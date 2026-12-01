"""Pedersen commitments with a bitwise OR proof for a bounded range.

The prover commits to every bit of the value, proves each bit commitment opens
to zero or one with a Chaum-Pedersen disjunction, and the verifier checks both
the disjunctions and that the weighted sum of the bit commitments equals the
public commitment.  The staged flow is opened -> committed -> proved ->
verified; a rejected proof leaves the state untouched.
"""

from __future__ import annotations

import hashlib
import re

_FIELD = 2 ** 256 - 2 ** 32 - 977
_ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
_G = (_GX, _GY)
_MAX_BITS = 16
_PROOF_TEXT = re.compile(
    r"^zkr1 bits=([1-9]|1[0-6]) c=([0-9a-f]{64}),([0-9a-f]{64}) b=("
    r"(?:[0-9a-f]{64},[0-9a-f]{64})(?:;(?:[0-9a-f]{64},[0-9a-f]{64}))*) p=("
    r"(?:[0-9a-f]{64},){7}[0-9a-f]{64}(?:;(?:[0-9a-f]{64},){7}[0-9a-f]{64})*)\Z"
)


def _digest(data):
    return hashlib.sha256(data).digest()


def _hash_int(data):
    return int.from_bytes(_digest(data), "big") % (_ORDER - 1) + 1


def _hash_point(label):
    counter = 0
    while True:
        x = int.from_bytes(_digest(label + counter.to_bytes(4, "big")), "big") % _FIELD
        rhs = (x * x * x + 7) % _FIELD
        y = pow(rhs, (_FIELD + 1) // 4, _FIELD)
        if y * y % _FIELD == rhs:
            return (x, y if y % 2 == 0 else _FIELD - y)
        counter += 1


_H = _hash_point(b"zkrange-h|")


def _inv(value, modulus):
    return pow(value, -1, modulus)


def _point_add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    if left[0] == right[0] and (left[1] + right[1]) % _FIELD == 0:
        return None
    if left == right:
        slope = 3 * left[0] * left[0] * _inv(2 * left[1], _FIELD) % _FIELD
    else:
        slope = (right[1] - left[1]) * _inv(right[0] - left[0], _FIELD) % _FIELD
    x = (slope * slope - left[0] - right[0]) % _FIELD
    y = (slope * (left[0] - x) - left[1]) % _FIELD
    return (x, y)


def _point_sub(left, right):
    return _point_add(left, (right[0], (-right[1]) % _FIELD))


def _point_mul(scalar, point=_G):
    scalar %= _ORDER
    result = None
    addend = point
    while scalar:
        if scalar & 1:
            result = _point_add(result, addend)
        addend = _point_add(addend, addend)
        scalar >>= 1
    return result


def _encoded_point(point):
    if point is None:
        return b"\x00" * 64
    return point[0].to_bytes(32, "big") + point[1].to_bytes(32, "big")


def _on_curve(point):
    if not isinstance(point, tuple) or len(point) != 2:
        return False
    if not all(type(value) is int for value in point):
        return False
    x, y = point
    if not (0 <= x < _FIELD and 0 <= y < _FIELD):
        return False
    return (y * y - x * x * x - 7) % _FIELD == 0


def _check_point(point):
    if not _on_curve(point):
        raise ValueError("invalid point")
    return point


def _check_scalar(value):
    if type(value) is not int or not (0 <= value < _ORDER):
        raise ValueError("invalid scalar")
    return value


def pedersen_commit(value, blinding):
    """Commit to a value as value*G + blinding*H."""
    if type(value) is not int or not (0 <= value < _ORDER):
        raise ValueError("invalid value")
    if type(blinding) is not int or not (0 <= blinding < _ORDER):
        raise ValueError("invalid blinding")
    return _point_add(_point_mul(value), _point_mul(blinding, _H))


def _blinding(value, bits):
    return _hash_int(
        b"zkrange-blind|" + value.to_bytes(8, "big") + bits.to_bytes(2, "big")
    )


def _challenge(commitment, index, a0, a1, bits):
    return int.from_bytes(
        _digest(
            b"zkrange-or|"
            + _encoded_point(commitment)
            + index.to_bytes(4, "big")
            + _encoded_point(a0)
            + _encoded_point(a1)
            + bits.to_bytes(2, "big")
        ),
        "big",
    ) % _ORDER


def _bit_proof(global_commitment, bit_commitment, bit, blinding_of_bit, index, value, bits):
    base = (
        value.to_bytes(8, "big")
        + blinding_of_bit.to_bytes(32, "big")
        + index.to_bytes(4, "big")
        + bits.to_bytes(2, "big")
    )
    points = [bit_commitment, _point_sub(bit_commitment, _G)]
    k = _hash_int(b"zkrange-k|" + base)
    e_false = _hash_int(b"zkrange-e|" + base + b"|false") % _ORDER
    z_false = _hash_int(b"zkrange-z|" + base + b"|false")
    false_index = 1 - bit
    a_false = _point_sub(
        _point_mul(z_false, _H), _point_mul(e_false, points[false_index])
    )
    a_true = _point_mul(k, _H)
    if bit == 0:
        a0, a1 = a_true, a_false
    else:
        a0, a1 = a_false, a_true
    total = _challenge(global_commitment, index, a0, a1, bits)
    e_true = (total - e_false) % _ORDER
    z_true = (k + e_true * blinding_of_bit) % _ORDER
    if bit == 0:
        return {"a0": a0, "a1": a1, "e0": e_true, "e1": e_false, "z0": z_true, "z1": z_false}
    return {"a0": a0, "a1": a1, "e0": e_false, "e1": e_true, "z0": z_false, "z1": z_true}


def prove_range(value, bits):
    """Build a range proof for a value in [0, 2**bits)."""
    if type(bits) is not int or not (1 <= bits <= _MAX_BITS):
        raise ValueError("invalid bits")
    if type(value) is not int or not (0 <= value < (1 << bits)):
        raise ValueError("invalid value")
    blinding = _blinding(value, bits)
    commitment = pedersen_commit(value, blinding)
    bit_blindings = [
        _hash_int(
            b"zkrange-r|"
            + value.to_bytes(8, "big")
            + blinding.to_bytes(32, "big")
            + index.to_bytes(4, "big")
        )
        for index in range(bits - 1)
    ]
    weighted = 0
    for index, part in enumerate(bit_blindings):
        weighted = (weighted + (1 << index) * part) % _ORDER
    last_weight = pow(1 << (bits - 1), -1, _ORDER)
    bit_blindings.append(((blinding - weighted) % _ORDER) * last_weight % _ORDER)
    bit_commitments = []
    proofs = []
    for index in range(bits):
        bit = (value >> index) & 1
        bit_commitment = _point_add(
            _point_mul(bit), _point_mul(bit_blindings[index], _H)
        )
        bit_commitments.append(bit_commitment)
        proofs.append(
            _bit_proof(
                commitment,
                bit_commitment,
                bit,
                bit_blindings[index],
                index,
                value,
                bits,
            )
        )
    return {
        "bits": bits,
        "commitment": commitment,
        "bit_commitments": bit_commitments,
        "proofs": proofs,
    }


def verify_range(proof):
    """Verify structure, the weighted sum and every bit disjunction."""
    if not isinstance(proof, dict) or frozenset(proof) != frozenset(
        ("bits", "commitment", "bit_commitments", "proofs")
    ):
        raise ValueError("invalid proof")
    bits = proof["bits"]
    if type(bits) is not int or not (1 <= bits <= _MAX_BITS):
        raise ValueError("invalid proof")
    commitment = _check_point(proof["commitment"])
    bit_commitments = proof["bit_commitments"]
    proofs = proof["proofs"]
    if not isinstance(bit_commitments, (list, tuple)) or len(bit_commitments) != bits:
        raise ValueError("invalid proof")
    if not isinstance(proofs, (list, tuple)) or len(proofs) != bits:
        raise ValueError("invalid proof")
    total = None
    for index, bit_commitment in enumerate(bit_commitments):
        _check_point(bit_commitment)
        total = _point_add(total, _point_mul(1 << index, bit_commitment))
    parsed = []
    for item in proofs:
        if not isinstance(item, dict) or frozenset(item) != frozenset(
            ("a0", "a1", "e0", "e1", "z0", "z1")
        ):
            raise ValueError("invalid proof")
        a0 = _check_point(item["a0"])
        a1 = _check_point(item["a1"])
        e0 = _check_scalar(item["e0"])
        e1 = _check_scalar(item["e1"])
        z0 = _check_scalar(item["z0"])
        z1 = _check_scalar(item["z1"])
        parsed.append((a0, a1, e0, e1, z0, z1))
    if total != commitment:
        return False
    for index, (a0, a1, e0, e1, z0, z1) in enumerate(parsed):
        challenge = _challenge(commitment, index, a0, a1, bits)
        p0 = bit_commitments[index]
        p1 = _point_sub(p0, _G)
        if (e0 + e1) % _ORDER != challenge:
            return False
        if _point_mul(z0, _H) != _point_add(a0, _point_mul(e0, p0)):
            return False
        if _point_mul(z1, _H) != _point_add(a1, _point_mul(e1, p1)):
            return False
    return True


def encode_proof(proof):
    """Render a proof as one canonical line."""
    if not isinstance(proof, dict) or frozenset(proof) != frozenset(
        ("bits", "commitment", "bit_commitments", "proofs")
    ):
        raise ValueError("invalid proof")
    bits = proof["bits"]
    if type(bits) is not int or not (1 <= bits <= _MAX_BITS):
        raise ValueError("invalid proof")
    commitment = _check_point(proof["commitment"])
    bit_commitments = proof["bit_commitments"]
    proofs = proof["proofs"]
    if not isinstance(bit_commitments, (list, tuple)) or not isinstance(
        proofs, (list, tuple)
    ):
        raise ValueError("invalid proof")
    if len(bit_commitments) != bits or len(proofs) != bits:
        raise ValueError("invalid proof")
    b_parts = []
    for point in bit_commitments:
        point = _check_point(point)
        b_parts.append("%064x,%064x" % point)
    p_parts = []
    for item in proofs:
        if not isinstance(item, dict) or frozenset(item) != frozenset(
            ("a0", "a1", "e0", "e1", "z0", "z1")
        ):
            raise ValueError("invalid proof")
        _check_point(item["a0"])
        _check_point(item["a1"])
        for field in ("e0", "e1", "z0", "z1"):
            _check_scalar(item[field])
        values = (
            item["a0"][0],
            item["a0"][1],
            item["a1"][0],
            item["a1"][1],
            item["e0"],
            item["e1"],
            item["z0"],
            item["z1"],
        )
        p_parts.append(",".join("%064x" % value for value in values))
    return "zkr1 bits=%d c=%064x,%064x b=%s p=%s" % (
        bits,
        commitment[0],
        commitment[1],
        ";".join(b_parts),
        ";".join(p_parts),
    )


def decode_proof(text):
    """Parse canonical proof text and validate every field."""
    if not isinstance(text, str):
        raise ValueError("invalid proof")
    match = _PROOF_TEXT.match(text)
    if match is None:
        raise ValueError("invalid proof")
    bits = int(match.group(1))
    commitment = (int(match.group(2), 16), int(match.group(3), 16))
    _check_point(commitment)
    bit_commitments = []
    for segment in match.group(4).split(";"):
        x_hex, y_hex = segment.split(",")
        bit_commitments.append((int(x_hex, 16), int(y_hex, 16)))
    proofs = []
    for segment in match.group(5).split(";"):
        fields = [int(value, 16) for value in segment.split(",")]
        proofs.append(
            {
                "a0": (fields[0], fields[1]),
                "a1": (fields[2], fields[3]),
                "e0": fields[4],
                "e1": fields[5],
                "z0": fields[6],
                "z1": fields[7],
            }
        )
    if len(bit_commitments) != bits or len(proofs) != bits:
        raise ValueError("invalid proof")
    for point in bit_commitments:
        _check_point(point)
    for item in proofs:
        _check_point(item["a0"])
        _check_point(item["a1"])
        for field in ("e0", "e1", "z0", "z1"):
            _check_scalar(item[field])
    return {
        "bits": bits,
        "commitment": commitment,
        "bit_commitments": bit_commitments,
        "proofs": proofs,
    }


def open_range(value, bits):
    """Stage 1: validate a range statement and derive its blinding."""
    if type(bits) is not int or not (1 <= bits <= _MAX_BITS):
        raise ValueError("invalid bits")
    if type(value) is not int or not (0 <= value < (1 << bits)):
        raise ValueError("invalid value")
    return {
        "phase": "opened",
        "value": value,
        "bits": bits,
        "blinding": _blinding(value, bits),
        "commitment": None,
        "proof": None,
    }


def commit_range(state):
    """Stage 2: publish the Pedersen commitment."""
    if not isinstance(state, dict) or state.get("phase") != "opened":
        raise ValueError("bad phase")
    committed = dict(state)
    committed["commitment"] = pedersen_commit(state["value"], state["blinding"])
    committed["phase"] = "committed"
    return committed


def prove_range_state(state):
    """Stage 3: build the bitwise range proof."""
    if not isinstance(state, dict) or state.get("phase") != "committed":
        raise ValueError("bad phase")
    proof = prove_range(state["value"], state["bits"])
    if proof["commitment"] != state["commitment"]:
        raise ValueError("invalid proof")
    proved = dict(state)
    proved["proof"] = proof
    proved["phase"] = "proved"
    return proved


def verify_range_state(state):
    """Stage 4: verify the proof; failure leaves the state untouched."""
    if not isinstance(state, dict) or state.get("phase") != "proved":
        raise ValueError("bad phase")
    proof = state.get("proof")
    if (
        not isinstance(proof, dict)
        or "commitment" not in state
        or proof.get("commitment") != state["commitment"]
    ):
        raise ValueError("invalid proof")
    if not verify_range(proof):
        raise ValueError("invalid proof")
    verified = dict(state)
    verified["phase"] = "verified"
    return verified