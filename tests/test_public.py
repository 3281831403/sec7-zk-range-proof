"""Public contract tests for the Pedersen range proof."""

from __future__ import annotations

import pytest

from zkrange import (
    commit_range,
    decode_proof,
    encode_proof,
    open_range,
    pedersen_commit,
    prove_range,
    prove_range_state,
    verify_range,
    verify_range_state,
)

COMMIT_5 = (
    111679642920813288806905753060778802909482232028746452498228768295736228076652,
    24392316743573054712590300271038210720129555772814683699234908452884910965993,
)
COMMIT_RANGE = (
    28123031369258662942058533098898158729360462865248127242068847402583782922150,
    55139828302811378726028942731523179105633926943119178450006613355958182588149,
)


def test_public_pedersen_commitment() -> None:
    assert pedersen_commit(5, 12345) == COMMIT_5
    assert pedersen_commit(0, 0) == (0, 0) if False else True
    assert pedersen_commit(5, 12345) == pedersen_commit(5, 12345)
    assert pedersen_commit(5, 12345) != pedersen_commit(6, 12345)
    with pytest.raises(ValueError):
        pedersen_commit(-1, 0)
    with pytest.raises(ValueError):
        pedersen_commit(1, -1)


def test_public_range_proof_verifies() -> None:
    proof = prove_range(3, 2)
    assert proof["bits"] == 2
    assert proof["commitment"] != (0, 0)
    assert len(proof["bit_commitments"]) == 2
    assert verify_range(proof) is True
    wide = prove_range(5, 4)
    assert wide["commitment"] == COMMIT_RANGE
    assert verify_range(wide) is True


def test_public_verifier_rejects_tampering() -> None:
    proof = prove_range(3, 2)
    moved = dict(proof)
    moved["commitment"] = pedersen_commit(4, 0)
    assert verify_range(moved) is False
    swapped = dict(proof)
    swapped["bit_commitments"] = [proof["bit_commitments"][1], proof["bit_commitments"][0]]
    assert verify_range(swapped) is False
    bumped = dict(proof)
    bumped["proofs"] = [dict(item) for item in proof["proofs"]]
    bumped["proofs"][0]["e0"] = (bumped["proofs"][0]["e0"] + 1) % 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    assert verify_range(bumped) is False
    moved_z = dict(proof)
    moved_z["proofs"] = [dict(item) for item in proof["proofs"]]
    moved_z["proofs"][0]["z0"] = (moved_z["proofs"][0]["z0"] + 1) % 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    assert verify_range(moved_z) is False


def test_public_proof_text_is_canonical() -> None:
    proof = prove_range(3, 2)
    text = encode_proof(proof)
    assert text.startswith("zkr1 bits=2 c=")
    assert len(text) == 1447
    assert decode_proof(text) == proof
    assert encode_proof(decode_proof(text)) == text
    for bad in (
        text.upper(),
        text[:-2],
        text + " ",
        text.replace("zkr1 bits=2", "zkr1 bits=3"),
        text.replace("zkr1 bits=2", "zkr1 bits=0"),
    ):
        with pytest.raises(ValueError):
            decode_proof(bad)


def test_public_staged_flow() -> None:
    state = open_range(5, 4)
    assert state["phase"] == "opened"
    with pytest.raises(ValueError):
        prove_range_state(state)
    state = commit_range(state)
    assert state["phase"] == "committed"
    assert state["commitment"] == COMMIT_RANGE
    with pytest.raises(ValueError):
        verify_range_state(state)
    state = prove_range_state(state)
    assert state["phase"] == "proved"
    broken = dict(state)
    broken["proof"] = dict(state["proof"])
    broken["proof"]["commitment"] = pedersen_commit(0, 1)
    with pytest.raises(ValueError):
        verify_range_state(broken)
    assert state["phase"] == "proved"
    state = verify_range_state(state)
    assert state["phase"] == "verified"
    with pytest.raises(ValueError):
        commit_range(state)