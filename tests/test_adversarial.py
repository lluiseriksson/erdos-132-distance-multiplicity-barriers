import ast
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_erdos132 as v132  # noqa: E402


def test_ast_purity_self_audit():
    purity = v132.ast_purity_audit(ROOT / "scripts" / "verify_erdos132.py")
    assert purity["float_literals"] == 0
    assert purity["float_calls"] == 0
    assert purity["ast_div"] == 0
    assert purity["math_imports"] == 0
    assert purity["ast_clean"] is True


def test_manifest_and_16_certificates_sha256():
    manifest = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text(encoding="utf-8"))
    assert len(manifest["certificates"]) == 16
    assert manifest["ast_purity"]["ast_clean"] is True
    for entry in manifest["certificates"]:
        cid = entry["id"]
        fpath = ROOT / "certificates" / f"{cid}.json"
        assert fpath.exists()
        raw = fpath.read_text(encoding="utf-8").encode("utf-8")
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_nonempty_and_id(cid):
    data = json.loads((ROOT / "certificates" / f"{cid}.json").read_text(encoding="utf-8"))
    assert data["id"] == cid
    assert "title" in data


@pytest.mark.parametrize("A,B", [(1, 3), (4, 12), (9, 27), (5, 7), (10, 15)])
def test_cm4_diamond_universal(A, B):
    assert v132.cm4_det(A, A, A, A, A, B) == 2 * A * B * (3 * A - B)


@pytest.mark.parametrize("A", [1, 2, 4, 7, 16])
def test_cm4_diamond_vanishes_at_3A(A):
    assert v132.cm4_det(A, A, A, A, A, 3 * A) == 0
    assert v132.cm4_det(A, A, A, A, A, 3 * A + 1) != 0


@pytest.mark.parametrize("A,B", [(1, 2), (4, 7), (4, 12), (5, 9), (8, 3)])
def test_cm4_iso_150_universal(A, B):
    assert v132.cm4_det(A, A, A, A, B, B) == -2 * A * (A * A - 4 * A * B + B * B)


@pytest.mark.parametrize("A,B", [(1, 1), (4, 8), (6, 2), (9, 3), (12, 4)])
def test_cm4_sym_22_and_square_diag(A, B):
    assert v132.cm4_det(A, A, A, B, B, B) == -2 * A * A * (A - 3 * B)
    assert v132.cm4_det(A, B, A, A, B, A) == 4 * B * B * (2 * A - B)


def test_z3_norm_multiplicative():
    pairs = [(1, 1), (2, -1), (8, 4), (8, -4), (5, 3), (-7, 2)]
    for x in pairs:
        for y in pairs:
            assert v132.z3_norm(v132.z3_mul(x, y)) == v132.z3_norm(x) * v132.z3_norm(y)


def test_z3_sign_exact_comparisons():
    assert v132.z3_sign(Fraction(8), Fraction(-4)) > 0
    assert v132.z3_sign(Fraction(7), Fraction(-4)) > 0  # 49 > 48
    assert v132.z3_sign(Fraction(6), Fraction(-4)) < 0  # 36 < 48
    assert v132.z3_sign(Fraction(-7), Fraction(4)) < 0


def test_r1_h2_roots_and_circumradius():
    A = (4, 0)
    for B in [(8, 4), (8, -4)]:
        res = v132.z3_add(v132.z3_sub(v132.z3_mul(B, B), v132.z3_scale(4, v132.z3_mul(A, B))), v132.z3_mul(A, A))
        assert res == (0, 0)
        assert v132.z3_mul(A, A) == v132.z3_mul(v132.z3_sub(v132.z3_scale(4, A), B), B)


def test_r1_h4_c02_barrier_verified():
    c02 = json.loads((ROOT / "certificates" / "C02.json").read_text(encoding="utf-8"))
    assert c02["hex_ext_triples_checked"] == 20
    assert c02["max_b_edges_achieved"] == 6
    assert c02["hex_ext_valid_3dist"] == 2


def test_r1_h2_c03_barrier_verified():
    c03 = json.loads((ROOT / "certificates" / "C03.json").read_text(encoding="utf-8"))
    assert c03["cand7_total_distinct_distances"] == 4
    assert c03["seed6_mults"]["8+4s3"] == 6


def test_moser_spindle_c04_barrier():
    c04 = json.loads((ROOT / "certificates" / "C04.json").read_text(encoding="utf-8"))
    assert c04["vertices"] == 7
    assert c04["total_pairs"] == 21
    assert c04["distinct_distances"] == 7
    assert c04["unit_edges_gt_7"] == 11
    assert c04["low_multiplicity_distances_le_7"] == 6


@pytest.mark.parametrize("n", [3, 4, 5, 6, 7, 8, 12, 16, 25, 30])
def test_regular_ngon_pair_sum_and_bound(n):
    k = n // 2
    mults = ([n] * (k - 1) + [k]) if (n % 2 == 0) else ([n] * k)
    assert sum(mults) == (n * (n - 1)) // 2
    assert all(m <= n for m in mults)


def test_hex19_exhaustive_no_single_low_mult():
    c13 = json.loads((ROOT / "certificates" / "C13.json").read_text(encoding="utf-8"))
    assert c13["subsets_checked"] == 18564
    assert c13["min_low_mult_observed"] >= 2
    assert c13["distinct_distance_hist"]["3"] >= 1


def test_ptolemy_integer_quads_c14():
    c14 = json.loads((ROOT / "certificates" / "C14.json").read_text(encoding="utf-8"))
    assert c14["convex_quads_audited"] >= 120
    assert c14["opposite_side_diameter_violations"] == 0


def test_tri_sq_norm_definiteness():
    for u in range(-6, 7):
        for v in range(-6, 7):
            val = v132.tri_sq_norm(u, v)
            assert val >= 0
            assert (val == 0) == (u == 0 and v == 0)
            assert 4 * val == (2 * u + v) ** 2 + 3 * (v ** 2)


def test_adversarial_perturbed_diamond_fails_flatness():
    # Perturbing B=12 -> B=11 or B=13 breaks Cayley-Menger flatness CM4 == 0
    for B in [10, 11, 13, 14, 15]:
        assert v132.cm4_det(4, 4, 4, 4, 4, B) != 0
