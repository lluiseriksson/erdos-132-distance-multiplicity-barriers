/-!
# Erdos #132 Planar Distance-Multiplicity & Rigidity Barriers — Pure Lean 4 Init

Zero Mathlib, zero `Classical.choice`, zero `sorryAx`.
Formalizes:
1. Exact Z^2 / Z[i] complex Ptolemy identity & squared-norm Cauchy bounds.
2. Exact 5x5 Cayley-Menger 4-point flatness determinant `cm4Det` and 5 universal
   polynomial factorizations, deriving the diamond `B = 3*A` (`R1.H4`) and
   dodecagonal `B^2 - 4*A*B + A^2 = 0` (`R1.H2`) rigidity equations plus
   equilateral/isosceles circumradius formulas.
3. Exact Z[sqrt(3)] (`Z3`) Galois norm multiplicativity & `R1.H2` root/circumradius
   identities, plus triangular lattice `Z[omega]` squared-norm positivity.
4. Constructive `R1.H4` pigeonhole degree forcing (`max deg >= 2`), finite
   distance-multiplicity pair sums, and regular `n`-gon all-<=n bounds.
-/

namespace Erdos132DistanceBarriers

/-- Exact squared Euclidean distance on `Int × Int`. -/
def sqDist (p q : Int × Int) : Int :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

theorem sqDist_symm (p q : Int × Int) : sqDist p q = sqDist q p := by
  simp only [sqDist]
  have hx : (p.1 - q.1) * (p.1 - q.1) = (q.1 - p.1) * (q.1 - p.1) := by
    have h : p.1 - q.1 = -(q.1 - p.1) := by omega
    rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hy : (p.2 - q.2) * (p.2 - q.2) = (q.2 - p.2) * (q.2 - p.2) := by
    have h : p.2 - q.2 = -(q.2 - p.2) := by omega
    rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [hx, hy]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq] at hmul
    exact hmul

theorem sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hz : x = 0
    · exact hz
    · exfalso
      by_cases hp : 0 < x
      · have : 0 < x * x := Int.mul_pos hp hp
        omega
      · have hn : 0 < -x := by omega
        have : 0 < (-x) * (-x) := Int.mul_pos hn hn
        have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
  · intro h
    rw [h]
    rfl

theorem sqDist_nonneg (p q : Int × Int) : 0 ≤ sqDist p q := by
  simp only [sqDist]
  exact Int.add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sqDist_translate (dx dy : Int) (p q : Int × Int) :
    sqDist (p.1 + dx, p.2 + dy) (q.1 + dx, q.2 + dy) = sqDist p q := by
  simp only [sqDist]
  have hx : p.1 + dx - (q.1 + dx) = p.1 - q.1 := by omega
  have hy : p.2 + dy - (q.2 + dy) = p.2 - q.2 := by omega
  rw [hx, hy]

theorem sqDist_eq_zero_iff (p q : Int × Int) :
    sqDist p q = 0 ↔ p.1 = q.1 ∧ p.2 = q.2 := by
  constructor
  · intro h
    simp only [sqDist] at h
    have hx0 := sq_nonneg (p.1 - q.1)
    have hy0 := sq_nonneg (p.2 - q.2)
    have hx : (p.1 - q.1) * (p.1 - q.1) = 0 := by omega
    have hy : (p.2 - q.2) * (p.2 - q.2) = 0 := by omega
    have h1 : p.1 - q.1 = 0 := (sq_eq_zero_iff _).mp hx
    have h2 : p.2 - q.2 = 0 := (sq_eq_zero_iff _).mp hy
    exact ⟨by omega, by omega⟩
  · intro h
    simp only [sqDist]
    have h1 : p.1 - q.1 = 0 := by omega
    have h2 : p.2 - q.2 = 0 := by omega
    rw [h1, h2]
    rfl

-- =========================================================================
-- Section 2: Gaussian Integer Ring Z[i] & Complex Ptolemy Identity
-- =========================================================================

def ziAdd (z w : Int × Int) : Int × Int := (z.1 + w.1, z.2 + w.2)
def ziSub (z w : Int × Int) : Int × Int := (z.1 - w.1, z.2 - w.2)
def ziMul (z w : Int × Int) : Int × Int := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def ziNorm (z : Int × Int) : Int := z.1 * z.1 + z.2 * z.2

theorem ziNorm_eq_sqDist (p q : Int × Int) : ziNorm (ziSub p q) = sqDist p q := rfl

theorem ziNorm_nonneg (z : Int × Int) : 0 ≤ ziNorm z := by
  simp only [ziNorm]
  exact Int.add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact Brahmagupta-Fibonacci / Z[i] norm multiplicativity. -/
theorem ziNorm_mul (z w : Int × Int) : ziNorm (ziMul z w) = ziNorm z * ziNorm w := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩
  simp only [ziNorm, ziMul, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc]
  have s1 : a * (c * (a * c)) = a * (a * (c * c)) := by ac_rfl
  have s2 : b * (d * (b * d)) = b * (b * (d * d)) := by ac_rfl
  have s3 : a * (d * (a * d)) = a * (a * (d * d)) := by ac_rfl
  have s4 : b * (c * (b * c)) = b * (b * (c * c)) := by ac_rfl
  have c1 : b * (d * (a * c)) = a * (b * (c * d)) := by ac_rfl
  have c2 : a * (c * (b * d)) = a * (b * (c * d)) := by ac_rfl
  have c3 : b * (c * (a * d)) = a * (b * (c * d)) := by ac_rfl
  have c4 : a * (d * (b * c)) = a * (b * (c * d)) := by ac_rfl
  rw [s1, s2, s3, s4, c1, c2, c3, c4]
  omega

/-- Exact complex Ptolemy identity over Z[i]:
    `(z1 - z2)(z3 - z4) + (z1 - z4)(z2 - z3) = (z1 - z3)(z2 - z4)`. -/
theorem complex_ptolemy_identity (z1 z2 z3 z4 : Int × Int) :
    ziAdd (ziMul (ziSub z1 z2) (ziSub z3 z4)) (ziMul (ziSub z1 z4) (ziSub z2 z3)) =
    ziMul (ziSub z1 z3) (ziSub z2 z4) := by
  rcases z1 with ⟨x1, y1⟩; rcases z2 with ⟨x2, y2⟩
  rcases z3 with ⟨x3, y3⟩; rcases z4 with ⟨x4, y4⟩
  simp only [ziAdd, ziMul, ziSub, Int.sub_mul, Int.mul_sub]
  apply Prod.ext <;> dsimp
  · have c1 : x3 * x2 = x2 * x3 := Int.mul_comm _ _
    have c2 : x4 * x2 = x2 * x4 := Int.mul_comm _ _
    have c3 : x4 * x3 = x3 * x4 := Int.mul_comm _ _
    have c4 : y3 * y2 = y2 * y3 := Int.mul_comm _ _
    have c5 : y4 * y2 = y2 * y4 := Int.mul_comm _ _
    have c6 : y4 * y3 = y3 * y4 := Int.mul_comm _ _
    rw [c1, c2, c3, c4, c5, c6]
    omega
  · try rw [Int.mul_comm x3 y2]
    try rw [Int.mul_comm x4 y2]
    try rw [Int.mul_comm x4 y3]
    try rw [Int.mul_comm x2 y3]
    try rw [Int.mul_comm x2 y4]
    try rw [Int.mul_comm x3 y4]
    try rw [Int.mul_comm x1 y2]
    try rw [Int.mul_comm x1 y3]
    try rw [Int.mul_comm x1 y4]
    try rw [Int.mul_comm x2 y1]
    try rw [Int.mul_comm x3 y1]
    try rw [Int.mul_comm x4 y1]
    omega

/-- Parallelogram norm identity over Z[i]. -/
theorem zi_parallelogram_id (a b : Int × Int) :
    ziNorm (ziAdd a b) + ziNorm (ziSub a b) = 2 * (ziNorm a + ziNorm b) := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
  simp only [ziNorm, ziAdd, ziSub, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm ax bx, Int.mul_comm ay by_]
  omega

/-- Squared norm of a sum is at most twice the sum of squared norms. -/
theorem ziNorm_add_le (a b : Int × Int) :
    ziNorm (ziAdd a b) ≤ 2 * (ziNorm a + ziNorm b) := by
  have hp := zi_parallelogram_id a b
  have hn := ziNorm_nonneg (ziSub a b)
  omega

/-- Weak squared Ptolemy inequality for arbitrary 4 integer lattice points:
    `sq(z1,z3) * sq(z2,z4) <= 2 * (sq(z1,z2)*sq(z3,z4) + sq(z1,z4)*sq(z2,z3))`. -/
theorem squared_ptolemy_weak_bound (z1 z2 z3 z4 : Int × Int) :
    sqDist z1 z3 * sqDist z2 z4 ≤
    2 * (sqDist z1 z2 * sqDist z3 z4 + sqDist z1 z4 * sqDist z2 z3) := by
  have hid := complex_ptolemy_identity z1 z2 z3 z4
  have hle := ziNorm_add_le (ziMul (ziSub z1 z2) (ziSub z3 z4)) (ziMul (ziSub z1 z4) (ziSub z2 z3))
  rw [hid] at hle
  rw [ziNorm_mul, ziNorm_mul, ziNorm_mul] at hle
  simpa only [ziNorm_eq_sqDist] using hle

-- =========================================================================
-- Section 3: Exact 5x5 Cayley-Menger Determinant & Rigidity Factorizations
-- =========================================================================

/-- Exact expanded 5x5 Cayley-Menger determinant on 6 squared pairwise distances. -/
def cm4Det (s12 s13 s23 s14 s24 s34 : Int) : Int :=
  -2 * s12 * s12 * s34 - 2 * s12 * s13 * s23 + 2 * s12 * s13 * s24 + 2 * s12 * s13 * s34 +
  2 * s12 * s14 * s23 - 2 * s12 * s14 * s24 + 2 * s12 * s14 * s34 + 2 * s12 * s23 * s34 +
  2 * s12 * s24 * s34 - 2 * s12 * s34 * s34 - 2 * s13 * s13 * s24 + 2 * s13 * s14 * s23 +
  2 * s13 * s14 * s24 - 2 * s13 * s14 * s34 + 2 * s13 * s23 * s24 - 2 * s13 * s24 * s24 +
  2 * s13 * s24 * s34 - 2 * s14 * s14 * s23 - 2 * s14 * s23 * s23 + 2 * s14 * s23 * s24 +
  2 * s14 * s23 * s34 - 2 * s23 * s24 * s34

/-- Diamond `(A, A, A, A, A, B)` Cayley-Menger factorization (`R1.H4`). -/
theorem cm4_diamond (A B : Int) :
    cm4Det A A A A A B = 2 * A * B * (3 * A - B) := by
  simp only [cm4Det, Int.mul_sub, Int.mul_assoc]
  have h1 : 2 * (A * (B * (3 * A))) = 6 * (A * (A * B)) := by
    have h6 : (2 : Int) * 3 = 6 := rfl
    have ht : 2 * (A * (B * (3 * A))) = (2 * 3) * (A * (A * B)) := by ac_rfl
    rw [ht, h6]
  have s1 : B * A = A * B := Int.mul_comm _ _
  have s2 : B * (B * A) = A * (B * B) := by ac_rfl
  try rw [h1]
  try rw [s1]
  try rw [s2]
  omega

/-- Planar diamond flatness (`A > 0`, `B > 0`) forces `B = 3*A` (`b^2 = 3a^2`, `R1.H4`). -/
theorem cm4_diamond_forces_three (A B : Int) (hA : 0 < A) (hB : 0 < B)
    (hcm : cm4Det A A A A A B = 0) : B = 3 * A := by
  rw [cm4_diamond] at hcm
  have h2ab : 0 < 2 * A * B := Int.mul_pos (by omega) hB
  rcases Int.mul_eq_zero.mp hcm with h0 | h1 <;> omega

/-- Dodecagonal isosceles `(A, A, A, A, B, B)` Cayley-Menger factorization (`R1.H2`). -/
theorem cm4_iso_150 (A B : Int) :
    cm4Det A A A A B B = -2 * A * (A * A - 4 * A * B + B * B) := by
  simp only [cm4Det, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have hr : -2 * (A * (4 * (A * B))) = -8 * (A * (A * B)) := by
    have c : (-2 : Int) * 4 = -8 := rfl
    have ht : -2 * (A * (4 * (A * B))) = (-2 * 4) * (A * (A * B)) := by ac_rfl
    rw [ht, c]
  have s4 : B * A = A * B := Int.mul_comm _ _
  have s1 : B * (A * A) = A * (A * B) := by ac_rfl
  have s2 : B * (A * B) = A * (B * B) := by ac_rfl
  try rw [hr]
  try rw [s4]
  try rw [s1]
  try rw [s2]
  omega

/-- Planar flatness of `(A, A, A, A, B, B)` forces `(b^2)^2 - 4a^2 b^2 + a^4 = 0` (`R1.H2`). -/
theorem cm4_iso_150_forces_quartic (A B : Int) (hA : 0 < A)
    (hcm : cm4Det A A A A B B = 0) : B * B - 4 * A * B + A * A = 0 := by
  rw [cm4_iso_150] at hcm
  have hneg : -2 * A ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp hcm with h0 | h1
  · exact absurd h0 hneg
  · omega

/-- Equilateral circumradius Cayley-Menger factorization (`B = A/3`). -/
theorem cm4_sym_22 (A B : Int) :
    cm4Det A A A B B B = -2 * A * A * (A - 3 * B) := by
  simp only [cm4Det, Int.mul_sub, Int.mul_assoc]
  have hr : -2 * (A * (A * (3 * B))) = -6 * (A * (A * B)) := by
    have c : (-2 : Int) * 3 = -6 := rfl
    have ht : -2 * (A * (A * (3 * B))) = (-2 * 3) * (A * (A * B)) := by ac_rfl
    rw [ht, c]
  have s4 : B * A = A * B := Int.mul_comm _ _
  have s1 : B * (A * A) = A * (A * B) := by ac_rfl
  have s2 : B * (A * B) = A * (B * B) := by ac_rfl
  try rw [hr]
  try rw [s4]
  try rw [s1]
  try rw [s2]
  omega

theorem cm4_sym_22_forces_circum (A B : Int) (hA : 0 < A)
    (hcm : cm4Det A A A B B B = 0) : A = 3 * B := by
  rw [cm4_sym_22] at hcm
  have haa : 0 < A * A := Int.mul_pos hA hA
  have hne : -2 * (A * A) ≠ 0 := by omega
  rw [Int.mul_assoc (-2) A A] at hcm
  rcases Int.mul_eq_zero.mp hcm with h0 | h1
  · exact absurd h0 hne
  · omega

/-- Square diagonal Cayley-Menger factorization (`B = 2*A`) for `s12=s23=s14=s34=A`, `s13=s24=B`. -/
theorem cm4_square_diag (A B : Int) :
    cm4Det A B A A B A = 4 * B * B * (2 * A - B) := by
  simp only [cm4Det, Int.mul_sub, Int.mul_assoc]
  have hr : 4 * (B * (B * (2 * A))) = 8 * (A * (B * B)) := by
    have c : (4 : Int) * 2 = 8 := rfl
    have ht : 4 * (B * (B * (2 * A))) = (4 * 2) * (A * (B * B)) := by ac_rfl
    rw [ht, c]
  have s4 : B * A = A * B := Int.mul_comm _ _
  have s1 : B * (A * A) = A * (A * B) := by ac_rfl
  have s2 : B * (A * B) = A * (B * B) := by ac_rfl
  try rw [hr]
  try rw [s4]
  try rw [s1]
  try rw [s2]
  omega

theorem cm4_square_diag_forces_two (A B : Int) (hB : 0 < B)
    (hcm : cm4Det A B A A B A = 0) : B = 2 * A := by
  rw [cm4_square_diag] at hcm
  have hbb : 0 < B * B := Int.mul_pos hB hB
  have hne : 4 * (B * B) ≠ 0 := by omega
  rw [Int.mul_assoc 4 B B] at hcm
  rcases Int.mul_eq_zero.mp hcm with h0 | h1
  · exact absurd h0 hne
  · omega

/-- Isosceles circumradius Cayley-Menger factorization for `(A, A, B)` triangle & circumradius `R`:
    `cm4Det A A B R R R = -2 * B * (A*A - 4*A*R + B*R)`. -/
theorem cm4_iso_circum (A B R : Int) :
    cm4Det A A B R R R = -2 * B * (A * A - 4 * A * R + B * R) := by
  simp only [cm4Det, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have h1 : -2 * (B * (A * A)) = -2 * (A * (A * B)) := by ac_rfl
  have h2 : -2 * (B * (4 * (A * R))) = -8 * (A * (B * R)) := by
    have c : (-2 : Int) * 4 = -8 := rfl
    have ht : -2 * (B * (4 * (A * R))) = (-2 * 4) * (A * (B * R)) := by ac_rfl
    rw [ht, c]
  have s1 : B * (A * R) = A * (B * R) := by ac_rfl
  have s2 : B * (R * A) = A * (B * R) := by ac_rfl
  have s3 : R * (B * A) = A * (B * R) := by ac_rfl
  have s4 : R * (A * B) = A * (B * R) := by ac_rfl
  have s5 : R * (A * R) = A * (R * R) := by ac_rfl
  have s6 : R * (R * A) = A * (R * R) := by ac_rfl
  have s7 : R * (R * B) = B * (R * R) := by ac_rfl
  have s8 : R * (B * R) = B * (R * R) := by ac_rfl
  have s9 : R * (B * B) = B * (B * R) := by ac_rfl
  have s10 : A * (R * B) = A * (B * R) := by ac_rfl
  try rw [h1]
  try rw [h2]
  try rw [s1]
  try rw [s2]
  try rw [s3]
  try rw [s4]
  try rw [s5]
  try rw [s6]
  try rw [s7]
  try rw [s8]
  try rw [s9]
  try rw [s10]
  omega

-- =========================================================================
-- Section 4: Exact Real Quadratic Ring Z[sqrt(3)] & Lattice Z[omega]
-- =========================================================================

/-- Elements `(a, b)` represent `a + b * sqrt(3)` in `Z[sqrt(3)]`. -/
def z3Add (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def z3Sub (x y : Int × Int) : Int × Int := (x.1 - y.1, x.2 - y.2)
def z3Mul (x y : Int × Int) : Int × Int := (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def z3Scale (k : Int) (x : Int × Int) : Int × Int := (k * x.1, k * x.2)
def z3Norm (x : Int × Int) : Int := x.1 * x.1 - 3 * x.2 * x.2

/-- Exact multiplicativity of the Galois field norm on `Z[sqrt(3)]`:
    `N(x * y) = N(x) * N(y)`. -/
theorem z3Norm_mul (x y : Int × Int) : z3Norm (z3Mul x y) = z3Norm x * z3Norm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [z3Norm, z3Mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
  have t1 : a * (c * (a * c)) = a * (a * (c * c)) := by ac_rfl
  have t2 : 3 * (b * (d * (3 * (b * d)))) = 9 * (b * (b * (d * d))) := by
    have h9 : (3 : Int) * 3 = 9 := rfl
    have ht : 3 * (b * (d * (3 * (b * d)))) = (3 * 3) * (b * (b * (d * d))) := by ac_rfl
    rw [ht, h9]
  have t3 : 3 * (b * (b * (3 * (d * d)))) = 9 * (b * (b * (d * d))) := by
    have h9 : (3 : Int) * 3 = 9 := rfl
    have ht : 3 * (b * (b * (3 * (d * d)))) = (3 * 3) * (b * (b * (d * d))) := by ac_rfl
    rw [ht, h9]
  have t4 : 3 * (b * (d * (a * c))) = 3 * (a * (b * (c * d))) := by ac_rfl
  have t5 : a * (c * (3 * (b * d))) = 3 * (a * (b * (c * d))) := by ac_rfl
  have t6 : 3 * (a * (d * (a * d))) = 3 * (a * (a * (d * d))) := by ac_rfl
  have t7 : 3 * (b * (c * (b * c))) = 3 * (b * (b * (c * c))) := by ac_rfl
  have t8 : 3 * (b * (c * (a * d))) = 3 * (a * (b * (c * d))) := by ac_rfl
  have t9 : 3 * (a * (d * (b * c))) = 3 * (a * (b * (c * d))) := by ac_rfl
  have t10 : a * (a * (3 * (d * d))) = 3 * (a * (a * (d * d))) := by ac_rfl
  have t11 : 3 * (b * (b * (c * c))) = 3 * (b * (b * (c * c))) := rfl
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
  omega

/-- Positive `Z[zeta_12]` root `B = 8 + 4*sqrt(3)` solves `(B)^2 - 4*A*B + A^2 = 0` for `A = 4`. -/
theorem r1_h2_dodec_pos_root_quartic :
    z3Add (z3Sub (z3Mul (8, 4) (8, 4)) (z3Scale 4 (z3Mul (4, 0) (8, 4)))) (z3Mul (4, 0) (4, 0)) = (0, 0) := by
  decide

/-- Negative `Z[zeta_12]` root `B' = 8 - 4*sqrt(3)` solves `(B')^2 - 4*A*B' + A^2 = 0` for `A = 4`. -/
theorem r1_h2_dodec_neg_root_quartic :
    z3Add (z3Sub (z3Mul (8, -4) (8, -4)) (z3Scale 4 (z3Mul (4, 0) (8, -4)))) (z3Mul (4, 0) (4, 0)) = (0, 0) := by
  decide

/-- Constructive circumradius equality in `Z[sqrt(3)]`: for `A = (4,0)` and `B = (8, 4)`,
    the `(A, A, B)` triangle circumradius `A^2 = (4A - B) * B` holds identically (`R = B`). -/
theorem r1_h2_circumradius_eq_side :
    z3Mul (4, 0) (4, 0) = z3Mul (z3Sub (z3Scale 4 (4, 0)) (8, 4)) (8, 4) := by
  decide

/-- Triangular Eisenstein lattice `Z[omega]` squared Euclidean norm `u^2 + u*v + v^2`. -/
def triSqNorm (u v : Int) : Int := u * u + u * v + v * v

/-- Exact sum-of-squares scaling identity `4 * (u^2 + u*v + v^2) = (2*u + v)^2 + 3*v^2`. -/
theorem four_mul_triSqNorm (u v : Int) :
    4 * triSqNorm u v = (2 * u + v) * (2 * u + v) + 3 * (v * v) := by
  simp only [triSqNorm, Int.add_mul, Int.mul_add, Int.mul_assoc]
  have h1 : 2 * (u * (2 * u)) = 4 * (u * u) := by
    have c : (2 : Int) * 2 = 4 := rfl
    have ht : 2 * (u * (2 * u)) = (2 * 2) * (u * u) := by ac_rfl
    rw [ht, c]
  have h2 : 2 * (u * v) = 2 * (u * v) := rfl
  have h3 : v * (2 * u) = 2 * (u * v) := by ac_rfl
  rw [h1, h3]
  omega

/-- Every point on the Eisenstein lattice `Z[omega]` has nonnegative squared distance. -/
theorem triSqNorm_nonneg (u v : Int) : 0 ≤ triSqNorm u v := by
  have h4 := four_mul_triSqNorm u v
  have hs1 := sq_nonneg (2 * u + v)
  have hs2 := sq_nonneg v
  omega

/-- Definiteness of `triSqNorm`: `u^2 + u*v + v^2 = 0 ↔ u = 0 ∧ v = 0`. -/
theorem triSqNorm_eq_zero_iff (u v : Int) : triSqNorm u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h4 := four_mul_triSqNorm u v
    have hs1 := sq_nonneg (2 * u + v)
    have hs2 := sq_nonneg v
    have hz1 : (2 * u + v) * (2 * u + v) = 0 := by omega
    have hz2 : v * v = 0 := by omega
    have hv : v = 0 := (sq_eq_zero_iff v).mp hz2
    have huv : 2 * u + v = 0 := (sq_eq_zero_iff (2 * u + v)).mp hz1
    exact ⟨by omega, hv⟩
  · intro h
    simp only [triSqNorm]
    rw [h.1, h.2]
    rfl

-- =========================================================================
-- Section 5: Graph-Degree Pigeonhole & Regular Polygon Multiplicity Bounds
-- =========================================================================

/-- Sum of multiplicities over a list of distances. -/
def sumMults : List Nat → Nat
  | [] => 0
  | m :: ms => m + sumMults ms

/-- Pigeonhole impossibility: if at most `low ≤ 1` distance has multiplicity `≤ n` while
    remaining distances have `≥ n + 1`, then `sumMults ms ≥ (ms.length - low) * (n + 1)`. -/
theorem sum_mults_ge_if_at_most_one_low :
    ∀ (ms : List Nat) (n low : Nat),
      (ms.filter (fun m => decide (m ≤ n))).length ≤ low →
      low ≤ 1 →
      sumMults ms ≥ (ms.length - low) * (n + 1) := by
  intro ms
  induction ms with
  | nil =>
    intro n low _ _
    simp [sumMults]
  | cons x xs ih =>
    intro n low hfilt hlow1
    simp only [List.filter, List.length] at hfilt ⊢
    by_cases hx : x ≤ n
    · have hdec : decide (x ≤ n) = true := decide_eq_true hx
      rw [hdec] at hfilt
      simp only [List.length_cons] at hfilt
      have hlow_pos : 1 ≤ low := by omega
      have hsub : (List.filter (fun m => decide (m ≤ n)) xs).length ≤ low - 1 := by omega
      have ih_xs := ih n (low - 1) hsub (by omega)
      have hlen : xs.length + 1 - low = xs.length - (low - 1) := by omega
      rw [hlen]
      simp only [sumMults]
      omega
    · have hdec : decide (x ≤ n) = false := decide_eq_false hx
      rw [hdec] at hfilt
      have hsub : (List.filter (fun m => decide (m ≤ n)) xs).length ≤ low := hfilt
      have ih_xs := ih n low hsub hlow1
      have hxgt : x ≥ n + 1 := by omega
      simp only [sumMults]
      by_cases hle : xs.length + 1 ≤ low
      · have hz : xs.length + 1 - low = 0 := by omega
        rw [hz, Nat.zero_mul]
        exact Nat.zero_le _
      · have hgt : low ≤ xs.length := by omega
        have hsplit : xs.length + 1 - low = (xs.length - low) + 1 := by omega
        rw [hsplit, Nat.add_mul, Nat.one_mul]
        omega

/-- Constructive `R1.H4` / 7-point 3-distance pigeonhole forcing:
    With `1` `b`-edge inside `{p0..p3}` and at most `3` `b`-edges inside `{r1,r2,r3}`,
    reaching `8` total `b`-edges forces at least one `r_i` to have `b`-degree `≥ 2` into `{p0..p3}`. -/
theorem r1_h4_pigeonhole_deg2 (d1 d2 d3 eR : Nat)
    (heR : eR ≤ 3) (htot : 1 + d1 + d2 + d3 + eR ≥ 8) :
    d1 ≥ 2 ∨ d2 ≥ 2 ∨ d3 ≥ 2 := by
  by_cases h1 : d1 ≥ 2
  · exact Or.inl h1
  · by_cases h2 : d2 ≥ 2
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : d3 ≥ 2
      · exact Or.inr (Or.inr h3)
      · exfalso
        omega

/-- Constructive `R1.H4` rigidity seal: under the hexagonal neighborhood cap `eCross + eR ≤ 5`,
    total `b`-edges satisfy `1 + eCross + eR ≤ 6 < 8`. -/
theorem r1_h4_hex_cap_excludes_8 (eCross eR : Nat) (hcap : eCross + eR ≤ 5) :
    ¬ (8 ≤ 1 + eCross + eR) := by
  omega

/-- Exact pair sum identity for even regular `2m`-gons (`m ≥ 1`):
    `m - 1` chord lengths occur `2m` times and the diameter occurs `m` times. -/
theorem regPoly_sum_even (m : Nat) (hm : 1 ≤ m) :
    2 * ((m - 1) * (2 * m) + m) = (2 * m) * (2 * m - 1) := by
  have ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [hk]
  have hk1 : k + 1 - 1 = k := by omega
  have hr : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hk1, hr]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  have hcm : k * (2 * k) = 2 * (k * k) := by ac_rfl
  rw [hcm]
  omega

/-- Exact pair sum identity for odd regular `(2m+1)`-gons:
    `m` chord lengths each occur `2m + 1` times. -/
theorem regPoly_sum_odd (m : Nat) :
    2 * (m * (2 * m + 1)) = (2 * m + 1) * (2 * m) := by
  rw [Nat.mul_comm (2 * m + 1) (2 * m)]
  rw [Nat.mul_assoc 2 m (2 * m + 1)]

end Erdos132DistanceBarriers
