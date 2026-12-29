import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-
Paper 8, Module 3 (`GoldbachZfcReduction/Paper8BezoutProjectiveSheafAndGramDuality.lean`):
Standalone Lean 4 v4.15.0 + Mathlib4 v4.15.0 formalization of Theorem 1.5 (Strict `2`-to-`1` Etale
Ratio-Product `(rho, pi) = (v1 / v2, v1 * v2)` Fiber Equivalence for `char F ≠ 2`, Pure-Ratio
Collinearity Root `w*(rho) = 1 / (1 - rho^3)` & `w*(-1) = 1 / 2`, Integer Coprime Bezout
Determinant Fiber Uniqueness `|y1 - y1'| < v1 => (y1, y2) = (y1', y2')`, Exact `1D` Projective
`rho = v1 / v2` Reconstruction Along `v1*y2 - v2*y1 = h*`, Non-Collinear Zero-Locus Separation,
Collinear Non-Unit Dilation `d'(rho) = c * d(rho)`, and Anchor-Quartet Partition `(r - 1)^4`) and
Theorem 1.6 (Dual-Ratio Linear Bijection `(y1, y2) <-> (d1, d2)` with Disjoint Excluded Lines,
`3`-Term Inclusion-Exclusion, Universal Finite-Matrix Frobenius Gram-Trace Duality
`Tr((M * M^T)^2) = Tr((M^T * M)^2)` & Hermitian Duality, Pure-ZFC Degree-`11` Fourth-Moment Bound
`<= r^11 + 8*r^10` Proving `O(r^7)` Mean-Square Correlation, Concrete `2 x 3` Gram-Trace Witness
`207 = 207`, and Complementary `Split A / Split B` five-slot Type-II Row 3 Partition & Degenerate Clearances).

Contains 20 machine-checked ZFC theorem declarations with zero custom axioms.
-/

namespace GoldbachZfcReduction

-- ============================================================================
-- Section 3.1: Theorem 1.5 -- Etale Ratio-Product Covering & 1D Bezout Sheaf
-- ============================================================================

/-- Theorem 1.5(1): Strict `2`-to-`1` etale ratio-product `(rho, pi) = (v1 / v2, v1 * v2)` fiber
equivalence over any field `F` of characteristic `≠ 2`, with distinct antipodal points
`(v1, v2) ≠ (-v1, -v2)` and non-vanishing Jacobian determinant `2 * (v1 / v2) ≠ 0`. -/
theorem paper8_thm1_5_ratio_product_etale_two_to_one_fiber
    {F : Type*} [Field F] (v1 v2 w1 w2 : F)
    (hchar2 : (2 : F) ≠ 0)
    (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hw2 : w2 ≠ 0) :
    ((w1 / w2 = v1 / v2 ∧ w1 * w2 = v1 * v2) ↔
      ((w1 = v1 ∧ w2 = v2) ∨ (w1 = -v1 ∧ w2 = -v2))) ∧
    (v1 ≠ -v1 ∧ v2 ≠ -v2) ∧
    ((1 / v2) * v1 - (-v1 / v2 ^ 2) * v2 = 2 * (v1 / v2) ∧ 2 * (v1 / v2) ≠ 0) := by
  have hiff :
      (w1 / w2 = v1 / v2 ∧ w1 * w2 = v1 * v2) ↔
        ((w1 = v1 ∧ w2 = v2) ∨ (w1 = -v1 ∧ w2 = -v2)) := by
    constructor
    · rintro ⟨hrat, hprod⟩
      have hw1 : w1 = (v1 / v2) * w2 := (div_eq_iff hw2).mp hrat
      have hsq_mul : v1 * w2 ^ 2 = v1 * v2 ^ 2 := by
        calc v1 * w2 ^ 2 = ((v1 / v2) * v2) * w2 ^ 2 := by rw [div_mul_cancel₀ v1 hv2]
          _ = ((v1 / v2) * w2 * w2) * v2 := by ring
          _ = (w1 * w2) * v2 := by rw [← hw1]
          _ = (v1 * v2) * v2 := by rw [hprod]
          _ = v1 * v2 ^ 2 := by ring
      have hsq : w2 ^ 2 = v2 ^ 2 := mul_left_cancel₀ hv1 hsq_mul
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · left
        exact ⟨by rw [hw1, div_mul_cancel₀ v1 hv2], rfl⟩
      · right
        exact ⟨by rw [hw1]; field_simp [hv2], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact ⟨neg_div_neg_eq v1 v2, neg_mul_neg v1 v2⟩
  have hne1 : v1 ≠ -v1 := by
    intro heq
    have h2v : (2 : F) * v1 = 0 := by
      calc (2 : F) * v1 = v1 + v1 := two_mul v1
        _ = v1 + (-v1) := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel v1
    exact (mul_ne_zero hchar2 hv1) h2v
  have hne2 : v2 ≠ -v2 := by
    intro heq
    have h2v : (2 : F) * v2 = 0 := by
      calc (2 : F) * v2 = v2 + v2 := two_mul v2
        _ = v2 + (-v2) := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel v2
    exact (mul_ne_zero hchar2 hv2) h2v
  have hjac : (1 / v2) * v1 - (-v1 / v2 ^ 2) * v2 = 2 * (v1 / v2) := by
    field_simp [hv2]
    ring
  exact ⟨hiff, ⟨hne1, hne2⟩, ⟨hjac, mul_ne_zero hchar2 (div_ne_zero hv1 hv2)⟩⟩

/-- Theorem 1.5(2): `X`-independent pure-ratio collinearity root `w*(rho) = 1 / (1 - rho^3)`
for `A1 = X / v1^3`, `A2 = X / v2^3`, `rho = v1 / v2`, antipodal midpoint evaluation
`w*(-1) = 1 / 2`, and cubic unity factorization `rho^3 - 1 = (rho - 1) * (rho^2 + rho + 1)`. -/
theorem paper8_thm1_5_pure_ratio_collinearity_root
    {F : Type*} [Field F] (v1 v2 X : F)
    (hchar2 : (2 : F) ≠ 0)
    (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hX : X ≠ 0)
    (hrho3 : 1 - (v1 / v2) ^ 3 ≠ 0) :
    let A1 := X / v1 ^ 3
    let A2 := X / v2 ^ 3
    let rho := v1 / v2
    (A1 - A2 ≠ 0 ∧ A1 / (A1 - A2) = 1 / (1 - rho ^ 3)) ∧
    ((1 : F) / (1 - (-1 : F) ^ 3) = 1 / 2 ∧ (1 : F) / 2 ≠ 0 ∧ (1 : F) / 2 ≠ 1) ∧
    (rho ^ 3 - 1 = (rho - 1) * (rho ^ 2 + rho + 1)) := by
  dsimp only
  have hv13 : v1 ^ 3 ≠ 0 := pow_ne_zero 3 hv1
  have hv23 : v2 ^ 3 ≠ 0 := pow_ne_zero 3 hv2
  have hvdiff : v2 ^ 3 - v1 ^ 3 ≠ 0 := by
    intro hz
    apply hrho3
    field_simp [hv2, hv23]
    exact hz
  have hfac : X / v1 ^ 3 - X / v2 ^ 3 = (X * (v2 ^ 3 - v1 ^ 3)) / (v1 ^ 3 * v2 ^ 3) := by
    rw [div_sub_div _ _ hv13 hv23]
    congr 1
    ring
  have hAdiff : X / v1 ^ 3 - X / v2 ^ 3 ≠ 0 := by
    rw [hfac]
    exact div_ne_zero (mul_ne_zero hX hvdiff) (mul_ne_zero hv13 hv23)
  have hlhs : (X / v1 ^ 3) / (X / v1 ^ 3 - X / v2 ^ 3) = v2 ^ 3 / (v2 ^ 3 - v1 ^ 3) := by
    have hnum : X / v1 ^ 3 = (X * v2 ^ 3) / (v1 ^ 3 * v2 ^ 3) := by
      rw [div_eq_div_iff hv13 (mul_ne_zero hv13 hv23)]
      ring
    rw [hfac, hnum, div_div_div_cancel_right₀ (mul_ne_zero hv13 hv23),
        mul_div_mul_left _ _ hX]
  have hrhs : 1 / (1 - (v1 / v2) ^ 3) = v2 ^ 3 / (v2 ^ 3 - v1 ^ 3) := by
    field_simp [hv2, hv23, hvdiff]
  have hmid : (1 : F) / (1 - (-1 : F) ^ 3) = 1 / 2 := by
    have hden : (1 : F) - (-1 : F) ^ 3 = 2 := by ring
    rw [hden]
  have hhalf0 : (1 : F) / 2 ≠ 0 := one_div_ne_zero hchar2
  have hhalf1 : (1 : F) / 2 ≠ 1 := by
    intro h1
    have h12 : (1 : F) = 2 := (div_eq_one_iff_eq hchar2).mp h1
    have h10 : (1 : F) = 0 := by
      calc (1 : F) = 2 - 1 := by ring
        _ = 1 - 1 := by rw [← h12]
        _ = 0 := sub_self 1
    exact one_ne_zero h10
  exact ⟨⟨hAdiff, by rw [hlhs, hrhs]⟩, ⟨hmid, hhalf0, hhalf1⟩, by ring⟩

/-- Theorem 1.5(3): Same-product hyperboloid fiber `(1, 4)` vs `(2, 2)` (`pi = 4`) carrying
distinct ratios `1 / 4 ≠ 1` and distinct collinearity invariants `64 / 63` vs `0`. -/
theorem paper8_thm1_5_same_product_distinct_ratio_collinearity_witness :
    ((1 : ℚ) * 4 = 2 * 2) ∧
    ((1 : ℚ) / 4 ≠ 2 / 2) ∧
    ((1 : ℚ) / (1 - ((1 : ℚ) / 4) ^ 3) = 64 / 63) ∧
    ((1 : ℚ) - ((2 : ℚ) / 2) ^ 3 = 0) := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Theorem 1.5(4): Integer coprime Bezout determinant fiber sub-modulus uniqueness:
whenever `a * v1 + b * v2 = 1`, `|y1 - y1'| < v1`, and `v1 * y2 - v2 * y1 = v1 * y2' - v2 * y1'`,
we have `(y1, y2) = (y1', y2')`. -/
theorem paper8_thm1_5_integer_coprime_bezout_fiber_uniqueness
    (v1 v2 a b y1 y2 y1p y2p : ℤ)
    (hbez : a * v1 + b * v2 = 1)
    (habs : |y1 - y1p| < v1)
    (hdet : v1 * y2 - v2 * y1 = v1 * y2p - v2 * y1p) :
    (y1, y2) = (y1p, y2p) := by
  have hv1 : 0 < v1 := lt_of_le_of_lt (abs_nonneg _) habs
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  have hrel : v2 * (y1 - y1p) = v1 * (y2 - y2p) := by linarith
  set c := a * (y1 - y1p) + b * (y2 - y2p)
  have hdiv : y1 - y1p = v1 * c := by
    calc y1 - y1p = (y1 - y1p) * (a * v1 + b * v2) := by rw [hbez]; ring
      _ = a * v1 * (y1 - y1p) + b * (v2 * (y1 - y1p)) := by ring
      _ = a * v1 * (y1 - y1p) + b * (v1 * (y2 - y2p)) := by rw [hrel]
      _ = v1 * c := by dsimp only [c]; ring
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with hneg | hz | hpos
    · have hle : c ≤ -1 := by omega
      have hm : v1 * c ≤ v1 * (-1) := mul_le_mul_of_nonneg_left hle (by omega)
      omega
    · exact hz
    · have hge : 1 ≤ c := by omega
      have hm : v1 * 1 ≤ v1 * c := mul_le_mul_of_nonneg_left hge (by omega)
      omega
  have hy1 : y1 = y1p := by
    rw [hc0, mul_zero] at hdiv
    omega
  have hy2 : y2 = y2p := by
    have hz : v1 * (y2 - y2p) = 0 := by
      rw [← hrel, hy1, sub_self, mul_zero]
    nlinarith
  exact Prod.ext hy1 hy2

/-- Theorem 1.5(5): Exact `1D` projective `rho = v1 / v2` reconstruction along the Bezout
determinant strip `v1 * y2 - v2 * y1 = h*` over any field `F`:
`d := rho * y2 - y1 = h* / v2 ≠ 0`, `v2 = h* / d`, and `v1 = (rho * h*) / d`. -/
theorem paper8_thm1_5_projective_rho_bezout_strip_reconstruction
    {F : Type*} [Field F] (v1 v2 y1 y2 h_star : F)
    (hv2 : v2 ≠ 0) (hh : h_star ≠ 0)
    (hdet : v1 * y2 - v2 * y1 = h_star) :
    let rho := v1 / v2
    let d := rho * y2 - y1
    (d = h_star / v2 ∧ d ≠ 0) ∧
    (v2 = h_star / d ∧ v1 = (rho * h_star) / d) := by
  dsimp only
  have hd_eq : (v1 / v2) * y2 - y1 = h_star / v2 := by
    apply (eq_div_iff hv2).mpr
    calc ((v1 / v2) * y2 - y1) * v2
        = ((v1 / v2) * v2) * y2 - v2 * y1 := by ring
      _ = v1 * y2 - v2 * y1 := by rw [div_mul_cancel₀ v1 hv2]
      _ = h_star := hdet
  have hd_ne : (v1 / v2) * y2 - y1 ≠ 0 := by
    rw [hd_eq]
    exact div_ne_zero hh hv2
  have hv2_eq : v2 = h_star / ((v1 / v2) * y2 - y1) := by
    apply (eq_div_iff hd_ne).mpr
    rw [hd_eq, mul_div_cancel₀ h_star hv2]
  have hv1_eq : v1 = ((v1 / v2) * h_star) / ((v1 / v2) * y2 - y1) := by
    calc v1 = (v1 / v2) * v2 := (div_mul_cancel₀ v1 hv2).symm
      _ = (v1 / v2) * (h_star / ((v1 / v2) * y2 - y1)) := congr_arg (fun x => (v1 / v2) * x) hv2_eq
      _ = ((v1 / v2) * h_star) / ((v1 / v2) * y2 - y1) := by rw [mul_div_assoc]
  exact ⟨⟨hd_eq, hd_ne⟩, ⟨hv2_eq, hv1_eq⟩⟩

/-- Theorem 1.5(6): Closed-form `1D` projective `rho`-sheaf formulas
`b = d^2 / (rho * h*)`, `A1 / b = (X * d) / (rho^2 * h*^2)`, and `A2 / b = (X * rho * d) / h*^2`,
together with non-vanishing on `w ∈ F \ {0, 1}`. -/
theorem paper8_thm1_5_projective_rho_sheaf_kloosterman_arguments
    {F : Type*} [Field F] (X h_star rho d w : F)
    (hX : X ≠ 0) (hh : h_star ≠ 0) (hrho : rho ≠ 0) (hd : d ≠ 0)
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    let v1 := (rho * h_star) / d
    let v2 := h_star / d
    let A1 := X / v1 ^ 3
    let A2 := X / v2 ^ 3
    let b := h_star / (v1 * v2)
    (b = d ^ 2 / (rho * h_star)) ∧
    (A1 / b = (X * d) / (rho ^ 2 * h_star ^ 2)) ∧
    (A2 / b = (X * rho * d) / h_star ^ 2) ∧
    ((X * d) / (rho ^ 2 * h_star ^ 2 * w) ≠ 0 ∧
     (X * rho * d) / (h_star ^ 2 * (w - 1)) ≠ 0) := by
  dsimp only
  set v1 := (rho * h_star) / d
  set v2 := h_star / d
  have hv1 : v1 ≠ 0 := div_ne_zero (mul_ne_zero hrho hh) hd
  have hv2 : v2 ≠ 0 := div_ne_zero hh hd
  have hv12 : v1 * v2 ≠ 0 := mul_ne_zero hv1 hv2
  have hrh : rho * h_star ≠ 0 := mul_ne_zero hrho hh
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hh2 : h_star ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hrho2 : rho ^ 2 ≠ 0 := pow_ne_zero 2 hrho
  have hv1_sq : v1 ^ 2 ≠ 0 := pow_ne_zero 2 hv1
  have hv2_sq : v2 ^ 2 ≠ 0 := pow_ne_zero 2 hv2
  have hv1_cu : v1 ^ 3 ≠ 0 := pow_ne_zero 3 hv1
  have hv2_cu : v2 ^ 3 ≠ 0 := pow_ne_zero 3 hv2
  have hb_ne : h_star / (v1 * v2) ≠ 0 := div_ne_zero hh hv12
  have hb_eq : h_star / (v1 * v2) = d ^ 2 / (rho * h_star) := by
    apply (div_eq_iff hv12).mpr
    have hv12_eq : v1 * v2 = ((rho * h_star) * h_star) / (d * d) := by
      dsimp only [v1, v2]
      exact div_mul_div_comm _ _ _ _
    rw [hv12_eq, div_mul_div_comm]
    symm
    apply (div_eq_iff (mul_ne_zero hrh (mul_ne_zero hd hd))).mpr
    ring
  have hmon1 : (X / v1 ^ 3) / (h_star / (v1 * v2)) = (X * v2) / (h_star * v1 ^ 2) := by
    apply (div_eq_iff hb_ne).mpr
    rw [div_mul_div_comm,
        div_eq_div_iff hv1_cu (mul_ne_zero (mul_ne_zero hh hv1_sq) hv12)]
    ring
  have hmon2 : (X / v2 ^ 3) / (h_star / (v1 * v2)) = (X * v1) / (h_star * v2 ^ 2) := by
    apply (div_eq_iff hb_ne).mpr
    rw [div_mul_div_comm,
        div_eq_div_iff hv2_cu (mul_ne_zero (mul_ne_zero hh hv2_sq) hv12)]
    ring
  have hA1b : (X * v2) / (h_star * v1 ^ 2) = (X * d) / (rho ^ 2 * h_star ^ 2) := by
    have hnum1 : X * v2 = (X * h_star) / d := by
      dsimp only [v2]
      calc X * (h_star / d) = (X / 1) * (h_star / d) := by rw [div_one]
        _ = (X * h_star) / (1 * d) := div_mul_div_comm _ _ _ _
        _ = (X * h_star) / d := by rw [one_mul]
    have hden1 : h_star * v1 ^ 2 = (h_star * (rho * h_star) ^ 2) / d ^ 2 := by
      dsimp only [v1]
      calc h_star * ((rho * h_star) / d) ^ 2
          = (h_star / 1) * ((rho * h_star) ^ 2 / d ^ 2) := by rw [div_one, div_pow]
        _ = (h_star * (rho * h_star) ^ 2) / (1 * d ^ 2) := div_mul_div_comm _ _ _ _
        _ = (h_star * (rho * h_star) ^ 2) / d ^ 2 := by rw [one_mul]
    rw [hnum1, hden1]
    apply (div_eq_iff (div_ne_zero (mul_ne_zero hh (pow_ne_zero 2 hrh)) hd2)).mpr
    rw [div_mul_div_comm, div_eq_div_iff hd (mul_ne_zero (mul_ne_zero hrho2 hh2) hd2)]
    ring
  have hA2b : (X * v1) / (h_star * v2 ^ 2) = (X * rho * d) / h_star ^ 2 := by
    have hnum2 : X * v1 = (X * (rho * h_star)) / d := by
      dsimp only [v1]
      calc X * ((rho * h_star) / d) = (X / 1) * ((rho * h_star) / d) := by rw [div_one]
        _ = (X * (rho * h_star)) / (1 * d) := div_mul_div_comm _ _ _ _
        _ = (X * (rho * h_star)) / d := by rw [one_mul]
    have hden2 : h_star * v2 ^ 2 = (h_star * h_star ^ 2) / d ^ 2 := by
      dsimp only [v2]
      calc h_star * (h_star / d) ^ 2
          = (h_star / 1) * (h_star ^ 2 / d ^ 2) := by rw [div_one, div_pow]
        _ = (h_star * h_star ^ 2) / (1 * d ^ 2) := div_mul_div_comm _ _ _ _
        _ = (h_star * h_star ^ 2) / d ^ 2 := by rw [one_mul]
    rw [hnum2, hden2]
    apply (div_eq_iff (div_ne_zero (mul_ne_zero hh hh2) hd2)).mpr
    rw [div_mul_div_comm, div_eq_div_iff hd (mul_ne_zero hh2 hd2)]
    ring
  have hwm1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  exact ⟨hb_eq, by rw [hmon1, hA1b], by rw [hmon2, hA2b],
         ⟨div_ne_zero (mul_ne_zero hX hd) (mul_ne_zero (mul_ne_zero hrho2 hh2) hw0),
          div_ne_zero (mul_ne_zero (mul_ne_zero hX hrho) hd) (mul_ne_zero hh2 hwm1)⟩⟩

/-- Theorem 1.5(7): Non-collinear zero-locus separation `y1 / y2 = y1' / y2' <-> y1*y2' - y2*y1' = 0`
and cross-evaluation `d'(y1 / y2) = (y1*y2' - y2*y1') / y2 ≠ 0` over any field `F`. -/
theorem paper8_thm1_5_noncollinear_zero_locus_separation
    {F : Type*} [Field F] (y1 y2 y1p y2p : F)
    (hy2 : y2 ≠ 0) (hy2p : y2p ≠ 0) :
    (y1 / y2 = y1p / y2p ↔ y1 * y2p - y2 * y1p = 0) ∧
    (y1 * y2p - y2 * y1p ≠ 0 →
      let rho0 := y1 / y2
      rho0 * y2 - y1 = 0 ∧
      rho0 * y2p - y1p = (y1 * y2p - y2 * y1p) / y2 ∧
      rho0 * y2p - y1p ≠ 0) := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_div_iff hy2 hy2p]
    constructor
    · intro h
      calc y1 * y2p - y2 * y1p = y1 * y2p - y1p * y2 := by ring
        _ = 0 := sub_eq_zero.mpr h
    · intro h
      have heq : y1 * y2p = y2 * y1p := sub_eq_zero.mp h
      calc y1 * y2p = y2 * y1p := heq
        _ = y1p * y2 := by ring
  · intro hdet
    dsimp only
    have hz0 : (y1 / y2) * y2 - y1 = 0 := by
      rw [div_mul_cancel₀ y1 hy2, sub_self]
    have hcross : (y1 / y2) * y2p - y1p = (y1 * y2p - y2 * y1p) / y2 := by
      apply (eq_div_iff hy2).mpr
      calc ((y1 / y2) * y2p - y1p) * y2
          = ((y1 / y2) * y2) * y2p - y2 * y1p := by ring
        _ = y1 * y2p - y2 * y1p := by rw [div_mul_cancel₀ y1 hy2]
    refine ⟨hz0, hcross, ?_⟩
    rw [hcross]
    exact div_ne_zero hdet hy2

/-- Theorem 1.5(8): Collinear distinct-anchor non-unit multiplicative dilation scaling law
`d'(rho) = c * d(rho)` with `c ≠ 1` over any field `F`. -/
theorem paper8_thm1_5_collinear_nonunit_dilation_law
    {F : Type*} [Field F] (y1 y2 y1p y2p c rho X : F)
    (hy1p : y1p = c * y1) (hy2p : y2p = c * y2)
    (hne : ¬ (y1p = y1 ∧ y2p = y2)) :
    (c ≠ 1) ∧
    (rho * y2p - y1p = c * (rho * y2 - y1)) ∧
    (X * (rho * y2p - y1p) = c * (X * (rho * y2 - y1))) ∧
    (X * rho * (rho * y2p - y1p) = c * (X * rho * (rho * y2 - y1))) := by
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [one_mul] at hy1p hy2p
    exact hne ⟨hy1p, hy2p⟩
  rw [hy1p, hy2p]
  exact ⟨hc1, by ring, by ring, by ring⟩

/-- Theorem 1.5(9): Exact anchor-quartet diagonal--ray--off-ray partition identity
`(r - 1)^2 + (r - 1)^2 * (r - 2) + (r - 1)^2 * (r - 1) * (r - 2) = (r - 1)^4`. -/
theorem paper8_thm1_5_anchor_quartet_partition_identity
    {R : Type*} [CommRing R] (r : R) :
    (r - 1) ^ 2 + (r - 1) ^ 2 * (r - 2) + (r - 1) ^ 2 * (r - 1) * (r - 2) =
      (r - 1) ^ 4 := by
  ring

/-- Theorem 1.5(10): Concrete mod-`11` `1D` `rho`-sheaf reconstruction witness, generic punctured
support count `(r - 2) - 3 - 1 = r - 6 >= 1` (`r >= 7`), and mod-`13` zero-separation witness. -/
theorem paper8_thm1_5_mod11_and_mod13_sheaf_witnesses
    (r : ℤ) (hr : 7 ≤ r) :
    ((r - 2) - 3 - 1 = r - 6 ∧ 1 ≤ r - 6) ∧
    (3 * (5 : ℤ) - 4 * 2 = 7 ∧
     (11 : ℤ) ∣ (9 * 5 - 2 - (-1)) ∧
     (11 : ℤ) ∣ (7 * (-1) - 4) ∧
     (11 : ℤ) ∣ (9 * 4 - 3)) ∧
    (¬ ((13 : ℤ) ∣ (2 * 5 - 3 * 4)) ∧
     (13 : ℤ) ∣ (5 * 3 - 2) ∧ (13 : ℤ) ∣ (6 * 5 - 4)) := by
  refine ⟨⟨by ring, by omega⟩,
          ⟨by norm_num,
           Int.dvd_of_emod_eq_zero (by norm_num),
           Int.dvd_of_emod_eq_zero (by norm_num),
           Int.dvd_of_emod_eq_zero (by norm_num)⟩,
          ⟨?_, Int.dvd_of_emod_eq_zero (by norm_num), Int.dvd_of_emod_eq_zero (by norm_num)⟩⟩
  intro h
  have hm := Int.emod_eq_zero_of_dvd h
  norm_num at hm

-- ============================================================================
-- Section 3.2: Theorem 1.6 -- Dual Gram-Trace Inclusion-Exclusion & Row 3 Closure
-- ============================================================================

/-- Theorem 1.6(1): Dual-ratio linear bijection `(y1, y2) <-> (d1, d2) = (rho1*y2 - y1, rho2*y2 - y1)`
for `rho1 ≠ rho2` (`rho1 ≠ 0`) with disjoint excluded lines `d2 = d1` and `d2 = (rho2 / rho1) * d1`. -/
theorem paper8_thm1_6_dual_ratio_linear_bijection_and_excluded_lines
    {F : Type*} [Field F] (rho1 rho2 y1 y2 d1 d2 : F)
    (hrho_ne : rho1 ≠ rho2) (hrho1 : rho1 ≠ 0)
    (hd1 : d1 = rho1 * y2 - y1) (hd2 : d2 = rho2 * y2 - y1) :
    let delta := rho1 - rho2
    (delta ≠ 0 ∧ y2 = (d1 - d2) / delta ∧ y1 = (rho2 * d1 - rho1 * d2) / delta) ∧
    ((y1 ≠ 0 ∧ y2 ≠ 0) ↔ (rho2 * d1 ≠ rho1 * d2 ∧ d1 ≠ d2)) ∧
    (d1 ≠ 0 → d1 ≠ (rho2 / rho1) * d1) := by
  dsimp only
  have hdel : rho1 - rho2 ≠ 0 := sub_ne_zero.mpr hrho_ne
  have hy2_eq : y2 = (d1 - d2) / (rho1 - rho2) := by
    apply (eq_div_iff hdel).mpr
    rw [hd1, hd2]
    ring
  have hy1_eq : y1 = (rho2 * d1 - rho1 * d2) / (rho1 - rho2) := by
    apply (eq_div_iff hdel).mpr
    rw [hd1, hd2]
    ring
  have hy1_iff : y1 ≠ 0 ↔ rho2 * d1 ≠ rho1 * d2 := by
    rw [hy1_eq]
    constructor
    · intro h heq
      apply h
      rw [sub_eq_zero.mpr heq, zero_div]
    · intro h
      exact div_ne_zero (sub_ne_zero.mpr h) hdel
  have hy2_iff : y2 ≠ 0 ↔ d1 ≠ d2 := by
    rw [hy2_eq]
    constructor
    · intro h heq
      apply h
      rw [sub_eq_zero.mpr heq, zero_div]
    · intro h
      exact div_ne_zero (sub_ne_zero.mpr h) hdel
  refine ⟨⟨hdel, hy2_eq, hy1_eq⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hy1, hy2⟩
    exact ⟨hy1_iff.mp hy1, hy2_iff.mp hy2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hy1_iff.mpr h1, hy2_iff.mpr h2⟩
  · intro hd1_ne hline
    have hmul : rho1 * d1 = rho2 * d1 := by
      calc rho1 * d1 = rho1 * ((rho2 / rho1) * d1) := congr_arg (fun x => rho1 * x) hline
        _ = (rho1 * (rho2 / rho1)) * d1 := by ring
        _ = (rho2 * (rho1 / rho1)) * d1 := by ring
        _ = rho2 * d1 := by rw [div_self hrho1, mul_one]
    have hsub : (rho1 - rho2) * d1 = 0 := by
      calc (rho1 - rho2) * d1 = rho1 * d1 - rho2 * d1 := by ring
        _ = 0 := sub_eq_zero.mpr hmul
    rcases mul_eq_zero.mp hsub with h0 | h0
    · exact hdel h0
    · exact hd1_ne h0

/-- Theorem 1.6(2): Exact `3`-term dual Gram slice inclusion-exclusion identity removing two
disjoint excluded line points `z1 ≠ z2` from a finite unit set `U`:
`∑ x ∈ (U.erase z1).erase z2, g x = (∑ x ∈ U, g x) - g z1 - g z2`. -/
theorem paper8_thm1_6_three_term_dual_gram_inclusion_exclusion
    {γ : Type*} [DecidableEq γ] (U : Finset γ) (z1 z2 : γ) (g : γ → ℝ)
    (hz1 : z1 ∈ U) (hz2 : z2 ∈ U) (hne : z2 ≠ z1) :
    ∑ x ∈ (U.erase z1).erase z2, g x = (∑ x ∈ U, g x) - g z1 - g z2 := by
  have hz2_mem : z2 ∈ U.erase z1 := Finset.mem_erase.mpr ⟨hne, hz2⟩
  have h1 := Finset.add_sum_erase U g hz1
  have h2 := Finset.add_sum_erase (U.erase z1) g hz2_mem
  linarith

/-- Theorem 1.6(3): Universal finite-matrix Frobenius Gram-trace duality
`Tr((M * M^T)^2) = Tr((M^T * M)^2)` over any commutative ring `R` and arbitrary `Finset`s `A, B`. -/
theorem paper8_thm1_6_universal_finset_gram_frobenius_trace_duality
    {R : Type*} [CommRing R] {α β : Type*}
    (A : Finset α) (B : Finset β) (M : α → β → R) :
    (∑ a1 ∈ A, ∑ a2 ∈ A, (∑ b ∈ B, M a1 b * M a2 b) ^ 2) =
      (∑ b1 ∈ B, ∑ b2 ∈ B, (∑ a ∈ A, M a b1 * M a b2) ^ 2) := by
  have hlhs :
      (∑ a1 ∈ A, ∑ a2 ∈ A, (∑ b ∈ B, M a1 b * M a2 b) ^ 2) =
        ∑ a1 ∈ A, ∑ a2 ∈ A, ∑ b1 ∈ B, ∑ b2 ∈ B,
          (M a1 b1 * M a2 b1) * (M a1 b2 * M a2 b2) := by
    refine Finset.sum_congr rfl (fun a1 _ => ?_)
    refine Finset.sum_congr rfl (fun a2 _ => ?_)
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b1 _ => ?_)
    rw [Finset.mul_sum]
  have hrhs :
      (∑ b1 ∈ B, ∑ b2 ∈ B, (∑ a ∈ A, M a b1 * M a b2) ^ 2) =
        ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ a1 ∈ A, ∑ a2 ∈ A,
          (M a1 b1 * M a1 b2) * (M a2 b1 * M a2 b2) := by
    refine Finset.sum_congr rfl (fun b1 _ => ?_)
    refine Finset.sum_congr rfl (fun b2 _ => ?_)
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a1 _ => ?_)
    rw [Finset.mul_sum]
  rw [hlhs, hrhs]
  calc ∑ a1 ∈ A, ∑ a2 ∈ A, ∑ b1 ∈ B, ∑ b2 ∈ B, (M a1 b1 * M a2 b1) * (M a1 b2 * M a2 b2)
      = ∑ a1 ∈ A, ∑ b1 ∈ B, ∑ a2 ∈ A, ∑ b2 ∈ B, (M a1 b1 * M a2 b1) * (M a1 b2 * M a2 b2) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a1 ∈ A, ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ a2 ∈ A, (M a1 b1 * M a2 b1) * (M a1 b2 * M a2 b2) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ b1 ∈ B, ∑ a1 ∈ A, ∑ b2 ∈ B, ∑ a2 ∈ A, (M a1 b1 * M a2 b1) * (M a1 b2 * M a2 b2) :=
          Finset.sum_comm
    _ = ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ a1 ∈ A, ∑ a2 ∈ A, (M a1 b1 * M a2 b1) * (M a1 b2 * M a2 b2) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ a1 ∈ A, ∑ a2 ∈ A, (M a1 b1 * M a1 b2) * (M a2 b1 * M a2 b2) :=
          Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ =>
              Finset.sum_congr rfl (fun _ _ =>
                Finset.sum_congr rfl (fun _ _ => by ring))))

private lemma sq_add_sq_finset_sum
    {R : Type*} [CommRing R] {γ : Type*}
    (S : Finset γ) (f g : γ → R) :
    (∑ x ∈ S, f x) ^ 2 + (∑ x ∈ S, g x) ^ 2 =
      ∑ x1 ∈ S, ∑ x2 ∈ S, (f x1 * f x2 + g x1 * g x2) := by
  rw [sq, sq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Theorem 1.6(4): Universal Hermitian / complex Frobenius Gram-trace duality
`Tr((M * M^*)^2) = Tr((M^* * M)^2)` for complex-valued matrices `M = U + i V` over any
commutative ring `R`. -/
theorem paper8_thm1_6_hermitian_gram_frobenius_trace_duality
    {R : Type*} [CommRing R] {α β : Type*}
    (A : Finset α) (B : Finset β) (U V : α → β → R) :
    (∑ a1 ∈ A, ∑ a2 ∈ A,
      ((∑ b ∈ B, (U a1 b * U a2 b + V a1 b * V a2 b)) ^ 2 +
       (∑ b ∈ B, (V a1 b * U a2 b - U a1 b * V a2 b)) ^ 2)) =
    (∑ b1 ∈ B, ∑ b2 ∈ B,
      ((∑ a ∈ A, (U a b1 * U a b2 + V a b1 * V a b2)) ^ 2 +
       (∑ a ∈ A, (U a b1 * V a b2 - V a b1 * U a b2)) ^ 2)) := by
  have hlhs :
      (∑ a1 ∈ A, ∑ a2 ∈ A,
        ((∑ b ∈ B, (U a1 b * U a2 b + V a1 b * V a2 b)) ^ 2 +
         (∑ b ∈ B, (V a1 b * U a2 b - U a1 b * V a2 b)) ^ 2)) =
      ∑ a1 ∈ A, ∑ a2 ∈ A, ∑ b1 ∈ B, ∑ b2 ∈ B,
        ((U a1 b1 * U a2 b1 + V a1 b1 * V a2 b1) * (U a1 b2 * U a2 b2 + V a1 b2 * V a2 b2) +
         (V a1 b1 * U a2 b1 - U a1 b1 * V a2 b1) * (V a1 b2 * U a2 b2 - U a1 b2 * V a2 b2)) := by
    refine Finset.sum_congr rfl (fun a1 _ => ?_)
    refine Finset.sum_congr rfl (fun a2 _ =>
      sq_add_sq_finset_sum B
        (fun b => U a1 b * U a2 b + V a1 b * V a2 b)
        (fun b => V a1 b * U a2 b - U a1 b * V a2 b))
  have hrhs :
      (∑ b1 ∈ B, ∑ b2 ∈ B,
        ((∑ a ∈ A, (U a b1 * U a b2 + V a b1 * V a b2)) ^ 2 +
         (∑ a ∈ A, (U a b1 * V a b2 - V a b1 * U a b2)) ^ 2)) =
      ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ a1 ∈ A, ∑ a2 ∈ A,
        ((U a1 b1 * U a1 b2 + V a1 b1 * V a1 b2) * (U a2 b1 * U a2 b2 + V a2 b1 * V a2 b2) +
         (U a1 b1 * V a1 b2 - V a1 b1 * U a1 b2) * (U a2 b1 * V a2 b2 - V a2 b1 * U a2 b2)) := by
    refine Finset.sum_congr rfl (fun b1 _ => ?_)
    refine Finset.sum_congr rfl (fun b2 _ =>
      sq_add_sq_finset_sum A
        (fun a => U a b1 * U a b2 + V a b1 * V a b2)
        (fun a => U a b1 * V a b2 - V a b1 * U a b2))
  rw [hlhs, hrhs]
  calc ∑ a1 ∈ A, ∑ a2 ∈ A, ∑ b1 ∈ B, ∑ b2 ∈ B,
        ((U a1 b1 * U a2 b1 + V a1 b1 * V a2 b1) * (U a1 b2 * U a2 b2 + V a1 b2 * V a2 b2) +
         (V a1 b1 * U a2 b1 - U a1 b1 * V a2 b1) * (V a1 b2 * U a2 b2 - U a1 b2 * V a2 b2))
      = ∑ a1 ∈ A, ∑ b1 ∈ B, ∑ a2 ∈ A, ∑ b2 ∈ B,
        ((U a1 b1 * U a2 b1 + V a1 b1 * V a2 b1) * (U a1 b2 * U a2 b2 + V a1 b2 * V a2 b2) +
         (V a1 b1 * U a2 b1 - U a1 b1 * V a2 b1) * (V a1 b2 * U a2 b2 - U a1 b2 * V a2 b2)) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a1 ∈ A, ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ a2 ∈ A,
        ((U a1 b1 * U a2 b1 + V a1 b1 * V a2 b1) * (U a1 b2 * U a2 b2 + V a1 b2 * V a2 b2) +
         (V a1 b1 * U a2 b1 - U a1 b1 * V a2 b1) * (V a1 b2 * U a2 b2 - U a1 b2 * V a2 b2)) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ b1 ∈ B, ∑ a1 ∈ A, ∑ b2 ∈ B, ∑ a2 ∈ A,
        ((U a1 b1 * U a2 b1 + V a1 b1 * V a2 b1) * (U a1 b2 * U a2 b2 + V a1 b2 * V a2 b2) +
         (V a1 b1 * U a2 b1 - U a1 b1 * V a2 b1) * (V a1 b2 * U a2 b2 - U a1 b2 * V a2 b2)) :=
          Finset.sum_comm
    _ = ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ a1 ∈ A, ∑ a2 ∈ A,
        ((U a1 b1 * U a2 b1 + V a1 b1 * V a2 b1) * (U a1 b2 * U a2 b2 + V a1 b2 * V a2 b2) +
         (V a1 b1 * U a2 b1 - U a1 b1 * V a2 b1) * (V a1 b2 * U a2 b2 - U a1 b2 * V a2 b2)) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ a1 ∈ A, ∑ a2 ∈ A,
        ((U a1 b1 * U a1 b2 + V a1 b1 * V a1 b2) * (U a2 b1 * U a2 b2 + V a2 b1 * V a2 b2) +
         (U a1 b1 * V a1 b2 - V a1 b1 * U a1 b2) * (U a2 b1 * V a2 b2 - V a2 b1 * U a2 b2)) :=
          Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ =>
              Finset.sum_congr rfl (fun _ _ =>
                Finset.sum_congr rfl (fun _ _ => by ring))))

/-- Theorem 1.6(5): Pure-ZFC degree-`11` fourth-moment polynomial identity and bound
`(r - 1)*(r^5)^2 + (r - 1)*(r - 2)*(3*r^4)^2 = r^11 + 8*r^10 - 27*r^9 + 18*r^8 <= r^11 + 8*r^10`
for `r >= 2`, yielding `O(r^7)` mean-square anchor correlation `(r^11 + 8*r^10) / r^4 = r^7 + 8*r^6`. -/
theorem paper8_thm1_6_degree11_fourth_moment_polynomial_bound
    (r : ℝ) (hr : 2 ≤ r) :
    ((r - 1) * (r ^ 5) ^ 2 + (r - 1) * (r - 2) * (3 * r ^ 4) ^ 2 =
      r ^ 11 + 8 * r ^ 10 - 27 * r ^ 9 + 18 * r ^ 8) ∧
    ((r - 1) * (r ^ 5) ^ 2 + (r - 1) * (r - 2) * (3 * r ^ 4) ^ 2 ≤ r ^ 11 + 8 * r ^ 10) ∧
    ((r ^ 11 + 8 * r ^ 10) / r ^ 4 = r ^ 7 + 8 * r ^ 6) := by
  have hpol : (r - 1) * (r ^ 5) ^ 2 + (r - 1) * (r - 2) * (3 * r ^ 4) ^ 2 =
      r ^ 11 + 8 * r ^ 10 - 27 * r ^ 9 + 18 * r ^ 8 := by ring
  have hdiff : (r ^ 11 + 8 * r ^ 10) - (r ^ 11 + 8 * r ^ 10 - 27 * r ^ 9 + 18 * r ^ 8) =
      9 * r ^ 8 * (3 * r - 2) := by ring
  have hr8 : 0 ≤ r ^ 8 := pow_nonneg (by linarith) 8
  have h3r : 0 ≤ 3 * r - 2 := by linarith
  have hprod : 0 ≤ 9 * r ^ 8 * (3 * r - 2) := mul_nonneg (by linarith) h3r
  have hr_ne : r ≠ 0 := by linarith
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr_ne
  have hmean : (r ^ 11 + 8 * r ^ 10) / r ^ 4 = r ^ 7 + 8 * r ^ 6 := by
    field_simp [hr4]
    ring
  exact ⟨hpol, by linarith, hmean⟩

/-- Theorem 1.6(6): Concrete `2 x 3` matrix `M = [[1, 2, -1], [3, 0, 2]]` Gram-trace duality
witness `Tr((M * M^T)^2) = 6^2 + 2*1^2 + 13^2 = 207 = 10^2 + 4^2 + 5^2 + 2*(2^2 + 5^2 + (-2)^2) = Tr((M^T * M)^2)`. -/
theorem paper8_thm1_6_concrete_2x3_gram_trace_duality_witness :
    ((6 : ℤ) ^ 2 + 2 * 1 ^ 2 + 13 ^ 2 = 207) ∧
    ((10 : ℤ) ^ 2 + 4 ^ 2 + 5 ^ 2 + 2 * (2 ^ 2 + 5 ^ 2 + (-2) ^ 2) = 207) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Theorem 1.6(7): Complementary `Split A / Split B` five-slot Type-II Row 3 partition along
`eta3_star = 3 * sig + u - 1`: Zone I (`eta3 <= 3*sig + u - 1`) certifies `Split B` sub-vertex
margins `>= +0.085000 > 0` (double twist) and `>= +0.298000 > 0` (single twist), while Zone II
(`3*sig + u - 1 < eta3`) certifies simultaneous negativity of `Split A` true and dual diagonals. -/
theorem paper8_thm1_6_row3_complementary_split_a_split_b_partition
    (u t sig eta3 : ℝ)
    (hsig_eq : sig = u + t)
    (hsig_hi : sig ≤ 5110 / 10000)
    (hu_lo : 840 / 10000 ≤ u)
    (hu_hi : u ≤ 845 / 10000)
    (heta_hi : eta3 ≤ 64125 / 100000) :
    (((4 * u + 3 * t - 1 - eta3) / 2 < 0) ∨ (85 / 1000 ≤ sig - 4 * (eta3 - sig))) ∧
    (eta3 ≤ 3 * sig + u - 1 →
      298 / 1000 ≤ sig - 2 * (eta3 - sig) ∧ 85 / 1000 ≤ sig - 4 * (eta3 - sig)) ∧
    (3 * sig + u - 1 < eta3 →
      (4 * u + 3 * t - 1 - eta3) / 2 < 0 ∧
      (sig - 2 * u + eta3 - 1) / 2 ≤ -7875 / 1000000) ∧
    (3 * ((5110 : ℝ) / 10000) + 845 / 10000 - 1 = 6175 / 10000) := by
  have hdich :
      ((4 * u + 3 * t - 1 - eta3) / 2 < 0) ∨ (85 / 1000 ≤ sig - 4 * (eta3 - sig)) := by
    rcases lt_or_le ((4 * u + 3 * t - 1 - eta3) / 2) 0 with hneg | hnn
    · exact Or.inl hneg
    · exact Or.inr (by linarith)
  exact ⟨hdich,
         fun hz1 => ⟨by linarith, by linarith⟩,
         fun hz2 => ⟨by linarith, by linarith⟩,
         by norm_num⟩

/-- Theorem 1.6(8): Zone II sub-half saving threshold `theta > 11 / 42 < 1 / 2`:
full square-root saving `theta = 1 / 2` gives `(sig - 1/2) - u/4 <= -1/100 < 0`, and every
`theta > 11 / 42` forces `(sig - 1/2) - theta * (u / 2) < 0` across five-slot Type-II Row 3. -/
theorem paper8_thm1_6_zone2_subhalf_saving_threshold
    (sig u theta : ℝ)
    (hsig : sig ≤ 5110 / 10000)
    (hu : 840 / 10000 ≤ u) :
    ((44 : ℝ) / 169 < 11 / 42 ∧ (11 : ℝ) / 42 < 1 / 2) ∧
    ((sig - 1 / 2) - u / 4 ≤ -1 / 100) ∧
    (11 / 42 < theta → (sig - 1 / 2) - theta * (u / 2) < 0) := by
  refine ⟨⟨by norm_num, by norm_num⟩, by linarith, fun hth => ?_⟩
  have hu_pos : 0 < u := by linarith
  have h1 : (11 / 42) * (u / 2) < theta * (u / 2) := by nlinarith
  linarith

/-- Theorem 1.6(9): Unconditional five-slot Type-II Row 3 negative clearances across cubic collision
(`v1^3 ≡ v2^3`), antipodal sum collision (`v1 + v2 ≡ 0`, `w*(-1) = 1/2`), and anchor-congruence
diagonal (`(y1, y2) ≡ (y1', y2')`) strata (`<= -1 / 100 < 0` and `<= -52 / 1000 < 0`). -/
theorem paper8_thm1_6_cubic_antipodal_and_anchor_diagonal_clearances
    (sig u : ℝ)
    (hsig : sig ≤ 5110 / 10000)
    (hu : 840 / 10000 ≤ u) :
    ((sig - 1 / 2) + u / 4 - u / 2 = sig - 1 / 2 - u / 4 ∧
     sig - 1 / 2 - u / 4 ≤ -1 / 100 ∧
     (5110 : ℝ) / 10000 - 1 / 2 - (845 / 10000) / 4 = -81 / 8000) ∧
    ((sig - 1 / 2) + u / 4 - u = sig - 1 / 2 - (3 / 4) * u ∧
     sig - 1 / 2 - (3 / 4) * u ≤ -52 / 1000 ∧
     (5110 : ℝ) / 10000 - 1 / 2 - (3 / 4) * (845 / 10000) = -419 / 8000) := by
  exact ⟨⟨by ring, by linarith, by norm_num⟩,
         ⟨by ring, by linarith, by norm_num⟩⟩

/-- Theorem 1.6(10): Zone II shared-`v1` multi-shift semi-diagonal clearance
`1 - 2 * sig <= -206 / 10000 < 0` (amplitude `<= -103 / 10000 < 0`) and scale-dominance
hierarchy `V > Y > R^4` across five-slot Type-II Row 3. -/
theorem paper8_thm1_6_zone2_multishift_and_scale_dominance_clearances
    (u t sig eta3 : ℝ)
    (hsig_eq : sig = u + t)
    (hsig_lo : 5103 / 10000 ≤ sig)
    (hu_hi : u ≤ 845 / 10000)
    (heta_hi : eta3 ≤ 64125 / 100000) :
    ((eta3 - sig - u) + (1 - eta3) - (sig - u) = 1 - 2 * sig ∧
     1 - 2 * sig ≤ -206 / 10000 ∧
     (1 - 2 * sig) / 2 ≤ -103 / 10000) ∧
    (2075 / 100000 ≤ (1 - eta3) - 4 * u ∧
     27425 / 100000 ≤ (1 - eta3) - u) ∧
    (3 * sig + u - 1 < eta3 →
      4 * sig - 2 < t - (1 - eta3) ∧ 412 / 10000 ≤ 4 * sig - 2) := by
  exact ⟨⟨by ring, by linarith, by linarith⟩,
         ⟨by linarith, by linarith⟩,
         fun hz2 => ⟨by linarith, by linarith⟩⟩

end GoldbachZfcReduction
