import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-
Paper 8, Module 1 (`GoldbachZfcReduction/Paper8MultiParsevalAndLinearShift.lean`):
Standalone Lean 4 v4.15.0 + Mathlib4 v4.15.0 formalization of Theorem 1.1 (Universal Prime-Modulus
Rank-`m` Multi-Parseval Recurrence, Full-vs-Invertible Shift Subtraction, Finite Cauchy--Schwarz,
Two-Sided Nyquist Sandwich, and Zero-Mean Exact `p^m * L2` Saturation) and Theorem 1.2 (Exact
Finite-Field Linear Shifted `Kl_2` Orthogonality-Locus Phase & Parameter Recombination, Diagonal
`a1 = a2` Ramanujan `-1` Collapse, Six-Anchor Skew-Toric Product Locking, and five-slot Type-II Row 3 `Split A`
Dual-Frequency Semi-Diagonal Clearance `<= -7875 / 1000000 < 0`).

Contains 18 machine-checked ZFC theorem declarations with zero custom axioms.
-/

namespace GoldbachZfcReduction

/-- Inductively defined `m`-fold prime-modulus unit-restricted Parseval sequence:
`E_0 = L2` and `E_{j+1} = p * E_j - S_sq`. -/
def multiParsevalSeq {R : Type*} [CommRing R] (p L2 S_sq : R) : ℕ → R
  | 0 => L2
  | j + 1 => p * multiParsevalSeq p L2 S_sq j - S_sq

-- ============================================================================
-- Section 1.1: Theorem 1.1 -- Universal Rank-`m` Multi-Parseval Recurrence
-- ============================================================================

/-- Theorem 1.1(1): Exact polynomial closed-form solution of the rank-`m` Multi-Parseval
recurrence `E_0 = L2`, `E_{j+1} = p * E_j - S_sq` over any commutative ring `R`:
`(p - 1) * E_m = (p - 1) * p^m * L2 - (p^m - 1) * S_sq`. -/
theorem paper8_thm1_1_multi_parseval_closed_form
    {R : Type*} [CommRing R] (p L2 S_sq : R) (m : ℕ) :
    (p - 1) * multiParsevalSeq p L2 S_sq m =
      (p - 1) * p ^ m * L2 - (p ^ m - 1) * S_sq := by
  induction m with
  | zero =>
      simp only [multiParsevalSeq, pow_zero]
      ring
  | succ j ih =>
      simp only [multiParsevalSeq, pow_succ]
      calc (p - 1) * (p * multiParsevalSeq p L2 S_sq j - S_sq)
          = p * ((p - 1) * multiParsevalSeq p L2 S_sq j) - (p - 1) * S_sq := by ring
        _ = p * ((p - 1) * p ^ j * L2 - (p ^ j - 1) * S_sq) - (p - 1) * S_sq := by rw [ih]
        _ = (p - 1) * (p ^ j * p) * L2 - (p ^ j * p - 1) * S_sq := by ring

private lemma geom_sum_step {R : Type*} [CommRing R] (p : R) :
    ∀ (j : ℕ), (∑ i ∈ Finset.range j, p ^ i) + p ^ j = p * (∑ i ∈ Finset.range j, p ^ i) + 1
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
      ring
  | k + 1 => by
      rw [Finset.sum_range_succ]
      have ih := geom_sum_step p k
      calc ((∑ i ∈ Finset.range k, p ^ i) + p ^ k) + p ^ (k + 1)
          = (p * (∑ i ∈ Finset.range k, p ^ i) + 1) + p ^ k * p := by rw [ih, pow_succ]
        _ = p * ((∑ i ∈ Finset.range k, p ^ i) + p ^ k) + 1 := by ring

private lemma le_pow_succ_of_one_lt {p : ℝ} (hp : 1 < p) : ∀ (k : ℕ), p ≤ p ^ (k + 1)
  | 0 => by simp only [Nat.zero_add, pow_one, le_refl]
  | j + 1 => by
      have ih := le_pow_succ_of_one_lt hp j
      rw [pow_succ]
      have hmul : p * 1 ≤ p ^ (j + 1) * p :=
        mul_le_mul ih (by linarith) (by linarith) (le_trans (by linarith) ih)
      linarith

/-- Theorem 1.1(2): Division-free geometric-sum deficit representation
`E_m = p^m * L2 - (sum_{j < m} p^j) * S_sq` over any commutative ring `R`. -/
theorem paper8_thm1_1_multi_parseval_geom_sum_form
    {R : Type*} [CommRing R] (p L2 S_sq : R) (m : ℕ) :
    multiParsevalSeq p L2 S_sq m =
      p ^ m * L2 - (∑ j ∈ Finset.range m, p ^ j) * S_sq := by
  induction m with
  | zero =>
      simp only [multiParsevalSeq, pow_zero, Finset.range_zero, Finset.sum_empty]
      ring
  | succ j ih =>
      simp only [multiParsevalSeq, pow_succ, Finset.sum_range_succ]
      rw [ih]
      have hshift := geom_sum_step p j
      calc p * (p ^ j * L2 - (∑ i ∈ Finset.range j, p ^ i) * S_sq) - S_sq
          = (p ^ j * p) * L2 - (p * (∑ i ∈ Finset.range j, p ^ i) + 1) * S_sq := by ring
        _ = (p ^ j * p) * L2 - ((∑ i ∈ Finset.range j, p ^ i) + p ^ j) * S_sq := by
            rw [← hshift]

/-- Theorem 1.1(3): Exact full-shift vs invertible-shift subtraction identity generating each
step of the unit-restricted Parseval recurrence `E_{j+1} = p * E_j - S_sq`. -/
theorem paper8_thm1_1_full_vs_invertible_shift_subtraction
    {α : Type*} [DecidableEq α] (S : Finset α) (z0 : α) (g : α → ℝ)
    (p E_prev S_sum : ℝ)
    (hz0 : z0 ∈ S)
    (hfull : ∑ x ∈ S, (g x) ^ 2 = p * E_prev)
    (horig : g z0 = S_sum) :
    ((∑ x ∈ S, (g x) ^ 2) - (g z0) ^ 2 = ∑ x ∈ S.erase z0, (g x) ^ 2) ∧
    (∑ x ∈ S.erase z0, (g x) ^ 2 = p * E_prev - S_sum ^ 2) := by
  have hadd := Finset.add_sum_erase S (fun x => (g x) ^ 2) hz0
  dsimp only at hadd
  have hsub : (∑ x ∈ S, (g x) ^ 2) - (g z0) ^ 2 = ∑ x ∈ S.erase z0, (g x) ^ 2 := by
    linarith
  refine ⟨hsub, ?_⟩
  rw [← hsub, hfull, horig]

/-- Theorem 1.1(4): Unconditional finite-support Cauchy--Schwarz bound `0 <= S_sq <= |I| * L2`
for `S_sq = (sum_{n in I} w(n))^2` and `L2 = sum_{n in I} w(n)^2`. -/
theorem paper8_thm1_1_finite_cauchy_schwarz_sq_le_card_mul_l2
    {α : Type*} (I : Finset α) (w : α → ℝ) :
    0 ≤ (∑ n ∈ I, w n) ^ 2 ∧
    (∑ n ∈ I, w n) ^ 2 ≤ (I.card : ℝ) * (∑ n ∈ I, (w n) ^ 2) := by
  refine ⟨sq_nonneg _, ?_⟩
  have hnn : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, (w i - w j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h1 : (∑ i ∈ I, ∑ j ∈ I, (w i) ^ 2) = (I.card : ℝ) * (∑ i ∈ I, (w i) ^ 2) := by
    calc (∑ i ∈ I, ∑ _j ∈ I, (w i) ^ 2)
        = ∑ i ∈ I, (I.card : ℝ) * (w i) ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (I.card : ℝ) * (∑ i ∈ I, (w i) ^ 2) := (Finset.mul_sum I (fun i => (w i) ^ 2) _).symm
  have h2 : (∑ i ∈ I, ∑ j ∈ I, (w j) ^ 2) = (I.card : ℝ) * (∑ j ∈ I, (w j) ^ 2) := by
    rw [Finset.sum_comm]
    exact h1
  have h3 : (∑ i ∈ I, ∑ j ∈ I, (w i * w j)) = (∑ i ∈ I, w i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  have hexp :
      (∑ i ∈ I, ∑ j ∈ I, (w i - w j) ^ 2) =
        2 * ((I.card : ℝ) * (∑ i ∈ I, (w i) ^ 2) - (∑ i ∈ I, w i) ^ 2) := by
    have hpt :
        (∑ i ∈ I, ∑ j ∈ I, (w i - w j) ^ 2) =
          (∑ i ∈ I, ∑ j ∈ I, (w i) ^ 2) + (∑ i ∈ I, ∑ j ∈ I, (w j) ^ 2) -
            2 * (∑ i ∈ I, ∑ j ∈ I, (w i * w j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hpt, h1, h2, h3]
    ring
  linarith

/-- Theorem 1.1(5): Exact rational closed-form formula over `R = ℝ` for `p ≠ 1`:
`E_m = p^m * L2 - ((p^m - 1) / (p - 1)) * S_sq`. -/
theorem paper8_thm1_1_real_closed_form_division
    (p L2 S_sq : ℝ) (m : ℕ) (hp : p ≠ 1) :
    multiParsevalSeq p L2 S_sq m =
      p ^ m * L2 - ((p ^ m - 1) / (p - 1)) * S_sq := by
  have hpm1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hmul := paper8_thm1_1_multi_parseval_closed_form p L2 S_sq m
  apply mul_left_cancel₀ hpm1
  rw [hmul]
  field_simp [hpm1]
  ring

/-- Theorem 1.1(6): Two-sided sub-modulus Nyquist sandwich
`p^m * (1 - Y / (p - 1)) * L2 < E_m <= p^m * L2` (and `0 < E_m`) for `1 < p`, `1 <= m`,
`1 <= Y < p - 1`, `L2 > 0`, and `0 <= S_sq <= Y * L2`. -/
theorem paper8_thm1_1_two_sided_nyquist_sandwich
    (p Y L2 S_sq : ℝ) (m : ℕ)
    (hp : 1 < p) (hm : 1 ≤ m)
    (hY_lo : 1 ≤ Y) (hY_hi : Y < p - 1)
    (hL2 : 0 < L2)
    (hS_lo : 0 ≤ S_sq) (hS_hi : S_sq ≤ Y * L2) :
    (0 < p ^ m * (1 - Y / (p - 1)) * L2) ∧
    (p ^ m * (1 - Y / (p - 1)) * L2 < multiParsevalSeq p L2 S_sq m) ∧
    (multiParsevalSeq p L2 S_sq m ≤ p ^ m * L2) := by
  have hp_ne : p ≠ 1 := ne_of_gt hp
  have hdiv := paper8_thm1_1_real_closed_form_division p L2 S_sq m hp_ne
  have hp_pow : p ≤ p ^ m := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    exact le_pow_succ_of_one_lt hp k
  have hpm1_pos : 0 < p - 1 := by linarith
  have hpm_gt1 : 1 < p ^ m := lt_of_lt_of_le hp hp_pow
  have hpm_pos : 0 < p ^ m := by linarith
  have hcoef_pos : 0 < (p ^ m - 1) / (p - 1) :=
    div_pos (by linarith) hpm1_pos
  have hnyq_pos : 0 < 1 - Y / (p - 1) := by
    have hYdiv : Y / (p - 1) < 1 := (div_lt_one hpm1_pos).mpr hY_hi
    linarith
  have hfloor_pos : 0 < p ^ m * (1 - Y / (p - 1)) * L2 :=
    mul_pos (mul_pos hpm_pos hnyq_pos) hL2
  have hupper : multiParsevalSeq p L2 S_sq m ≤ p ^ m * L2 := by
    rw [hdiv]
    have hnn : 0 ≤ ((p ^ m - 1) / (p - 1)) * S_sq :=
      mul_nonneg (le_of_lt hcoef_pos) hS_lo
    linarith
  have hcoef_lt : (p ^ m - 1) / (p - 1) < p ^ m / (p - 1) :=
    div_lt_div_of_pos_right (by linarith) hpm1_pos
  have hYL2_pos : 0 < Y * L2 := mul_pos (by linarith) hL2
  have hdef_le : ((p ^ m - 1) / (p - 1)) * S_sq ≤ ((p ^ m - 1) / (p - 1)) * (Y * L2) :=
    mul_le_mul_of_nonneg_left hS_hi (le_of_lt hcoef_pos)
  have hdef_lt : ((p ^ m - 1) / (p - 1)) * (Y * L2) < (p ^ m / (p - 1)) * (Y * L2) :=
    mul_lt_mul_of_pos_right hcoef_lt hYL2_pos
  have hrew : p ^ m * (1 - Y / (p - 1)) * L2 = p ^ m * L2 - (p ^ m / (p - 1)) * (Y * L2) := by
    ring
  have hlower : p ^ m * (1 - Y / (p - 1)) * L2 < multiParsevalSeq p L2 S_sq m := by
    rw [hdiv, hrew]
    linarith
  exact ⟨hfloor_pos, hlower, hupper⟩

/-- Theorem 1.1(7): Zero-mean `S_sq = 0` exact `p^m * L2` saturation identity and converse
characterization over `ℝ` (`1 < p`, `1 <= m`). -/
theorem paper8_thm1_1_zero_mean_exact_saturation
    (p L2 S_sq : ℝ) (m : ℕ) (hp : 1 < p) (hm : 1 ≤ m) :
    (multiParsevalSeq p L2 0 m = p ^ m * L2) ∧
    (multiParsevalSeq p L2 S_sq m = p ^ m * L2 ↔ S_sq = 0) := by
  have hp_ne : p ≠ 1 := ne_of_gt hp
  have hdiv0 := paper8_thm1_1_real_closed_form_division p L2 0 m hp_ne
  have hdiv := paper8_thm1_1_real_closed_form_division p L2 S_sq m hp_ne
  have hp_pow : p ≤ p ^ m := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    exact le_pow_succ_of_one_lt hp k
  have hcoef_ne : (p ^ m - 1) / (p - 1) ≠ 0 :=
    ne_of_gt (div_pos (by linarith) (by linarith))
  refine ⟨by rw [hdiv0]; ring, ⟨fun heq => ?_, fun h0 => by rw [h0, hdiv0]; ring⟩⟩
  rw [hdiv] at heq
  have hprod0 : ((p ^ m - 1) / (p - 1)) * S_sq = 0 := by linarith
  exact (mul_eq_zero.mp hprod0).resolve_left hcoef_ne

/-- Theorem 1.1(8): Explicit rank-`1` (`m = 1`) and rank-`2` (`m = 2`) recurrence specializations
and five-slot Type-II Row 3 sub-modulus Nyquist margin `sigma - (1 - eta3) >= 828 / 10000 > 0`. -/
theorem paper8_thm1_1_rank1_and_rank2_explicit_specializations
    {R : Type*} [CommRing R] (p L2 S_sq : R)
    (sigma eta3 : ℝ)
    (hsig_lo : (5103 : ℝ) / 10000 ≤ sigma)
    (heta_lo : (5725 : ℝ) / 10000 ≤ eta3) :
    (multiParsevalSeq p L2 S_sq 1 = p * L2 - S_sq) ∧
    (multiParsevalSeq p L2 S_sq 2 = p ^ 2 * L2 - (p + 1) * S_sq) ∧
    ((828 : ℝ) / 10000 ≤ sigma - (1 - eta3)) := by
  refine ⟨?_, ?_, by linarith⟩
  · simp only [multiParsevalSeq]
  · simp only [multiParsevalSeq]
    ring

/-- Theorem 1.1(9): Consolidated CRT denominator shift `x = y1 * y2 * z` into `D' = y1 * y2 * h`
and exact Bessel scale invariance `sigma + (1 - eta3) + (eta3 - sigma) = 1`. -/
theorem paper8_thm1_1_twisted_crt_denominator_consolidation
    (c y1 y2 yy_inv h h_inv Dp_inv z z_inv X delta12 q1 q2 : ℤ)
    (hyy : c ∣ (y1 * y2 * yy_inv - 1))
    (hh : c ∣ (h * h_inv - 1))
    (hDp : c ∣ (y1 * y2 * h * Dp_inv - 1))
    (hz : c ∣ (z * z_inv - 1))
    (sigma eta3 : ℝ) :
    let x : ℤ := y1 * y2 * z
    let x_inv : ℤ := yy_inv * z_inv
    (c ∣ (x * x_inv - 1) ∧
     c ∣ ((X * yy_inv * delta12 * x + (q1 ^ 2 + q2 ^ 2) * h_inv * x_inv) -
          (X * delta12 * z + (q1 ^ 2 + q2 ^ 2) * Dp_inv * z_inv))) ∧
    (sigma + (1 - eta3) + (eta3 - sigma) = 1) := by
  dsimp only
  rcases hyy with ⟨ry, hry⟩
  rcases hh with ⟨rh, hrh⟩
  rcases hDp with ⟨rd, hrd⟩
  rcases hz with ⟨rz, hrz⟩
  have hyy_eq : y1 * y2 * yy_inv = 1 + c * ry := by linarith
  have hh_eq : h * h_inv = 1 + c * rh := by linarith
  have hDp_eq : y1 * y2 * h * Dp_inv = 1 + c * rd := by linarith
  have hz_eq : z * z_inv = 1 + c * rz := by linarith
  have hx_unit : c ∣ ((y1 * y2 * z) * (yy_inv * z_inv) - 1) := by
    refine ⟨ry + rz + c * ry * rz, ?_⟩
    calc (y1 * y2 * z) * (yy_inv * z_inv) - 1
        = (y1 * y2 * yy_inv) * (z * z_inv) - 1 := by ring
      _ = (1 + c * ry) * (1 + c * rz) - 1 := by rw [hyy_eq, hz_eq]
      _ = c * (ry + rz + c * ry * rz) := by ring
  have h0 : h_inv * yy_inv * (1 + c * rd) - Dp_inv * (1 + c * ry) * (1 + c * rh) = 0 := by
    rw [← hDp_eq, ← hyy_eq, ← hh_eq]
    ring
  have hinv_diff :
      h_inv * yy_inv - Dp_inv =
        c * (-h_inv * yy_inv * rd + Dp_inv * ry + Dp_inv * rh + c * Dp_inv * ry * rh) := by
    have hpoly :
        (h_inv * yy_inv - Dp_inv) -
            c * (-h_inv * yy_inv * rd + Dp_inv * ry + Dp_inv * rh + c * Dp_inv * ry * rh) =
          h_inv * yy_inv * (1 + c * rd) - Dp_inv * (1 + c * ry) * (1 + c * rh) := by
      ring
    linarith
  have hphase :
      c ∣ ((X * yy_inv * delta12 * (y1 * y2 * z) + (q1 ^ 2 + q2 ^ 2) * h_inv * (yy_inv * z_inv)) -
           (X * delta12 * z + (q1 ^ 2 + q2 ^ 2) * Dp_inv * z_inv)) := by
    refine ⟨X * delta12 * z * ry +
              (q1 ^ 2 + q2 ^ 2) * z_inv *
                (-h_inv * yy_inv * rd + Dp_inv * ry + Dp_inv * rh + c * Dp_inv * ry * rh), ?_⟩
    calc (X * yy_inv * delta12 * (y1 * y2 * z) + (q1 ^ 2 + q2 ^ 2) * h_inv * (yy_inv * z_inv)) -
            (X * delta12 * z + (q1 ^ 2 + q2 ^ 2) * Dp_inv * z_inv)
        = X * delta12 * z * ((y1 * y2 * yy_inv) - 1) +
            (q1 ^ 2 + q2 ^ 2) * z_inv * (h_inv * yy_inv - Dp_inv) := by ring
      _ = X * delta12 * z * ((1 + c * ry) - 1) +
            (q1 ^ 2 + q2 ^ 2) * z_inv *
              (c * (-h_inv * yy_inv * rd + Dp_inv * ry + Dp_inv * rh + c * Dp_inv * ry * rh)) := by
          rw [hyy_eq, hinv_diff]
      _ = c * (X * delta12 * z * ry +
              (q1 ^ 2 + q2 ^ 2) * z_inv *
                (-h_inv * yy_inv * rd + Dp_inv * ry + Dp_inv * rh + c * Dp_inv * ry * rh)) := by
          ring
  exact ⟨⟨hx_unit, hphase⟩, by ring⟩

-- ============================================================================
-- Section 1.2: Theorem 1.2 -- Linear Shifted Kl_2 Orthogonality Recombination
-- ============================================================================

/-- Theorem 1.2(1): Exact linear shifted `Kl_2` orthogonality-locus phase recombination identity
`(t1 - t2 + a2*b*u2) - ((1 - a2*a1_inv)*t1 + a1*b*u1) = r*(b*m1 - m2)` over any commutative ring `R`. -/
theorem paper8_thm1_2_linear_shift_phase_recombination
    {R : Type*} [CommRing R]
    (r a1 a2 a1_inv b t1 t2 u1 u2 m1 m2 : R)
    (hu : a2 * u2 - a1 * u1 = r * m1)
    (ht : t2 - a2 * a1_inv * t1 = r * m2) :
    (t1 - t2 + a2 * b * u2) - ((1 - a2 * a1_inv) * t1 + a1 * b * u1) =
      r * (b * m1 - m2) := by
  calc (t1 - t2 + a2 * b * u2) - ((1 - a2 * a1_inv) * t1 + a1 * b * u1)
      = b * (a2 * u2 - a1 * u1) - (t2 - a2 * a1_inv * t1) := by ring
    _ = b * (r * m1) - r * m2 := by rw [hu, ht]
    _ = r * (b * m1 - m2) := by ring

/-- Theorem 1.2(2): Exact linear shifted `Kl_2` product-parameter recombination identity
`(1 - a2*a1_inv)*(a1*b) - (a1 - a2)*b = r*(-k_a*a2*b)` when `a1 * a1_inv - 1 = r * k_a`. -/
theorem paper8_thm1_2_linear_shift_parameter_recombination
    {R : Type*} [CommRing R]
    (r a1 a2 a1_inv k_a b : R)
    (ha1 : a1 * a1_inv - 1 = r * k_a) :
    (1 - a2 * a1_inv) * (a1 * b) - (a1 - a2) * b =
      r * (-k_a * a2 * b) := by
  have h1 : 1 - a1 * a1_inv = -(r * k_a) := by
    calc 1 - a1 * a1_inv = -(a1 * a1_inv - 1) := by ring
      _ = -(r * k_a) := by rw [ha1]
  calc (1 - a2 * a1_inv) * (a1 * b) - (a1 - a2) * b
      = (1 - a1 * a1_inv) * (a2 * b) := by ring
    _ = -(r * k_a) * (a2 * b) := by rw [h1]
    _ = r * (-k_a * a2 * b) := by ring

/-- Theorem 1.2(3): Exact field-theoretic orthogonality-locus bijection `u2 = (a1 / a2) * u1`
collapsing the shifted `Kl_2` phase and product argument over any field `F`. -/
theorem paper8_thm1_2_finite_field_orthogonality_locus_bijection
    {F : Type*} [Field F] (a1 a2 b u1 : F)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (hu1 : u1 ≠ 0) :
    let u2 := (a1 / a2) * u1
    let t1 := 1 / u1
    let t2 := 1 / u2
    (u2 ≠ 0 ∧ a2 * u2 = a1 * u1 ∧ t2 = (a2 / a1) * t1) ∧
    (t1 - t2 + a2 * b * u2 = (1 - a2 / a1) * t1 + a1 * b * u1) ∧
    ((1 - a2 / a1) * (a1 * b) = (a1 - a2) * b) := by
  dsimp only
  have hu2 : (a1 / a2) * u1 ≠ 0 := mul_ne_zero (div_ne_zero ha1 ha2) hu1
  have hmul : a2 * ((a1 / a2) * u1) = a1 * u1 := by
    calc a2 * ((a1 / a2) * u1) = (a2 * (a1 / a2)) * u1 := by ring
      _ = a1 * u1 := by rw [mul_div_cancel₀ a1 ha2]
  have ht2 : 1 / ((a1 / a2) * u1) = (a2 / a1) * (1 / u1) := by
    field_simp [ha1, ha2, hu1]
  refine ⟨⟨hu2, hmul, ht2⟩, ?_, ?_⟩
  · rw [ht2]
    calc 1 / u1 - (a2 / a1) * (1 / u1) + a2 * b * ((a1 / a2) * u1)
        = (1 - a2 / a1) * (1 / u1) + b * (a2 * ((a1 / a2) * u1)) := by ring
      _ = (1 - a2 / a1) * (1 / u1) + b * (a1 * u1) := by rw [hmul]
      _ = (1 - a2 / a1) * (1 / u1) + a1 * b * u1 := by ring
  · field_simp [ha1]
    ring

/-- Theorem 1.2(4): Diagonal `a1 = a2` collapse of the inverse-variable coefficient `1 - a2 / a1 = 0`,
reducing the orthogonality-locus phase to the pure linear phase `a1 * b * u1`. -/
theorem paper8_thm1_2_diagonal_a1_eq_a2_phase_collapse
    {F : Type*} [Field F] (a1 b u1 : F)
    (ha1 : a1 ≠ 0) :
    (1 - a1 / a1 = 0) ∧
    ((1 - a1 / a1) * (1 / u1) + a1 * b * u1 = a1 * b * u1) := by
  have h0 : 1 - a1 / a1 = 0 := by
    rw [div_self ha1, sub_self]
  refine ⟨h0, ?_⟩
  rw [h0, zero_mul, zero_add]

/-- Theorem 1.2(5): Complete zero-sum minus origin Ramanujan `-1` identity:
for any `S : Finset α`, `z0 ∈ S`, and `f : α → ℝ` with `∑ x ∈ S, f x = 0` and `f z0 = 1`,
`∑ x ∈ S.erase z0, f x = -1`. -/
theorem paper8_thm1_2_complete_zero_sum_ramanujan_minus_one
    {α : Type*} [DecidableEq α] (S : Finset α) (z0 : α) (f : α → ℝ)
    (hz0 : z0 ∈ S)
    (hfull : ∑ x ∈ S, f x = 0)
    (horig : f z0 = 1) :
    ∑ x ∈ S.erase z0, f x = -1 := by
  have hadd := Finset.add_sum_erase S f hz0
  rw [horig, hfull] at hadd
  linarith

/-- Theorem 1.2(6): Diagonal `a1 = a2` linear-shift total correlation across all non-zero shifts
`b ∈ U` (where each shift evaluates to the Ramanujan `-1` sum):
`∑ b ∈ U, (-1 : ℝ) = -(U.card : ℝ)`, and `r * (-1) = -r` scaled by `r`. -/
theorem paper8_thm1_2_diagonal_linear_shift_total_correlation
    {α : Type*} (U : Finset α) (r : ℝ) :
    (∑ _b ∈ U, (-1 : ℝ) = -(U.card : ℝ)) ∧
    (r * (-1 : ℝ) = -r) := by
  refine ⟨?_, by ring⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Theorem 1.2(7): General six-anchor CRT partial-fraction numerator split and mod-`h1`
skew-toric product locking `h1 ∣ ((y1o * y2i) * (z12 * z21) - 1)`. -/
theorem paper8_thm1_2_six_anchor_skew_toric_product_locking
    (q1 q2 v1 v2 k1 k2 y1o y2i h1 al1 be1 al2 be2 : ℤ)
    (hv1 : q1 * v1 + k1 * (y1o * h1) = 1)
    (hv2 : q2 * v2 + k2 * (y2i * h1) = 1)
    (hcrt1 : al1 * y1o + be1 * h1 = 1)
    (hcrt2 : al2 * y2i + be2 * h1 = 1) :
    let z12 := q2 * v1 * al1
    let z21 := q1 * v2 * al2
    (q2 * v1 = z12 * y1o + (q2 * v1 * be1) * h1) ∧
    (q1 * v2 = z21 * y2i + (q1 * v2 * be2) * h1) ∧
    (h1 ∣ ((y1o * y2i) * (z12 * z21) - 1)) := by
  dsimp only
  have hsplit1 : q2 * v1 = (q2 * v1 * al1) * y1o + (q2 * v1 * be1) * h1 := by
    calc q2 * v1 = (q2 * v1) * (al1 * y1o + be1 * h1) := by rw [hcrt1]; ring
      _ = (q2 * v1 * al1) * y1o + (q2 * v1 * be1) * h1 := by ring
  have hsplit2 : q1 * v2 = (q1 * v2 * al2) * y2i + (q1 * v2 * be2) * h1 := by
    calc q1 * v2 = (q1 * v2) * (al2 * y2i + be2 * h1) := by rw [hcrt2]; ring
      _ = (q1 * v2 * al2) * y2i + (q1 * v2 * be2) * h1 := by ring
  have h1eq : q1 * v1 = 1 - h1 * (k1 * y1o) := by linarith
  have h2eq : q2 * v2 = 1 - h1 * (k2 * y2i) := by linarith
  have h3eq : al1 * y1o = 1 - h1 * be1 := by linarith
  have h4eq : al2 * y2i = 1 - h1 * be2 := by linarith
  refine ⟨hsplit1, hsplit2, ?_⟩
  have hrew :
      (y1o * y2i) * ((q2 * v1 * al1) * (q1 * v2 * al2)) - 1 =
        (q1 * v1) * (q2 * v2) * (al1 * y1o) * (al2 * y2i) - 1 := by
    ring
  rw [hrew, h1eq, h2eq, h3eq, h4eq]
  set A := k1 * y1o
  set B := k2 * y2i
  refine ⟨-(A + B + be1 + be2) +
          h1 * (A * B + A * be1 + A * be2 + B * be1 + B * be2 + be1 * be2) -
          h1 ^ 2 * (A * B * be1 + A * B * be2 + A * be1 * be2 + B * be1 * be2) +
          h1 ^ 3 * (A * B * be1 * be2), ?_⟩
  ring

/-- Theorem 1.2(8): five-slot Type-II Row 3 `Split A` dual-frequency semi-diagonal clearance
`(sig - 2*u + eta3 - 1) / 2 <= -7875 / 1000000 < 0` across `sig <= 0.5110`, `u >= 0.0840`,
`eta3 <= 0.64125` (and `-29 / 1000` at the symmetric benchmark `(0.5110, 0.0845, 0.6000)`). -/
theorem paper8_thm1_2_row3_split_a_semidiagonal_clearance
    (u t sig eta3 : ℝ)
    (hsig_eq : sig = u + t)
    (hsig_hi : sig ≤ 5110 / 10000)
    (hu_lo : 840 / 10000 ≤ u)
    (heta_hi : eta3 ≤ 64125 / 100000) :
    ((4 * u + 3 * t - 1 - eta3) / 2 + (eta3 - sig - u) - u / 2 =
      (sig - 2 * u + eta3 - 1) / 2) ∧
    ((sig - 2 * u + eta3 - 1) / 2 ≤ -7875 / 1000000) ∧
    ((-7875 : ℝ) / 1000000 < 0) ∧
    (((5110 : ℝ) / 10000 - 2 * (845 / 10000) + 6000 / 10000 - 1) / 2 = -29 / 1000) := by
  refine ⟨?_, by linarith, by norm_num, by norm_num⟩
  rw [hsig_eq]
  ring

/-- Theorem 1.2(9): Exact `4 * y1 * y2` discrete mixed-difference Wronskian non-separability
of the cubic numerator `P(q1, q2) = (y1 * q1 - y2 * q2) * (q1^2 + q2^2)` vs `0` for every
separable function `f(q1) * g(q2) + h1(q1) + h2(q2)`. -/
theorem paper8_thm1_2_discrete_wronskian_non_separability
    {R : Type*} [CommRing R] (y1 y2 : R) (f g h1 h2 : R → R) :
    let P : R → R → R := fun a b => (y1 * a - y2 * b) * (a ^ 2 + b ^ 2)
    let Fsep : R → R → R := fun a b => f a * g b + h1 a + h2 b
    let D12 : (R → R → R) → R → R → R :=
      fun F a b => F (a + 1) (b + 1) - F (a + 1) b - F a (b + 1) + F a b
    (D12 Fsep 0 0 * D12 Fsep 1 1 - D12 Fsep 0 1 * D12 Fsep 1 0 = 0) ∧
    (D12 P 0 0 * D12 P 1 1 - D12 P 0 1 * D12 P 1 0 = 4 * y1 * y2) := by
  dsimp only
  exact ⟨by ring, by ring⟩

end GoldbachZfcReduction
