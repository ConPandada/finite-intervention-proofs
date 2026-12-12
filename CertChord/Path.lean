import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Scalar path analysis. The signed effect is always the value at the end minus
the value at the beginning. No distributional or model assumptions are used. -/
namespace CertChord
open Set

theorem lens_gap (A B C : ℝ) :
    (B - A)^2 - (C - A)^2 = (B - C) * ((B - C) - 2 * (A - C)) := by
  ring

theorem lens_wins_iff (A B C : ℝ) :
    |B - A| < |C - A| ↔ (B - C) * ((B - C) - 2 * (A - C)) < 0 := by
  rw [← lens_gap, sub_neg]
  exact (sq_lt_sq).symm

theorem hvp_wins_iff {A C b : ℝ} (hb : b ≠ 0) :
    |C + b - A| < |C - A| ↔ (A - C) / b > 1 / 2 := by
  have h : (C - A)^2 - (C + b - A)^2 = (2 * b^2) * ((A-C)/b - 1/2) := by
    field_simp
    ring
  rw [← sq_lt_sq, ← sub_pos, h, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- The first-order coefficient survives every bounded quadratic correction. -/
theorem bias_floor {η m R M : ℝ} (hη : 0 ≤ η) (hr : |R| ≤ M * η^2) :
    η * |m| - M * η^2 ≤ |η * m + R| := by
  have h := abs_sub (η*m+R) R
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg hη] at h
  linarith

/-- Taylor's theorem along a real line, with the sharp factor one half.
The bound is on the second derivative of the *line*, including its direction. -/
theorem line_bound {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 2 f)
    (hL : ∀ t ∈ Ioo a b, |iteratedDeriv 2 f t| ≤ L) :
    |f b - (f a + (b-a)*deriv f a)| ≤ L * (b-a)^2 / 2 := by
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) hab hf.contDiffOn
  have h1 : iteratedDerivWithin 1 f (Icc a b) a = deriv f a := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt.of_le (by norm_num)) (left_mem_Icc.mpr hab.le), iteratedDeriv_one]
  rw [taylorWithinEval_succ, taylor_within_zero_eval, h1] at he
  norm_num [Nat.factorial, smul_eq_mul] at he
  rw [he, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (b-a)), abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hL t ht) (sq_nonneg _))
    (by norm_num)

/-- A first-derivative correction leaves a quadratic remainder for a *fixed* mask.
Here e is the exact readout minus the frozen readout. -/
theorem frozen_corrected {e : ℝ → ℝ} {η L : ℝ} (hη : 0 < η)
    (he : ContDiff ℝ 2 e) (h0 : e 0 = 0)
    (hL : ∀ t ∈ Ioo 0 η, |iteratedDeriv 2 e t| ≤ L) :
    |e η - η * deriv e 0| ≤ L * η^2 / 2 := by
  simpa [h0] using line_bound hη he hL

/-- Second-order Taylor step at an arbitrary mesh point. -/
theorem step_bound {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 3 f)
    (hL : ∀ t ∈ Ioo a b, |iteratedDeriv 3 f t| ≤ L) :
    |(f b - f a) - ((b-a)*deriv f a + (b-a)^2 * iteratedDeriv 2 f a / 2)|
      ≤ L * (b-a)^3 / 6 := by
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2) hab hf.contDiffOn
  have hi (n : ℕ) (hn : n ≤ 3) :
      iteratedDerivWithin n f (Icc a b) a = iteratedDeriv n f a := by
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt.of_le (by exact_mod_cast hn)) (left_mem_Icc.mpr hab.le)
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval] at he
  norm_num [Nat.factorial, smul_eq_mul, hi 1 (by decide), hi 2 (by decide)] at he
  have hEq : (f b - f a) - ((b-a)*deriv f a + (b-a)^2 * iteratedDeriv 2 f a / 2)
      = iteratedDeriv 3 f t * (b-a)^3 / 6 := by
    linarith
  rw [hEq, abs_div, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hab.le) 3),
      abs_of_pos (by norm_num : (0:ℝ)<6)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hL t ht)
    (pow_nonneg (sub_nonneg.mpr hab.le) 3)) (by norm_num)

/-- Absolute errors accumulate even when the mesh is nonuniform. -/
theorem path_bound (f : ℝ → ℝ) (t : ℕ → ℝ) (N : ℕ) (L : ℝ)
    (hf : ContDiff ℝ 3 f) (h : ∀ i < N, t i < t (i+1))
    (hL : ∀ i < N, ∀ x ∈ Ioo (t i) (t (i+1)), |iteratedDeriv 3 f x| ≤ L) :
    |(f (t N) - f (t 0)) - ∑ i ∈ Finset.range N,
      ((t (i+1)-t i)*deriv f (t i) + (t (i+1)-t i)^2 * iteratedDeriv 2 f (t i) / 2)|
      ≤ ∑ i ∈ Finset.range N, L * (t (i+1)-t i)^3 / 6 := by
  rw [← Finset.sum_range_sub (fun i => f (t i)), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  exact step_bound (h i (Finset.mem_range.mp hi)) hf (hL i (Finset.mem_range.mp hi))

end CertChord

namespace CertChord
open Set

/-- The averaged-map obstruction, with the calculus and algebra composed. -/
theorem averaged_floor (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (B d η L : ℝ) (hη : 0 < η)
    (hL : ∀ t ∈ Ioo 0 η, |iteratedDeriv 2 f t| ≤ L) :
    η * |B - deriv f 0| - (|d| + L/2)*η^2 ≤
      |η * B + η^2 * d - (f η - f 0)| := by
  let e := f η - (f 0 + η * deriv f 0)
  have h : |e| ≤ L * η^2 / 2 := by simpa [e] using line_bound hη hf hL
  have hr : |η^2 * d - e| ≤ (|d| + L/2)*η^2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg η)]
    linarith
  have he : η * B + η^2 * d - (f η - f 0) =
      η * (B - deriv f 0) + (η^2 * d - e) := by unfold e; ring
  rw [he]
  exact bias_floor hη.le hr

/-- A scalar activation on the unit interpolation segment. The clean tangent
matches the state and derivative even when the endpoint value is far away. -/
theorem scalar_defect (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L : ℝ)
    (hL : ∀ t ∈ Ioo (0:ℝ) 1, |iteratedDeriv 2 f t| ≤ L) :
    |f 1 - (f 0 + deriv f 0)| ≤ L/2 := by
  simpa using line_bound (show (0:ℝ)<1 by norm_num) hf hL

/-- Growth of the normalized gate recurrence, expressed in scaled coordinates. -/
theorem gate_lower (u : ℕ → ℝ) (h0 : 0 ≤ u 0)
    (h : ∀ n, u n ^ 2 ≤ u (n+1)) (n : ℕ) :
    u 0 ^ (2^n) ≤ u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg h0 _) ih 2).trans (h n)

end CertChord
