import CertChord.Graph
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A fixed-score selection result and a probability bound. The scores need not
bound network error. The proxy's failure on two keys is proved with real exp. -/

namespace CertChord

open Finset
variable {ι : Type*}

/-- Sorting by a threshold maximizes the mass captured by a fixed number of rows.
Ties can be resolved in any order. -/
theorem top_mass (w : ι → ℝ) (chosen other : Finset ι) (t : ℝ)
    (size : chosen.card = other.card)
    (high : ∀ i ∈ chosen, t ≤ w i) (low : ∀ i ∈ other, i ∉ chosen → w i ≤ t) :
    ∑ i ∈ other, w i ≤ ∑ i ∈ chosen, w i := by
  classical
  let gain := fun i => max (w i - t) 0
  have h : ∑ i ∈ other, (w i - t) ≤ ∑ i ∈ chosen, (w i - t) := by
    calc
      _ ≤ ∑ i ∈ other, gain i := sum_le_sum fun _ _ => le_max_left _ _
      _ = ∑ i ∈ other ∩ chosen, gain i := by
        symm
        apply sum_subset inter_subset_left
        intro i hio hic
        have hn : i ∉ chosen := fun h => hic (mem_inter.mpr ⟨hio,h⟩)
        exact max_eq_right (sub_nonpos.mpr (low i hio hn))
      _ ≤ ∑ i ∈ chosen, gain i :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => le_max_right _ _)
      _ = _ := sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (high i hi))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, size] at h
  exact (sub_le_sub_iff_right _).mp h

/-- With a uniform proxy error, the best retained proxy mass loses at most
2 k ε of true retained mass against a competing k-set. -/
theorem selection_regret (w score : ι → ℝ) (chosen other : Finset ι)
    (ε : ℝ) (h : ∀ i, |w i - score i| ≤ ε)
    (size : chosen.card = other.card)
    (best : ∑ i ∈ other, score i ≤ ∑ i ∈ chosen, score i) :
    (∑ i ∈ other, w i) - (∑ i ∈ chosen, w i) ≤ 2 * chosen.card * ε := by
  have limit (s : Finset ι) :
      |(∑ i ∈ s, w i) - ∑ i ∈ s, score i| ≤ (s.card:ℝ)*ε := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using (sum_le_sum (s := s) (f := fun i => |w i - score i|)
      (g := fun _ => ε) (fun i _ => h i))
  have hc := (abs_le.mp (limit chosen)).1
  have ho := (abs_le.mp (limit other)).2
  rw [← size] at ho
  linarith

/-- Finite reweighting in L1, with normalization on both distributions. -/
theorem probability_shift (s : Finset ι) (p q u : ι → ℝ) (Z : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (rescale : ∀ i ∈ s, q i * Z = p i * u i) :
    ∑ i ∈ s, |q i - p i| ≤ 2 * ∑ i ∈ s, |p i * (u i - 1)| := by
  have hz : ∑ i ∈ s, p i * (u i - 1) = Z - 1 := by
    calc
      _ = ∑ i ∈ s, (q i * Z - p i) := by
        exact sum_congr rfl (fun i hi => by rw [rescale i hi]; ring)
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, hp, hq, one_mul]
  have localBound : ∀ i ∈ s, |q i - p i| ≤ q i * |Z - 1| + |p i * (u i - 1)| := by
    intro i hi
    have id : q i - p i = -(q i * (Z-1)) + p i * (u i-1) := by
      rw [mul_sub (q i), rescale i hi]
      ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (hq0 i hi)]
  have mass := abs_sum_le_sum_abs (fun i => p i * (u i-1)) s
  rw [hz] at mass
  have result := sum_le_sum localBound
  rw [sum_add_distrib, ← sum_mul, hq, one_mul] at result
  linarith

/-- First-block attention routing when only the specified keys change logits.
The hypotheses explicitly require nonnegative normalized distributions. -/
theorem softmax_bound (s patch : Finset ι) (included : patch ⊆ s)
    (p q shift : ι → ℝ) (Z D : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hq : ∑ i ∈ s, q i = 1)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (mask : ∀ i ∈ s, i ∉ patch → shift i = 0)
    (size : ∀ i ∈ patch, |shift i| ≤ D)
    (rescale : ∀ i ∈ s, q i * Z = p i * Real.exp (shift i)) :
    ∑ i ∈ s, |q i - p i| ≤ min 2 (2 * (∑ i ∈ patch, p i) * (Real.exp D - 1)) := by
  apply le_min
  · calc
      _ ≤ ∑ i ∈ s, (q i + p i) := by
        apply sum_le_sum
        intro i hi
        simpa [abs_of_nonneg (hq0 i hi),abs_of_nonneg (hp0 i hi)] using abs_sub (q i) (p i)
      _ = 2 := by rw [sum_add_distrib, hp, hq]; norm_num
  · apply (probability_shift s p q (fun i => Real.exp (shift i)) Z hp hq hq0 rescale).trans
    rw [mul_assoc, sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ = ∑ i ∈ patch, |p i * (Real.exp (shift i) - 1)| := by
        symm
        apply sum_subset included
        intro i hi hnot
        simp [mask i hi hnot]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hp0 i (included hi))]
        apply mul_le_mul_of_nonneg_left _ (hp0 i (included hi))
        obtain ⟨lo,up⟩ := abs_le.mp (size i hi)
        exact abs_sub_le_iff.mpr ⟨sub_le_sub (Real.exp_le_exp.mpr up) le_rfl, by
          linarith [Real.add_one_le_exp (shift i), Real.add_one_le_exp D]⟩

/-- A distribution with weights (1,99) and a logit increment of four.
The exact L1 shift is larger than the unclipped linear score term 2 μ D. -/
theorem two_key_failure :
    2 * (1/100:ℝ) * 4 < 2 * (Real.exp 4 / (99 + Real.exp 4) - 1/100) := by
  have h : (2:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)
    linarith
  have h4 : (16:ℝ) < Real.exp 4 := by
    have e : Real.exp 4 = Real.exp 1 ^ (4:ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e]
    have h2 : (4:ℝ) < Real.exp 1 ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.exp 1 ^ 2 - 4)]
  have hz : (0:ℝ) < 99 + Real.exp 4 := by positivity
  have hfrac : (1:ℝ) / 20 < Real.exp 4 / (99 + Real.exp 4) := by
    rw [lt_div_iff₀ hz]
    linarith
  linarith

/-- A readout of the square of a bridge has a zero clean gradient but a nonzero
finite effect. No choice of finite inflow or positive exponent fixes this. -/
theorem flat_bridge (a c : ℝ) (q : ℕ) :
    c * (|deriv (fun x : ℝ => x^2) 0| * a^q) < |(1:ℝ)^2 - 0^2| := by
  have d : deriv (fun x : ℝ => x^2) 0 = 0 := by
    simp
  rw [d]
  norm_num

end CertChord
