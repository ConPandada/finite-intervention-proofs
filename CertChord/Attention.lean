import CertChord.Selection

/-! The probability and content parts of a finite change to a single
attention head. Only patched values may move. -/
namespace CertChord
open Finset

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An identity without a small-change assumption. Using the new values
in the second term retains the interaction between probabilities and values. -/
theorem head_shift (s : Finset ι) (p q : ι → ℝ) (v dv : ι → E) :
    (∑ i ∈ s, q i • (v i + dv i)) - ∑ i ∈ s, p i • v i =
      (∑ i ∈ s, p i • dv i) + ∑ i ∈ s, (q i-p i) • (v i+dv i) := by
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sub_smul, smul_add (p i)]
  abel

/-- An attention head with any finite number of values in a real normed space. -/
theorem head_bound (s patch : Finset ι) (included : patch ⊆ s)
    (p q shift : ι → ℝ) (v dv : ι → E) (Z D V ν : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hq : ∑ i ∈ s, q i = 1)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (mask : ∀ i ∈ s, i ∉ patch → shift i = 0 ∧ dv i = 0)
    (size : ∀ i ∈ patch, |shift i| ≤ D)
    (rescale : ∀ i ∈ s, q i * Z = p i * Real.exp (shift i))
    (hv : ∀ i ∈ s, ‖v i‖ ≤ V) (hd : ∀ i ∈ s, ‖dv i‖ ≤ ν)
    (hV : 0 ≤ V) (hν : 0 ≤ ν) :
    ‖(∑ i ∈ s, q i • (v i + dv i)) - ∑ i ∈ s, p i • v i‖ ≤
      (∑ i ∈ patch, p i) * ν +
        min 2 (2 * (∑ i ∈ patch, p i) * (Real.exp D - 1)) * (V + ν) := by
  have prob := softmax_bound s patch included p q shift Z D hp hq hp0 hq0
    (fun i hi h => (mask i hi h).1) size rescale
  rw [head_shift]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have cut : ∑ i ∈ patch, p i • dv i = ∑ i ∈ s, p i • dv i := by
      apply sum_subset included
      intro i hi h
      rw [(mask i hi h).2,smul_zero]
    rw [← cut,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp0 i (included hi))]
    exact mul_le_mul_of_nonneg_left (hd i (included hi)) (hp0 i (included hi))
  · apply le_trans _ (mul_le_mul_of_nonneg_right prob (add_nonneg hV hν))
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (hv i hi) (hd i hi))) (abs_nonneg _)

end CertChord
