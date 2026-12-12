import CertChord.Segment
import CertChord.VectorTaylor

/-! Exact Banach-valued Taylor integral, with the expansion at the clean
input. The integrand is the actual Hessian applied twice to the direction.
The fixed linear correction is a separate term. -/

namespace CertChord
open Set MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem vector_remainder (f : E → F) (a d : E)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (a + s • d)) :
    f (a+d) - (f a + fderiv ℝ f a d) =
      ∫ s in (0:ℝ)..1, (1-s) • fderiv ℝ (fderiv ℝ f) (a+s • d) d d := by
  let H := fun s : ℝ => f (a+s • d) + (1-s) • fderiv ℝ f (a+s • d) d
  let L := ContinuousLinearMap.apply ℝ F d
  have hJ : SegmentC1 (fderiv ℝ f) a d :=
    fun s hs => (hf s hs).fderiv_right (m:=1) (by norm_num)
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt H
      ((1-s) • fderiv ℝ (fderiv ℝ f) (a+s • d) d d) s := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have h := segment_deriv f a d s ((hf s hs).differentiableAt (by norm_num))
    have hD := L.hasFDerivAt.comp_hasDerivAt s
      (segment_deriv (fderiv ℝ f) a d s (hJ s hs).differentiableAt_one)
    have hh := h.add (((hasDerivAt_id' s).const_sub 1).smul hD)
    simpa [H,L,Function.comp_def,add_comm,add_left_comm,add_assoc] using hh
  have hcontinuous : ContinuousOn (fun s : ℝ =>
      (1-s) • fderiv ℝ (fderiv ℝ f) (a+s • d) d d) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).smul
      (((segment_fderiv_continuous _ a d hJ).clm_apply continuousOn_const).clm_apply
        continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one hcontinuous)]
  simp [H]

/-- An arbitrary linear surrogate may preserve higher-order terms while
missing part of the directional derivative. This is an equality at full strength. -/
theorem vector_bias (f : E → F) (a d : E) (B : E →L[ℝ] F)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (a + s • d)) :
    f (a+d) - (f a + B d) = (fderiv ℝ f a - B) d +
      ∫ s in (0:ℝ)..1, (1-s) • fderiv ℝ (fderiv ℝ f) (a+s • d) d d := by
  rw [← vector_remainder f a d hf,ContinuousLinearMap.sub_apply]
  abel

/-- Error of a frozen output is the full missing linear term plus the remainder. -/
theorem frozen_integral (f : E → F) (a d : E)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (a + s • d)) :
    f (a+d) - f a = fderiv ℝ f a d +
      ∫ s in (0:ℝ)..1, (1-s) • fderiv ℝ (fderiv ℝ f) (a+s • d) d d := by
  simpa using vector_bias f a d 0 hf

end CertChord

namespace CertChord
open Set
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Rescale the segment without replacing the derivative bound by a point value. -/
theorem scaled_remainder {f : E → F} {a d : E} {L : ℝ}
    (hf : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (a + s • d))
    (hL : SegmentBound (fderiv ℝ f) a d L)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖f (a+t • d) - f a - t • fderiv ℝ f a d‖ ≤ (L*‖d‖^2/2)*t^2 := by
  have seg (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : s*t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1,(mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩
  have h := vector_taylor_bound (a:=a) (d:=t • d) (f:=f) (L:=L)
    (fun s hs => by rw [smul_smul]; exact hf _ (seg s hs))
    (fun s hs => by rw [smul_smul]; exact hL _ (seg s hs))
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

/-- Take f to be the exact readout minus a fixed masked readout.
Quadratic error on any right neighborhood is equivalent to zero missing tangent. -/
theorem quadratic_iff_no_leakage {f : E → F} {a d : E} {L : ℝ}
    (hf : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (a + s • d))
    (hL : SegmentBound (fderiv ℝ f) a d L) :
    (∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ t ∈ Ioo (0:ℝ) ε,
       ‖f (a+t • d) - f a‖ ≤ K*t^2) ↔ fderiv ℝ f a d = 0 := by
  have lp := hL.nonneg
  constructor
  · rintro ⟨K,ε,hK,hε,h⟩
    let w := fderiv ℝ f a d
    by_contra hw
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let c := K + L*‖d‖^2/2
    have hc : 0 ≤ c := by unfold c; positivity
    let t := min (min 1 (ε/2)) (‖w‖/(c+1))
    have ht : 0 < t := by unfold t; positivity
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have htε : t < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
      (by linarith)
    have hsmall : t*(c+1) ≤ ‖w‖ := (le_div_iff₀ (by positivity : 0 < c+1)).mp (min_le_right _ _)
    have hlin : ‖t • w‖ ≤ c*t^2 := by
      let v := f (a+t • d) - f a
      have hh := scaled_remainder hf hL (show t ∈ Icc (0:ℝ) 1 from ⟨ht.le,ht1⟩)
      calc
        _ = ‖v - (v - t • w)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖v‖ + ‖v - t • w‖ := norm_sub_le _ _
        _ ≤ K*t^2 + L*‖d‖^2/2*t^2 := add_le_add (h t ⟨ht,htε⟩) hh
        _ = c*t^2 := by unfold c; ring
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hlin
    have hlt : t*c < ‖w‖ := by linarith
    nlinarith [mul_lt_mul_of_pos_left hlt ht]
  · intro he
    refine ⟨L*‖d‖^2/2,1,by positivity,zero_lt_one,?_⟩
    intro t ht
    simpa only [he,smul_zero,sub_zero] using scaled_remainder hf hL (Ioo_subset_Icc_self ht)

end CertChord
