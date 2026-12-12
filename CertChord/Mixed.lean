import CertChord.Segment

/-!
A four-corner contrast measures curvature over a rectangle. Both directions
act on a common readout with the same base point and fixed auxiliary inputs.
A separate estimate quantifies disagreement between the two edge-based
contrasts when the duplicated endpoints agree only up to a tolerance.
-/

namespace CertChord
open Set

variable {F : Type*} [NormedAddCommGroup F]

/-- Horizontal edges and vertical edges each yield one difference of differences.
If both reconstructions of each corner agree to within ε, the two contrasts
agree to within 4ε. This is a consistency check, not a smoothness criterion. -/
theorem four_corner_consistency (h00 h10 h01 h11 v00 v10 v01 v11 : F) {ε : ℝ}
    (e00 : ‖h00 - v00‖ ≤ ε) (e10 : ‖h10 - v10‖ ≤ ε)
    (e01 : ‖h01 - v01‖ ≤ ε) (e11 : ‖h11 - v11‖ ≤ ε) :
    ‖((h11 - h01) - (h10 - h00)) - ((v11 - v10) - (v01 - v00))‖ ≤ 4 * ε := by
  have reindex : ((h11 - h01) - (h10 - h00)) - ((v11 - v10) - (v01 - v00)) =
      ((h11 - v11) - (h01 - v01)) - ((h10 - v10) - (h00 - v00)) := by abel
  rw [reindex]
  apply (norm_sub_le _ _).trans
  have top := (norm_sub_le _ _).trans (add_le_add e11 e01)
  have bottom := (norm_sub_le _ _).trans (add_le_add e10 e00)
  exact (add_le_add top bottom).trans_eq (by ring)

variable [NormedSpace ℝ F] [CompleteSpace F]

/-- Two applications of the vector-valued fundamental theorem of calculus.
First differentiate in the first variable, then in the second. The outer
integral needs only the derivatives on the two horizontal edges. -/
theorem mixed_integral (f dx dyx : ℝ → ℝ → F)
    (edge : ∀ t ∈ ({0, 1} : Set ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => f u t) (dx s t) s) ∧
        ContinuousOn (fun s => dx s t) (Icc 0 1))
    (slice : ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (dx s) (dyx s t) t) ∧
        ContinuousOn (dyx s) (Icc 0 1)) :
    f 1 1 - f 0 1 - f 1 0 + f 0 0 =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, dyx s t := by
  obtain ⟨lo, clo⟩ := edge 0 (by simp)
  obtain ⟨hi, chi⟩ := edge 1 (by simp)
  have outer : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => f u 1 - f u 0) (dx s 1 - dx s 0) s := by
    rw [uIcc_of_le zero_le_one]
    exact fun s hs => (hi s hs).sub (lo s hs)
  calc
    _ = (f 1 1 - f 1 0) - (f 0 1 - f 0 0) := by abel
    _ = ∫ s in (0 : ℝ)..1, dx s 1 - dx s 0 :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt outer
        (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (chi.sub clo))).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro s hs
      obtain ⟨hd, hc⟩ := slice s hs
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (by rw [uIcc_of_le zero_le_one]; exact hd)
        (ContinuousOn.intervalIntegrable_of_Icc zero_le_one hc)).symm

/-- Mixed finite difference on an arbitrary affine parallelogram. The
curried Fréchet derivative is evaluated first in the direction of change
of the Jacobian (b) and then on the original displacement (a). The only
regularity required is local C² at each point of the closed rectangle. -/
theorem mixed_frechet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → F) (h a b : E)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 H (h + s • a + t • b)) :
    H (h + a + b) - H (h + b) - H (h + a) + H h =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        fderiv ℝ (fderiv ℝ H) (h + s • a + t • b) b a := by
  let f := fun s t : ℝ => H (h + s • a + t • b)
  let dx := fun s t : ℝ => fderiv ℝ H (h + s • a + t • b) a
  let dyx := fun s t : ℝ => fderiv ℝ (fderiv ℝ H) (h + s • a + t • b) b a
  have edge (t : ℝ) (ht : t ∈ ({0, 1} : Set ℝ)) :
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => f u t) (dx s t) s) ∧
        ContinuousOn (fun s => dx s t) (Icc 0 1) := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl <;> simp
    have hor : SegmentC1 H (h + t • b) a := by
      intro s hs
      rw [add_right_comm]
      exact (hc s hs t ht').of_le (by norm_num)
    have swap (s : ℝ) : h + s • a + t • b = h + t • b + s • a := add_right_comm _ _ _
    simp only [f, dx, swap]
    exact ⟨fun s hs => segment_deriv H _ _ s (hor s hs).differentiableAt_one,
      (segment_fderiv_continuous H _ _ hor).clm_apply continuousOn_const⟩
  have slice (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (dx s) (dyx s t) t) ∧
        ContinuousOn (dyx s) (Icc 0 1) := by
    have vert : SegmentC1 (fderiv ℝ H) (h + s • a) b :=
      fun t ht => (hc s hs t ht).fderiv_right (by norm_num)
    constructor
    · intro t ht
      have hd := segment_deriv _ _ _ t (vert t ht).differentiableAt_one
      exact (ContinuousLinearMap.apply ℝ F a).hasFDerivAt.comp_hasDerivAt t hd
    · exact ((segment_fderiv_continuous _ _ _ vert).clm_apply
        (continuousOn_const (c := b))).clm_apply (continuousOn_const (c := a))
  simpa only [f, dyx, one_smul, zero_smul, add_zero] using
    mixed_integral f dx dyx edge slice

end CertChord
