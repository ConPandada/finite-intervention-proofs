import CertChord.Graph

/-! Vector-valued local errors for the graph bound. The path parameter is real.
Only Fréchet derivatives at points on the indicated closed segments are required.
The argument uses a scalar comparison function, so completeness is unnecessary. -/

namespace CertChord
open Set

section Local

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A derivative bound on the segment from a to a + d. Differentiability is
explicit since the totalized Fréchet derivative alone would not imply it. -/
def SegmentBound (f : E → F) (a d : E) (C : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (a + t • d) ∧
    ‖fderiv ℝ f (a + t • d)‖ ≤ C

theorem SegmentBound.nonneg {f : E → F} {a d : E} {C : ℝ}
    (h : SegmentBound f a d C) : 0 ≤ C :=
  (norm_nonneg _).trans (h 0 (left_mem_Icc.mpr zero_le_one)).2

/-- Chain rule for the actual line, including its direction factor. -/
theorem frechet_line {f : E → F} {a d : E} {t : ℝ}
    (h : DifferentiableAt ℝ f (a + t • d)) :
    HasDerivAt (fun s : ℝ => f (a + s • d)) (fderiv ℝ f (a + t • d) d) t := by
  have p : HasDerivAt (fun s : ℝ => a + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add a
  exact h.hasFDerivAt.comp_hasDerivAt t p

theorem SegmentBound.growth {f : E → F} {a d : E} {C t : ℝ}
    (h : SegmentBound f a d C) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f (a + t • d) - f a‖ ≤ C * ‖d‖ * t := by
  have line := fun s hs => frechet_line (h s hs).1
  have est := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (line s hs).hasDerivWithinAt)
    (fun s hs => ContinuousLinearMap.le_of_opNorm_le _
      (h s (Ico_subset_Icc_self hs)).2 d) t ht
  simpa using est

/-- Replacing an output by its clean value costs at most first order. -/
theorem vector_frozen_bound {f : E → F} {a d : E} {C : ℝ}
    (h : SegmentBound f a d C) : ‖f (a + d) - f a‖ ≤ C * ‖d‖ := by
  simpa using h.growth (right_mem_Icc.mpr zero_le_one)

/-- Sharp first-order Taylor remainder. The second derivative is a curried
bilinear map, bounded in the induced operator norm on the whole segment. -/
theorem vector_taylor_bound {f : E → F} {a d : E} {L : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (a + t • d))
    (hL : SegmentBound (fderiv ℝ f) a d L) :
    ‖f (a + d) - f a - fderiv ℝ f a d‖ ≤ L * ‖d‖^2 / 2 := by
  let R (t : ℝ) := f (a + t • d) - f a - t • fderiv ℝ f a d
  let R' (t : ℝ) := (fderiv ℝ f (a + t • d) - fderiv ℝ f a) d
  have hR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt R (R' t) t := by
    simpa only [R, R', ContinuousLinearMap.sub_apply, one_smul, Pi.sub_def, id_eq]
      using ((frechet_line (hf t ht)).sub_const (f a)).sub
        ((hasDerivAt_id t).smul_const (fderiv ℝ f a d))
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖R' t‖ ≤ L * ‖d‖^2 * t := by
    refine (ContinuousLinearMap.le_of_opNorm_le _
      (hL.growth (Ico_subset_Icc_self ht)) d).trans ?_
    exact le_of_eq (by ring)
  have hB (t : ℝ) :
      HasDerivAt (fun s : ℝ => L * ‖d‖^2 * s^2 / 2) (L * ‖d‖^2 * t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (L * ‖d‖^2)).div_const 2 using 1
    simp
    ring
  have est := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hR t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hR t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [R]) hB hbound (right_mem_Icc.mpr zero_le_one)
  simpa [R] using est

end Local

/-- The factor 1/2 cannot be reduced, even on the real unit interval.
The witness is the square function with second derivative of norm two. -/
theorem vector_taylor_sharp {c : ℝ} (hc : c < 1 / 2) :
    ∃ f : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (0 + t • (1 : ℝ))) ∧
      SegmentBound (fderiv ℝ f) 0 1 2 ∧
      c * 2 * ‖(1 : ℝ)‖^2 < ‖f (0 + 1) - f 0 - fderiv ℝ f 0 1‖ := by
  let f : ℝ → ℝ := fun x => x^2
  have df (x : ℝ) : HasDerivAt f (2 * x) x := by
    simpa [f, Pi.pow_def] using (hasDerivAt_id x).pow 2
  have D : fderiv ℝ f = fun x => (2*x) • (1 : ℝ →L[ℝ] ℝ) := by
    funext x
    apply HasFDerivAt.fderiv
    rw [hasFDerivAt_iff_hasDerivAt]
    simpa using df x
  have dD (x : ℝ) : HasDerivAt (fderiv ℝ f) ((2:ℝ) • (1 : ℝ →L[ℝ] ℝ)) x := by
    rw [D]
    simpa using ((hasDerivAt_id x).const_mul (2:ℝ)).smul_const (1 : ℝ →L[ℝ] ℝ)
  refine ⟨f, fun _ _ => (df _).differentiableAt, ?_, ?_⟩
  · intro t _
    refine ⟨(dD _).differentiableAt, ?_⟩
    rw [← norm_deriv_eq_norm_fderiv, (dD _).deriv, norm_smul]
    norm_num
  · rw [D]
    norm_num [f]
    linarith

section Graph

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {g : Step X} {gs : List (Step X)} {x : X} {m : X → ℝ}
  {B D : Step X → List (Step X) → X → ℝ}

/-- Sensitivity of the approximate suffix, tested between the two hybrid
states produced by this step at its true input. -/
def SuffixBound (m : X → ℝ) (g : Step X) (gs : List (Step X)) (x : X) (b : ℝ) : Prop :=
  SegmentBound (fun y => m (execute Step.approx gs y)) (g.approx x) (g.full x - g.approx x) b

/-- Differentiability for the chain rule must hold along the approximate
trajectory issuing from each interpolated state, including at the readout. -/
def ChainAt (m : X → ℝ) : List (Step X) → X → Prop
  | [], y => DifferentiableAt ℝ m y
  | g :: gs, y => DifferentiableAt ℝ g.approx y ∧ ChainAt m gs (g.approx y)

noncomputable def chainProduct (m : X → ℝ) : List (Step X) → X → ℝ
  | [], y => ‖fderiv ℝ m y‖
  | g :: gs, y => chainProduct m gs (g.approx y) * ‖fderiv ℝ g.approx y‖

theorem chain_derivative_bound (m : X → ℝ) (gs : List (Step X)) (y : X)
    (h : ChainAt m gs y) :
    DifferentiableAt ℝ (fun z => m (execute Step.approx gs z)) y ∧
      ‖fderiv ℝ (fun z => m (execute Step.approx gs z)) y‖ ≤ chainProduct m gs y := by
  induction gs generalizing y with
  | nil => exact ⟨h, le_rfl⟩
  | cons g gs ih =>
    rw [ChainAt] at h
    obtain ⟨ht, htBound⟩ := ih (g.approx y) h.2
    have hc := ht.hasFDerivAt.comp y h.1.hasFDerivAt
    refine ⟨hc.differentiableAt, ?_⟩
    change ‖fderiv ℝ ((fun z => m (execute Step.approx gs z)) ∘ g.approx) y‖ ≤ _
    rw [hc.fderiv, chainProduct]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right htBound (norm_nonneg _))

/-- A sufficient per-step condition for suffix sensitivity. Bounding the
product at the anchor alone would not check the whole segment. -/
theorem suffix_bound_of_chain {b : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, let y := g.approx x + t • (g.full x - g.approx x)
      ChainAt m gs y ∧ chainProduct m gs y ≤ b) : SuffixBound m g gs x b := by
  intro t ht
  obtain ⟨hd, hn⟩ := chain_derivative_bound m gs _ (h t ht).1
  exact ⟨hd, hn.trans (h t ht).2⟩

theorem valid_of_suffix_bound
    (hb : SuffixBound m g gs x (B g gs x))
    (hd : ‖g.full x - g.approx x‖ ≤ D g gs x) : Valid m B D g gs x := by
  unfold SuffixBound at hb
  refine ⟨hb.nonneg, hd, ?_⟩
  have h := vector_frozen_bound hb
  rw [add_comm (g.approx x), sub_add_cancel, Real.norm_eq_abs] at h
  exact h

/-- The local map can use a different input space from the register state.
Its output difference specifies the step difference, so common registers cancel. -/
theorem tangent_valid {f : E → X} {a d : E} {L R : ℝ}
    (hg : g.full x - g.approx x = f (a + d) - (f a + fderiv ℝ f a d))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (a + t • d))
    (hL : SegmentBound (fderiv ℝ f) a d L) (hr : ‖d‖ ≤ R)
    (hb : SuffixBound m g gs x (B g gs x))
    (hD : L * R^2 / 2 ≤ D g gs x) : Valid m B D g gs x := by
  apply valid_of_suffix_bound hb
  rw [hg, sub_add_eq_sub_sub]
  refine (vector_taylor_bound hf hL).trans (le_trans ?_ hD)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg d) hr 2) hL.nonneg)
    (by norm_num)

theorem frozen_valid {f : E → X} {a d : E} {C R : ℝ}
    (hg : g.full x - g.approx x = f (a + d) - f a)
    (hf : SegmentBound f a d C) (hr : ‖d‖ ≤ R)
    (hb : SuffixBound m g gs x (B g gs x))
    (hD : C * R ≤ D g gs x) : Valid m B D g gs x := by
  apply valid_of_suffix_bound hb
  rw [hg]
  exact (vector_frozen_bound hf).trans ((mul_le_mul_of_nonneg_left hr hf.nonneg).trans hD)

end Graph
end CertChord
