import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Vector-valued second derivatives at a fixed anchor. The local source at a
node uses the directional Hessian on the incoming velocity. Its contribution
at the output is transported by the derivative of the entire suffix. -/

namespace CertChord.Curvature

open Filter Topology

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The local second-order source, before any downstream propagation. -/
noncomputable def source (f : E → F) (a v : E) : F :=
  fderiv ℝ (fderiv ℝ f) a v v

theorem velocity {x : ℝ → E} {t : ℝ} {f : E → F}
    (hf : ContDiffAt ℝ 2 f (x t)) (hx : ContDiffAt ℝ 2 x t) :
    deriv (f ∘ x) t = fderiv ℝ f (x t) (deriv x t) :=
  ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (hx.differentiableAt (by norm_num)).hasDerivAt).deriv

/-- The vector chain rule for a curved input path. Only local smoothness is required. -/
theorem second_chain {x : ℝ → E} {t : ℝ} {f : E → F}
    (hf : ContDiffAt ℝ 2 f (x t)) (hx : ContDiffAt ℝ 2 x t) :
    iteratedDeriv 2 (f ∘ x) t =
      fderiv ℝ f (x t) (iteratedDeriv 2 x t) + source f (x t) (deriv x t) := by
  have he : deriv (f ∘ x) =ᶠ[𝓝 t] fun s => fderiv ℝ f (x s) (deriv x s) := by
    filter_upwards [hx.eventually (by norm_num),
      hx.continuousAt.eventually (hf.eventually (by norm_num))] with s hs hfs
    exact velocity hfs hs
  have hv : DifferentiableAt ℝ (deriv x) t :=
    (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.clm_apply
      (differentiableAt_const (1 : ℝ))
  have hJ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
    |>.comp_hasDerivAt t (hx.differentiableAt (by norm_num)).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      he.deriv_eq, add_comm]
  exact (hJ.clm_apply hv.hasDerivAt).deriv

/-- The affine tangent at a fixed input. -/
noncomputable def tangent (f : E → F) (a : E) : E → F :=
  fun z => f a + (fderiv ℝ f a z - fderiv ℝ f a a)

@[simp] theorem tangent_value (f : E → F) (a : E) : tangent f a a = f a := by
  simp [tangent]

theorem tangent_smooth (f : E → F) (a z : E) :
    ContDiffAt ℝ 2 (tangent f a) z := by
  exact contDiffAt_const.add ((fderiv ℝ f a).contDiff.contDiffAt.sub contDiffAt_const)

@[simp] theorem tangent_fderiv (f : E → F) (a z : E) :
    fderiv ℝ (tangent f a) z = fderiv ℝ f a := by
  unfold tangent
  rw [fderiv_const_add, fderiv_sub_const, ContinuousLinearMap.fderiv]

@[simp] theorem tangent_source (f : E → F) (a z v : E) :
    source (tangent f a) z v = 0 := by
  have h : fderiv ℝ (tangent f a) = Function.const E (fderiv ℝ f a) :=
    funext (tangent_fderiv f a)
  simp [source, h, fderiv_const]

/-- The tangent keeps incoming acceleration but contributes no local curvature. -/
theorem tangent_second {x : ℝ → E} {t : ℝ} (f : E → F)
    (hx : ContDiffAt ℝ 2 x t) :
    iteratedDeriv 2 (tangent f (x t) ∘ x) t =
      fderiv ℝ f (x t) (iteratedDeriv 2 x t) := by
  rw [second_chain (tangent_smooth f (x t) (x t)) hx, tangent_source, tangent_fderiv, add_zero]

/-- Replacing a single node preserves the value and velocity. Even for a nonlinear
suffix, the lost acceleration is exactly its Jacobian applied to the local source. -/
theorem tangent_transfer {x : ℝ → E} {t : ℝ} {f : E → F} {g : F → G}
    (hf : ContDiffAt ℝ 2 f (x t)) (hx : ContDiffAt ℝ 2 x t)
    (hg : ContDiffAt ℝ 2 g (f (x t))) :
    (g ∘ (tangent f (x t) ∘ x)) t = (g ∘ (f ∘ x)) t ∧
    deriv (g ∘ (tangent f (x t) ∘ x)) t = deriv (g ∘ (f ∘ x)) t ∧
    iteratedDeriv 2 (g ∘ (f ∘ x)) t - iteratedDeriv 2 (g ∘ (tangent f (x t) ∘ x)) t =
      fderiv ℝ g (f (x t)) (source f (x t) (deriv x t)) := by
  have hu := tangent_smooth f (x t) (x t)
  have hgu : ContDiffAt ℝ 2 g ((tangent f (x t) ∘ x) t) := by simpa using hg
  have hv : deriv (tangent f (x t) ∘ x) t = deriv (f ∘ x) t := by
    rw [velocity hu hx, velocity hf hx, tangent_fderiv]
  refine ⟨by simp, ?_, ?_⟩
  · rw [velocity hgu (hu.comp t hx), velocity hg (hf.comp t hx), hv]
    simp
  · rw [second_chain hg (hf.comp t hx), second_chain hgu (hu.comp t hx), hv,
        Function.comp_apply, Function.comp_apply, tangent_value, add_sub_add_right_eq_sub,
        ← map_sub, second_chain hf hx, tangent_second f hx, add_sub_cancel_left]

/-! A finite DAG is evaluated by topologically ordered updates of the state E.
Registers holding earlier values can be read by every subsequent update.
The local Hessian therefore acts on the full incoming state, including mixed terms. -/

/-- Composition in execution order, from the first update to the last. -/
def run : List (E → E) → E → E
  | [] => id
  | f :: fs => run fs ∘ f

/-- Smoothness is needed only at the successive anchor states. -/
def SmoothAt : List (E → E) → E → Prop
  | [], _ => True
  | f :: fs, a => ContDiffAt ℝ 2 f a ∧ SmoothAt fs (f a)

theorem smooth_run {fs : List (E → E)} {a : E} (h : SmoothAt fs a) :
    ContDiffAt ℝ 2 (run fs) a := by
  induction fs generalizing a with
  | nil => exact contDiffAt_id
  | cons f fs ih =>
    rw [SmoothAt] at h
    exact (ih h.2).comp a h.1

/-- One vector per node, in execution order, already transported to the output. -/
noncomputable def contributions : List (E → E) → E → E → List E
  | [], _, _ => []
  | f :: fs, a, v =>
    fderiv ℝ (run fs) (f a) (source f a v) ::
      contributions fs (f a) (fderiv ℝ f a v)

/-- All the curvature sources add. An initially curved input path contributes its
own acceleration transported by the derivative of the full computation. -/
theorem curvature_sum {x : ℝ → E} {t : ℝ} {fs : List (E → E)}
    (h : SmoothAt fs (x t)) (hx : ContDiffAt ℝ 2 x t) :
    iteratedDeriv 2 (run fs ∘ x) t =
      fderiv ℝ (run fs) (x t) (iteratedDeriv 2 x t) +
      (contributions fs (x t) (deriv x t)).sum := by
  induction fs generalizing x with
  | nil => simp [run, contributions]
  | cons f fs ih =>
    rw [SmoothAt] at h
    have hs := smooth_run h.2
    rw [run, Function.comp_assoc, ih (x := f ∘ x) h.2 (h.1.comp t hx),
        second_chain h.1 hx, velocity h.1 hx, Function.comp_apply,
        map_add, contributions, List.sum_cons,
        fderiv_comp (x t) (hs.differentiableAt (by norm_num))
          (h.1.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply, add_assoc]

/-- Replace an arbitrary group of updates by affine tangents at the original
anchor states. The zero-based mask is fixed before differentiation. -/
noncomputable def linearize : List (E → E) → (ℕ → Bool) → E → List (E → E)
  | [], _, _ => []
  | f :: fs, mask, a =>
    (if mask 0 then tangent f a else f) ::
      linearize fs (fun i => mask (i+1)) (f a)

/-- The signed sum over the marked positions. -/
def selected : List E → (ℕ → Bool) → E
  | [], _ => 0
  | v :: vs, mask => (if mask 0 then v else 0) + selected vs (fun i => mask (i+1))

/-- Simultaneous replacement removes the sum of exactly the marked contributions.
Each contribution uses the derivative of the original suffix, even when several
of the later nodes are themselves replaced. -/
theorem group_replacement {x : ℝ → E} {t : ℝ} {fs : List (E → E)}
    (mask : ℕ → Bool) (h : SmoothAt fs (x t)) (hx : ContDiffAt ℝ 2 x t) :
    run (linearize fs mask (x t)) (x t) = run fs (x t) ∧
    deriv (run (linearize fs mask (x t)) ∘ x) t = deriv (run fs ∘ x) t ∧
    iteratedDeriv 2 (run fs ∘ x) t - iteratedDeriv 2 (run (linearize fs mask (x t)) ∘ x) t =
      selected (contributions fs (x t) (deriv x t)) mask := by
  induction fs generalizing x mask with
  | nil => simp [linearize, contributions, selected]
  | cons f fs ih =>
    rw [SmoothAt] at h
    rw [linearize, run, run, Function.comp_assoc, Function.comp_assoc, contributions, selected]
    cases hm : mask 0 with
    | false =>
      have hi := ih (x := f ∘ x) (fun i => mask (i+1)) h.2 (h.1.comp t hx)
      simpa only [hm, Bool.false_eq_true, if_false, zero_add, Function.comp_apply,
        velocity h.1 hx] using hi
    | true =>
      have hu := tangent_smooth f (x t) (x t)
      have ht := tangent_transfer h.1 hx (smooth_run h.2)
      have hi := ih (x := tangent f (x t) ∘ x) (fun i => mask (i+1))
        (by simpa using h.2) (hu.comp t hx)
      simp only [Function.comp_apply, tangent_value, velocity hu hx, tangent_fderiv] at ht hi
      simp only [if_true, Function.comp_apply, tangent_value]
      refine ⟨hi.1, hi.2.1.trans ht.2.1, ?_⟩
      rw [← ht.2.2, ← hi.2.2, sub_add_sub_cancel]

theorem smooth_linearize {fs : List (E → E)} {a : E} (mask : ℕ → Bool)
    (h : SmoothAt fs a) : SmoothAt (linearize fs mask a) a := by
  induction fs generalizing mask a with
  | nil => trivial
  | cons f fs ih =>
    rw [SmoothAt] at h
    rw [linearize, SmoothAt]
    have hs := ih (fun i => mask (i+1)) h.2
    cases mask 0
    · exact ⟨h.1, hs⟩
    · exact ⟨tangent_smooth f a a, by simpa using hs⟩

/-- A continuous linear readout transports both derivatives without adding a source. -/
theorem linear_readout (L : E →L[ℝ] F) {x : ℝ → E} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    deriv (L ∘ x) t = L (deriv x t) ∧
    iteratedDeriv 2 (L ∘ x) t = L (iteratedDeriv 2 x t) := by
  have hL : ContDiffAt ℝ 2 L (x t) := L.contDiff.contDiffAt
  have hJ : fderiv ℝ L = Function.const E L := funext fun _ => L.fderiv
  rw [velocity hL hx, second_chain hL hx, source, hJ, fderiv_const]
  simp

/-- Group ablation at a linear readout, with the sign of the curvature change. -/
theorem readout_replacement (L : E →L[ℝ] F) {x : ℝ → E} {t : ℝ} {fs : List (E → E)}
    (mask : ℕ → Bool) (h : SmoothAt fs (x t)) (hx : ContDiffAt ℝ 2 x t) :
    deriv (L ∘ (run (linearize fs mask (x t)) ∘ x)) t = deriv (L ∘ (run fs ∘ x)) t ∧
    iteratedDeriv 2 (L ∘ (run fs ∘ x)) t -
      iteratedDeriv 2 (L ∘ (run (linearize fs mask (x t)) ∘ x)) t =
      L (selected (contributions fs (x t) (deriv x t)) mask) := by
  have hf := linear_readout L ((smooth_run h).comp t hx)
  have ha := linear_readout L ((smooth_run (smooth_linearize mask h)).comp t hx)
  have hg := group_replacement mask h hx
  rw [ha.1, hf.1, hg.2.1, ha.2, hf.2, ← map_sub, hg.2.2]
  exact ⟨rfl, rfl⟩

omit [NormedSpace ℝ E] in
/-- Any partition by node index recovers the full sum, including empty groups. -/
theorem selected_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vs : List E) (group : ℕ → ι) :
    ∑ i, selected vs (fun n => decide (group n = i)) = vs.sum := by
  induction vs generalizing group with
  | nil => simp [selected]
  | cons v vs ih =>
    simp only [selected, decide_eq_true_eq, Finset.sum_add_distrib, List.sum_cons]
    rw [ih (fun n => group (n+1))]
    simp

theorem line_velocity (a v : E) :
    deriv (fun s : ℝ => a + s • v) = fun _ => v := by
  funext s
  simpa only [one_smul] using (((hasDerivAt_id s).smul_const v).const_add a).deriv

/-- On an affine perturbation, the readout curvature equals the sum of the
signed contributions of an arbitrary finite partition of the graph. -/
theorem affine_readout_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (group : ℕ → ι)
    (L : E →L[ℝ] F) {fs : List (E → E)} (a v : E) (t : ℝ)
    (h : SmoothAt fs (a + t • v)) :
    iteratedDeriv 2 (L ∘ (run fs ∘ fun s : ℝ => a + s • v)) t =
      ∑ i, L (selected (contributions fs (a + t • v) v) (fun n => decide (group n = i))) := by
  let x : ℝ → E := fun s => a + s • v
  have hx : ContDiffAt ℝ 2 x t := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hv : deriv x = fun _ => v := line_velocity a v
  have hz : iteratedDeriv 2 x t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hv, deriv_const]
  rw [(linear_readout L ((smooth_run h).comp t hx)).2, curvature_sum h hx, hz, hv,
      map_zero, zero_add, ← map_sum, selected_partition]

/-- An observable form of the partition identity. Compute the curvature lost by
replacing each group separately at the same anchor and add those signed changes. -/
theorem tangent_conservation {ι : Type*} [Fintype ι] [DecidableEq ι] (group : ℕ → ι)
    (L : E →L[ℝ] F) {fs : List (E → E)} (a v : E) (t : ℝ)
    (h : SmoothAt fs (a + t • v)) :
    let x := fun s : ℝ => a + s • v
    let full := iteratedDeriv 2 (L ∘ (run fs ∘ x)) t
    full = ∑ i, (full - iteratedDeriv 2
      (L ∘ (run (linearize fs (fun n => decide (group n = i)) (x t)) ∘ x)) t) := by
  let x := fun s : ℝ => a + s • v
  have hx : ContDiffAt ℝ 2 x t := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  refine (affine_readout_sum group L a v t h).trans (Finset.sum_congr rfl ?_)
  intro i _
  have he := (readout_replacement L (fun n => decide (group n = i)) h hx).2
  have hv : deriv x = fun _ => v := line_velocity a v
  rw [hv] at he
  exact he.symm

end CertChord.Curvature
