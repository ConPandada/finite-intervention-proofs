import CertChord.Curvature
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! A solver step with state x(t) and an explicit scalar parameter t.
Each derivative is taken along exactly the same path and solver schedule. -/

namespace CertChord.Solver
open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem joint_velocity {x : ℝ → E} {t : ℝ} (h : DifferentiableAt ℝ x t) :
    deriv (fun s => (x s, s)) t = (deriv x t, (1:ℝ)) :=
  (h.hasDerivAt.prodMk (hasDerivAt_id' t)).deriv

theorem joint_acceleration {x : ℝ → E} {t : ℝ} (h : ContDiffAt ℝ 2 x t) :
    iteratedDeriv 2 (fun s => (x s, s)) t = (iteratedDeriv 2 x t,(0:ℝ)) := by
  have he : deriv (fun s => (x s,s)) =ᶠ[𝓝 t] fun s => (deriv x s,(1:ℝ)) := by
    filter_upwards [h.eventually (by norm_num)] with s hs
    exact joint_velocity (hs.differentiableAt (by norm_num))
  have hv : DifferentiableAt ℝ (deriv x) t :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.clm_apply
      (differentiableAt_const (1 : ℝ))
  rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq,iteratedDeriv_succ,iteratedDeriv_one]
  exact (hv.hasDerivAt.prodMk (hasDerivAt_const t (1:ℝ))).deriv

theorem solver_velocity (G : E × ℝ → F) (x : ℝ → E) (t : ℝ)
    (hG : ContDiffAt ℝ 2 G (x t,t)) (hx : ContDiffAt ℝ 2 x t) :
    deriv (fun s => G (x s,s)) t =
      fderiv ℝ G (x t,t) (deriv x t,0) + fderiv ℝ G (x t,t) (0,1) := by
  let y := fun s : ℝ => (x s,s)
  have hy : ContDiffAt ℝ 2 y t := hx.prodMk contDiffAt_id
  change deriv (G ∘ y) t = _
  rw [Curvature.velocity (x := y) (t := t) hG hy, joint_velocity (hx.differentiableAt (by norm_num)),
      ← map_add]
  simp [y]

theorem solver_acceleration (G : E × ℝ → F) (x : ℝ → E) (t : ℝ)
    (hG : ContDiffAt ℝ 2 G (x t,t)) (hx : ContDiffAt ℝ 2 x t) :
    let J := fderiv ℝ G (x t,t)
    let H := fderiv ℝ (fderiv ℝ G) (x t,t)
    let a : E × ℝ := (deriv x t,0)
    let b : E × ℝ := (0,1)
    iteratedDeriv 2 (fun s => G (x s,s)) t =
      J (iteratedDeriv 2 x t,0) + H a a + (2:ℝ) • H a b + H b b := by
  let y := fun s : ℝ => (x s,s)
  have hy : ContDiffAt ℝ 2 y t := hx.prodMk contDiffAt_id
  have hs := hG.isSymmSndFDerivAt (by simp)
  have vs : deriv y t = (deriv x t,(0:ℝ)) + ((0:E),(1:ℝ)) := by
    simpa using joint_velocity (hx.differentiableAt (by norm_num))
  have acc : iteratedDeriv 2 y t = (iteratedDeriv 2 x t,(0:ℝ)) := joint_acceleration hx
  dsimp only
  change iteratedDeriv 2 (G ∘ y) t = _
  rw [Curvature.second_chain (x := y) (t := t) hG hy,vs,acc,Curvature.source]
  simp only [y, map_add, ContinuousLinearMap.add_apply, two_smul]
  rw [hs.eq ((0:E),1) (deriv x t,0)]
  abel

end CertChord.Solver
