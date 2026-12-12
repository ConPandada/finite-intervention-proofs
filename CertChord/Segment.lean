import CertChord.Graph
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
A finite intervention can be integrated either one write at a time or by
injecting a fixed vector of defects simultaneously into all writes. The paths
need not coincide. All changes are signed endpoint differences.
-/

namespace CertChord
open Set MeasureTheory

section Segment

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of a readout along the actual displacement, at a single parameter. -/
theorem segment_deriv (H : E → F) (z d : E) (t : ℝ)
    (h : DifferentiableAt ℝ H (z + t • d)) :
    HasDerivAt (fun s : ℝ => H (z + s • d)) (fderiv ℝ H (z + t • d) d) t := by
  have path : HasDerivAt (fun s : ℝ => z + s • d) d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add z
  exact h.hasFDerivAt.comp_hasDerivAt t path

/-- Local regularity in the ambient space, only at points of the segment. -/
def SegmentC1 (H : E → F) (z d : E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 H (z + t • d)

/-- Local C¹ regularity supplies continuity in operator norm along the segment. -/
theorem segment_fderiv_continuous (H : E → F) (z d : E) (h : SegmentC1 H z d) :
    ContinuousOn (fun t : ℝ => fderiv ℝ H (z + t • d)) (Icc 0 1) := by
  intro t ht
  have hp : ContinuousAt (fun s : ℝ => z + s • d) t :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hc := ((h t ht).fderiv_right (m := 0) (by simp)).continuousAt
  exact (hc.comp (f := fun s : ℝ => z + s • d) hp).continuousWithinAt

variable [CompleteSpace F]

/-- The segment formula with pointwise Fréchet differentiability and a separate
integrability assumption. No continuity of the derivative is needed here. -/
theorem segment_ftc_of_integrable (H : E → F) (z d : E)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ H (z + t • d))
    (hi : IntervalIntegrable (fun t : ℝ => fderiv ℝ H (z + t • d) d) volume 0 1) :
    H (z + d) - H z = ∫ t in (0 : ℝ)..1, fderiv ℝ H (z + t • d) d := by
  have hp : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => H (z + s • d)) (fderiv ℝ H (z + t • d) d) t := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => segment_deriv H z d t (hd t ht)
  simpa only [one_smul, zero_smul, add_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hp hi).symm

/-- The vector-valued segment formula under local C¹ regularity. -/
theorem segment_ftc (H : E → F) (z d : E) (h : SegmentC1 H z d) :
    H (z + d) - H z = ∫ t in (0 : ℝ)..1, fderiv ℝ H (z + t • d) d := by
  apply segment_ftc_of_integrable H z d (fun t ht => (h t ht).differentiableAt_one)
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (segment_fderiv_continuous H z d h).clm_apply continuousOn_const

/-- An averaged Fréchet derivative is a single continuous linear operator.
Evaluation on a fixed displacement commutes with its Bochner integral. -/
theorem segment_average (H : E → F) (z d : E) (h : SegmentC1 H z d) :
    H (z + d) - H z = (∫ t in (0 : ℝ)..1, fderiv ℝ H (z + t • d)) d := by
  rw [segment_ftc H z d h]
  exact (ContinuousLinearMap.apply ℝ F d).intervalIntegral_comp_comm
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (segment_fderiv_continuous H z d h))

/-- Affine readouts use the same derivative at every scale and base point. -/
theorem affine_segment (L : E →L[ℝ] F) (b : F) (z d : E) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ (fun u => L u + b) (z + t • d) d) = L d := by
  have h : ∀ u, fderiv ℝ (fun v => L v + b) u = L :=
    fun _ => (L.hasFDerivAt.add_const b).fderiv
  simp [h]

end Segment

section Hybrids
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Integrate a single write with the true prefix fixed and the remaining steps
approximate. A write with zero discrepancy needs no regularity hypothesis. -/
theorem jump_integral (m : X → ℝ) (g : Step X) (tail : List (Step X)) (x : X)
    (h : g.full x ≠ g.approx x →
      SegmentC1 (m ∘ execute Step.approx tail) (g.approx x) (g.full x - g.approx x)) :
    jump m g tail x = ∫ t in (0 : ℝ)..1, fderiv ℝ (m ∘ execute Step.approx tail)
      (g.approx x + t • (g.full x - g.approx x)) (g.full x - g.approx x) := by
  by_cases he : g.full x = g.approx x
  · simp [jump, he]
  simpa only [jump, add_sub_cancel, Function.comp_apply] using
    segment_ftc _ _ _ (h he)

/-- A finite sum of exact line integrals. The derivative at a step belongs to its
own approximate suffix, evaluated on that step's hybrid segment. -/
theorem graph_integral (m : X → ℝ) (gs : List (Step X)) (x : X)
    (h : Along (fun g tail u => g.full u ≠ g.approx u →
      SegmentC1 (m ∘ execute Step.approx tail) (g.approx u) (g.full u - g.approx u)) gs x) :
    m (execute Step.full gs x) - m (execute Step.approx gs x) =
      total (fun g tail u => ∫ t in (0 : ℝ)..1, fderiv ℝ (m ∘ execute Step.approx tail)
        (g.approx u + t • (g.full u - g.approx u)) (g.full u - g.approx u)) gs x := by
  rw [telescope]
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [Along] at h
    rw [total, total, jump_integral m g gs x h.1, ih _ h.2]

end Hybrids

section Injections
variable {X : Type*} [NormedAddCommGroup X]

/-- Differences of writes evaluated on the source execution. Each occurrence of
a step gets its own coordinate, even if two steps use identical update maps. -/
def defects (src dst : Step X → X → X) :
    (gs : List (Step X)) → X → Fin gs.length → X
  | [], _ => Fin.elim0
  | g :: gs, x => Fin.cons (src g x - dst g x) (defects src dst gs (src g x))

/-- Inject one additive correction immediately after each state update. -/
def injected (choose : Step X → X → X) :
    (gs : List (Step X)) → X → (Fin gs.length → X) → X
  | [], x, _ => x
  | g :: gs, x, y => injected choose gs (choose g x + y (0 : Fin (gs.length+1))) (Fin.tail y)

theorem injected_zero (choose : Step X → X → X) (gs : List (Step X)) (x : X) :
    injected choose gs x 0 = execute choose gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [injected, execute]
    simp only [Pi.zero_apply, add_zero]
    exact ih _

/-- All frozen source defects injected into the destination reproduce the
source endpoint exactly, without differentiability or linearity assumptions. -/
theorem injected_defects (src dst : Step X → X → X) (gs : List (Step X)) (x : X) :
    injected dst gs x (defects src dst gs x) = execute src gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [injected, defects, execute]
    simp only [Fin.cons_zero, Fin.tail_cons, add_sub_cancel]
    exact ih _

/-- Both vectors below use the convention full minus approximate. The full
trajectory evaluates every discrepancy at its own true input. -/
def fullDefects (gs : List (Step X)) (x : X) : Fin gs.length → X :=
  defects Step.full Step.approx gs x

/-- Full minus approximate writes, now evaluated on the approximate trajectory. -/
def approxDefects (gs : List (Step X)) (x : X) : Fin gs.length → X :=
  -defects Step.approx Step.full gs x

variable [NormedSpace ℝ X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The averaged derivative on the simultaneous injection path starting at zero. -/
noncomputable def meanDerivative (H : X → F) (d : X) : X →L[ℝ] F :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ H (t • d)

/-- An execution difference as the averaged derivative of the destination
readout applied to the frozen source defects. -/
theorem injected_change (m : X → F) (src dst : Step X → X → X)
    (gs : List (Step X)) (x : X)
    (h : SegmentC1 (m ∘ injected dst gs x) 0 (defects src dst gs x)) :
    m (execute src gs x) - m (execute dst gs x) =
      meanDerivative (m ∘ injected dst gs x) (defects src dst gs x) (defects src dst gs x) := by
  simpa only [meanDerivative, zero_add, Function.comp_apply, injected_zero, injected_defects]
    using segment_average _ _ _ h

/-- Two exact finite sums, one term per graph update. The full graph is traversed
in the *negative* approximate-defect direction. Reversing its endpoint difference
cancels the minus sign on the vector being evaluated, but leaves it on the path.
The second sum uses the approximate graph and the positive full defects. -/
theorem simultaneous_exact (m : X → F) (gs : List (Step X)) (x : X)
    (hf : SegmentC1 (m ∘ injected Step.full gs x) 0 (-approxDefects gs x))
    (ha : SegmentC1 (m ∘ injected Step.approx gs x) 0 (fullDefects gs x)) :
    (m (execute Step.full gs x) - m (execute Step.approx gs x) =
      ∑ i, meanDerivative (m ∘ injected Step.full gs x) (-approxDefects gs x)
        (Pi.single i (approxDefects gs x i))) ∧
    (m (execute Step.full gs x) - m (execute Step.approx gs x) =
      ∑ i, meanDerivative (m ∘ injected Step.approx gs x) (fullDefects gs x)
        (Pi.single i (fullDefects gs x i))) := by
  have split (L : (Fin gs.length → X) →L[ℝ] F) (d : Fin gs.length → X) :
      (∑ i, L (Pi.single i (d i))) = L d := by
    rw [← map_sum, Finset.univ_sum_single]
  rw [split, split]
  constructor
  · have rev := injected_change m Step.approx Step.full gs x
      (by simpa only [approxDefects, neg_neg] using hf)
    rw [approxDefects, neg_neg, map_neg, ← rev, neg_sub]
  · exact injected_change m Step.full Step.approx gs x ha

end Injections

end CertChord
