# Finite intervention proofs

This project formalizes the mathematics of a finite change to a scalar or vector readout. It includes a general register program, vector differentiation and integration, a normalized layer, two explicit failures of proxy error bounds, and a complex polynomial calculation.

## Reproduction

Use the toolchain in `lean-toolchain`. The manifest pins mathlib and its transitive dependencies. Run these commands from the repository root.

```sh
lake exe cache get Mathlib.Analysis.Calculus.Taylor \
  Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.Calculus.Deriv.Inv \
  Mathlib.Analysis.Calculus.Deriv.Comp Mathlib.Analysis.Calculus.Deriv.Prod \
  Mathlib.Analysis.Calculus.FDeriv.Symmetric Mathlib.Analysis.InnerProductSpace.Calculus \
  Mathlib.Analysis.Complex.Basic Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus \
  Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
lake build
lake env lean -t0 Audit.lean
```

The first command retrieves precompiled dependencies. The last one requests trust level zero and lists the axiom dependencies of all 103 public theorems, including helper lemmas, across 12 modules. Expected dependencies are a subset of `propext`, `Classical.choice` and `Quot.sound`. The private auxiliary estimate in Normalization is checked as a dependency of the public results.

## How to read the development

### 1. Local prediction and the finite change

| Module | Main arguments |
| --- | --- |
| [Path](CertChord/Path.lean) | `lens_wins_iff` and `hvp_wins_iff` compare errors including negative curvature. `averaged_floor` gives a first-order obstruction to repairing a biased linear term. `path_bound` sums the third-order remainder on any increasing mesh. Here the scalar path is globally smooth to the specified order, with bounds needed on the step interiors. |
| [Curvature](CertChord/Curvature.lean) | `second_chain` separates incoming acceleration from a local quadratic source. `group_replacement` and `readout_replacement` replace a fixed group by anchor tangents. `tangent_conservation` sums the lost readout curvatures for any finite partition. A nonlinear readout can be a last register before the continuous linear projection. |
| [Remainder](CertChord/Remainder.lean) | `vector_remainder` and `vector_bias` are exact Banach-valued integral identities. `quadratic_iff_no_leakage` characterizes quadratic error on a right neighborhood in terms of the missing directional derivative under a segment Hessian bound. |

### 2. Graph replacements

| Module | Main arguments |
| --- | --- |
| [Graph](CertChord/Graph.lean) | `telescope` compares two programs with the same input using full prefixes and comparison suffixes. `full_coverage` gives exactness on agreeing trajectories. `graph_budget` adds local bounds. `dual_budget` cancels weighted edge terms in forward and reverse recurrences. |
| [Segment](CertChord/Segment.lean) | `segment_ftc`, `segment_average` and `graph_integral` integrate derivatives on the actual replacement segments. `injected_defects` reconstructs the opposite program by induction. `simultaneous_exact` proves two simultaneous injection formulas, with the full program traversed in the negative direction of the approximate defects. |
| [VectorTaylor](CertChord/VectorTaylor.lean) | `vector_taylor_bound` proves the sharp factor one half for normed spaces without assuming completeness. `vector_taylor_sharp` rules out smaller universal constants. `chain_derivative_bound` controls downstream products of operator norms. `tangent_valid` and `frozen_valid` discharge the local obligations in `Graph.Valid` from the given derivative bounds. |

### 3. Operations, scores and controls

| Module | Main arguments |
| --- | --- |
| [Normalization](CertChord/Normalization.lean) | The gain and preprocessing maps are continuous linear operators. `normalize_native` identifies the native denominator. The remaining lemmas prove the value bound, Fréchet derivative, contraction of the normalized rank-one correction and a second derivative norm bound. No claim of optimality is made for the second derivative coefficient three. |
| [Radius](CertChord/Radius.lean) | `den_real` identifies the real restriction of the bilinear continuation. `den_rescale` handles direction scaling. `den_roots` proves the modulus of both roots of the first normalization denominator. A zero centered direction is treated separately. |
| [Selection](CertChord/Selection.lean) | `top_mass` and `selection_regret` require fixed weights. `softmax_bound` proves the exponential probability envelope. `two_key_failure` and `flat_bridge` exhibit failures of stronger claims about the empirical proxy. |
| [Attention](CertChord/Attention.lean) | `head_shift` and `head_bound` combine key-induced probability shifts with vector value shifts supported on the chosen keys. No inner product is needed on the value space. |
| [Solver](CertChord/Solver.lean) | `solver_velocity` and `solver_acceleration` differentiate a smooth parameterized update. Symmetry of the second Fréchet derivative accounts for the factor two multiplying the mixed term. |
| [Mixed](CertChord/Mixed.lean) | `mixed_frechet` identifies a common four-corner contrast with an iterated integral in two directions. `four_corner_consistency` bounds the discrepancy between reconstructions of the same corners. |

## Scope

The formalized claims are conditional on the hypotheses in each statement. In particular, the mask is fixed when differentiating. The graph states may store a whole register file. To apply a graph identity to a model, its updates must represent the intended computation and agree at the clean input. The available calculus does not certify any specific GPU execution, network weights, generalization claim, score calibration, or numerical winding search. The polynomial roots are local candidates. A scalar output may cancel a singularity or encounter another one earlier.
