# Finite intervention proofs

This Lean 4 project checks the mathematical core of the comparisons in the accompanying paper. It contains no model weights, prompts, intervention records, or manuscript files.

## Reproduce

Use the Lean toolchain pinned by this project. Mathlib is pinned in the Lake manifest. From the repository root run

```sh
lake exe cache get Mathlib.Analysis.Calculus.Taylor Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Analysis.SpecialFunctions.ExpDeriv
lake build
lake env lean -t0 Audit.lean
```

The first command retrieves prebuilt mathlib dependencies. No GPU or Python runtime is needed. The last command requests kernel checking at trust level zero and lists the axioms of every named result in this project. The expected dependencies are a subset of `propext`, `Classical.choice` and `Quot.sound`.

## What is checked

| Paper argument | Lean file | Results and hypotheses |
| --- | --- | --- |
| Local and finite accuracy | [Path](CertChord/Path.lean) | `lens_gap`, `lens_wins_iff` and `hvp_wins_iff` compare absolute errors, including negative quadratic coefficients. The ratio criterion requires a nonzero coefficient. |
| Taylor residual and bias | [Path](CertChord/Path.lean) | `line_bound`, `scalar_defect`, `bias_floor` and `averaged_floor` prove the quadratic residual and the bias floor. `step_bound` and `path_bound` give the third-order local and nonuniform summed bounds. For convenience the formal scalar functions are globally smooth to the stated order. Derivative bounds are needed only on the step interiors. |
| A finite acyclic computation | [Graph](CertChord/Graph.lean) | `telescope` replaces one register update at a time. The state type can store the entire register file. `full_coverage` checks exactness when all writes agree along the full execution. |
| A graph error budget | [Graph](CertChord/Graph.lean) | `graph_budget` proves the bound from the local discrepancy and suffix sensitivity conditions in `Valid`. `total_scale` and `tangent_budget` factor out the common squared radius. `dual_budget` proves the forward and reverse envelope identity for any finite index set. Establishing those conditions for a given vector-valued primitive remains an obligation of the application. |
| Frozen rows and instabilities | [Path](CertChord/Path.lean) and [Graph](CertChord/Graph.lean) | `frozen_corrected` bounds the residual of a fixed differentiable error path after its linear correction. `relay` and `no_quadratic_bound` demonstrate linear leakage. `gate_lower` proves the lower bound given the scaled recurrence. |
| Bridge choice | [Selection](CertChord/Selection.lean) | `top_mass` proves optimal retained mass at a threshold, with arbitrary ties. `selection_regret` bounds the loss for a uniformly accurate proxy. The premises require a fixed target vector and a uniform approximation bound. |
| Attention and failure cases | [Selection](CertChord/Selection.lean) | `probability_shift` and `softmax_bound` bound logit reweighting on a specified subset of keys. `two_key_failure` and `flat_bridge` disprove two proposed universal score bounds. |

## Scope

The graph program is deterministic and topologically ordered. Each comparison substitutes an update on a common state type. Readout differences become differences of effects when both programs agree at the clean input. For a mask selected from the query, the derivative claims apply after fixing that mask. The project proves no correctness claim for a particular checkpoint, GPU implementation, learned data distribution or empirical ranking. The paper gives the vector calculus, operation-specific derivations, complex-radius examples and the connection to model interventions separately.
