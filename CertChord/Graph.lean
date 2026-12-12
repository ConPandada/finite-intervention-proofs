import CertChord.Path

/-! A feed-forward computation in topological order. A state may store *all*
registers of the graph, including skip connections. Each step updates one register
or an entire block. True-prefix / approximate-suffix hybrids make all differences
below exact even when the suffix is nonlinear. -/

namespace CertChord

structure Step (X : Type*) where
  full : X → X
  approx : X → X

variable {X : Type*}

def execute (choose : Step X → X → X) : List (Step X) → X → X
  | [], x => x
  | g :: gs, x => execute choose gs (choose g x)

/-- Sum a cost that can depend on the unprocessed suffix and the true input. -/
def total (c : Step X → List (Step X) → X → ℝ) : List (Step X) → X → ℝ
  | [], _ => 0
  | g :: gs, x => c g gs x + total c gs (g.full x)

def jump (m : X → ℝ) (g : Step X) (gs : List (Step X)) (x : X) : ℝ :=
  m (execute Step.approx gs (g.full x)) - m (execute Step.approx gs (g.approx x))

theorem telescope (m : X → ℝ) (gs : List (Step X)) (x : X) :
    m (execute Step.full gs x) - m (execute Step.approx gs x) = total (jump m) gs x := by
  induction gs generalizing x with
  | nil => simp [execute, total]
  | cons g gs ih =>
    rw [total, ← ih, jump, execute, execute]
    ring

/-- Local conditions are only required at the actual full-trajectory states. -/
def Along (P : Step X → List (Step X) → X → Prop) : List (Step X) → X → Prop
  | [], _ => True
  | g :: gs, x => P g gs x ∧ Along P gs (g.full x)

theorem full_coverage (gs : List (Step X)) (x : X)
    (h : Along (fun g _ u => g.full u = g.approx u) gs x) :
    execute Step.full gs x = execute Step.approx gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [Along] at h
    rw [execute, execute, ← h.1, ih _ h.2]

section Bounds
variable [NormedAddCommGroup X]

/-- Local magnitude and downstream sensitivity are independent obligations.
No attention score is assumed to satisfy either one. -/
def Valid (m : X → ℝ) (B D : Step X → List (Step X) → X → ℝ)
    (g : Step X) (gs : List (Step X)) (x : X) : Prop :=
  0 ≤ B g gs x ∧
  ‖g.full x - g.approx x‖ ≤ D g gs x ∧
  |jump m g gs x| ≤ B g gs x * ‖g.full x - g.approx x‖

theorem graph_budget (m : X → ℝ) (gs : List (Step X)) (x : X)
    (B D : Step X → List (Step X) → X → ℝ) (ok : Along (Valid m B D) gs x) :
    |m (execute Step.full gs x) - m (execute Step.approx gs x)| ≤
      total (fun g tail u => B g tail u * D g tail u) gs x := by
  rw [telescope]
  induction gs generalizing x with
  | nil => simp [total]
  | cons g gs ih =>
    rw [Along] at ok
    obtain ⟨⟨hpos, hD, hB⟩, rest⟩ := ok
    rw [total, total]
    exact (abs_add_le _ _).trans
      (add_le_add (hB.trans (mul_le_mul_of_nonneg_left hD hpos)) (ih _ rest))

omit [NormedAddCommGroup X] in
theorem total_scale (c : Step X → List (Step X) → X → ℝ) (r : ℝ)
    (gs : List (Step X)) (x : X) :
    total (fun g tail u => r * c g tail u) gs x = r * total c gs x := by
  induction gs generalizing x with
  | nil => simp [total]
  | cons g gs ih =>
    rw [total, total, ih, mul_add]

/-- A quadratic local discrepancy implies a quadratic graph bound. The constant
can depend on the path. Its uniformity must be checked separately for big-O. -/
theorem tangent_budget (m : X → ℝ) (gs : List (Step X)) (x : X)
    (B L α : Step X → List (Step X) → X → ℝ) (r : ℝ)
    (ok : Along (Valid m B (fun g tail u =>
      L g tail u * (α g tail u * r)^2 / 2)) gs x) :
    |m (execute Step.full gs x) - m (execute Step.approx gs x)| ≤
      (r^2 / 2) * total (fun g tail u => L g tail u * B g tail u * (α g tail u)^2) gs x := by
  apply (graph_budget m gs x B _ ok).trans
  rw [← total_scale]
  apply le_of_eq
  congr 1
  funext g tail u
  ring

end Bounds

/-- A clamped internal linear relay loses a first-order term, while the tangent
retains it. This is a scalar network, with a linear readout of a quadratic gate. -/
theorem relay (a b L t : ℝ) :
    let full := b * (a*t + L*(a*t)^2/2)
    let tangent := b * a * t
    let frozen := (0 : ℝ)
    full - tangent = b*L*a^2*t^2/2 ∧
    full - frozen = b*a*t + b*L*a^2*t^2/2 := by
  dsimp
  constructor <;> ring

/-- No fixed multiple of a quadratic proxy bounds linear leakage at all scales. -/
theorem no_quadratic_bound (c : ℝ) (hc : 0 ≤ c) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ c*t^2 < t := by
  let t := 1 / (c + 1)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := by
    unfold t
    exact (div_le_iff₀ (by positivity : 0 < c + 1)).mpr (by linarith)
  have ht2 : c*t < 1 := by
    unfold t
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < c + 1)]
    linarith
  exact ⟨t,ht,ht1,by nlinarith [mul_lt_mul_of_pos_right ht2 ht]⟩

end CertChord

namespace CertChord

/-- A forward discrepancy recurrence and a reverse sensitivity recurrence
give a single weighted bound. This algebraic result allows any finite index set.
Acyclicity is sufficient for construction of the two recurrences, but is not
needed for the cancellation proof once the hypotheses hold. -/
theorem dual_budget {ι : Type*} (s : Finset ι)
    (err defect readout back : ι → ℝ) (edge : ι → ι → ℝ)
    (positive : ∀ i ∈ s, 0 ≤ back i)
    (forward : ∀ i ∈ s, err i ≤ defect i + ∑ j ∈ s, edge i j * err j)
    (reverse : ∀ j ∈ s, back j = readout j + ∑ i ∈ s, back i * edge i j) :
    ∑ j ∈ s, readout j * err j ≤ ∑ i ∈ s, back i * defect i := by
  have upper : ∑ i ∈ s, back i * err i ≤
      (∑ i ∈ s, back i * defect i) + ∑ i ∈ s, ∑ j ∈ s, back i * edge i j * err j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (forward i hi) (positive i hi)
    simpa only [mul_add, Finset.mul_sum, mul_assoc] using h
  have decomp : ∑ j ∈ s, back j * err j =
      (∑ j ∈ s, readout j * err j) + ∑ i ∈ s, ∑ j ∈ s, back i * edge i j * err j := by
    rw [Finset.sum_comm (s := s) (t := s), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul, ← add_mul, ← reverse j hj]
  exact le_of_add_le_add_right (decomp ▸ upper)

end CertChord
