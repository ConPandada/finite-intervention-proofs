import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stabilized root-mean-square normalization in real inner product spaces.
The centering and gain are explicit bounded linear maps. No choice of coordinates,
finite-dimensionality, or completeness is required. -/

noncomputable section
namespace CertChord.Normalization
open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ}

/-- The unscaled radial factor. In the normalization layer, ρ = d ε. -/
def scale (ρ : ℝ) (x : E) : ℝ := (Real.sqrt (‖x‖^2 + ρ))⁻¹

def radial (ρ : ℝ) (x : E) : E := scale ρ x • x

def outer : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := (smulRightL ℝ E E).comp (innerSL ℝ)

/-- Identity minus the outer product of a vector with itself. -/
def shrink (u : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - outer u u

theorem shrink_apply (u v : E) : shrink u v = v - ⟪u, v⟫ • u := rfl

theorem shrink_norm_le {u : E} (hu : ‖u‖ ≤ 1) : ‖shrink u‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, shrink_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v u,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h : ‖u‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg u) hu 2
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ⟪v, u⟫), sq_nonneg ⟪v, u⟫]

omit [InnerProductSpace ℝ E] in
theorem scale_pos (hp : 0 < ρ) (x : E) : 0 < scale ρ x := by
  unfold scale
  positivity

omit [InnerProductSpace ℝ E] in
theorem scale_le (hp : 0 < ρ) (x : E) : scale ρ x ≤ (Real.sqrt ρ)⁻¹ := by
  unfold scale
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem radial_norm_le (hp : 0 < ρ) (x : E) : ‖radial ρ x‖ ≤ 1 := by
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos hp x), scale,
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact (Real.le_sqrt (norm_nonneg x) (by positivity)).mpr (le_add_of_nonneg_right hp.le)

theorem scale_hasFDerivAt (hp : 0 < ρ) (x : E) :
    HasFDerivAt (scale ρ) ((-(scale ρ x)^2) • innerSL ℝ (radial ρ x)) x := by
  have hq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ρ
  have h := hq.sqrt (by dsimp; positivity)
  have hpos : 0 < Real.sqrt (‖x‖^2 + ρ) := by positivity
  have hi := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x h
  convert hi using 1
  ext v
  simp [scale, radial, two_smul]
  field_simp
  ring

/-- The Jacobian is a positive scalar times a contraction. -/
theorem radial_hasFDerivAt (hp : 0 < ρ) (x : E) :
    HasFDerivAt (radial ρ) (scale ρ x • shrink (radial ρ x)) x := by
  have h := (scale_hasFDerivAt hp x).fun_smul (hasFDerivAt_id x)
  convert h using 1
  ext v
  change scale ρ x • (v - ⟪radial ρ x, v⟫ • radial ρ x) =
    scale ρ x • v + ((-(scale ρ x)^2) * ⟪radial ρ x, v⟫) • x
  rw [smul_sub, neg_mul, neg_smul, ← sub_eq_add_neg, radial, smul_smul, smul_smul]
  congr 2
  ring

theorem radial_derivative_le (hp : 0 < ρ) (x : E) :
    ‖fderiv ℝ (radial ρ) x‖ ≤ scale ρ x := by
  rw [(radial_hasFDerivAt hp x).fderiv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (scale_pos hp x)]
  exact mul_le_of_le_one_right (scale_pos hp x).le (shrink_norm_le (radial_norm_le hp x))

theorem shrink_derivative {u : E} (hu : ‖u‖ ≤ 1) :
    DifferentiableAt ℝ shrink u ∧ ‖fderiv ℝ shrink u‖ ≤ 2 := by
  let T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := outer
  have h := (T.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) u)).const_sub
    (ContinuousLinearMap.id ℝ E)
  have hT (v w : E) : ‖T v w‖ = ‖v‖ * ‖w‖ := by
    change ‖smulRightL ℝ E E (innerSL ℝ v) w‖ = _
    rw [norm_smulRightL_apply, innerSL_apply_norm]
  refine ⟨h.differentiableAt, ?_⟩
  change ‖fderiv ℝ (fun x => ContinuousLinearMap.id ℝ E - T x (_root_.id x)) u‖ ≤ 2
  rw [h.fderiv]
  apply opNorm_le_bound _ (by norm_num)
  intro v
  change ‖-(T u v + T v u)‖ ≤ 2 * ‖v‖
  rw [norm_neg]
  refine (norm_add_le (T u v) (T v u)).trans ?_
  rw [hT, hT]
  linarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg v)]

private theorem radial_aux {u : E} {s : ℝ} (hs : 0 < s) (hu : ‖u‖ ≤ 1)
    {J P : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] E}
    (hA : ‖A‖ ≤ 2) (hJ : ‖J‖ ≤ s) (hP : ‖P‖ ≤ 1) :
    ‖s • A.comp J + ((-s^2) • innerSL ℝ u).smulRight P‖ ≤ 3 * s^2 := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul]
  have hfirst : ‖s • A (J v)‖ ≤ s * (2 * (s * ‖v‖)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left ((A.le_of_opNorm_le hA (J v)).trans
      (mul_le_mul_of_nonneg_left (J.le_of_opNorm_le hJ v) (by norm_num))) hs.le
  have hsecond : ‖((-s^2) * ⟪u, v⟫) • P‖ ≤ s^2 * ‖v‖ := by
    rw [norm_smul, norm_mul, norm_neg, norm_pow, Real.norm_eq_abs, abs_of_pos hs]
    apply (mul_le_of_le_one_right (by positivity) hP).trans
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) u v).trans
      (mul_le_of_le_one_left (norm_nonneg v) hu)) (sq_nonneg s)
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans (le_of_eq (by ring)))

/-- Differentiating the factored Jacobian gives one scalar-factor term
and two outer-product terms. Each costs at most the squared radial scale. -/
theorem radial_second (hp : 0 < ρ) (x : E) :
    DifferentiableAt ℝ (fderiv ℝ (radial ρ)) x ∧
      ‖fderiv ℝ (fderiv ℝ (radial ρ)) x‖ ≤ 3 / ρ := by
  have hU := radial_norm_le hp x
  have hS := shrink_derivative hU
  have h := (scale_hasFDerivAt hp x).fun_smul
    (hS.1.hasFDerivAt.comp x (radial_hasFDerivAt hp x))
  have hD : fderiv ℝ (radial (E := E) ρ) = fun y => scale ρ y • (shrink ∘ radial ρ) y :=
    funext fun y => (radial_hasFDerivAt hp y).fderiv
  rw [hD]
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, Function.comp_apply]
  have hpos := scale_pos hp x
  have hP := shrink_norm_le hU
  have hA : ‖scale ρ x • shrink (radial ρ x)‖ ≤ scale ρ x := by
    rw [← (radial_hasFDerivAt hp x).fderiv]
    exact radial_derivative_le hp x
  have hsq : scale ρ x ^ 2 ≤ ρ⁻¹ := by
    have hs := pow_le_pow_left₀ hpos.le (scale_le hp x) 2
    rwa [inv_pow, Real.sq_sqrt hp.le] at hs
  apply (radial_aux hpos hU hS.2 hA hP).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- Choosing the unit direction of the constant channels removes their common
offset. The identity map instead gives the uncentered normalization. -/
theorem center_unit {u : E} (hu : ‖u‖ = 1) :
    ‖shrink u‖ ≤ 1 ∧ ∀ c : ℝ, shrink u (c • u) = 0 := by
  refine ⟨shrink_norm_le hu.le, fun c => ?_⟩
  rw [shrink_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  simp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d ε : ℝ} (C : E →L[ℝ] E) (G : E →L[ℝ] F) (b : F)

/-- Stabilized normalization with a positive averaging divisor d, preprocessing
operator C, gain G and bias b. The equivalent usual form is given below. -/
def normalize (d ε : ℝ) (x : E) : F :=
  (Real.sqrt d • G : E →L[ℝ] F) (radial (d * ε) (C x)) + b

theorem normalize_native (hd : 0 < d) (he : 0 < ε) (x : E) :
    normalize C G b d ε x = G ((Real.sqrt (‖C x‖^2 / d + ε))⁻¹ • C x) + b := by
  have h : ‖C x‖^2 / d + ε = (‖C x‖^2 + d * ε) / d := by field_simp
  rw [normalize, radial, scale, smul_apply, ← map_smul, smul_smul, h,
    Real.sqrt_div (by positivity), inv_div, div_eq_mul_inv]

theorem normalize_norm_le (hd : 0 < d) (he : 0 < ε) (x : E) :
    ‖normalize C G b d ε x‖ ≤ Real.sqrt d * ‖G‖ + ‖b‖ := by
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  apply (le_opNorm _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (radial_norm_le (mul_pos hd he) _)).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg d)]

theorem normalize_hasFDerivAt (hd : 0 < d) (he : 0 < ε) (x : E) :
    HasFDerivAt (normalize C G b d ε)
      ((Real.sqrt d • G : E →L[ℝ] F).comp
        ((scale (d*ε) (C x) • shrink (radial (d*ε) (C x))).comp C)) x := by
  exact ((Real.sqrt d • G : E →L[ℝ] F).hasFDerivAt.comp x
    ((radial_hasFDerivAt (mul_pos hd he) (C x)).comp x C.hasFDerivAt)).add_const b

theorem normalize_derivative_le (hd : 0 < d) (he : 0 < ε) (x : E) :
    ‖fderiv ℝ (normalize C G b d ε) x‖ ≤ ‖G‖ * ‖C‖ / Real.sqrt ε := by
  rw [(normalize_hasFDerivAt C G b hd he x).fderiv,
    ← (radial_hasFDerivAt (mul_pos hd he) (C x)).fderiv]
  apply (opNorm_comp_le _ _).trans
  apply (mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right ((radial_derivative_le (mul_pos hd he) _).trans
      (scale_le (mul_pos hd he) _)) (norm_nonneg _))) (norm_nonneg _)).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg d), Real.sqrt_mul hd.le]
  apply le_of_eq
  have hsd := Real.sqrt_pos_of_pos hd
  have hse := Real.sqrt_pos_of_pos he
  field_simp

/-- Uniform second-derivative bound in the curried bilinear operator norm.
Each of the two input directions picks up one factor of the preprocessing norm. -/
theorem normalize_second (hd : 0 < d) (he : 0 < ε) (x : E) :
    DifferentiableAt ℝ (fderiv ℝ (normalize C G b d ε)) x ∧
    ‖fderiv ℝ (fderiv ℝ (normalize C G b d ε)) x‖ ≤
      3 * ‖G‖ * ‖C‖^2 / (Real.sqrt d * ε) := by
  let A := (Real.sqrt d • G : E →L[ℝ] F)
  let K : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] F) :=
    (compL ℝ E E F A).comp ((compL ℝ E E E).flip C)
  have hK : ‖K‖ ≤ ‖A‖ * ‖C‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro U
    change ‖A.comp (U.comp C)‖ ≤ _
    refine (opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (opNorm_comp_le U C) (norm_nonneg A)).trans ?_)
    exact le_of_eq (by ring)
  have hD : fderiv ℝ (normalize C G b d ε) =
      K ∘ fderiv ℝ (radial (d * ε)) ∘ C := by
    funext y
    rw [(normalize_hasFDerivAt C G b hd he y).fderiv, Function.comp_apply, Function.comp_apply,
      (radial_hasFDerivAt (mul_pos hd he) (C y)).fderiv]
    rfl
  obtain ⟨hs, hsbound⟩ := radial_second (mul_pos hd he) (C x)
  have h := K.hasFDerivAt.comp x (hs.hasFDerivAt.comp x C.hasFDerivAt)
  rw [hD]
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  apply (opNorm_comp_le _ _).trans
  apply (mul_le_mul hK ((opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hsbound (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans
  unfold A
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg d)]
  apply le_of_eq
  have hsd := Real.sqrt_pos_of_pos hd
  field_simp
  rw [Real.sq_sqrt hd.le]
  ring

end CertChord.Normalization
