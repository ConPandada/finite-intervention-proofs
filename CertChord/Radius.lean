import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Complex roots of the first variance denominator. The real squared norm
is continued as a quadratic polynomial; taking a Hermitian norm at complex
arguments would give a different function. The output can cancel a root. -/
namespace CertChord.Radius
open RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For LayerNorm take x and v after centering. The positive stabilizer
includes the dimension factor. -/
def den (x v : E) (ε : ℝ) (z : ℂ) : ℂ :=
  (↑(‖v‖ ^ 2) : ℂ) * z ^ 2 + 2 * ↑⟪x,v⟫ * z + ↑(‖x‖^2 + ε)

theorem den_real (x v : E) (ε t : ℝ) :
    den x v ε t = ↑(‖x + t • v‖^2 + ε) := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold den
  push_cast
  ring

theorem den_rescale (x v : E) (ε s : ℝ) (z : ℂ) :
    den x (s • v) ε z = den x v ε (s * z) := by
  unfold den
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  push_cast
  ring

theorem zero_direction (x : E) {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    den x 0 ε z ≠ 0 := by
  have h : 0 < ‖x‖^2 + ε := by positivity
  simpa [den] using (Complex.ofReal_ne_zero.mpr h.ne')

theorem discriminant (x : E) {v : E} (hv : v ≠ 0) {ε : ℝ} (he : 0 < ε) :
    0 < ‖v‖^2 * (‖x‖^2 + ε) - ⟪x,v⟫ ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2
  rw [sq_abs, mul_pow] at h
  have hp : 0 < ‖v‖^2 * ε := by positivity
  linarith

def root (A B u : ℝ) : ℂ := (-(B:ℂ) + Complex.I * u) / A

/-- Solve A z² + 2 B z + C = 0 in the nondegenerate case. -/
theorem pair {A B C : ℝ} (hA : 0 < A) (hd : 0 < A*C - B^2) (z : ℂ) :
    (A:ℂ)*z^2 + 2*B*z + C = 0 ↔
      z = root A B (Real.sqrt (A*C-B^2)) ∨
      z = root A B (-Real.sqrt (A*C-B^2)) := by
  have ha : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have sq : (Complex.I * ↑(Real.sqrt (A*C-B^2)))^2 =
      -((A:ℂ)*C - (B:ℂ)^2) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hd.le]
    push_cast
    ring
  rw [← mul_eq_zero_iff_left ha]
  have h : (A:ℂ)*(A*z^2+2*B*z+C) =
      (A*z+B)^2 - (Complex.I * ↑(Real.sqrt (A*C-B^2)))^2 := by rw [sq]; ring
  rw [h, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  unfold root
  rw [eq_div_iff ha, eq_div_iff ha, Complex.ofReal_neg, mul_neg, mul_comm z (A:ℂ)]
  constructor
  · rintro (h₁|h₂)
    · left; linear_combination h₁
    · right; linear_combination h₂
  · rintro (h₁|h₂)
    · left; linear_combination h₁
    · right; linear_combination h₂

theorem root_norm {A B C u : ℝ} (ha : 0 < A) (hu : u ^ 2 = A*C - B^2) :
    ‖root A B u‖ = Real.sqrt (C/A) := by
  have h : 0 ≤ C/A := by
    apply div_nonneg _ ha.le
    exact nonneg_of_mul_nonneg_right (by nlinarith [sq_nonneg B,sq_nonneg u] : 0 ≤ A*C) ha
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt h, root, norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  field_simp
  nlinarith

/-- Both conjugate roots have exactly the same modulus. -/
theorem den_roots (x : E) {v : E} (hv : v ≠ 0) {ε : ℝ} (he : 0 < ε) :
    (∃ z : ℂ, den x v ε z = 0) ∧
    ∀ z : ℂ, den x v ε z = 0 → ‖z‖ = Real.sqrt ((‖x‖^2+ε)/‖v‖^2) := by
  have ha : 0 < ‖v‖^2 := by positivity
  have hd := discriminant x hv he
  constructor
  · exact ⟨_, (pair ha hd _).mpr (Or.inl rfl)⟩
  · intro z hz
    rcases (pair ha hd z).mp hz with rfl|rfl
    · exact root_norm ha (Real.sq_sqrt hd.le)
    · exact root_norm ha (by rw [neg_sq, Real.sq_sqrt hd.le])

end
end CertChord.Radius
