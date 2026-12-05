import Mathlib
import Theorems.BalianLowTheorem.A
import Theorems.BalianLowTheorem.Ops

open MeasureTheory Complex Set Filter Topology FourierTransform
open scoped ComplexInnerProductSpace

namespace TuriMath.BalianLowTheorem

/-- If `∫ x² |f|² < ∞` then `x ↦ x f(x)` is in `L²`. -/
theorem memLp_of_lintegral (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 * ‖f x‖ ^ 2) < ⊤) :
    MemLp (fun x : ℝ => (x : ℂ) * f x) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) * f x) volume :=
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => (x : ℂ)) volume).mul hf
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ⟨?_, ?_⟩
  · exact (hm.norm.pow 2)
  · have : ∀ x : ℝ, ‖(x : ℂ) * f x‖ ^ 2 = x ^ 2 * ‖f x‖ ^ 2 := by
      intro x; rw [norm_mul]; simp [mul_pow]
    simp only [this]
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq ?_) h
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal (by positivity)]

lemma norm_sq_L2 (u : L2) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have h : ⟪u, u⟫ = ∫ x, (inner ℂ (u x) (u x) : ℂ) := L2.inner_def u u
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ∀ x, (inner ℂ (u x) (u x) : ℂ) = (((‖u x‖ ^ 2 : ℝ)) : ℂ) := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; simp
  simp only [h2] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by push_cast; exact h)

lemma hasDerivAt_ex (x : ℝ) :
    HasDerivAt (fun t : ℝ => ex (t * x)) (2 * Real.pi * I * x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * I * x * (t : ℂ))) (2 * Real.pi * I * x) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp).const_mul (2 * Real.pi * I * x)
  have h2 := h1.cexp
  have h3 : cexp (2 * Real.pi * I * x * (((0:ℝ)) : ℂ)) = 1 := by simp
  rw [h3, one_mul] at h2
  convert h2 using 1
  funext t; unfold ex; congr 1; push_cast; ring

/-- Modulation difference quotients converge in `L²` when `x f ∈ L²` (limit is `2πi x f`). -/
theorem exists_P (f : L2) (h : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 volume) :
    ∃ P : L2, Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (Mo t f - f)) (𝓝[≠] 0) (𝓝 P) := by
  refine ⟨((2 * Real.pi * I : ℂ)) • h.toLp _, ?_⟩
  set P : L2 := ((2 * Real.pi * I : ℂ)) • h.toLp _ with hP
  set F : ℝ → ℝ → ℝ := fun t x =>
    ‖((t : ℂ)⁻¹ * (ex (t * x) - 1) - 2 * Real.pi * I * x) * f x‖ ^ 2 with hF
  have hnorm : ∀ t : ℝ, ‖(t : ℂ)⁻¹ • (Mo t f - f) - P‖ ^ 2 = ∫ x, F t x := by
    intro t
    rw [norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((t : ℂ)⁻¹ • (Mo t f - f)) P,
      Lp.coeFn_smul (t : ℂ)⁻¹ (Mo t f - f), Lp.coeFn_sub (Mo t f) f, coe_Mo t f,
      Lp.coeFn_smul (2 * Real.pi * I : ℂ) (h.toLp _), h.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    simp only [hF]
    rw [h1]
    simp only [Pi.sub_apply]
    rw [h2]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [h3]
    simp only [Pi.sub_apply]
    rw [h5]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h4, h6]
    congr 2
    ring
  have hbd : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ x : ℝ, ‖F t x‖ ≤ 16 * Real.pi ^ 2 * ‖(x : ℂ) * f x‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine Filter.Eventually.of_forall fun x => ?_
    have ht' : t ≠ 0 := ht
    have e1 : ‖ex (t * x) - 1‖ ≤ 2 * Real.pi * |t * x| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (t * x))
      unfold ex
      rw [show (2 * Real.pi * I * ((t * x : ℝ) : ℂ)) = I * ((2 * Real.pi * (t * x) : ℝ) : ℂ) by
        push_cast; ring]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at this
      exact this
    have e2 : ‖(t : ℂ)⁻¹ * (ex (t * x) - 1)‖ ≤ 2 * Real.pi * |x| := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      calc |t|⁻¹ * ‖ex (t * x) - 1‖ ≤ |t|⁻¹ * (2 * Real.pi * |t * x|) := by gcongr
        _ = 2 * Real.pi * |x| := by
          rw [abs_mul]; field_simp [abs_ne_zero.2 ht']
    have e3 : ‖(t : ℂ)⁻¹ * (ex (t * x) - 1) - 2 * Real.pi * I * x‖ ≤ 4 * Real.pi * |x| := by
      refine (norm_sub_le _ _).trans ?_
      have : ‖(2 * Real.pi * I * x : ℂ)‖ = 2 * Real.pi * |x| := by
        simp [norm_mul, abs_of_pos Real.pi_pos]
      rw [this]; linarith
    have e4 : ‖F t x‖ = F t x := by simp [hF]
    rw [e4, hF]
    simp only
    rw [norm_mul, mul_pow, norm_mul (x : ℂ) (f x), mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    have hx : 0 ≤ ‖f x‖ ^ 2 := by positivity
    have : ‖(t : ℂ)⁻¹ * (ex (t * x) - 1) - 2 * Real.pi * I * x‖ ^ 2 ≤ (4 * Real.pi * |x|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) e3 2
    calc _ ≤ (4 * Real.pi * |x|) ^ 2 * ‖f x‖ ^ 2 := by gcongr
      _ = 16 * Real.pi ^ 2 * (x ^ 2 * ‖f x‖ ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs]; ring
  have hint : Integrable (fun x : ℝ => 16 * Real.pi ^ 2 * ‖(x : ℂ) * f x‖ ^ 2) volume :=
    MeasureTheory.Integrable.const_mul ⟨h.aestronglyMeasurable.norm.pow 2, ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).2⟩ _
  have hlim : Tendsto (fun t : ℝ => ∫ x, F t x) (𝓝[≠] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := 𝓝[≠] (0:ℝ)) (F := F) (f := fun _ => (0:ℝ))
      (fun x : ℝ => 16 * Real.pi ^ 2 * ‖(x : ℂ) * f x‖ ^ 2)
      (Filter.Eventually.of_forall fun t => by
        simp only [hF]
        have : AEStronglyMeasurable (fun x : ℝ =>
            ((t : ℂ)⁻¹ * (ex (t * x) - 1) - 2 * Real.pi * I * x) * f x) volume :=
          (by have := ex_measurable; fun_prop : AEStronglyMeasurable (fun x : ℝ =>
            ((t : ℂ)⁻¹ * (ex (t * x) - 1) - 2 * Real.pi * I * x)) volume).mul
            (Lp.aestronglyMeasurable f)
        exact this.norm.pow 2)
      hbd hint
      (Filter.Eventually.of_forall fun x => by
        have hd := (hasDerivAt_ex x).tendsto_slope_zero
        have hz : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (ex (t * x) - 1) - 2 * Real.pi * I * x)
            (𝓝[≠] 0) (𝓝 0) := by
          have := hd.sub_const (2 * Real.pi * I * x)
          simp only [sub_self] at this
          refine this.congr fun t => ?_
          simp [ex_zero]
        have hc : Continuous fun z : ℂ => ‖z * f x‖ ^ 2 := by fun_prop
        have := (hc.tendsto 0).comp hz
        simp only [zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at this
        exact this)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ => ‖(t : ℂ)⁻¹ • (Mo t f - f) - P‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa [hnorm] using hlim
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero] at this
  refine this.congr fun t => ?_
  simp [Real.sqrt_sq (norm_nonneg _)]

end TuriMath.BalianLowTheorem
