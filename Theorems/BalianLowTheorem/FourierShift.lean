import Theorems.BalianLowTheorem.Dct
import Mathlib
import Theorems.BalianLowTheorem.A
import Theorems.BalianLowTheorem.Ops

open MeasureTheory Complex Set Filter Topology FourierTransform
open scoped ComplexInnerProductSpace

namespace TuriMath.BalianLowTheorem

/-- The `L²` Fourier transform turns translation into modulation. -/
theorem fourier_Tr (s : ℝ) (f : L2) : (𝓕 (Tr s f) : L2) = Mo (-s) (𝓕 f : L2) := by
  have hc1 : Continuous fun f : L2 => (𝓕 (Tr s f) : L2) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (Tr s).continuous
  have hc2 : Continuous fun f : L2 => Mo (-s) (𝓕 f : L2) :=
    (Mo (-s)).continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    (by norm_num)
  refine congrFun (hd.equalizer hc1 hc2 ?_) f
  funext φ
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  have hg : Function.HasTemperateGrowth (fun x : ℝ => x - s) := by fun_prop
  let ψ : SchwartzMap ℝ ℂ := SchwartzMap.compCLM ℂ hg
    ⟨1, |s| + 1, fun x => by
      have := abs_sub_abs_le_abs_sub x s
      have h2 := le_abs_self (|x - s|)
      simp only [Real.norm_eq_abs, pow_one]
      nlinarith [abs_nonneg (x - s), abs_nonneg s, abs_sub_abs_le_abs_sub x s,
        abs_sub_abs_le_abs_sub (x - s) (-s)]⟩ φ
  have hψ : Tr s (φ.toLp 2) = ψ.toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [coe_Tr s (φ.toLp 2), (φ.coeFn_toLp 2 volume), shift_ae s (φ.coeFn_toLp 2 volume),
      ψ.coeFn_toLp 2 volume] with x h1 h2 h3 h4
    rw [h1, h3, h4]; rfl
  rw [hψ, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume, coe_Mo (-s) ((𝓕 φ).toLp 2),
    (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3]
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← integral_add_right_eq_self _ s, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hψv : ψ (v + s) = φ v := by simp [ψ]
  simp only [hψv, ex, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Translation difference quotients converge in `L²` when `ξ ĝ(ξ) ∈ L²`. -/
theorem exists_Q (g : L2) (h : MemLp (fun ξ : ℝ => (ξ : ℂ) * (𝓕 g : L2) ξ) 2 volume) :
    ∃ Q : L2, Tendsto (fun s : ℝ => (s : ℂ)⁻¹ • (Tr s g - g)) (𝓝[≠] 0) (𝓝 Q) := by
  obtain ⟨P, hP⟩ := exists_P (𝓕 g : L2) h
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
  have h1 := (hP.comp hneg).neg
  have h2 : Tendsto (fun s : ℝ => (Lp.fourierTransformₗᵢ ℝ ℂ).symm
      (-(((-s : ℝ) : ℂ)⁻¹ • (Mo (-s) (𝓕 g : L2) - (𝓕 g : L2))))) (𝓝[≠] 0)
      (𝓝 ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (-P))) :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.tendsto _).comp h1
  refine ⟨(Lp.fourierTransformₗᵢ ℝ ℂ).symm (-P), h2.congr fun s => ?_⟩
  have : (𝓕 ((s : ℂ)⁻¹ • (Tr s g - g)) : L2) =
      -(((-s : ℝ) : ℂ)⁻¹ • (Mo (-s) (𝓕 g : L2) - (𝓕 g : L2))) := by
    have e : (𝓕 ((s : ℂ)⁻¹ • (Tr s g - g)) : L2) =
        (Lp.fourierTransformₗᵢ ℝ ℂ) ((s : ℂ)⁻¹ • (Tr s g - g)) := rfl
    rw [e, map_smul, map_sub]
    have e2 : ∀ x : L2, (Lp.fourierTransformₗᵢ ℝ ℂ) x = (𝓕 x : L2) := fun x => rfl
    rw [e2, e2, fourier_Tr]
    simp only [Complex.ofReal_neg, inv_neg, neg_smul, neg_neg]
  rw [← this]
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply _

end TuriMath.BalianLowTheorem
