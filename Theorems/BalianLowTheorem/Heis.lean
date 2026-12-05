import Mathlib
import Theorems.BalianLowTheorem.A
import Theorems.BalianLowTheorem.Ops

open MeasureTheory Complex Set Filter Topology FourierTransform
open scoped ComplexInnerProductSpace

namespace TuriMath.BalianLowTheorem

lemma tendsto_of_quot (u : ℝ → L2) (g P : L2)
    (hP : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (u t - g)) (𝓝[≠] 0) (𝓝 P)) :
    Tendsto u (𝓝[≠] 0) (𝓝 g) := by
  have hz : Tendsto (fun τ : ℝ => (τ : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have h0 := hz.smul hP
  rw [zero_smul] at h0
  have h1 := h0.add_const g
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ' : τ ≠ 0 := hτ
  have : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ'
  simp only [smul_smul, mul_inv_cancel₀ this, one_smul]
  abel

lemma heis_key (g : L2) (τ : ℝ) :
    ⟪Mo τ g - g, Tr τ g - g⟫ - starRingEnd ℂ ⟪Mo (-τ) g - g, Tr (-τ) g - g⟫
      = (ex (-(τ ^ 2)) - 1) * starRingEnd ℂ ⟪Mo (-τ) g, Tr (-τ) g⟫ := by
  have hF' : ⟪Tr (-τ) g, Mo (-τ) g⟫ = ex (τ ^ 2) * ⟪Mo τ g, Tr τ g⟫ := by
    rw [inner_Tr, neg_neg, Tr_Mo, inner_smul_right, ← inner_Mo]
    have : -(τ * -τ) = τ ^ 2 := by ring
    rw [this]
  have hF : starRingEnd ℂ ⟪Mo (-τ) g, Tr (-τ) g⟫ = ex (τ ^ 2) * ⟪Mo τ g, Tr τ g⟫ := by
    rw [inner_conj_symm]; exact hF'
  have h1 : ⟪g, Mo (-τ) g⟫ = ⟪Mo τ g, g⟫ := (inner_Mo τ g g).symm
  have h2 : ⟪Tr (-τ) g, g⟫ = ⟪g, Tr τ g⟫ := by rw [inner_Tr, neg_neg]
  have he : ex (-(τ ^ 2)) * ex (τ ^ 2) = 1 := by rw [← ex_add]; simp [ex_zero]
  rw [hF]
  simp only [inner_sub_left, inner_sub_right, map_sub, inner_conj_symm, h1, h2, hF']
  linear_combination (-⟪Mo τ g, Tr τ g⟫) * he

/-- Heisenberg commutator: the limits `P = lim (Mo t g - g)/t`, `Q = lim (Tr s g - g)/s` satisfy
`⟪P,Q⟫ - conj ⟪P,Q⟫ = -2πi ⟪g,g⟫`. -/
theorem heisenberg (g P Q : L2)
    (hP : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (Mo t g - g)) (𝓝[≠] 0) (𝓝 P))
    (hQ : Tendsto (fun s : ℝ => (s : ℂ)⁻¹ • (Tr s g - g)) (𝓝[≠] 0) (𝓝 Q)) :
    ⟪P, Q⟫ - starRingEnd ℂ ⟪P, Q⟫ = -(2 * Real.pi * I) * ⟪g, g⟫ := by
  have hMo := tendsto_of_quot _ g P hP
  have hTr := tendsto_of_quot _ g Q hQ
  have hneg : Tendsto (fun τ : ℝ => -τ) (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)),
      eventually_nhdsWithin_of_forall fun τ hτ => neg_ne_zero.2 hτ⟩
  have hsq : Tendsto (fun τ : ℝ => τ ^ 2) (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_pow 2).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)),
      eventually_nhdsWithin_of_forall fun τ hτ => pow_ne_zero 2 hτ⟩
  have hK : Tendsto (fun τ : ℝ => ⟪(τ : ℂ)⁻¹ • (Mo τ g - g), (τ : ℂ)⁻¹ • (Tr τ g - g)⟫)
      (𝓝[≠] 0) (𝓝 ⟪P, Q⟫) := Filter.Tendsto.inner hP hQ
  have hK' := hK.comp hneg
  have hD := hK.sub ((Complex.continuous_conj.tendsto _).comp hK')
  -- derivative piece
  have hd : HasDerivAt (fun s : ℝ => cexp (-(2 * Real.pi * I) * (s : ℂ)))
      (cexp (-(2 * Real.pi * I) * ((0:ℝ) : ℂ)) * (-(2 * Real.pi * I) * 1)) 0 := by
    have : HasDerivAt (fun z : ℂ => cexp (-(2 * Real.pi * I) * z))
        (cexp (-(2 * Real.pi * I) * ((0:ℝ) : ℂ)) * (-(2 * Real.pi * I) * 1)) ((0:ℝ) : ℂ) :=
      ((hasDerivAt_id _).const_mul _).cexp
    exact this.comp_ofReal
  have hφ := hd.tendsto_slope_zero.comp hsq
  have hF : Tendsto (fun τ : ℝ => starRingEnd ℂ ⟪Mo (-τ) g, Tr (-τ) g⟫) (𝓝[≠] 0)
      (𝓝 (starRingEnd ℂ ⟪g, g⟫)) :=
    (Complex.continuous_conj.tendsto _).comp
      (Filter.Tendsto.inner (hMo.comp hneg) (hTr.comp hneg))
  have hφ' : Tendsto (fun τ : ℝ => ((τ ^ 2 : ℝ) : ℂ)⁻¹ * (ex (-(τ ^ 2)) - 1)) (𝓝[≠] 0)
      (𝓝 (cexp (-(2 * Real.pi * I) * ((0:ℝ) : ℂ)) * (-(2 * Real.pi * I) * 1))) := by
    refine hφ.congr fun τ => ?_
    have : cexp (-(2 * Real.pi * I) * ((0 + τ ^ 2 : ℝ) : ℂ)) = ex (-(τ ^ 2)) := by
      unfold ex; congr 1; push_cast; ring
    simp only [Function.comp, Complex.real_smul, this]
    simp
  have hR := hφ'.mul hF
  have hEq : (fun τ : ℝ => ⟪(τ : ℂ)⁻¹ • (Mo τ g - g), (τ : ℂ)⁻¹ • (Tr τ g - g)⟫
      - starRingEnd ℂ ⟪((-τ : ℝ) : ℂ)⁻¹ • (Mo (-τ) g - g), ((-τ : ℝ) : ℂ)⁻¹ • (Tr (-τ) g - g)⟫)
      =ᶠ[𝓝[≠] 0] fun τ : ℝ => ((τ ^ 2 : ℝ) : ℂ)⁻¹ * (ex (-(τ ^ 2)) - 1) *
        starRingEnd ℂ ⟪Mo (-τ) g, Tr (-τ) g⟫ := by
    filter_upwards with τ
    simp only [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, map_mul]
    have := heis_key g τ
    push_cast
    simp only [inv_neg]
    linear_combination ((τ : ℂ) ^ 2)⁻¹ * this
  have := tendsto_nhds_unique_of_eventuallyEq hD hR hEq
  rw [this, inner_conj_symm]
  simp

end TuriMath.BalianLowTheorem
