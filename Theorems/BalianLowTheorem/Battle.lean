import Mathlib
import Theorems.BalianLowTheorem.A
import Theorems.BalianLowTheorem.Ops

open MeasureTheory Complex Set Filter Topology FourierTransform
open scoped ComplexInnerProductSpace

namespace TuriMath.BalianLowTheorem

noncomputable def W (a b : ℝ) (m n : ℤ) (f : L2) : L2 := Mo (m * b) (Tr (n * a) f)

lemma W_adj (a b : ℝ) (hab : a * b = 1) (m n : ℤ) (f h : L2) :
    ⟪W a b m n f, h⟫ = ⟪f, W a b (-m) (-n) h⟫ := by
  unfold W
  rw [inner_Mo, inner_Tr, Tr_Mo, inner_smul_right]
  have : ex (-((-((n:ℝ) * a)) * (-((m:ℝ) * b)))) = 1 := by
    have h1 : -((-((n:ℝ) * a)) * (-((m:ℝ) * b))) = ((-(n * m : ℤ) : ℤ) : ℝ) := by
      push_cast; linear_combination (-((n:ℝ) * m)) * hab
    rw [h1, ex_int]
  rw [this, one_mul]
  simp only [Int.cast_neg, neg_mul]

lemma W_adj' (a b : ℝ) (hab : a * b = 1) (m n : ℤ) (f h : L2) :
    ⟪f, W a b m n h⟫ = ⟪W a b (-m) (-n) f, h⟫ := by
  have := W_adj a b hab (-m) (-n) f h
  rw [neg_neg, neg_neg] at this
  exact this.symm

lemma Mo_comm (s t : ℝ) (f : L2) : Mo s (Mo t f) = Mo t (Mo s f) := by
  rw [← Mo_add, ← Mo_add, add_comm]

lemma Tr_comm (s t : ℝ) (f : L2) : Tr s (Tr t f) = Tr t (Tr s f) := by
  rw [← Tr_add, ← Tr_add, add_comm]

lemma W_Mo (a b : ℝ) (m n : ℤ) (τ : ℝ) (f : L2) :
    W a b m n (Mo τ f) = ex (-(n * a * τ)) • Mo τ (W a b m n f) := by
  unfold W
  rw [Tr_Mo, map_smul, Mo_comm]

lemma Mo_Tr (t τ : ℝ) (f : L2) : Mo t (Tr τ f) = ex (τ * t) • Tr τ (Mo t f) := by
  rw [Tr_Mo, smul_smul, ← ex_add]
  simp [ex_zero]

lemma W_Tr (a b : ℝ) (m n : ℤ) (τ : ℝ) (f : L2) :
    W a b m n (Tr τ f) = ex (τ * (m * b)) • Tr τ (W a b m n f) := by
  unfold W
  rw [Tr_comm, Mo_Tr]

lemma B_eq (a b : ℝ) (g : L2) (B : HilbertBasis (ℤ × ℤ) ℂ L2)
    (hB : ∀ m n : ℤ, (B (m, n) : ℝ → ℂ) =ᵐ[volume] A.gaborFun g a b m n) (m n : ℤ) :
    B (m, n) = W a b m n g := by
  refine Lp.ext ?_
  unfold W
  filter_upwards [hB m n, coe_Mo (m * b) (Tr (n * a) g), coe_Tr (n * a) g] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

lemma key_Mo (a b : ℝ) (hab : a * b = 1) (g : L2) (m n : ℤ) (τ : ℝ) :
    ⟪Mo τ g, W a b m n g⟫ = ex (-(n * a * τ)) * ⟪W a b (-m) (-n) g, Mo (-τ) g⟫ := by
  rw [W_adj' a b hab, W_Mo, inner_smul_left, conj_ex, inner_Mo]
  push_cast
  ring_nf

lemma key_Tr (a b : ℝ) (hab : a * b = 1) (g : L2) (m n : ℤ) (τ : ℝ) :
    ⟪Tr τ g, W a b m n g⟫ = ex (τ * (m * b)) * ⟪W a b (-m) (-n) g, Tr (-τ) g⟫ := by
  rw [W_adj' a b hab, W_Tr, inner_smul_left, conj_ex, inner_Tr]
  push_cast
  ring_nf

lemma sym_limit (g P : L2) (φ : ℝ → L2)
    (hφ : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (φ t - g)) (𝓝[≠] 0) (𝓝 P)) (e e' : L2)
    (c : ℝ → ℂ) (hc : Tendsto c (𝓝 0) (𝓝 1))
    (h : ∀ τ, ⟪φ τ, e⟫ = c τ * ⟪e', φ (-τ)⟫) (hg : ⟪g, e⟫ = ⟪e', g⟫)
    (hc0 : ∀ τ, c τ * ⟪e', g⟫ = ⟪e', g⟫) : ⟪P, e⟫ = -⟪e', P⟫ := by
  have hu : Tendsto (fun t : ℝ => ⟪(t : ℂ)⁻¹ • (φ t - g), e⟫) (𝓝[≠] 0) (𝓝 ⟪P, e⟫) :=
    hφ.inner tendsto_const_nhds
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have hv : Tendsto (fun t : ℝ => ⟪e', ((-t : ℝ) : ℂ)⁻¹ • (φ (-t) - g)⟫) (𝓝[≠] 0)
      (𝓝 ⟪e', P⟫) :=
    (tendsto_const_nhds.inner (hφ.comp hneg))
  have hc' : Tendsto c (𝓝[≠] 0) (𝓝 1) := hc.mono_left nhdsWithin_le_nhds
  have hw := (hc'.neg).mul hv
  have hw' : Tendsto (fun t : ℝ => ⟪(t : ℂ)⁻¹ • (φ t - g), e⟫) (𝓝[≠] 0)
      (𝓝 (-1 * ⟪e', P⟫)) := by
    refine hw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have e1 : ⟪φ t - g, e⟫ = c t * ⟪e', φ (-t) - g⟫ := by
      rw [inner_sub_left, inner_sub_right, h t, hg]
      linear_combination (hc0 t)
    rw [inner_smul_left, inner_smul_right, e1]
    simp only [map_inv₀, Complex.conj_ofReal]
    push_cast
    field_simp
  have := tendsto_nhds_unique hu hw'
  rw [this]; ring

/-- Battle's symmetry argument: if the Gabor system is an orthonormal basis (`ab = 1`) and the
limits `P`, `Q` exist, then `⟪P,Q⟫` is real. -/
theorem battle_real (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) (g : L2)
    (B : HilbertBasis (ℤ × ℤ) ℂ L2)
    (hB : ∀ m n : ℤ, (B (m, n) : ℝ → ℂ) =ᵐ[volume] A.gaborFun g a b m n) (P Q : L2)
    (hP : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (Mo t g - g)) (𝓝[≠] 0) (𝓝 P))
    (hQ : Tendsto (fun s : ℝ => (s : ℂ)⁻¹ • (Tr s g - g)) (𝓝[≠] 0) (𝓝 Q)) :
    starRingEnd ℂ ⟪P, Q⟫ = ⟪P, Q⟫ := by
  have hBW : ∀ m n : ℤ, B (m, n) = W a b m n g := B_eq a b g B hB
  have hB0 : B (0, 0) = g := by
    rw [hBW]; simp [W, Mo_zero, Tr_zero]
  have horth : ∀ k l : ℤ × ℤ, ⟪B k, B l⟫ = if k = l then 1 else 0 :=
    fun k l => orthonormal_iff_ite.mp B.orthonormal k l
  -- the delta facts
  have hdel : ∀ m n : ℤ, ⟪g, B (m, n)⟫ = ⟪B (-m, -n), g⟫ := by
    intro m n
    conv_lhs => rw [← hB0]
    conv_rhs => rw [← hB0]
    rw [horth, horth]
    have : ((0:ℤ), (0:ℤ)) = (m, n) ↔ (-m, -n) = ((0:ℤ), (0:ℤ)) := by
      simp only [Prod.mk.injEq]; omega
    simp only [this]
  have hdel0 : ∀ m n : ℤ, ¬ (m = 0 ∧ n = 0) → ⟪B (-m, -n), g⟫ = 0 := by
    intro m n h
    conv_lhs => rw [← hB0]
    rw [horth, if_neg]
    simp only [Prod.mk.injEq]; omega
  have hα : ∀ m n : ℤ, ⟪P, B (m, n)⟫ = -⟪B (-m, -n), P⟫ := by
    intro m n
    refine sym_limit g P (fun τ => Mo τ g) hP _ _ (fun τ => ex (-(n * a * τ))) ?_ ?_ ?_ ?_
    · have : Continuous (fun τ : ℝ => ex (-(n * a * τ))) :=
        ex_measurable.comp (by fun_prop)
      simpa [ex_zero] using this.tendsto 0
    · intro τ
      rw [hBW, hBW, key_Mo a b hab]
    · exact hdel m n
    · intro τ
      by_cases h : m = 0 ∧ n = 0
      · obtain ⟨-, rfl⟩ := h; simp [ex_zero]
      · rw [hdel0 m n h]; simp
  have hβ : ∀ m n : ℤ, ⟪Q, B (m, n)⟫ = -⟪B (-m, -n), Q⟫ := by
    intro m n
    refine sym_limit g Q (fun τ => Tr τ g) hQ _ _ (fun τ => ex (τ * (m * b))) ?_ ?_ ?_ ?_
    · have : Continuous (fun τ : ℝ => ex (τ * (m * b))) :=
        ex_measurable.comp (by fun_prop)
      simpa [ex_zero] using this.tendsto 0
    · intro τ
      rw [hBW, hBW, key_Tr a b hab]
    · exact hdel m n
    · intro τ
      by_cases h : m = 0 ∧ n = 0
      · obtain ⟨rfl, -⟩ := h; simp [ex_zero]
      · rw [hdel0 m n h]; simp
  have hs := B.hasSum_inner_mul_inner P Q
  have hc : ∀ k : ℤ × ℤ, starRingEnd ℂ (⟪P, B k⟫ * ⟪B k, Q⟫)
      = ⟪P, B (-k)⟫ * ⟪B (-k), Q⟫ := by
    rintro ⟨m, n⟩
    have h1 := hα m n
    have h2 := hβ m n
    have h3 := hα (-m) (-n)
    have h4 := hβ (-m) (-n)
    simp only [neg_neg] at h3 h4
    have e1 : starRingEnd ℂ ⟪P, B (m, n)⟫ = -⟪P, B (-m, -n)⟫ := by
      rw [h1, map_neg, inner_conj_symm]
    have e2 : starRingEnd ℂ ⟪B (m, n), Q⟫ = -⟪B (-m, -n), Q⟫ := by
      rw [inner_conj_symm]
      exact hβ m n
    rw [map_mul, e1, e2]
    simp only [Prod.neg_mk]
    ring
  have hs2 := hs.star
  have hs3 : HasSum (fun k : ℤ × ℤ => ⟪P, B k⟫ * ⟪B k, Q⟫) (starRingEnd ℂ ⟪P, Q⟫) := by
    rw [← (Equiv.neg (ℤ × ℤ)).hasSum_iff]
    convert hs2 using 1
    · ext k
      simp only [Function.comp, Equiv.neg_apply]
      rw [show star (⟪P, B k⟫ * ⟪B k, Q⟫) = starRingEnd ℂ (⟪P, B k⟫ * ⟪B k, Q⟫) from rfl, hc]
    · rfl
  exact (hs3.unique hs).symm ▸ rfl

end TuriMath.BalianLowTheorem
