import Mathlib
import Theorems.BalianLowTheorem.A
import Theorems.BalianLowTheorem.B

open MeasureTheory Complex Set SchwartzMap FourierTransform
open scoped ContDiff ComplexInnerProductSpace

namespace TuriMath.BalianLowTheorem

/-- A Schwartz-test-function characterisation of a.e. zero for `L²` functions. -/
lemma ae_zero_of_schwartz {d : ℝ → ℂ} (hd : MemLp d 2 volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), ∫ ξ, φ ξ * d ξ = 0) : d =ᵐ[volume] 0 := by
  have hloc : LocallyIntegrable d volume := hd.locallyIntegrable (by norm_num)
  have := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun g hg hc => by
    have hc' : HasCompactSupport (fun x => (g x : ℂ)) := hc.comp_left (g := Complex.ofReal) (by simp)
    have hg' : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have := h (hc'.toSchwartzMap hg')
    simpa [Complex.real_smul] using this)
  exact this

/-- The `L²` Fourier transform satisfies the distributional formula used in `B`. -/
lemma fourier_formula (G : Lp ℂ 2 (volume : Measure ℝ)) (g : ℝ → ℂ) (hgG : g =ᵐ[volume] G)
    (φ : 𝓢(ℝ, ℂ)) :
    ∫ ξ, φ ξ * (𝓕 G : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      ∫ x : ℝ, (∫ ξ : ℝ, cexp (-(2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) * φ ξ) * g x := by
  have h := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ) (Lp.fourier_toTemperedDistribution_eq G)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hgG] with x hx
  rw [hx, fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine congrArg (· * G x) (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
  simp only [smul_eq_mul]
  refine congrArg (· * φ ξ) (congrArg cexp ?_)
  push_cast; ring

lemma ghat_ae (G : Lp ℂ 2 (volume : Measure ℝ)) (g : ℝ → ℂ) (hgG : g =ᵐ[volume] G)
    (ghat : ℝ → ℂ) (hm : MemLp ghat 2 volume)
    (hf : ∀ φ : 𝓢(ℝ, ℂ),
      ∫ ξ, φ ξ * ghat ξ =
        ∫ x : ℝ, (∫ ξ : ℝ, cexp (-(2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) * φ ξ) * g x) :
    ghat =ᵐ[volume] (𝓕 G : Lp ℂ 2 (volume : Measure ℝ)) := by
  have hF : MemLp (⇑(𝓕 G : Lp ℂ 2 (volume : Measure ℝ))) 2 volume := Lp.memLp _
  have hd := ae_zero_of_schwartz (hm.sub hF) (fun φ => by
    have : ∀ ξ, φ ξ * (ghat - ⇑(𝓕 G : Lp ℂ 2 (volume : Measure ℝ))) ξ
        = φ ξ * ghat ξ - φ ξ * (𝓕 G : Lp ℂ 2 (volume : Measure ℝ)) ξ := fun ξ => by
      simp [mul_sub]
    simp_rw [this]
    rw [integral_sub, hf φ, fourier_formula G g hgG φ, sub_self]
    · exact (φ.memLp 2 volume).integrable_mul hm
    · exact (φ.memLp 2 volume).integrable_mul hF)
  filter_upwards [hd] with x hx
  simpa [sub_eq_zero] using hx



lemma conv_ae (f f' : ℝ → ℂ) (h : f =ᵐ[volume] f') :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 * ‖f x‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (x ^ 2) * ‖f' x‖ₑ ^ 2 := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

lemma gabor_memLp (a b : ℝ) (g : ℝ → ℂ) (hg : MemLp g 2 volume) (m n : ℤ) :
    MemLp (B.gabor a b g m n) 2 volume := by
  have h1 : MemLp (fun x => g (x - n * a)) 2 volume :=
    hg.comp_measurePreserving (measurePreserving_sub_right volume ((n : ℝ) * a))
  have h2 : MemLp (fun x : ℝ => cexp (2 * Real.pi * I * m * b * x)) ⊤ volume := by
    refine memLp_top_of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [show (2 * Real.pi * I * m * b * x : ℂ) = ((2 * Real.pi * m * b * x : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  exact h2.mul h1

lemma gaborFun_eq (a b : ℝ) (G : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) :
    A.gaborFun G a b m n = B.gabor a b ⇑G m n := by
  funext x
  simp only [A.gaborFun, B.gabor]
  congr 2
  push_cast; ring

lemma gabor_ae (a b : ℝ) (g : ℝ → ℂ) (G : Lp ℂ 2 (volume : Measure ℝ)) (h : g =ᵐ[volume] G)
    (m n : ℤ) : B.gabor a b g m n =ᵐ[volume] B.gabor a b ⇑G m n := by
  have := (measurePreserving_sub_right (volume : Measure ℝ) ((n : ℝ) * a)).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [this] with x hx
  simp only [B.gabor, Function.comp_apply] at hx ⊢
  rw [hx]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA a b ha hb hab g hg horth hcomp ghat hgh hfor
    set G : Lp ℂ 2 (volume : Measure ℝ) := hg.toLp g with hG
    have hgG : g =ᵐ[volume] G := hg.coeFn_toLp.symm
    set e : ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) :=
      fun p => (gabor_memLp a b g hg p.1 p.2).toLp (B.gabor a b g p.1 p.2) with he
    have hinner : ∀ p q, ⟪e p, e q⟫ = ∫ x, B.gabor a b g q.1 q.2 x *
        (starRingEnd ℂ) (B.gabor a b g p.1 p.2 x) := by
      intro p q
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(gabor_memLp a b g hg p.1 p.2).coeFn_toLp,
        (gabor_memLp a b g hg q.1 q.2).coeFn_toLp] with x hp hq
      simp only [he, hp, hq, RCLike.inner_apply]
    have hon : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]
      intro p q
      rw [hinner, horth q.1 q.2 p.1 p.2]
      congr 1
      simp only [eq_iff_iff, Prod.ext_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
    let Bas : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
      HilbertBasis.mkOfOrthogonalEqBot hon (by
        rw [Submodule.eq_bot_iff]
        intro f hf
        rw [Submodule.mem_orthogonal] at hf
        have hp : ∀ p, ⟪e p, f⟫ = 0 := fun p =>
          hf _ (Submodule.subset_span ⟨p, rfl⟩)
        have hz := hcomp f (Lp.memLp f) (fun m n => by
          have := hp (m, n)
          rw [L2.inner_def] at this
          rw [← this]
          refine integral_congr_ae ?_
          filter_upwards [(gabor_memLp a b g hg m n).coeFn_toLp] with x hx
          simp only [he, hx, RCLike.inner_apply])
        exact Lp.eq_zero_iff_ae_eq_zero.2 hz)
    have hcoe : ⇑Bas = e := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
    have key := hA a b ha hb hab G ⟨Bas, fun m n => by
      rw [hcoe]
      refine ((gabor_memLp a b g hg m n).coeFn_toLp).trans ?_
      rw [gaborFun_eq]
      exact gabor_ae a b g G hgG m n⟩
    have hgh' := ghat_ae G g hgG ghat hgh hfor
    rcases key with h | h
    · left
      rw [← conv_ae ⇑G g hgG.symm]; exact h
    · right
      rw [← conv_ae _ ghat hgh'.symm]; exact h
  · intro hB a b ha hb hab G ⟨Bs, hBs⟩
    have hGm : MemLp (⇑G) 2 volume := Lp.memLp G
    have hq : ∀ p : ℤ × ℤ, (Bs p : ℝ → ℂ) =ᵐ[volume] B.gabor a b ⇑G p.1 p.2 := fun p => by
      rw [← gaborFun_eq]; exact hBs p.1 p.2
    have key := hB a b ha hb hab ⇑G hGm
      (fun m n m' n' => by
        have h := (orthonormal_iff_ite.1 Bs.orthonormal) (m', n') (m, n)
        rw [L2.inner_def] at h
        have : ∫ x, B.gabor a b ⇑G m n x * (starRingEnd ℂ) (B.gabor a b ⇑G m' n' x) =
            ∫ x, ⟪(Bs (m', n') : ℝ → ℂ) x, (Bs (m, n) : ℝ → ℂ) x⟫ := by
          refine integral_congr_ae ?_
          filter_upwards [hq (m, n), hq (m', n')] with x h1 h2
          simp only [RCLike.inner_apply, h1, h2]
        rw [this, h]
        congr 1
        simp only [eq_iff_iff, Prod.ext_iff]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩)
      (fun f hf hz => by
        set F : Lp ℂ 2 (volume : Measure ℝ) := hf.toLp f
        have hF : F = 0 := by
          apply Bs.repr.injective
          ext p
          rw [HilbertBasis.repr_apply_apply, map_zero]
          simp only [lp.coeFn_zero, Pi.zero_apply]
          rw [L2.inner_def]
          rw [← hz p.1 p.2]
          refine integral_congr_ae ?_
          filter_upwards [hq p, hf.coeFn_toLp] with x h1 h2
          simp only [RCLike.inner_apply, h1]
          rw [show (F : ℝ → ℂ) x = f x from h2]
        filter_upwards [hf.coeFn_toLp.symm, Lp.eq_zero_iff_ae_eq_zero.1 hF] with x h1 h2
        rw [h1]; simpa using h2)
      (⇑(𝓕 G : Lp ℂ 2 (volume : Measure ℝ))) (Lp.memLp _)
      (fourier_formula G ⇑G Filter.EventuallyEq.rfl)
    rcases key with h | h
    · left; rw [conv_ae _ ⇑G Filter.EventuallyEq.rfl]; exact h
    · right; rw [conv_ae _ _ Filter.EventuallyEq.rfl]; exact h

end TuriMath.BalianLowTheorem
