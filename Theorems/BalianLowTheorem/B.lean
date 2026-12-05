import Mathlib

/-!
# Balian–Low theorem — statement B (Gauss, blind to A)

Everything is phrased with plain functions `ℝ → ℂ` and explicit integrals rather than
`Lp` classes, `HilbertBasis` or the `Lp` Fourier transform.

Source quote → Lean, one line each:
* "g is a square-integrable function on the real line" → `g : ℝ → ℂ`, `MemLp g 2 volume`.
* "g_{m,n}(x) = e^{2πimbx} g(x − na)" → `gabor a b g m n x = cexp (2πi·m·b·x) * g (x - n*a)`.
* "for integers m and n" → `m n : ℤ`.
* "a,b>0 satisfying ab=1" → `∀ a b : ℝ, 0 < a → 0 < b → a * b = 1 → …` (every such pair).
* "{g_{m,n}} is an orthonormal basis for L²(ℝ)", split into the two halves of the definition:
  - orthonormal: `∫ g_{m,n} · conj g_{m',n'} = 1` if `(m,n) = (m',n')`, else `0`;
  - complete: every `f ∈ L²(ℝ)` with `∫ f · conj g_{m,n} = 0` for all `m, n` is `0` a.e.
* "ĝ" (Fourier transform of an L² function, ĝ(ξ) = ∫ g(x) e^{−2πixξ} dx, extended by Plancherel)
  → any `ghat : ℝ → ℂ` in `L²` satisfying the multiplication formula
  `∫ φ·ĝ = ∫ φ̂·g` for every Schwartz `φ`, with `φ̂(x) = ∫ e^{−2πixξ} φ(ξ) dξ` written out.
  This determines ĝ a.e. (it is ĝ as a tempered distribution), and such a `ghat` always exists
  (`exists_ghat` below, via Mathlib's L² Fourier transform), so the `∀ ghat` is not vacuous.
* "∫ x² |g(x)|² dx = ∞" → `∫⁻ x, ENNReal.ofReal (x ^ 2) * ‖g x‖ₑ ^ 2 = ⊤`
  (a lower Lebesgue integral of a nonnegative function, valued in `[0, ∞]`).
* "∫ ξ² |ĝ(ξ)|² dξ = ∞" → `∫⁻ ξ, ENNReal.ofReal (ξ ^ 2) * ‖ghat ξ‖ₑ ^ 2 = ⊤`.
* "either … or" (inclusive) → `∨`.
-/

open MeasureTheory Complex Set SchwartzMap FourierTransform

noncomputable section

namespace TuriMath.BalianLowTheorem.B

/-- The Gabor function `g_{m,n}(x) = e^{2πimbx} g(x − na)`. -/
def gabor (a b : ℝ) (g : ℝ → ℂ) (m n : ℤ) (x : ℝ) : ℂ :=
  cexp (2 * Real.pi * I * m * b * x) * g (x - n * a)

def Statement : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a * b = 1 →
  ∀ g : ℝ → ℂ, MemLp g 2 volume →
  (∀ m n m' n' : ℤ,
      ∫ x, gabor a b g m n x * (starRingEnd ℂ) (gabor a b g m' n' x) =
        if m = m' ∧ n = n' then 1 else 0) →
  (∀ f : ℝ → ℂ, MemLp f 2 volume →
      (∀ m n : ℤ, ∫ x, f x * (starRingEnd ℂ) (gabor a b g m n x) = 0) → f =ᵐ[volume] 0) →
  ∀ ghat : ℝ → ℂ, MemLp ghat 2 volume →
  (∀ φ : 𝓢(ℝ, ℂ),
      ∫ ξ, φ ξ * ghat ξ =
        ∫ x : ℝ, (∫ ξ : ℝ, cexp (-(2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) * φ ξ) * g x) →
  (∫⁻ x, ENNReal.ofReal (x ^ 2) * ‖g x‖ₑ ^ 2 = ⊤) ∨
    (∫⁻ ξ, ENNReal.ofReal (ξ ^ 2) * ‖ghat ξ‖ₑ ^ 2 = ⊤)

/-! ## Sanity section -/

/-- The `ghat` hypothesis can always be met: Mathlib's L² Fourier transform satisfies it. -/
theorem exists_ghat (g : ℝ → ℂ) (hg : MemLp g 2 volume) :
    ∃ ghat : ℝ → ℂ, MemLp ghat 2 volume ∧ ∀ φ : 𝓢(ℝ, ℂ),
      ∫ ξ, φ ξ * ghat ξ =
        ∫ x : ℝ, (∫ ξ : ℝ, cexp (-(2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) * φ ξ) * g x := by
  set G : Lp ℂ 2 (volume : Measure ℝ) := hg.toLp g
  refine ⟨⇑(𝓕 G : Lp ℂ 2 (volume : Measure ℝ)), Lp.memLp _, fun φ => ?_⟩
  have h := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ) (Lp.fourier_toTemperedDistribution_eq G)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine congrArg (· * g x) (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
  simp only [smul_eq_mul]
  refine congrArg (· * φ ξ) (congrArg cexp ?_)
  push_cast; ring

/-- The box function `1_{(0,1]}`. -/
def box : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator fun _ => 1

lemma gabor_box (m n : ℤ) (x : ℝ) :
    gabor 1 1 box m n x = (Ioc (n : ℝ) (n + 1)).indicator (fun y => cexp (2 * Real.pi * I * m * y)) x := by
  have : x - n * 1 ∈ Ioc (0 : ℝ) 1 ↔ x ∈ Ioc (n : ℝ) (n + 1) := by
    simp only [mem_Ioc, mul_one]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Ioc (n : ℝ) (n + 1)
  · rw [indicator_of_mem hx, gabor, box, indicator_of_mem (this.2 hx)]; simp
  · rw [indicator_of_notMem hx, gabor, box, indicator_of_notMem (fun h => hx (this.1 h))]; simp

lemma integral_against_box (F : ℝ → ℂ) (m n : ℤ) :
    ∫ x, F x * (starRingEnd ℂ) (gabor 1 1 box m n x) =
      ∫ x in Ioc (n : ℝ) (n + 1), F x * cexp (-(2 * Real.pi * I * m * x)) := by
  rw [← integral_indicator measurableSet_Ioc]
  congr 1; funext x
  rw [gabor_box]
  by_cases hx : x ∈ Ioc (n : ℝ) (n + 1)
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← Complex.exp_conj]
    congr 2; simp [map_mul, Complex.conj_ofReal, map_ofNat]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp

lemma integral_exp_unit (k : ℤ) (n : ℤ) :
    ∫ x in Ioc (n : ℝ) (n + 1), cexp (2 * Real.pi * I * k * x) = if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, hk]
    rw [integral_exp_mul_complex hc]
    have : cexp (2 * Real.pi * I * k * ((n : ℝ) + 1 : ℝ)) = cexp (2 * Real.pi * I * k * ((n : ℝ) : ℝ)) := by
      rw [show (2 * Real.pi * I * k * (((n : ℝ) + 1 : ℝ) : ℂ)) =
          2 * Real.pi * I * k * ((n : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

lemma box_orthonormal (m n m' n' : ℤ) :
    ∫ x, gabor 1 1 box m n x * (starRingEnd ℂ) (gabor 1 1 box m' n' x) =
      if m = m' ∧ n = n' then 1 else 0 := by
  rw [integral_against_box]
  by_cases hn : n = n'
  · subst hn
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun x : ℝ => cexp (2 * Real.pi * I * ((m - m' : ℤ) : ℂ) * x)), integral_exp_unit]
    · simp [sub_eq_zero]
    · intro x hx
      simp only [gabor_box, indicator_of_mem hx, ← Complex.exp_add]
      congr 1; push_cast; ring
  · simp only [show ¬(m = m' ∧ n = n') from fun h => hn h.2, ite_false]
    refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℂ)) ?_).trans (by simp)
    intro x hx
    have hx' : x ∉ Ioc (n : ℝ) (n + 1) := by
      rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := hx
      have a1 : (n : ℝ) < n' + 1 := by linarith
      have a2 : (n' : ℝ) < n + 1 := by linarith
      have b1 : n < n' + 1 := by exact_mod_cast a1
      have b2 : n' < n + 1 := by exact_mod_cast a2
      omega
    simp [gabor_box, indicator_of_notMem hx']

lemma box_complete (f : ℝ → ℂ) (hf : MemLp f 2 volume)
    (h : ∀ m n : ℤ, ∫ x, f x * (starRingEnd ℂ) (gabor 1 1 box m n x) = 0) :
    f =ᵐ[volume] 0 := by
  have hloc : ∀ n : ℤ, f =ᵐ[volume.restrict (Ioc (n : ℝ) (n + 1))] 0 := by
    intro n
    have hab : (n : ℝ) < n + 1 := by linarith
    have hcoef : ∀ k : ℤ, fourierCoeffOn hab f k = 0 := by
      intro k
      rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hab.le]
      have := h k n
      rw [integral_against_box] at this
      rw [← this]
      simp only [add_sub_cancel_left, div_one, one_smul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      rw [fourier_coe_apply, smul_eq_mul, mul_comm]
      congr 2; push_cast; ring
    have hs := hasSum_sq_fourierCoeffOn hab (hf.restrict (Ioc (n : ℝ) (n + 1)))
    simp only [hcoef, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_sub_cancel_left, inv_one, one_smul] at hs
    have h0 : ∫ x in (n : ℝ)..(n + 1), ‖f x‖ ^ 2 = 0 := (hasSum_zero.unique hs).symm
    rw [intervalIntegral.integral_of_le hab.le] at h0
    have hint : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Ioc (n : ℝ) (n + 1))) :=
      (hf.restrict _).integrable_norm_pow (by norm_num)
    rw [integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint] at h0
    filter_upwards [h0] with x hx
    simpa using hx
  have : f =ᵐ[volume.restrict (⋃ n : ℤ, Ioc (n : ℝ) (n + 1))] 0 :=
    (ae_restrict_iUnion_iff _ _).2 hloc
  rwa [iUnion_Ioc_intCast, Measure.restrict_univ] at this

lemma box_memLp : MemLp box 2 volume :=
  memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ) (Or.inr (by simp))

/-- Concrete case: for `a = b = 1` and `g = 1_{(0,1]}`, every hypothesis of `Statement`
holds at once (Gabor system orthonormal and complete, `ghat` exists). -/
theorem box_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) * 1 = 1 ∧ MemLp box 2 volume ∧
    (∀ m n m' n' : ℤ,
      ∫ x, gabor 1 1 box m n x * (starRingEnd ℂ) (gabor 1 1 box m' n' x) =
        if m = m' ∧ n = n' then 1 else 0) ∧
    (∀ f : ℝ → ℂ, MemLp f 2 volume →
      (∀ m n : ℤ, ∫ x, f x * (starRingEnd ℂ) (gabor 1 1 box m n x) = 0) → f =ᵐ[volume] 0) ∧
    (∃ ghat : ℝ → ℂ, MemLp ghat 2 volume ∧ ∀ φ : 𝓢(ℝ, ℂ),
      ∫ ξ, φ ξ * ghat ξ =
        ∫ x : ℝ, (∫ ξ : ℝ, cexp (-(2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) * φ ξ) * box x) :=
  ⟨one_pos, one_pos, one_mul 1, box_memLp, box_orthonormal, box_complete,
    exists_ghat box box_memLp⟩

/-- For the box, the time integral is finite (it is 1/3), so the time side cannot be the
infinite one. -/
theorem box_time_finite : ∫⁻ x, ENNReal.ofReal (x ^ 2) * ‖box x‖ₑ ^ 2 < ⊤ := by
  have hle : ∀ x, ENNReal.ofReal (x ^ 2) * ‖box x‖ₑ ^ 2 ≤ (Ioc (0 : ℝ) 1).indicator 1 x := by
    intro x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · rw [box, indicator_of_mem hx, indicator_of_mem hx]
      simp only [eNorm_one, one_pow, mul_one, Pi.one_apply]
      exact ENNReal.ofReal_le_one.2 (by nlinarith [hx.1, hx.2])
    · rw [box, indicator_of_notMem hx, indicator_of_notMem hx]; simp
  calc _ ≤ ∫⁻ x, (Ioc (0 : ℝ) 1).indicator 1 x := lintegral_mono hle
    _ = 1 := by rw [lintegral_indicator_one measurableSet_Ioc]; simp
    _ < ⊤ := ENNReal.one_lt_top

/-- So `Statement` is informative: for the box it forces `∫ ξ² |ĝ(ξ)|² = ∞`
(true: ĝ(ξ) decays only like 1/ξ). -/
example (h : Statement) (ghat : ℝ → ℂ) (hm : MemLp ghat 2 volume)
    (hf : ∀ φ : 𝓢(ℝ, ℂ), ∫ ξ, φ ξ * ghat ξ =
        ∫ x : ℝ, (∫ ξ : ℝ, cexp (-(2 * Real.pi * I * (x : ℂ) * (ξ : ℂ))) * φ ξ) * box x) :
    ∫⁻ ξ, ENNReal.ofReal (ξ ^ 2) * ‖ghat ξ‖ₑ ^ 2 = ⊤ :=
  (h 1 1 one_pos one_pos (one_mul 1) box box_memLp box_orthonormal box_complete ghat hm hf).resolve_left
    box_time_finite.ne

/-! ### Concrete values of the Gabor functions -/

/-- `g_{0,0} = g`. -/
example (a b : ℝ) (g : ℝ → ℂ) (x : ℝ) : gabor a b g 0 0 x = g x := by simp [gabor]

/-- `g_{0,n}` is `g` shifted right by `na`: for `a = 2`, `n = 3`, `g_{0,3}(7) = g(1)`. -/
example (b : ℝ) (g : ℝ → ℂ) : gabor 2 b g 0 3 7 = g 1 := by norm_num [gabor]

/-- For the box, `m = 1`, `n = 0`, `x = 1/2`: `g_{1,0}(1/2) = e^{πi} · 1 = −1`. -/
example : gabor 1 1 box 1 0 (1 / 2) = -1 := by
  rw [gabor_box, indicator_of_mem (by norm_num)]
  rw [show (2 * Real.pi * I * ((1 : ℤ) : ℂ) * (((1 / 2 : ℝ)) : ℂ)) = Real.pi * I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- For the box, `g_{5,2}` vanishes off `(2,3]`: `g_{5,2}(1) = 0`. -/
example : gabor 1 1 box 5 2 1 = 0 := by
  rw [gabor_box, indicator_of_notMem (by norm_num)]

end TuriMath.BalianLowTheorem.B
