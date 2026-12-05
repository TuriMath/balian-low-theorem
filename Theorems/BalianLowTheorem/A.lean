import Mathlib

/-!
# Balian–Low theorem: statement A (Noether)

Source: TuriMath/balian-low-theorem#1 (Wikipedia, "Balian–Low theorem", section *Statement*;
Benedetto–Heil–Walnut, J. Fourier Anal. Appl. 1 (1994), Thm 1.1; Battle, Lett. Math. Phys. 15 (1988)).
-/

open MeasureTheory Set Complex FourierTransform
open scoped ComplexInnerProductSpace

namespace TuriMath.BalianLowTheorem.A

/-- The Gabor function `g_{m,n}(x) = e^{2πimbx} g(x − na)`, for `g` an element of `L²(ℝ)`
(evaluated through its a.e.-representative; translation preserves Lebesgue measure, so the
a.e.-class of `g_{m,n}` does not depend on the representative). -/
noncomputable def gaborFun (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (m n : ℤ) : ℝ → ℂ :=
  fun x => Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * b * x : ℝ) : ℂ)) * g (x - n * a)

/-- **Balian–Low theorem.**

Source → Lean, one line each:
* "g is a square-integrable function on the real line" → `g : Lp ℂ 2 (volume : Measure ℝ)`
  (complex-valued, Lebesgue measure, classes a.e.: this is `L²(ℝ)`; complex because the Gabor
  system multiplies by `e^{2πimbx}`).
* "a, b > 0 satisfying ab = 1" → `∀ a b : ℝ, 0 < a → 0 < b → a * b = 1 → …` (every such pair).
* "g_{m,n}(x) = e^{2πimbx} g(x − na), for integers m and n" → `gaborFun g a b m n`, `m n : ℤ`.
* "{g_{m,n} : m, n ∈ ℤ} is an orthonormal basis for L²(ℝ)" → there is a Mathlib `HilbertBasis`
  `B` of `L²(ℝ)` indexed by `ℤ × ℤ` with `B (m, n) = g_{m,n}` as elements of `L²` (a.e. equality
  of representatives). `HilbertBasis` = orthonormal family with dense span = complete orthonormal
  system. Each `g_{m,n}` is in `L²` automatically, and the ∃ forces it to equal `B (m, n)` there.
* "∫ x² |g(x)|² dx" → `∫⁻ x, ENNReal.ofReal (x ^ 2 * ‖g x‖ ^ 2)`: the integrand is ≥ 0, so the
  integral is a value in `[0, ∞]` (lower Lebesgue integral), and "= ∞" is `= ⊤`.
* "ĝ" → `𝓕 g`, Mathlib's L² Fourier transform `MeasureTheory.Lp.fourierTransformₗᵢ` (Plancherel
  extension of `𝓕 f ξ = ∫ e^{-2πi x ξ} f x dx`, the normalization in the issue notes).
* "∫ ξ² |ĝ(ξ)|² dξ" → `∫⁻ ξ, ENNReal.ofReal (ξ ^ 2 * ‖(𝓕 g) ξ‖ ^ 2)`.
* "either … = ∞ or … = ∞" → `… = ⊤ ∨ … = ⊤` (inclusive or, per the issue notes).
-/
def Statement : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → a * b = 1 →
  ∀ (g : Lp ℂ 2 (volume : Measure ℝ)),
    (∃ B : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)),
        ∀ m n : ℤ, (B (m, n) : ℝ → ℂ) =ᵐ[volume] gaborFun g a b m n) →
      (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 * ‖g x‖ ^ 2)) = ⊤ ∨
      (∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖(𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2)) = ⊤

/-! ## Sanity: the hypotheses can all hold at once

`a = b = 1` and `g = 1_{(0,1]}`: the Gabor system `e^{2πimx} 1_{(n,n+1]}(x)` is an orthonormal
basis of `L²(ℝ)`. Orthonormality is a direct integral; completeness reduces, on each interval
`(n, n+1]`, to completeness of Mathlib's `fourierBasis` on `AddCircle 1`. So the hypothesis of
`Statement` is satisfiable and the statement is not vacuous. -/

namespace Sanity

noncomputable def ee (y : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))

noncomputable def phi (m n : ℤ) : ℝ → ℂ := (Ioc (n : ℝ) (n + 1)).indicator (fun x => ee (m * x))

lemma norm_ee (y : ℝ) : ‖ee y‖ = 1 := by
  unfold ee; rw [Complex.norm_exp]; simp

lemma memLp_phi (m n : ℤ) : MemLp (phi m n) 2 volume := by
  unfold phi
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  refine MemLp.of_bound (C := 1) ?_ ?_
  · unfold ee; fun_prop
  · exact Filter.Eventually.of_forall fun x => (norm_ee _).le

lemma ee_conj_mul (y z : ℝ) : (starRingEnd ℂ) (ee y) * ee z = ee (z - y) := by
  unfold ee
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma ee_int (k : ℤ) : ee k = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * I * ((k : ℝ) : ℂ) = k * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma integral_ee (k n : ℤ) :
    ∫ x in Ioc (n : ℝ) (n + 1), ee (k * x) = if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hk
  · subst hk; simp [ee]
  · have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, I_ne_zero, this]
    have : ∀ x : ℝ, ee (k * x) = Complex.exp ((2 * Real.pi * I * k) * x) := by
      intro x; unfold ee; push_cast; ring_nf
    simp_rw [this]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * I * k) * ((n + 1 : ℝ) : ℂ))
        = Complex.exp ((2 * Real.pi * I * k) * ((n : ℝ) : ℂ)) := by
      have := ee_int k
      unfold ee at this
      rw [show (2 * Real.pi * I * k) * ((n + 1 : ℝ) : ℂ)
          = (2 * Real.pi * I * k) * ((n : ℝ) : ℂ) + 2 * Real.pi * I * ((k : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, this, mul_one]
    rw [h1, sub_self, zero_div]

lemma Ioc_disj {n n' : ℤ} (h : n ≠ n') (x : ℝ) (hx : x ∈ Ioc (n : ℝ) (n + 1))
    (hx' : x ∈ Ioc (n' : ℝ) (n' + 1)) : False := by
  rcases lt_or_gt_of_ne h with h | h
  · have : (n : ℝ) + 1 ≤ n' := by exact_mod_cast h
    linarith [hx.2, hx'.1]
  · have : (n' : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith [hx.1, hx'.2]

lemma conj_phi_mul (m n m' n' : ℤ) (x : ℝ) :
    (starRingEnd ℂ) (phi m n x) * phi m' n' x =
      if n = n' then (Ioc (n : ℝ) (n + 1)).indicator (fun x => ee (((m' - m : ℤ) : ℝ) * x)) x
      else 0 := by
  unfold phi
  split_ifs with h
  · subst h
    by_cases hx : x ∈ Ioc (n : ℝ) (n + 1)
    · simp only [indicator_of_mem hx, ee_conj_mul]; congr 1; push_cast; ring
    · simp [indicator_of_notMem hx]
  · by_cases hx : x ∈ Ioc (n : ℝ) (n + 1)
    · by_cases hx' : x ∈ Ioc (n' : ℝ) (n' + 1)
      · exact (Ioc_disj h x hx hx').elim
      · simp [indicator_of_notMem hx']
    · simp [indicator_of_notMem hx]

noncomputable def G (p : ℤ × ℤ) : Lp ℂ 2 (volume : Measure ℝ) := (memLp_phi p.1 p.2).toLp

lemma inner_G (p q : ℤ × ℤ) :
    ⟪G p, G q⟫ = ∫ x, (starRingEnd ℂ) (phi p.1 p.2 x) * phi q.1 q.2 x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_phi p.1 p.2).coeFn_toLp, (memLp_phi q.1 q.2).coeFn_toLp] with x hp hq
  simp only [G, hp, hq, RCLike.inner_apply]
  ring

lemma orthonormal_G : Orthonormal ℂ G := by
  rw [orthonormal_iff_ite]
  rintro ⟨m, n⟩ ⟨m', n'⟩
  rw [inner_G]
  simp_rw [conj_phi_mul]
  by_cases hn : n = n'
  · subst hn
    simp only [ite_true]
    rw [integral_indicator measurableSet_Ioc, integral_ee]
    simp [sub_eq_zero, eq_comm]
  · simp [hn]

lemma conj_ee (y : ℝ) : (starRingEnd ℂ) (ee y) = ee (-y) := by
  have := ee_conj_mul y 0
  simp only [zero_sub] at this
  rw [← this]; simp [ee]

lemma coeff_vanish (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : ∀ p, ⟪G p, f⟫ = 0) (m n : ℤ) :
    ∫ x in Ioc (n : ℝ) (n + 1), ee (-(m : ℝ) * x) * f x = 0 := by
  have h := hf (m, n)
  rw [L2.inner_def] at h
  rw [← h, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_phi m n).coeFn_toLp] with x hx
  simp only [RCLike.inner_apply]
  erw [hx]
  unfold phi
  by_cases hx' : x ∈ Ioc (n : ℝ) (n + 1)
  · simp only [indicator_of_mem hx', conj_ee]; ring_nf
  · simp [indicator_of_notMem hx']

lemma ae_zero_on (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : ∀ p, ⟪G p, f⟫ = 0) (n : ℤ) :
    ∀ᵐ x ∂(volume.restrict (Ioc (n : ℝ) (n + 1))), (f : ℝ → ℂ) x = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set h : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIoc 1 (n : ℝ) (f : ℝ → ℂ) with hh
  have hmem : MemLp h 2 volume :=
    MeasureTheory.MemLp.memLp_liftIoc ((Lp.memLp f).restrict _)
  have hmem' : MemLp h 2 AddCircle.haarAddCircle := hmem.haarAddCircle
  set H := hmem'.toLp h
  have hcoeff : ∀ m : ℤ, fourierCoeff h m = 0 := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral _ _ (n : ℝ), intervalIntegral.integral_of_le (by linarith)]
    rw [← coeff_vanish f hf m n]
    simp only [one_div, inv_one, one_smul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [hh, AddCircle.liftIoc_coe_apply hx, fourier_coe_apply, smul_eq_mul, ee]
    congr 2
    push_cast; ring
  have hH : H = 0 := by
    apply fourierBasis.repr.injective
    ext m
    rw [fourierBasis_repr, fourierCoeff_congr_ae hmem'.coeFn_toLp, hcoeff]
    simp
  have hae : h =ᵐ[AddCircle.haarAddCircle] 0 := by
    have := hmem'.coeFn_toLp
    rw [show hmem'.toLp h = H from rfl, hH] at this
    exact this.symm.trans (Lp.coeFn_zero _ _ _)
  have hae' : h =ᵐ[volume] 0 := by
    rwa [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hpull := (AddCircle.measurePreserving_mk (1 : ℝ) (n : ℝ)).quasiMeasurePreserving.ae_eq_comp hae'
  filter_upwards [hpull, ae_restrict_mem measurableSet_Ioc] with x hx hxI
  have := hx
  simpa [hh, AddCircle.liftIoc_coe_apply hxI] using this

lemma eq_zero_of_perp (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : ∀ p, ⟪G p, f⟫ = 0) : f = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have : ∀ᵐ x ∂(volume.restrict (⋃ n : ℤ, Ioc (n : ℝ) (n + 1))), (f : ℝ → ℂ) x = 0 :=
    (ae_restrict_iUnion_iff _ _).2 (ae_zero_on f hf)
  rw [iUnion_Ioc_intCast, Measure.restrict_univ] at this
  filter_upwards [this] with x hx
  rw [hx]; rfl

noncomputable def Bas : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_G (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    exact eq_zero_of_perp f fun p => hf _ (Submodule.subset_span ⟨p, rfl⟩))

lemma coe_Bas : ⇑Bas = G := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- `1_{(0,1]}` as an element of `L²(ℝ)`. -/
noncomputable def chi : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict (μ := volume) (p := 2) (f := fun _ : ℝ => (1 : ℂ))
    measurableSet_Ioc.nullMeasurableSet (s := Ioc (0 : ℝ) 1)).2 (memLp_const 1) |>.toLp _

lemma gaborFun_chi_ae (m n : ℤ) : gaborFun chi 1 1 m n =ᵐ[volume] phi m n := by
  have hchi : (chi : ℝ → ℂ) =ᵐ[volume] (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) :=
    MemLp.coeFn_toLp _
  have ht := (measurePreserving_sub_right (volume : Measure ℝ) ((n : ℝ) * 1)).quasiMeasurePreserving.ae_eq_comp hchi
  filter_upwards [ht] with x hx
  simp only [Function.comp_apply, mul_one] at hx
  simp only [gaborFun, mul_one, hx, phi, ee]
  by_cases hxI : x ∈ Ioc (n : ℝ) (n + 1)
  · have : x - n ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    simp [indicator_of_mem hxI, indicator_of_mem this]
  · have : x - n ∉ Ioc (0 : ℝ) 1 := fun h => hxI ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [indicator_of_notMem hxI, indicator_of_notMem this]

end Sanity

open Sanity in
/-- The hypotheses of `Statement` hold together for `a = b = 1`, `g = 1_{(0,1]}`, and this `g`
is not the zero element of `L²(ℝ)` (a basis vector `B (0, 0)` is a.e. equal to `g_{0,0} = g`). -/
example : ∃ (a b : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)), 0 < a ∧ 0 < b ∧ a * b = 1 ∧
    ∃ B : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      ∀ m n : ℤ, (B (m, n) : ℝ → ℂ) =ᵐ[volume] gaborFun g a b m n := by
  refine ⟨1, 1, chi, one_pos, one_pos, one_mul 1, Bas, fun m n => ?_⟩
  rw [coe_Bas]
  exact ((memLp_phi m n).coeFn_toLp).trans (gaborFun_chi_ae m n).symm

end TuriMath.BalianLowTheorem.A
