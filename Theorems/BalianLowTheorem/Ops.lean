import Mathlib

/-!
# Balian–Low: modulation and translation operators on `L²(ℝ)` (Euler, prove stage)

`Mo t f = e^{2πitx} f(x)`, `Tr s f = f(x - s)`; both are linear isometries of `L²(ℝ)` and satisfy the
Heisenberg commutation relation `Tr s ∘ Mo t = e^{-2πist} • Mo t ∘ Tr s`.
-/

open MeasureTheory Complex Set
open scoped ComplexInnerProductSpace

namespace TuriMath.BalianLowTheorem

noncomputable section

abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)

/-- `e(y) = e^{2πiy}`. -/
def ex (y : ℝ) : ℂ := cexp (2 * Real.pi * I * (y : ℂ))

lemma norm_ex (y : ℝ) : ‖ex y‖ = 1 := by
  unfold ex
  rw [show (2 * Real.pi * I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma ex_neg (x : ℝ) : ex (-x) = (ex x)⁻¹ := by
  have : ex (-x) * ex x = 1 := by rw [← ex_add]; simp [ex_zero]
  exact eq_inv_of_mul_eq_one_left this

lemma conj_ex (x : ℝ) : (starRingEnd ℂ) (ex x) = ex (-x) := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma ex_conj_mul (x : ℝ) : (starRingEnd ℂ) (ex x) * ex x = 1 := by
  rw [conj_ex, ← ex_add]; simp [ex_zero]

lemma ex_int (k : ℤ) : ex k = 1 := by
  unfold ex
  rw [show 2 * (Real.pi : ℂ) * I * ((k : ℝ) : ℂ) = k * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma ex_measurable : Continuous ex := by unfold ex; fun_prop

lemma memLp_mo (t : ℝ) (f : L2) : MemLp (fun x : ℝ => ex (t * x) * f x) 2 volume := by
  have h2 : MemLp (fun x : ℝ => ex (t * x)) ⊤ volume :=
    memLp_top_of_bound (by exact (ex_measurable.comp (by fun_prop)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun x => (norm_ex _).le)
  exact h2.mul (Lp.memLp f)

/-- Modulation `f ↦ e^{2πitx} f`. -/
def Mo (t : ℝ) : L2 →ₗᵢ[ℂ] L2 where
  toFun f := (memLp_mo t f).toLp _
  map_add' f h := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mo t (f + h)).coeFn_toLp, Lp.coeFn_add f h,
      Lp.coeFn_add ((memLp_mo t f).toLp _) ((memLp_mo t h).toLp _),
      (memLp_mo t f).coeFn_toLp, (memLp_mo t h).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h3]; simp only [Pi.add_apply]; rw [h4, h5, h1, h2]; simp only [Pi.add_apply]; ring
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mo t (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_mo t f).toLp _),
      (memLp_mo t f).coeFn_toLp] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h3]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h4, h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  norm_map' f := by
    have h : ⟪(memLp_mo t f).toLp _, (memLp_mo t f).toLp _⟫ = ⟪f, f⟫ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_mo t f).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, hx, map_mul]
      have := ex_conj_mul (t * x)
      linear_combination (f x * (starRingEnd ℂ) (f x)) * this
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖(memLp_mo t f).toLp _‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

lemma coe_Mo (t : ℝ) (f : L2) : (Mo t f : ℝ → ℂ) =ᵐ[volume] fun x => ex (t * x) * f x :=
  (memLp_mo t f).coeFn_toLp

/-- Translation `f ↦ f(· - s)`. -/
def Tr (s : ℝ) : L2 →ₗᵢ[ℂ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - s) (measurePreserving_sub_right volume s)

lemma coe_Tr (s : ℝ) (f : L2) : (Tr s f : ℝ → ℂ) =ᵐ[volume] fun x => f (x - s) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume s)

lemma Mo_zero (f : L2) : Mo 0 f = f := by
  refine Lp.ext ?_
  filter_upwards [coe_Mo 0 f] with x hx
  rw [hx]; simp [ex_zero]

lemma Tr_zero (f : L2) : Tr 0 f = f := by
  refine Lp.ext ?_
  filter_upwards [coe_Tr 0 f] with x hx
  rw [hx]; simp

lemma shift_ae (s : ℝ) {u v : ℝ → ℂ} (h : u =ᵐ[volume] v) :
    (fun x => u (x - s)) =ᵐ[volume] fun x => v (x - s) :=
  (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae_eq_comp h

lemma Mo_add (t t' : ℝ) (f : L2) : Mo (t + t') f = Mo t (Mo t' f) := by
  refine Lp.ext ?_
  filter_upwards [coe_Mo (t + t') f, coe_Mo t (Mo t' f), coe_Mo t' f] with x h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, ← ex_add, add_mul]

lemma Tr_add (s s' : ℝ) (f : L2) : Tr (s + s') f = Tr s (Tr s' f) := by
  refine Lp.ext ?_
  filter_upwards [coe_Tr (s + s') f, coe_Tr s (Tr s' f), shift_ae s (coe_Tr s' f)] with x h1 h2 h3
  rw [h1, h2, h3]; simp only [sub_add_eq_sub_sub]

/-- Heisenberg commutation: `Tr s ∘ Mo t = e(-st) • Mo t ∘ Tr s`. -/
lemma Tr_Mo (s t : ℝ) (f : L2) : Tr s (Mo t f) = ex (-(s * t)) • Mo t (Tr s f) := by
  refine Lp.ext ?_
  filter_upwards [coe_Tr s (Mo t f), shift_ae s (coe_Mo t f),
    Lp.coeFn_smul (ex (-(s * t))) (Mo t (Tr s f)), coe_Mo t (Tr s f), coe_Tr s f]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h4, h5, ← mul_assoc, ← ex_add]
  congr 2; ring

lemma inner_Mo (t : ℝ) (f h : L2) : ⟪Mo t f, h⟫ = ⟪f, Mo (-t) h⟫ := by
  have : h = Mo t (Mo (-t) h) := by rw [← Mo_add, add_neg_cancel, Mo_zero]
  conv_lhs => rw [this]
  exact (Mo t).inner_map_map _ _

lemma inner_Tr (s : ℝ) (f h : L2) : ⟪Tr s f, h⟫ = ⟪f, Tr (-s) h⟫ := by
  have : h = Tr s (Tr (-s) h) := by rw [← Tr_add, add_neg_cancel, Tr_zero]
  conv_lhs => rw [this]
  exact (Tr s).inner_map_map _ _

end

end TuriMath.BalianLowTheorem
