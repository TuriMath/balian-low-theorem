import Mathlib
import Theorems.BalianLowTheorem.A
import Theorems.BalianLowTheorem.Ops
import Theorems.BalianLowTheorem.Dct
import Theorems.BalianLowTheorem.FourierShift
import Theorems.BalianLowTheorem.Heis
import Theorems.BalianLowTheorem.Battle

/-!
# Balian–Low theorem: proof (Euler)

Derivative-free version of Battle's "Heisenberg" argument.  Assume both second moments are finite.
Then the difference quotients of modulation (`P`) and translation (`Q`) of `g` converge in `L²`
(`exists_P`, `exists_Q`, the latter through `𝓕 (Tr s f) = Mo (-s) 𝓕 f`).  The Heisenberg
commutation relation forces `⟪P,Q⟫ - conj ⟪P,Q⟫ = -2πi ⟪g,g⟫ ≠ 0` (`heisenberg`), while the
symmetry of the Gabor orthonormal basis under `(m,n) ↦ (-m,-n)` forces `⟪P,Q⟫` to be real
(`battle_real`).
-/

open MeasureTheory Complex Set Filter Topology FourierTransform
open scoped ComplexInnerProductSpace

namespace TuriMath.BalianLowTheorem

theorem main : A.Statement := by
  intro a b ha hb hab g ⟨B, hB⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨h1, h2⟩ := hne
  have hx : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 volume :=
    memLp_of_lintegral _ (Lp.aestronglyMeasurable g) (lt_top_iff_ne_top.2 h1)
  have hξ : MemLp (fun ξ : ℝ => (ξ : ℂ) * (𝓕 g : L2) ξ) 2 volume :=
    memLp_of_lintegral _ (Lp.aestronglyMeasurable _) (lt_top_iff_ne_top.2 h2)
  obtain ⟨P, hP⟩ := exists_P g hx
  obtain ⟨Q, hQ⟩ := exists_Q g hξ
  have hH := heisenberg g P Q hP hQ
  have hR := battle_real a b ha hb hab g B hB P Q hP hQ
  rw [hR, sub_self] at hH
  have hg0 : ⟪g, g⟫ = 0 := by
    have hc : -(2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    exact (mul_eq_zero.1 hH.symm).resolve_left hc
  have hgn : g = B (0, 0) := by
    refine Lp.ext ?_
    filter_upwards [hB 0 0] with x hx
    rw [hx]; simp [A.gaborFun]
  have hnorm : ‖g‖ = 1 := by rw [hgn]; exact B.orthonormal.1 _
  rw [inner_self_eq_norm_sq_to_K, hnorm] at hg0
  norm_num at hg0

end TuriMath.BalianLowTheorem
