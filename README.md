# Balian–Low theorem

Let g ∈ L²(ℝ) and let a, b > 0 with ab = 1. Put g_{m,n}(x) = e^{2πimbx} g(x − na) for integers m, n. If {g_{m,n} : m, n ∈ ℤ} is an orthonormal basis of L²(ℝ), then either ∫ x² |g(x)|² dx = ∞ or ∫ ξ² |ĝ(ξ)|² dξ = ∞ (inclusive or), where ĝ is the L² Fourier transform with ĝ(ξ) = ∫ g(x) e^{−2πixξ} dx. No other assumption is placed on g.

**Source:** Wikipedia, "Balian–Low theorem" (Statement); Benedetto–Heil–Walnut, J. Fourier Anal. Appl. 1 (1994), Thm 1.1; Battle, Lett. Math. Phys. 15 (1988); Balian (1981), Low (1985).
**Status:** verified, Tier 3; proof in TuriMath/balian-low-theorem#3.

## What is checked

`Theorems/BalianLowTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent (statements PR: TuriMath/balian-low-theorem#2). To judge whether the theorem is the right one, read `A.lean`.

## Proof

The proof follows Battle's Heisenberg-commutator argument, in a derivative-free form. Modulation and translation are defined as operators on L² (`Ops.lean`), and the Heisenberg commutator is handled through group-level difference quotients with dominated convergence (`Dct.lean`, `Heis.lean`). If both weighted integrals were finite, the position and frequency derivatives P, Q of g would exist in L² and the commutator identity would make ⟨P,Q⟩ − ⟨Q,P⟩ a nonzero multiple of ⟨g, g⟩. The symmetry (m, n) ↦ (−m, −n) of the orthonormal basis, together with Parseval, shows ⟨P,Q⟩ is real, so ⟨g, g⟩ = 0, contradicting ‖g‖ = 1 (g = g₀,₀ is a basis vector) (`Battle.lean`, `Proof.lean`). The Fourier side uses that the Fourier transform turns translation into modulation, proved by density of Schwartz functions (`FourierShift.lean`).

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
