import ZInQKernel.Contrib.OneProof.K16KatoLocDescent

/-!
# Kato's period and de Rham datum of the newform, held once

`KatoPeriodDatum W` collects the fields of Kato's data node that depend only on the newform `f` attached to
`W` (and on the fixed `SL₂(ℤ)`-combination `ξ`), not on a lattice, a tower level or the smoothing integers:

* `ξ`: the fixed combination;
* `S(f)` with its de Rham generator `f₀`;
* Betti `V_ℚ(f)` with complex conjugation `ιB`, the period map `per_f`, `δ(f, 1, ξ)`, the rational basis
  `e_B^±` and the periods `Ω^±`;
* the `L`-values `L_S(f, χ, 1)`;
* the de Rham zeta elements `z_{m,dR}(c, d, ξ, S)` (functions of `c`, `d`, `ξ`, `S`).

The node `KatoZetaDataLoc W M Pd` is parametric in one such datum, so every node over the same `Pd` shares
these fields definitionally. Every field is DATA, read as Kato's objects exactly as the corresponding fields
of `KatoZetaData` were.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.K16KatoModular

variable {E' : WeierstrassCurve ℚ}

/-- **Kato's period and de Rham datum of the newform attached to `W`.** Every field is DATA. -/
structure KatoPeriodDatum (W : KatoNewformRep E') where
  /-- The fixed `SL₂(ℤ)`-combination `ξ`. -/
  ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ →₀ ℤ
  /-- `S(f)` with its de Rham generator `f₀`. -/
  Sf : Type
  [Sf_acg : AddCommGroup Sf]
  [Sf_mod : Module ℚ Sf]
  f₀ : Sf
  /-- Betti `V_ℚ(f)` with complex conjugation `ιB`. -/
  VB : Type
  [VB_acg : AddCommGroup VB]
  [VB_mod : Module ℚ VB]
  ιB : VB →ₗ[ℚ] VB
  /-- `per_f`. -/
  perf : Sf →ₗ[ℚ] TensorProduct ℚ ℂ VB
  /-- `δ(f, 1, ξ)`. -/
  δ : Matrix.SpecialLinearGroup (Fin 2) ℤ → VB
  /-- `L_S(f, χ, 1)`. -/
  LS : Finset ℕ → (m : ℕ) → DirichletCharacter ℂ m → ℂ
  /-- De Rham zeta elements. -/
  zdR : (m : ℕ) → ℤ → ℤ → Matrix.SpecialLinearGroup (Fin 2) ℤ → Finset ℕ →
    TensorProduct ℚ Sf (CyclotomicField m ℚ)
  /-- The rational basis `e_B^±` and the periods `Ω^±`. -/
  eB : Bool → VB
  Ωper : Bool → ℂ

attribute [instance] KatoPeriodDatum.Sf_acg KatoPeriodDatum.Sf_mod KatoPeriodDatum.VB_acg
  KatoPeriodDatum.VB_mod

end ZInQ.Manuscript.RC.KatoSupport
