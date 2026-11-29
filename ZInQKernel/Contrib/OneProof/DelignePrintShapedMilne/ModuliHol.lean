import ZInQKernel.Contrib.OneProof.DelignePrintShapedMilne.Bridges

/-! # The row `deligneCanonicalModelY3EveryPrint` from the holomorphy of the moduli map

`ModuliMapHolomorphic` is the conclusion of `DelignePSMilne.holFamily_of_prints`: for every
witness `(Y, Φ)` of the printed fine-moduli clause list `Y3Fix.R1fpPropsAbP` and every map `Ψ`
sending `(z, g)` to a `ℂ`-point of `Y` whose class is that of a level object of `[z, g]`, the
family `τ ↦ Ψ(τ, g)` is holomorphic on `ℍ` for every `g`.

Proved here (standard axioms):

* `moduliMapHolomorphic_of_prints`: T2c″ and M1 give `ModuliMapHolomorphic`
  (`holFamily_of_prints`), so it is weaker than the two together.
* `deligneCanonicalModelY3EveryPrint_of_hol`: T2a, T2c′, `ModuliMapHolomorphic` and M2 give
  `Y3Hodge.DeligneCanonicalModelY3EveryPrint` (the argument of
  `deligneCanonicalModelY3EveryPrint_of_milne`, with `holFamily_of_prints` replaced by the
  hypothesis).
* `deligneCanonicalModelY3EveryPrint_of_milne_hol`: the discharge from T2a, T2c′, T2c″, M1 and M2
  recovered through the two.
-/

set_option autoImplicit false

noncomputable section

namespace DelignePSMilne

open CategoryTheory AlgebraicGeometry Limits
open LeafQM LeafQM.AV
open ShimuraCFT RayClassCFT
open Y3Hodge (HPM toPM)
open DelignePS

/-- **The moduli map of every witness is holomorphic.** For every witness `(Y, Φ)` of
`Y3Fix.R1fpPropsAbP` (a scheme over `ℚ` whose points over every field `K ⊇ ℚ` correspond, by
`Φ`, to the isomorphism classes of level objects over `K`) and every `Ψ` with
`Φ(Ψ(z, g)) = [P]` for each level object `P` of `[z, g]`, the family `τ ↦ Ψ(τ, g)` of
`ℂ`-points of `Y` is holomorphic on `ℍ`, for every `g`. -/
def ModuliMapHolomorphic : Prop :=
  ∀ {Y : Over (Spec (CommRingCat.of ℚ))} {Φ : PtEquiv Y}, Y3Fix.R1fpPropsAbP Y Φ →
    ∀ {Ψ : HPM → BAQˣ → (fieldPt ℂ ⟶ Y)},
      (∀ (z : HPM) (g : BAQˣ) (P : QML3 ℂ), IsLevelPoint P z g → Φ ℂ (Ψ z g) = M3.mk P) →
      ∀ g : BAQˣ, ShimuraSplit.IsHolFamily (X := Y.left) (fun τ => (Ψ (toPM τ) g).left)

/-- **T2c″ and M1 give `ModuliMapHolomorphic`** (`holFamily_of_prints`). -/
theorem moduliMapHolomorphic_of_prints (hR : BoutotCarayolRepresentabilityPrint)
    (hF : MilneShimuraFamilyPrint) : ModuliMapHolomorphic := by
  intro Y Φ hY Ψ hΨ g
  exact holFamily_of_prints hR hF hY hΨ g

/-- **The discharge from the holomorphy of the moduli map.** T2a (Voight), T2c′ (Boutot–Carayol
1.5), `ModuliMapHolomorphic` and M2 (Milne, §14 PEL case with Definition 12.8) give
`Y3Hodge.DeligneCanonicalModelY3EveryPrint`. On a witness `(Y, Φ)`, `Ψ` is the moduli map of
B2.1 (`DelignePS.moduli_clauses_of_prints`), holomorphic by the hypothesis, so `(Y, Ψ)` is a
model on which `Aut(ℂ)` acts as on the moduli objects (`agree_of_witness`); M2 gives the
reciprocity law in the geometric normalization, and B2.4 (`DelignePS.recip_kernel_of_cv`) the
row's clause, with `−ε`. -/
theorem deligneCanonicalModelY3EveryPrint_of_hol (hV : VoightQMComplexModuliPrint)
    (hP : BoutotCarayolPolarizationPrint) (hH : ModuliMapHolomorphic)
    (hM : MilneCanonicalModelPrint) :
    Y3Hodge.DeligneCanonicalModelY3EveryPrint := by
  intro Y Φ hY
  obtain ⟨Ψ, hon, hfib, hmod, hH1, hunits⟩ :=
    moduli_clauses_of_prints hV hP ZInQ.Contrib.OneProof.GAGAMorphism.gagaMorphism_proof Y Φ
  have hhol : ∀ g : BAQˣ, ShimuraSplit.IsHolFamily (X := Y.left) (fun τ => (Ψ (toPM τ) g).left) :=
    fun g => hH hY hmod g
  obtain ⟨ε, δ, hrec⟩ := hM Y Ψ hY.1 hY.2.1 ⟨hon, hfib, hhol⟩
    (fun σ z g z' g' P Q hPl hQl hPQ => agree_of_witness hY hmod σ z g z' g' P Q hPl hQl hPQ)
  exact ⟨Ψ, ⟨hon, hfib, hhol, ⟨hH1, hhol 1⟩, -ε, δ, recip_kernel_of_cv hrec⟩, hunits⟩

/-- **The discharge from T2a, T2c′, T2c″, M1 and M2, through `ModuliMapHolomorphic`.** -/
theorem deligneCanonicalModelY3EveryPrint_of_milne_hol (hV : VoightQMComplexModuliPrint)
    (hP : BoutotCarayolPolarizationPrint) (hR : BoutotCarayolRepresentabilityPrint)
    (hF : MilneShimuraFamilyPrint) (hM : MilneCanonicalModelPrint) :
    Y3Hodge.DeligneCanonicalModelY3EveryPrint :=
  deligneCanonicalModelY3EveryPrint_of_hol hV hP (moduliMapHolomorphic_of_prints hR hF) hM

end DelignePSMilne
