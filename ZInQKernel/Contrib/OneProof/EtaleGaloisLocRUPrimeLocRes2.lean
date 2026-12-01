import ZInQKernel.Contrib.OneProof.EtaleGaloisLocRUPrime

/-! # `R_U′` against the local restriction at `2` in the form `H^q(katoGPLocRes)`

`katoRUPrimeLocRes2 M q N` is `H^q` of the tree's `katoGPLocRes M N` (the same body as the local
restriction map used downstream). Since `katoGPLocResNat` followed by `katoGPLocTermIso` is that map
(`katoGPLocResNat_galois`), no further isomorphism occurs: `katoRUPrime_globalNat_katoLocRes2`, given
the named identity `KatoRUBetaThetaAgree M N`.
-/

open CategoryTheory

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (M : ℕ) [NeZero M]

/-- `H^q` of the local restriction at `2`, `H^q(Y, j_* Ñ) → H^q(Spec ℚ₂, (Res_ι N)~)`. -/
abbrev katoRUPrimeLocRes2 (q : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map (katoGPLocRes M N))

/-- **`katoRUPrime_globalNat_katoLocRes2`**: given `KatoRUBetaThetaAgree M N`,
`R_U′ ∘ (H^q(Y, j_* Ñ) → H^q(U, Ñ)) = H^q(katoGPLocRes M N)`. -/
theorem katoRUPrime_globalNat_katoLocRes2 (q : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (hN : KatoRUBetaThetaAgree M N) :
    (katoK16GlobalNatQ ℚ M q).app ((katoKOSheaf M).obj N) ≫ katoRUPrime M q N = katoRUPrimeLocRes2 M q N :=
  katoRUPrime_globalNat_locRes M q N hN

end ZInQ.Contrib.EtaleGaloisComparison
