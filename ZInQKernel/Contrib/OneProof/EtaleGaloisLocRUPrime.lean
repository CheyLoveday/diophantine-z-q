import ZInQKernel.Contrib.OneProof.EtaleGaloisLocalCq

/-! # `R_U′`: restriction to `Spec ℚ₂` in the local coefficient form

For a discrete `Gal(ℚ̄/ℚ)`-module `X`, `θ_X : g_U^* X̃ ≅ E₂⁻¹(Res_ι X)` (`etaleGaloisLocThetaX`, from the
Galois-level `etaleGaloisLocPsi`) and
`R_U′ := H^q(θ_X) ∘ R_U : H^q(U, X̃) → H^q(Spec ℚ₂, (Res_ι X)~)` (`katoRUPrime`).

`katoRUPrime_globalNat`: `R_U′ ∘ (H^q(Y, j_* X̃) → H^q(U, X̃))` is the tree's local restriction at `2`
(`katoGPLocResNat` followed by `katoGPLocTermIso`, i.e. `H^q` of `katoGPLocRes`) — **conditional on the
named sheaf identity `KatoRUBetaThetaAgree`** (`β ≫ θ_X = katoGPSheafIso.hom`), which is
DERIVABLE-NOT-YET-PROVED (see its docstring); it is used only where it appears as a hypothesis.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (M : ℕ) [NeZero M]

/-- **θ_X** (sheaf level): `g_U^* X̃ ≅ E₂⁻¹(Res_ι X)` for a discrete `Gal(ℚ̄/ℚ)`-module `X`. -/
def etaleGaloisLocThetaX (X : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleInverseImage (katoRUg M)).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj X) ≅
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj X) :=
  (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.app _ ≪≫
    (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.mapIso ((etaleGaloisLocPsi M).app X)

/-- **`KatoRUBetaThetaAgree` — DERIVABLE-NOT-YET-PROVED.** The base change
`β : g^* j_* X̃ ⟶ g_U^* X̃` followed by `θ_X` is the tree's `g^* j_* X̃ ≅ E₂⁻¹(Res_ι X)`.

Status. Its content is proved generically: `betaS` / `betaS'` (along `T → K₀ → U → Y`, with
`η ≫ j = η_Y` and `g = ε ≫ η_Y` as hypotheses) give
`β ≫ (ε ≫ η)^* ≅ ε^* η^* ≫ ε^*(counit_η) = g^*(j_* η_* ≅ η_{Y*}) ≫ (g^* ≅ ε^* η_Y^*) ≫ ε^*(counit_{η_Y})`,
which, after `E₂`, the unit of `E₂` and the field comparison, is this identity. The concrete instance is
blocked by a kernel `deterministic timeout` (elaboration succeeds). Bisection: each of the
iso-level `unfold; rfl` decompositions of `katoGPGlobalStep`, `katoGPDirectComp`, `katoGPInverseComp`,
`katoGPGenericCounit.hom = counit`, the whisker-component `rfl` lemmas and the components of
`katoRUBeta` passes in seconds, and the seven components of the concrete instance of `betaS'` were
compared with the independently written components by `rfl`. Pieces 1–4 and 7 of that component check
agree by fast `rfl`; the two pieces carrying `eqToIso` of the `η ≫ j = η_Y` / `g = ε ≫ η_Y` hypotheses
time out in the kernel even as standalone `rfl` statements. Diagnosis: the scheme `katoTowY` (and
`katoTowU`) writes the numeral `2 : 𝓞 ℚ` with its `Nat.AtLeastTwo` instance given by an auxiliary proof
constant of `katoTowCoverOf`, while the domain and codomain of `katoFullOpen ℚ M` carry the instance
`Nat.instAtLeastTwoHAddOfNat 1 …`. Both print as `⋯`. Comparisons across the two spellings are fast at
the level of isomorphisms and natural transformations, but time out in the kernel under `.hom.app`,
`.map` or composition. Any proof combining them times out
(about two minutes, also at four times the default budget in a scratch run), including a direct
instance of the generic lemma against an independently written concrete statement (that statement
alone checks in about eighteen seconds), while an `example` whose type is inferred from the instance
checks fast. The fully explicit printed types agree token for token once `U := katoTowU M` is forced
(the unfolded spelling of `katoTowU M` enters through the domain of `katoFullOpen ℚ M`); the remaining
difference is hidden from the printer (suspected: proof terms, e.g. `Submonoid.powers` membership
proofs inside the localization defining `katoTowU M`, or universe/instance detail in the implicit
objects of the compositions). -/
def KatoRUBetaThetaAgree (X : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) : Prop :=
  (katoRUBeta M).app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj X) ≫ (etaleGaloisLocThetaX M X).hom =
    (katoGPSheafIso M).hom.app X

/-- `A ↦ H^q(Spec ℚ₂, A)` on étale sheaves of `ℚ₂`. -/
abbrev katoFieldTerm (q : ℕ) : EtaleAb (Spec (CommRingCat.of ℚ_[2])) ⥤ AddCommGrpCat.{0} :=
  etaleK16DegreeZeroFunctor (Spec (CommRingCat.of ℚ_[2])) ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
      DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)

/-- **`R_U′`**: `H^q(U, X̃) → H^q(Spec ℚ₂, (Res_ι X)~)`, `R_U` followed by `H^q(θ_X)`. -/
def katoRUPrime (q : ℕ) (X : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoK16HqU ℚ M q).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj X) ⟶
      (katoFieldTerm q).obj ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj X)) :=
  (katoRU M q).app _ ≫ (katoFieldTerm q).map (etaleGaloisLocThetaX M X).hom

/-- **`katoRUPrime_globalNat`**: given `KatoRUBetaThetaAgree M X`, `R_U′` after
`H^q(Y, j_* X̃) → H^q(U, X̃)` is the tree's local restriction at `2` (`katoGPLocResNat` followed by
`katoGPLocTermIso`). -/
theorem katoRUPrime_globalNat (q : ℕ) (X : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (hX : KatoRUBetaThetaAgree M X) :
    (katoK16GlobalNatQ ℚ M q).app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj X) ≫ katoRUPrime M q X =
      (katoGPLocResNat M q).app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj X) ≫
        (katoGPLocTermIso M q).hom.app X := by
  have h := etaleGaloisRU_globalNat M q ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj X)
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker h _).trans ?_)
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine ((katoFieldTerm q).map_comp _ _).symm.trans ?_
  exact congrArg (katoFieldTerm q).map hX

/-- The same, with the right side `H^q` of the tree's `katoGPLocRes`. -/
theorem katoRUPrime_globalNat_locRes (q : ℕ) (X : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (hX : KatoRUBetaThetaAgree M X) :
    (katoK16GlobalNatQ ℚ M q).app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj X) ≫ katoRUPrime M q X =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
        (DerivedCategory.Plus.ι.map (katoGPLocRes M X)) :=
  (katoRUPrime_globalNat M q X hX).trans (katoGPLocResNat_galois M q X)

end ZInQ.Contrib.EtaleGaloisComparison
