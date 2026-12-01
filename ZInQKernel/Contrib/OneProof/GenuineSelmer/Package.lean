import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StagedModelsFinal
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.Wrapper
import ZInQKernel.Contrib.OneProof.GenuineSelmer.LamPin

/-!
# The genuine Selmer package: the shared staged objects of the post leaves, carried as data

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194), Lemma
`ex:limits-inner-limit` (tex 4385–4451), Definition `ex:arith-coordinate` (tex 3877–3892) and the
branch split (tex 2584–2593).

`CommonCoordinateInputsGenuineSR D` is a proposition of the shape
`∃ C, ∀ F, ∃ U Ψ, ∀ x, ∃ P Gs I, Nonempty (GenuineStageSTURS …)`. The other post leaves cannot
name "the same" staged presentation, ultrafilter or moving character: each can choose its own.
Here the shared objects are carried once, as data:

* `AddressPackage` (data): at one address, the staged presentation, lane E2's chain inputs at the
  retained stages, the staged chains with minimal retained models of the full support
  (`GenuineStageSTURS`), and the pins
  - `S₁`, `hS₁`, `hsub`: the support of every stage lies in a fixed finite set together with the
    moving support of the stage (so `StagedSupportPinned`, `AddressPackage.pinned`);
  - `hpidx`: the index type is finite (`AddressPackage.finite_ι`); no index needs to be relaxed,
    so an address with no unused prime, where the text has no chain (tex 4150), is allowed;
  - `hpl`: the chain places are distinct;
  - `hlam0`: when `U_x = ∅` the starting functional is a paired functional (`StartLamPinned`);
* `FamilyPackage` (data): per final family one ultrafilter, one genuine moving character with
  exact moving supports, and an address package at every address;
* **`GenuineSelmerPackage W`** (data, for an elliptic `E_ℓ`): the prints of the leaf, one
  coefficient datum `C` and a family package at every final family of `W`.

Derived definitions and PROVED facts:

* `AddressPackage.uPrimG`: the primitive coordinate of the limit chain, `limV … 0 ∈ Frac Λ`, and
  `uPrimG_isTExpansion`: its `t`-expansion is `u_{prim,x}`; `uPrimG_unique`: it is the only
  element of `Frac Λ` with that expansion;
* `AddressPackage.finite_ι`, `AddressPackage.pinned`, `AddressPackage.retainedModelsExist`
  (from the named prints and the companion fact, for every `n`, `G′`);
* **`GenuineSelmerPackage.toGenuineSR`** (PROVED): the package gives the common-coordinate leaf
  `CommonCoordinateInputsGenuineSR`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmer

open NumberField IsDedekindDomain IsLocalRing
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8 residualCohomologyAt)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective
  genuineCochainsInjective_proved)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf

/-! ### The address package -/

/-- **The genuine Selmer data of one address, as data** (tex 3877–3892, 4142–4194, 4385–4451,
4470–4472): the staged presentation over the family's moving character, lane E2's chain inputs at
the retained stages, the staged chains with minimal retained models of the full support, and the
pins of the support, the indices, the chain places and the starting functional.
Kind: definition (data). -/
structure AddressPackage {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (C : TateCoef (Ecurve ℓ))
    (D : RCData ℓ) (F : Family) (x : Addr F.b) (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (h28 : MilneADT_I_2_8)
    (hI : IwasawaGenerators) : Type 1 where
  /-- the staged presentation over the family's moving character (tex 2720–2760, 3455–3498) -/
  P : StagedPresentation C D F x Ψ.toFamily
  /-- decidable equality of the places of the supports (definition) -/
  [dec : ∀ s, DecidableEq (Places C.K (P.S₀ s))]
  /-- the retained stages (tex 4401–4406) -/
  Gs : Set ℕ
  /-- lane E2's chain inputs at the retained stages (tex 2914–2936) -/
  I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t
  /-- the staged chains with minimal retained models of the full support (tex 4142–4194,
  4385–4451) -/
  Q : GenuineStageSTURS P h28 hI genuineCochainsInjective_proved U hU Gs (e2ProviderOnS P I)
  /-- a fixed finite set of places (tex 4470–4472) -/
  S₁ : Set (HeightOneSpectrum (𝓞 C.K))
  /-- it is finite -/
  hS₁ : S₁.Finite
  /-- every stage's support lies in it together with the moving support of the stage
  (tex 2729–2731, 4470–4472) -/
  hsub : ∀ s, P.S₀ s ⊆ S₁ ∪ Ψ.toFamily.Sr s
  /-- the index type is finite (tex 4142–4146; when `U_x = ∅` there is no chain, tex 4150) -/
  hpidx : Finite P.ι
  /-- the chain places are distinct (tex 4142–4146) -/
  hpl : Function.Injective P.pl
  /-- when `U_x = ∅`, the starting functional is a paired functional (Proposition 8.6 at
  `T = ∅`; tex 3705–3876, 4150) -/
  hlam0 : StartLamPinned Q.pre

attribute [instance] AddressPackage.dec

namespace AddressPackage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI)

/-- **The primitive coordinate of the address**, the value at `0` of the limit chain in
`F = Frac Λ` (tex 4153, 4185–4193). Kind: definition. -/
def uPrimG : FractionRing Lambda := A.Q.pre.limV U hU A.Q.hG 0

/-- **Its `t`-expansion is `u_{prim,x}`** (tex 4153). Kind: PROVED (`GenuineStageSTURS.hprim`). -/
theorem uPrimG_isTExpansion : IsTExpansion A.uPrimG (D.uPrim F x) := A.Q.hprim

/-- **`u_{prim,x}` determines the primitive coordinate**: any element of `Frac Λ` with
`t`-expansion `u_{prim,x}` is `uPrimG`. Kind: PROVED (`IsTExpansion.unique_left`). -/
theorem uPrimG_unique {u : FractionRing Lambda} (hu : IsTExpansion u (D.uPrim F x)) :
    u = A.uPrimG :=
  hu.unique_left A.uPrimG_isTExpansion

/-- **The indices are finite** (tex 4142–4146). Kind: PROVED. -/
theorem finite_ι : Finite A.P.ι := A.hpidx

/-- **The support is pinned** (`StagedSupportPinned`; tex 4470–4472), for a moving character with
exact moving supports. Kind: PROVED. -/
theorem pinned (hex : ∀ i, Ψ.C.Sr (Ψ.r i) = placesOf C.K (Ψ.r i : ℤ)) :
    StagedSupportPinned A.P A.S₁ :=
  stagedSupportPinned_of_genuine_exactSr Ψ hex A.P A.hS₁ A.hsub

/-- **Retained models of every support exist along `U`** (tex 4391–4406, 4453–4648): the pins of the
package give the pinned support, finitely many indices and distinct chain places, the side
conditions of `retainedModelsExist_staged_of_pinned_all` (the flatness and the finiteness of the
terms from the pinned support), so with the named prints and the companion fact the package's
presentation has retained models of
`stagedCx P s (chainT P.pidx n)` for every `n` and every `U`-large set of positive stages.
Kind: PROVED from the named prints. -/
theorem retainedModelsExist
    (h410 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_4_10_totallyComplex)
    (h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex)
    (h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (hcomp : CompanionFact D) (hex : ∀ i, Ψ.C.Sr (Ψ.r i) = placesOf C.K (Ψ.r i : ℤ))
    (n : ℕ) (G' : Set ℕ) (hpos : ∀ s ∈ G', 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G') :
    RetainedModelsExist (stagedCx A.P) A.P.pidx n G' U := by
  have : Finite A.P.ι := A.hpidx
  have hpin := A.pinned hex
  exact retainedModelsExist_staged_of_pinned_all A.P h410 h51 h28 h23 hlcd hloc hglob A.hpl hcomp.1
    hpin n G' U hpos hG (fun s _ _ m => KummerFree.stagedCx_flat_of_pinned A.P hpin s _ m)
    (fun s _ _ m => stagedCx_finite_of_pinned A.P hloc hglob hlcd A.hpl hcomp.1 hpin s _ m)

end AddressPackage

/-! ### The family package and the package -/

/-- **The genuine Selmer data of one final family, as data** (tex 2720–2760, 3500–3702): one
nonprincipal ultrafilter, one genuine moving character with exact moving supports, and the address
package at every address. Kind: definition (data). -/
structure FamilyPackage {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (C : TateCoef (Ecurve ℓ))
    (D : RCData ℓ) (F : Family) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) : Type 1 where
  /-- the family's ultrafilter (tex 4401–4406) -/
  U : Ultrafilter ℕ
  /-- it is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- the family's genuine moving character (tex 3500–3702) -/
  Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q
  /-- its moving supports are exactly the places above the moving primes (tex 2729–2731) -/
  hex : ∀ i, Ψ.C.Sr (Ψ.r i) = placesOf C.K (Ψ.r i : ℤ)
  /-- the address packages -/
  addr : ∀ x : Addr F.b, AddressPackage C D F x Ψ U hU h28 hI

/-- **The genuine Selmer package of `W`**: the shared staged objects of every post leaf, chosen once
(tex 2589–2593, 4142–4194, 4385–4451). Kind: definition (data). -/
structure GenuineSelmerPackage {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ) : Type 1 where
  /-- PRINT (paraphrased): Milne, *Arithmetic Duality Theorems*, I.2.8 (tex 3470–3487) -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 (tex 3470–3480) -/
  iwasawa : IwasawaGenerators
  /-- the coefficient datum (tex 2747–2781) -/
  C : TateCoef (Ecurve ℓ)
  /-- the family packages -/
  fam : ∀ Co Ce : ℤ, ∀ F : Family, W.toRCData.FinalFamilyAt Co Ce F →
    FamilyPackage C W.toRCData F milne iwasawa

namespace GenuineSelmerPackage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- The address package of `pkg` at an address of a final family. Kind: definition. -/
abbrev at_ (pkg : GenuineSelmerPackage W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) :
    AddressPackage pkg.C W.toRCData F x (pkg.fam Co Ce F hF).Ψ (pkg.fam Co Ce F hF).U
      (pkg.fam Co Ce F hF).hU pkg.milne pkg.iwasawa :=
  (pkg.fam Co Ce F hF).addr x

/-- **The package gives the common-coordinate leaf** (tex 4142–4194, 4385–4451): introduce the
existentials of `CommonCoordinateInputsGenuineSR` by the package's fields. Kind: PROVED. -/
theorem toGenuineSR (pkg : GenuineSelmerPackage W) :
    CommonCoordinateInputsGenuineSR W.toRCData where
  elliptic := inferInstance
  milne := pkg.milne
  iwasawa := pkg.iwasawa
  chains := ⟨pkg.C, fun Co Ce F hF =>
    ⟨(pkg.fam Co Ce F hF).U, (pkg.fam Co Ce F hF).hU, (pkg.fam Co Ce F hF).Ψ, fun x =>
      ⟨(pkg.at_ hF x).P, (pkg.at_ hF x).dec, (pkg.at_ hF x).Gs, (pkg.at_ hF x).I,
        ⟨(pkg.at_ hF x).Q⟩⟩⟩⟩

/-- **The package gives the current common-coordinate leaf** `CommonCoordinateInputsNF`
(tex 4142–4194). Kind: PROVED. -/
theorem toNF (pkg : GenuineSelmerPackage W) : CommonCoordinateInputsNF W.toRCData :=
  commonCoordinateInputsNF_of_genuineSR pkg.toGenuineSR

/-- **(4.7) from the package** (tex 4142–4194). Kind: PROVED. -/
theorem commonCoordinateTarget (pkg : GenuineSelmerPackage W) : CommonCoordinateTarget W.toRCData :=
  commonCoordinateTarget_of_genuineSR pkg.toGenuineSR

end GenuineSelmerPackage

end ZInQ.Contrib.OneProof.GenuineSelmer
