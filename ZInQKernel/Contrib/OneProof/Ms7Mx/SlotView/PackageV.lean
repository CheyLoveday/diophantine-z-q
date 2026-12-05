import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_EmptyChain_Package

/-!
# The companion package with views, and the current common-coordinate leaf

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; no chain when
`U_x = ∅`, tex 4150–4153), Lemma `ex:limits-inner-limit` (tex 4385–4451).

* `View.toChainValuesE` (definition): the chain values of a view: no step, the value `V.uPrim`,
  unit `1`;
* `commonCoordinateInputsNF_of_limitV`, **`GenuineSelmerPackageV.toNFV`** (PROVED): the reader
  `GenuineSelmerPackageE.toNF` on the package with views, through
  `commonCoordinateInputsNF_of_chainValuesE` (the inner-limit datum at a chain, as in the tree);
* **`W6hAddrDataVNB`**, **`w6hPkgVNB`** (definitions), `w6hPkgE_toNFNBV`,
  `w6hPkgE_movingTraceBoundNBV`, `w6hPkgE_presentationsNBV` (PROVED): the edition-B companion
  package with views and its readers.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

/-- **The chain values of a view** (tex 4150–4153): no step (`ps = []`), the value `V.uPrim`,
unit `ε = 1`; the corrected expansion from `htilde` with `η_x = 1`. Definition. -/
def View.toChainValuesE {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
    (V : View C D F x U hU) : ChainValuesE C D F x where
  hprime := V.hprime
  hgood := V.hgood
  ps := []
  hnd := List.nodup_nil
  hps := V.hU0.symm
  v _ := V.uPrim
  σ _ := 1
  h47 i hi := absurd hi (Nat.not_lt_zero i)
  hprim := V.hprim
  htildeE := ⟨1, fun _ => rfl, by
    rw [Units.val_one, map_one, one_mul,
      ZInQ.Contrib.OneProof.Ms5Final.etaF_eq_one_of_unusedAt_eq_empty V.hU0, one_mul,
      ← V.uTilde_eq]
    exact V.htilde⟩

/-- **The current leaf from the inner limit with views** (as
`commonCoordinateInputsNF_of_limitE`). PROVED. -/
theorem commonCoordinateInputsNF_of_limitV {ℓ : ℕ} {D : RCData ℓ}
    (h : CommonCoordinateInputsLimitV D) : CommonCoordinateInputsNF D := by
  obtain ⟨hE, C, hT⟩ := h
  refine commonCoordinateInputsNF_of_chainValuesE ⟨hE, C, fun Co Ce F hF x => ?_⟩
  obtain ⟨U, hU, hx⟩ := hT Co Ce F hF
  rcases hx x with h | h
  · exact h.map fun t => t.toChainValuesE
  · exact h.map fun t => t.toChainValuesE

/-- **The current common-coordinate leaf from the package with views** (as
`GenuineSelmerPackageE.toNF`). PROVED. -/
theorem GenuineSelmerPackageV.toNFV {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (pkg : GenuineSelmerPackageV W) : CommonCoordinateInputsNF W.toRCData :=
  commonCoordinateInputsNF_of_limitV pkg.toLimitV

section Data

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The address data with views** (as `W6hAddrDataENB`): at every address of every final family,
a slot with the view over `companionCoef`, `famU` and the family character `w6hFamΨNB`.
Definition. -/
abbrev W6hAddrDataVNB (W : WData ℓ) (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))] : Type 1 :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    AddrSlotV (companionCoef ℓ W.toRCData.kfin S) W.toRCData F x
      (w6hFamΨNB hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter famU famU_le h28 hI

/-- **The companion package with views** (as `w6hPkgENB`). Definition. -/
def w6hPkgVNB {W : WData ℓ} (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrDataVNB W hcomp hS2N hS hcm hℓ hT h28 hI S) : GenuineSelmerPackageV W where
  milne := h28
  iwasawa := hI
  C := companionCoef ℓ W.toRCData.kfin S
  fam := fun Co Ce F hF =>
    { U := famU
      hU := famU_le
      Ψ := (w6hFamΨNB hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter
      hex := w6hFamΨ_hexNB hcomp hS2N hF.1 hS hcm hℓ hT
      addr := addr Co Ce F hF }

variable {W : WData ℓ} {hcomp : CompanionFactSeven W.toRCData}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
  {hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {hcm : CMjInteger}
  {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
  [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]

/-- **The current common-coordinate leaf from the address data with views** (as
`w6hPkgE_toNFNB`). PROVED. -/
theorem w6hPkgE_toNFNBV (addr : W6hAddrDataVNB W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    CommonCoordinateInputsNF W.toRCData :=
  (w6hPkgVNB hcomp hS2N hS hcm hℓ hT h28 hI S addr).toNFV

variable {addr : W6hAddrDataVNB W hcomp hS2N hS hcm hℓ hT h28 hI S}

/-- The moving trace bound for the companion package with views (as
`w6hPkgE_movingTraceBoundNB`). PROVED. -/
theorem w6hPkgE_movingTraceBoundNBV
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) :
    PackageMovingTraceBoundV (w6hPkgVNB hcomp hS2N hS hcm hℓ hT h28 hI S addr)
      (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' hS hcm hℓ) :=
  fun _ _ _ hF i => (w6hFamΨNB hcomp hS2N hF.1 hS hcm hℓ hT).movingTraceBound hN i

/-- The presentations for the companion package with views (as `w6hPkgE_presentationsNB`).
PROVED. -/
theorem w6hPkgE_presentationsNBV :
    PackagePresentationsV (w6hPkgVNB hcomp hS2N hS hcm hℓ hT h28 hI S addr) :=
  fun _ _ _ hF i => (w6hFamΨNB hcomp hS2N hF.1 hS hcm hℓ hT).pres i

end Data

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
