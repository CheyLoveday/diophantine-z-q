import ZInQKernel.Contrib.OneProof.Ms4Repair.EmptyPackage
import ZInQKernel.Contrib.OneProof.Ms4Repair.Regular
import ZInQKernel.Contrib.OneProof.Ms4Address.Companion

/-!
# The address cores of the final theorem from the isolated statements

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892), Lemma
`ex:arith-common-coordinate` (tex 4142–4194; tex 4150: `U_x = ∅`), Lemma `ex:limits-inner-limit`
(tex 4385–4451) and tex 4470–4472.

The final theorem takes `core : CoreFamily …`: an address core (`AddrCore`: the address package
without the coordinate pins `hprim`, `hret`, `hnil`, which the base data `coordBase` closes) at
every `ℓ > 0`, `h`, admissible family carrying a character over the companion (`CharOver`), and
address. Here the cores are built on both sides:

* `addrCoreOf` (definition): at an address with an unused prime, over `stagedPresentationOf`,
  from the step data `StageChainInputs` and the orientation `σB` of the retained bases;
* `addrCoreEmpty` (definition): at an address with no unused prime, over `emptyPresentationOf`,
  from the step data, `σB` and the start pin;
* `CoreGaps` (data): at one `(ℓ, h)`, the inputs of both: the companion facts of the index datum,
  the primes of `2N` in its support and of `3ℓ` dividing `2N`, the Cai–Chen–Liu print over `K`,
  and per family and address `MovingConjInversion`, the step data, `σB`, and at the addresses with
  no unused prime the two places of the one index and the start pin;
* **`coreFamily_ofGaps`** (definition): `CoreFamily` from `CoreGaps` at every `(ℓ, h)`, `ℓ > 0`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Repair

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar CCLThm2_15AppliedWithUnits)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE GenuineFamilyMovingCharacterT)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam FullAnchor)

attribute [local instance] Classical.propDecidable

/-! ### The two cores -/

section Cores

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The address core at an address with an unused prime** (tex 3877–3892, 4142–4194,
4385–4451, 4470–4472). Definition. -/
def addrCoreOf {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} (I : PresentationInputs (D := D) (x := x) G)
    (M : ModelData I U)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin)
    (Qc : ChainGap I h28 hI M cp emb κ print hcf hrk)
    (σB : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ (Fin (M.r 3) ⊕ Unit)) :
    AddrCore C D F x G U hU h28 hI where
  P := stagedPresentationOf I
  Gs := M.Gs
  I := fun t _ => addrE2 I cp emb κ print hcf hrk t
  hgood := fun _ hq => goodAt_of_admissible I.hF I.hS2N I.hN hq
  hG := M.hG
  pre := Qc.toChains
  r := M.r
  RM := M.RM
  hmin := fun s h i => hmin_of_resRk _ (Qc.hpos s h) M.r (M.hr s h) i
  σB := σB
  S₁ := fixedSupport ℓ C (F.h x)
  hS₁ := fixedSupport_finite I.hS2N (Family.h_ne_zero I.hF x)
  hsub := pinned_sub I
  hpidx := finite_ι_of I
  hpl := stagedPresentationOf_hpl I
  hlam0 := startLamPinned_of_ne_nil _ (by
    change (unusedAt F x).toList ≠ []
    intro h
    exact (Finset.nonempty_iff_ne_empty.mp I.hU) (Finset.toList_eq_nil.mp h))

/-- **The address core at an address with no unused prime** (tex 3705–3876, 3877–3892, 4150,
4385–4451, 4470–4472). Definition. -/
def addrCoreEmpty {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} (I : EmptyInputs (D := D) (x := x) G)
    (M : ModelDataP (emptyPresentationOf I) U)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin)
    (Qc : StageChainInputs (emptyPresentationOf I) h28 hI genuineCochainsInjective_proved M.Gs
      (e2ProviderOnS (emptyPresentationOf I) (fun t _ => e2Empty I cp emb κ print hcf hrk t)))
    (σB : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ (Fin (M.r 3) ⊕ Unit))
    (start : StartLamPinned Qc.toChains) :
    AddrCore C D F x G U hU h28 hI where
  P := emptyPresentationOf I
  Gs := M.Gs
  I := fun t _ => e2Empty I cp emb κ print hcf hrk t
  hgood := fun _ hq => goodAt_of_admissible I.hF I.hS2N I.hN hq
  hG := M.hG
  pre := Qc.toChains
  r := M.r
  RM := M.RM
  hmin := fun s h i => hmin_of_resRk _ (Qc.hpos s h) M.r (M.hr s h) i
  σB := σB
  S₁ := fixedSupport ℓ C (F.h x)
  hS₁ := fixedSupport_finite I.hS2N (Family.h_ne_zero I.hF x)
  hsub := fun _ _ hv => hv
  hpidx := finite_ι_empty I
  hpl := emptyPresentationOf_hpl I
  hlam0 := start

/-- The empty core has no step. PROVED (`rfl`). -/
theorem addrCoreEmpty_ps {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} (I : EmptyInputs (D := D) (x := x) G)
    (M : ModelDataP (emptyPresentationOf I) U)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin)
    (Qc : StageChainInputs (emptyPresentationOf I) h28 hI genuineCochainsInjective_proved M.Gs
      (e2ProviderOnS (emptyPresentationOf I) (fun t _ => e2Empty I cp emb κ print hcf hrk t)))
    (σB : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ (Fin (M.r 3) ⊕ Unit))
    (start : StartLamPinned Qc.toChains) :
    (addrCoreEmpty (hU := hU) I M cp emb κ print hcf hrk Qc σB start).P.ps = [] :=
  rfl

end Cores

/-! ### The presentation inputs of a character over the companion -/

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {D : RCData ℓ}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar D.kfin))))}
  [HasFullTwoTorsion ↥(quadField (sqrtQbar D.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar D.kfin)))]
  {F : Family} {x : Addr F.b}

/-- **The presentation inputs at an address with an unused prime**, for a character over the
companion with exact moving supports (tex 2595–2603, 2720, 3500–3702, 4142–4146). Definition. -/
def charPresentationInputs (G : GenuineFamilyMovingCharacter
      (companionCoef ℓ D.kfin S).K ℓ F.Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf (companionCoef ℓ D.kfin S).K (G.r i : ℤ))
    (hcf : CompanionFact D) (hF : F.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S) (hℓ : 0 < ℓ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hU : (unusedAt F x).Nonempty) (hconj : MovingConjInversion G) :
    PresentationInputs (C := companionCoef ℓ D.kfin S) (D := D) (x := x) G where
  r := sqrtGen D.kfin
  hr := sqrtGen_sq D.kfin
  hgen := adjoin_sqrtGen D.kfin
  h2 := finrank_companion hcf.1
  htc := isTotallyComplex_companion hcf.1
  hF := hF
  hkS := hcf.2.2.2.2.1
  hS2N := hS2N
  hℓ := hℓ
  hN := hN
  hex := hex
  hU := hU
  hconj := hconj

/-- **The inputs of the empty presentation**, for a character over the companion with exact moving
supports (tex 2595–2603, 2720, 3500–3702, 4150). Definition. -/
def charEmptyInputs (G : GenuineFamilyMovingCharacter (companionCoef ℓ D.kfin S).K ℓ F.Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf (companionCoef ℓ D.kfin S).K (G.r i : ℤ))
    (hcf : CompanionFact D) (hF : F.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S) (hℓ : 0 < ℓ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (h0 : unusedAt F x = ∅) (hconj : MovingConjInversion G)
    (pp : PadPlaces (C := companionCoef ℓ D.kfin S) G x) :
    EmptyInputs (C := companionCoef ℓ D.kfin S) (D := D) (x := x) G where
  r := sqrtGen D.kfin
  hr := sqrtGen_sq D.kfin
  hgen := adjoin_sqrtGen D.kfin
  h2 := finrank_companion hcf.1
  htc := isTotallyComplex_companion hcf.1
  hF := hF
  hkS := hcf.2.2.2.2.1
  hS2N := hS2N
  hℓ := hℓ
  hN := hN
  hex := hex
  hU0 := h0
  hconj := hconj
  pad := pp.pad
  pad_ne := pp.pad_ne
  pad_out := pp.pad_out
  pad_one := pp.pad_one

end Inputs

end ZInQ.Contrib.OneProof.Ms4Repair
