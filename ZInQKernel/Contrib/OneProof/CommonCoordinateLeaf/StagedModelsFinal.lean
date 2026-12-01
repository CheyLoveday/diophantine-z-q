import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StagedModelsAssembly
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeStaged

/-!
# Retained models of the staged support complexes for the genuine moving character

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451), Lemma
`ex:limits-residual-bound` (tex 4453–4648), the Kummer conditions (tex 2743–2760, 3413–3468), the
support of tex 4470–4472 and the chain data of tex 4142–4146.

The flatness of the staged terms (`KummerFree.stagedCx_flat_of_pinned`: the Kummer
old-condition terms are free over the stage rings) discharges the last structural input of
`retainedModelsExist_staged_genuine_of_flat`:

* **`retainedModelsExist_staged_genuine`** (PROVED from the named prints): for a staged
  presentation over a genuine moving character with exact moving supports, with
  `S₀ s ⊆ S₁ ∪ Sr s` (`S₁` finite), the companion fact, every index relaxed at some step and
  distinct chain places, `RetainedModelsExist (stagedCx P) P.pidx n G' U`;
* **`retainedModelsExist_staged_genuine_e2`** (PROVED from the named prints): the same with `k < 0`
  and the distinct chain places taken from lane E2's chain inputs;
* **`exists_genuine_retainedModelsExist_staged`** (PROVED from the named prints): from the
  companion fact alone there is a genuine moving character over `ℚ(√k)` with exact moving
  supports for which every staged presentation as above has retained models.

The prints are Milne ADT I.2.1, I.2.3, I.2.8, I.4.10, I.4.15, I.5.1 and the local cohomological
dimension, by their names in the tree. Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.ChebFD.C10 (Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3E1RingClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b}

/-- **Target: retained models of the full support for the genuine moving character**
(tex 4391–4406, 4453–4648, 4470–4472, 4142–4146). For a staged presentation over a genuine
moving character with exact moving supports, with `S₀ s ⊆ S₁ ∪ Sr s` (`S₁` finite), the
companion fact (giving `k < 0`), every index relaxed at some step (giving finitely many indices)
and distinct chain places: retained models of `stagedCx P s (chainT P.pidx n)` of one rank tuple
exist on a `U`-large subset of `G'`. Kind: PROVED from the named prints. -/
theorem retainedModelsExist_staged_genuine (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcomp : CompanionFact D) (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf C.K (G.r i : ℤ))
    (P : StagedPresentation C D Fam x G.toFamily) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, P.S₀ s ⊆ S₁ ∪ G.toFamily.Sr s)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hpl : Function.Injective P.pl)
    (n : ℕ) (G' : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G', 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G') :
    RetainedModelsExist (stagedCx P) P.pidx n G' U := by
  have : Finite P.ι := finite_ι_of_pidx P hpidx
  have hpin := stagedSupportPinned_of_genuine_exactSr G hex P hS₁ hsub
  exact retainedModelsExist_staged_genuine_of_flat h410 h51 h28 h23 hlcd hloc hglob hcomp G hex P
    hS₁ hsub hpidx hpl n G' U hpos hG
    (fun s _ _ m => KummerFree.stagedCx_flat_of_pinned P hpin s _ m)

/-- **The same with the side conditions from lane E2's chain inputs** (tex 2920–2921, 4142–4146):
`k < 0` and the distinct chain places come from `I : E2ChainInputsS P t`, the finiteness of the
indices from `hpidx`. Kind: PROVED from the named prints. -/
theorem retainedModelsExist_staged_genuine_e2 (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf C.K (G.r i : ℤ))
    (P : StagedPresentation C D Fam x G.toFamily) {t : ℕ} (I : E2ChainInputsS P t)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, P.S₀ s ⊆ S₁ ∪ G.toFamily.Sr s)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p)
    (n : ℕ) (G' : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G', 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G') :
    RetainedModelsExist (stagedCx P) P.pidx n G' U := by
  have : Finite P.ι := finite_ι_of_pidx P hpidx
  have hpin := stagedSupportPinned_of_genuine_exactSr G hex P hS₁ hsub
  exact retainedModelsExist_staged_genuine_of_flat_e2 h410 h51 h28 h23 hlcd hloc hglob G hex P I
    hS₁ hsub hpidx n G' U hpos hG
    (fun s _ _ m => KummerFree.stagedCx_flat_of_pinned P hpin s _ m)

/-- **Target: retained models for the companion-only genuine moving character**
(tex 2595–2603, 3500–3702, 4391–4406, 4453–4648, 4470–4472): from the companion fact alone (no
common-coordinate field) there are a square root `s` of `k` and a genuine moving character `G`
over `ℚ(s)` with exact moving supports such that, for every coefficient datum over `ℚ(s)` and
every staged presentation over `G` with `S₀ s' ⊆ S₁ ∪ Sr s'` (`S₁` finite), every index relaxed at
some step and distinct chain places, retained models of the full support exist on a `U`-large
subset. Kind: PROVED from the named prints. -/
theorem exists_genuine_retainedModelsExist_staged (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcomp : CompanionFact D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ (s : Qbar) (_ : s ^ 2 = algebraMap ℚ Qbar D.kfin)
      (G : GenuineFamilyMovingCharacter (quadField s) ℓ F.Q),
      (∀ i, (G.I i).sqrtD = s ∧ (G.I i).D = D.kfin) ∧
      (∀ i, G.C.Sr (G.r i) = placesOf (quadField s) (G.r i : ℤ)) ∧
      ∀ (S : Set (HeightOneSpectrum (𝓞 (quadField s))))
        (e : AlgebraicClosure (quadField s) ≃ₐ[ℚ] ZInQ.Manuscript.RC.PrintsArith.Qbar)
        [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion (quadField s) S
          ((Ecurve ℓ).baseChange (quadField s))]
        {x : Addr F.b}
        (P : StagedPresentation (TateCoef.mk (E := Ecurve ℓ) (quadField s) S e) D F x G.toFamily)
        {S₁ : Set (HeightOneSpectrum (𝓞 (quadField s)))}, S₁.Finite →
        (∀ s', P.S₀ s' ⊆ S₁ ∪ G.toFamily.Sr s') →
        (∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) → Function.Injective P.pl →
        ∀ (n : ℕ) (G' : Set ℕ) (U : Ultrafilter ℕ), (∀ s' ∈ G', 0 < s') →
          (∀ᶠ s' in (U : Filter ℕ), s' ∈ G') → RetainedModelsExist (stagedCx P) P.pidx n G' U := by
  obtain ⟨s, hs, G, hI, -, hex⟩ :=
    exists_genuineFamilyMovingCharacter_exactSrC hcomp hS2N hF (subset_refl _) hS hcm hℓ hT
  exact ⟨s, hs, G, hI, hex, fun S e _ x P S₁ hS₁ hsub hpidx hpl n G' U hpos hG =>
    retainedModelsExist_staged_genuine (C := TateCoef.mk (E := Ecurve ℓ) (quadField s) S e)
      h410 h51 h28 h23 hlcd hloc hglob hcomp G hex P hS₁ hsub hpidx hpl n G' U hpos hG⟩

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf
