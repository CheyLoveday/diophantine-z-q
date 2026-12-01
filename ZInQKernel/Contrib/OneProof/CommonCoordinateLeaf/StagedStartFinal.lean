import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StagedModelsFinal
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeSplit
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeResidual

/-!
# Starting states of the staged chains for the genuine moving character

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4406), the global and
local counts of Lemma `ex:limits-residual-bound` (tex 4519–4575) and the support of
tex 4470–4472.

`StartShape.exists_staged_st0_of_pinned_counts` gives the initial states of one shape for `C_∅`
from the pinned support, flat terms, the residual Kummer count and the splitting of the moving
primes. For the genuine moving character with exact moving supports:

* **`exists_staged_st0_genuine`** (PROVED from the named prints and the two named inputs
  `StagedKummerResidualCount P`, `MovingPrimesSplit G.toFamily`): the flatness (the Kummer
  old-condition terms are free), the pinned support, the finiteness of the chain indices and
  `k < 0` are discharged;
* **`exists_genuine_staged_st0`** (PROVED from the named prints and the local Kummer count
  `KummerFree.StagedLocalKummerCount P`, i.e. `#E^{(h)}(K_w)/2 = 2^{2+d_w}` at the places above
  `2N`):
  from the companion fact alone there is a genuine moving character over `ℚ(√k)` with exact moving
  supports whose moving primes split (`StartShape.movingPrimesSplit_toFamily`), for which every
  staged presentation as above has initial states of one shape.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.ChebFD.C10 (Qbar)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3E1RingClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b}

/-- **Initial states of one shape for the genuine moving character** (tex 4391–4406, 4519–4575):
for a staged presentation over a genuine moving character with exact moving supports, with
`S₀ s ⊆ S₁ ∪ Sr s` (`S₁` finite), the companion fact, every index relaxed at some step, distinct
chain places, the residual Kummer count and split moving primes, the chains have initial states
`CMState m₀ m₁ m₂ (stagedCx P s ∅) 0` of one shape at `U`-many stages of `G'`.
Kind: PROVED from the named prints and the two named inputs. -/
theorem exists_staged_st0_genuine (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcomp : CompanionFact D) (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf C.K (G.r i : ℤ))
    (P : StagedPresentation C D Fam x G.toFamily) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, P.S₀ s ⊆ S₁ ∪ G.toFamily.Sr s)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hpl : Function.Injective P.pl)
    (hK : StartShape.StagedKummerResidualCount P) (hsplit : StartShape.MovingPrimesSplit G.toFamily)
    (G' : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G', 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G')
    (z : ∀ s, (stagedCx P s ∅).X 1) (hz : ∀ s, (stagedCx P s ∅).d 1 2 rfl (z s) = 0)
    (lam : ∀ s, (stagedCx P s ∅).X 2 →ₗ[StageRing s] StageRing s)
    (hlam : ∀ s, lam s ∘ₗ (stagedCx P s ∅).d 1 2 rfl = 0) :
    ∃ m0 m1 m2 : ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G' ∧
      Nonempty (CMState m0 m1 m2 (stagedCx P s ∅) 0) := by
  have : Finite P.ι := finite_ι_of_pidx P hpidx
  have hpin := stagedSupportPinned_of_genuine_exactSr G hex P hS₁ hsub
  exact StartShape.exists_staged_st0_of_pinned_counts P h410 h51 h28 h23 hlcd hloc hglob hpl
    hcomp.1 hpin hK hsplit G' U hpos hG
    (fun s _ _ m => KummerFree.stagedCx_empty_flat_of_pinned P hpin s m) z hz lam hlam

/-- **Target: initial states for the companion-only genuine moving character**
(tex 2595–2603, 3500–3702, 4391–4406, 4519–4575): from the companion fact alone there are a
square root `s` of `k` and a genuine moving character `G` over `ℚ(s)` with exact moving supports
such that, for every coefficient datum over `ℚ(s)` and every staged presentation over `G` with
`S₀ s' ⊆ S₁ ∪ Sr s'` (`S₁` finite), every index relaxed at some step, distinct chain places and the
local Kummer count `#E^{(h)}(K_w)/2E^{(h)}(K_w) = 2^{2+d_w}` at the places above `2N`
(tex 4551–4556), the chains have initial states of one shape at `U`-many stages. The splitting of
the moving primes and the residual Kummer count are PROVED from the data. Kind: PROVED from the
named prints and `KummerFree.StagedLocalKummerCount P`. -/
theorem exists_genuine_staged_st0 (h410 : MilneADT_I_4_10_totallyComplex)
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
        KummerFree.StagedLocalKummerCount P →
        ∀ (G' : Set ℕ) (U : Ultrafilter ℕ), (∀ s' ∈ G', 0 < s') →
          (∀ᶠ s' in (U : Filter ℕ), s' ∈ G') →
          ∀ (z : ∀ n, (stagedCx P n ∅).X 1), (∀ n, (stagedCx P n ∅).d 1 2 rfl (z n) = 0) →
          ∀ (lam : ∀ n, (stagedCx P n ∅).X 2 →ₗ[StageRing n] StageRing n),
            (∀ n, lam n ∘ₗ (stagedCx P n ∅).d 1 2 rfl = 0) →
            ∃ m0 m1 m2 : ℕ, ∀ᶠ n in (U : Filter ℕ), n ∈ G' ∧
              Nonempty (CMState m0 m1 m2 (stagedCx P n ∅) 0) := by
  obtain ⟨s, hs, G, hI, -, hex, hdisc⟩ :=
    StartShape.exists_genuineFamilyMovingCharacter_exactSr_disc hcomp hS2N hF (subset_refl _) hS
      hcm hℓ hT
  refine ⟨s, hs, G, hI, hex, fun S e _ x P S₁ hS₁ hsub hpidx hpl hK G' U hpos hG z hz lam hlam =>
    ?_⟩
  have : Finite P.ι := finite_ι_of_pidx P hpidx
  have hpin := stagedSupportPinned_of_genuine_exactSr
    (C := TateCoef.mk (E := Ecurve ℓ) (quadField s) S e) G hex P hS₁ hsub
  exact StartShape.exists_staged_st0_of_pinned_genuine G P h410 h51 h28 h23 hlcd hloc hglob hpl
    hcomp.1 hpin (KummerFree.stagedKummerResidualCount_of_localCount P hK) (fun i => (hI i).1)
    hdisc G' U hpos hG
    (fun n _ _ m => KummerFree.stagedCx_empty_flat_of_pinned P hpin n m) z hz lam hlam

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf
