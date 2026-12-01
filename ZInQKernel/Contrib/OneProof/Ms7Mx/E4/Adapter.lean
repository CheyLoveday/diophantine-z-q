import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Genuine
import ZInQKernel.Contrib.OneProof.Ms7E9.BaseZero.Local

/-!
# The adapter to the base-zero inputs, and satisfiability (Lemma 8.8, the stage maps)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3904–3986), (5.7c) (tex 5315–5335) and the support
of the Kummer complex (tex 4005–4018).

* `smOfAddress` (the adapter): at an address package `A` at the address `0`, the genuine stage
  maps have exactly the type of the field `sm` of `Ms7E9.BaseZeroInputs4L`, i.e.
  `StageMapsInput A.Q C.K S hFull`, under `haveI := isElliptic_curveOver …`. At the address `0`,
  `h_0 = 1` (`family_h_zero`).
* `stageKummerSupport_union`: if `P_K ⊆ S₀ s` at the retained stages, then
  `S = P_K ∪ (places of the chain)` satisfies `StageKummerSupport`. The inclusion `P_K ⊆ S₀ s` is not
  derivable from the consumed data: it is the supplier condition `PkInStageSupport`
  (`Support.lean`), discharged where the stage supports are built, e.g. from a support text
  `S₀ s = placesTwoN ∪ …` (`pkInStageSupport_of_superset`, `LevelGuard.lean`).
* `chainKummerUnramified_of`: the hypothesis (c2) at the places of the chain follows from the
  local statement at the places outside `P_K`, since the places of the chain lie outside
  `S₀ s ⊇ P_K` (`P.hw`). This unguarded route is superseded by the guarded leaf of `GoodOdd.lean`
  (`KummerUnramifiedGoodOdd` with `ChainGoodOdd`), whose form matches the print.

Kinds: definitions and PROVED; one hypothesis predicate (`KummerUnramifiedOffPk`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms3StageMaps (StageMapsInput)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-! ### Satisfiability of the hypotheses -/

section Sat

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The support `P_K ∪ (places of the chain)` satisfies route B's condition** when
`P_K ⊆ S₀ s` at the retained stages. PROVED. -/
theorem stageKummerSupport_union (G : Set ℕ) (hPk0 : ∀ s ∈ G, P.Pk ⊆ P.S₀ s) :
    StageKummerSupport P (P.Pk ∪ Set.range P.pl) G := by
  intro s hs
  refine ⟨Set.subset_union_left, ?_, fun j => Set.mem_union_right _ ⟨j, rfl⟩⟩
  rintro v (hv | hv)
  · exact Set.mem_union_left _ (hPk0 s hs hv)
  · exact Set.mem_union_right _ hv

variable {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n))

/-- Hypothesis predicate (edition 2; superseded by the guarded `KummerUnramifiedGoodOdd` with
`ChainGoodOdd`, `GoodOdd.lean`, whose form matches the print, Milne, *Abelian Varieties* (1986),
Cor. 20.8). **The `2`-adic Kummer cocycles of the local points are unramified at every place
outside `P_K`** (the places above `2N`). -/
def KummerUnramifiedOffPk : Prop :=
  ∀ q, q ∉ P.Pk → TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull q

/-- **The hypothesis (c2) at the places of the chain** from the local statement outside `P_K`:
the places of the chain lie outside `S₀ s ⊇ P_K`. PROVED. -/
theorem chainKummerUnramified_of {s₀ : ℕ} (hPk0 : P.Pk ⊆ P.S₀ s₀)
    (hleaf : KummerUnramifiedOffPk P hFull) : ChainKummerUnramified P hFull :=
  fun j => hleaf (P.pl j) fun h => P.hw s₀ j (hPk0 h)

end Sat

/-! ### The adapter -/

section Adapter

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The genuine stage maps at the type of the field `sm` of `Ms7E9.BaseZeroInputs4L`**
(tex 3951–3968, 5315–5335): over an address package at the address `0`, for a Kummer support
`S` with route B's condition and the hypothesis (c2) at the places of the chain. Definition. -/
def smOfAddress (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (S : Set (HeightOneSpectrum (𝓞 C.K)))
    (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n))
    (hSupp : StageKummerSupport A.P S A.Gs) (hleaf : ChainKummerUnramified A.P hFull) :
    haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    StageMapsInput A.Q C.K S hFull :=
  genuineStageMaps A.Q (family_h_zero F) hSupp hleaf

/-- **The adapter's maps are induced by genuine maps of Selmer data** (lane E4's predicate).
PROVED. -/
theorem smOfAddress_fromSelData (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (S : Set (HeightOneSpectrum (𝓞 C.K)))
    (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n))
    (hSupp : StageKummerSupport A.P S A.Gs) (hleaf : ChainKummerUnramified A.P hFull) :
    StageMapsFromSelDataMx (smOfAddress A S hFull hSupp hleaf) :=
  stageMapsFromSelData_genuine A.Q (family_h_zero F) hSupp hleaf

end Adapter

end ZInQ.Contrib.OneProof.Ms7Mx.E4
