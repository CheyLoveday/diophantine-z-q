import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StageCoefS
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StagedIsotropy
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StageTrace

/-!
# The stage objects of the start pin at a chain address (S2-chain, lane a3-iii)

Manuscript `diophantine_zq.tex`: the global trace on the cone of the Weil cup-product pair data,
closed and inducing `H³ ≅ A_s` (tex 3750–3752, 3820–3831, 3980–3981), at a chain address on the
staged `C_∅` (tex 3765–3767, 4142–4166); Nekovář, *Selmer complexes*, 5.3.1.1, 6.3.1.

For a staged presentation `P` (SV2's `stagedFrame P`):

* `hasRootsOfUnity_mono`, **`cycS_inflMap`** (PROVED): roots of unity of `K_{S₀}` lie in `K_S`,
  and the cyclotomic character commutes with the inflation `G_{K,S} → G_{K,S₀}` (`resUnr_comp`,
  `resAbs_apply_coe`);
* `presPrimeS_mem`, `presPrimeS_bijective` (PROVED): the places of the staged presentation are
  the places of `P.S s` (the chain places are distinct and new);
* **`stageTraceS P … s I`** (definition), `stageTraceS_closed`, `stageTraceS_inducesIsoH3`
  (PROVED): the trace on degree three of `Cone(pairDS P s I).resE` (a1-T's construction through
  `stageConeInputS`);
* **`stagePinS P …`** (definition): `StagePinS P s` at every stage, with a1-I's
  `stagedIsotropy` (CP-I4); `stagePinS_nonempty` (PROVED, rule 7) at every `s`, `s = 1` included.

Inputs: the counted `hPT`, `hGD`, `hML`; the support facts `hK`, `hfin`, `h2`, `hpl` (discharged at
the headline's chain slots in `ChainPinNV.lean`). Instances: local only. Kinds: definitions and
PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.OneProof.Ms7Mx.E6 ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### Roots of unity under a change of support -/

section Cyc

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  {N : ℕ} [NeZero N]

omit [NumberField K] [NeZero N] in
/-- **Roots of unity of `K_{S₀}` lie in `K_S`** for `S₀ ⊆ S`. PROVED. -/
theorem hasRootsOfUnity_mono (h : S₀ ⊆ S) (hμ₀ : HasRootsOfUnity K S₀ N) :
    HasRootsOfUnity K S N := by
  obtain ⟨ζ, hζ⟩ := hμ₀
  have hK : IsPrimitiveRoot ((ζ : KS K S₀) : AlgebraicClosure K) N :=
    hζ.map_of_injective (f := (IntermediateField.val (unramifiedOutside K S₀)).toRingHom)
      (RingHom.injective _)
  refine ⟨⟨(ζ : AlgebraicClosure K), unramifiedOutside_mono K h ζ.2⟩, ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective
    (f := (IntermediateField.val (unramifiedOutside K S)).toRingHom) hK (RingHom.injective _)

/-- **The cyclotomic character commutes with inflation** (`G_{K,S} → G_{K,S₀}`). PROVED. -/
theorem cycS_inflMap (h : S₀ ⊆ S) (hμ₀ : HasRootsOfUnity K S₀ N) (hμ : HasRootsOfUnity K S N)
    (g : GKS K S) : cycS hμ₀ (inflMap K h g) = cycS hμ g := by
  obtain ⟨σ, rfl⟩ := resAbs_surjective K S g
  have e : inflMap K h (resAbs K S σ) = resAbs K S₀ σ := by
    change resUnrCont K h (resAbs K S σ) = _
    rw [resUnrCont_apply, resUnr_comp]
  rw [e]
  obtain ⟨ζ, hζ⟩ := id hμ₀
  let ζ' : KS K S := ⟨(ζ : AlgebraicClosure K), unramifiedOutside_mono K h ζ.2⟩
  have hK : IsPrimitiveRoot ((ζ : KS K S₀) : AlgebraicClosure K) N :=
    hζ.map_of_injective (f := (IntermediateField.val (unramifiedOutside K S₀)).toRingHom)
      (RingHom.injective _)
  have hζ' : ζ' ^ N = 1 := Subtype.ext (by
    change ((ζ : KS K S₀) : AlgebraicClosure K) ^ N = 1
    exact hK.pow_eq_one)
  have h1 := congrArg (fun y : KS K S₀ => (y : AlgebraicClosure K))
    (cycS_spec hμ₀ (resAbs K S₀ σ) hζ.pow_eq_one)
  have h2 := congrArg (fun y : KS K S => (y : AlgebraicClosure K))
    (cycS_spec hμ (resAbs K S σ) hζ')
  simp only [galS, resAbs_apply_coe, SubmonoidClass.coe_pow] at h1 h2
  have h3 : ((ζ : KS K S₀) : AlgebraicClosure K) ^ ((cycS hμ₀ (resAbs K S₀ σ) : (ZMod N)ˣ) :
      ZMod N).val = ((ζ : KS K S₀) : AlgebraicClosure K) ^ ((cycS hμ (resAbs K S σ) :
      (ZMod N)ˣ) : ZMod N).val := h1.symm.trans h2
  have h4 := hK.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h3
  exact Units.ext (ZMod.val_injective N h4)

omit [NumberField K] [NeZero N] in
/-- `μ_{2^∞} ⊆ K_S` from `μ_{2^∞} ⊆ K_{S₀}`. PROVED. -/
theorem hasTwoPowerRoots_mono (h : S₀ ⊆ S) [H : HasTwoPowerRoots K S₀] : HasTwoPowerRoots K S :=
  ⟨fun n => hasRootsOfUnity_mono h (H.roots n)⟩

end Cyc

/-! ### The trace at a chain address -/

section Trace

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- The places of the staged presentation lie in `P.S s`. PROVED. -/
theorem presPrimeS_mem (s : ℕ) (w : Places C.K (P.S₀ s) ⊕ (P.ι × Bool)) :
    presPrime C.K (P.S₀ s) (P.S s) (P.place s) w ∈ P.S s := by
  rcases w with v | j
  · exact P.hS s v.2
  · exact (P.place s j).2

omit [(Ecurve ℓ).IsElliptic] in
/-- **The places of the staged presentation are the places of `P.S s`** (the chain places are
distinct and outside `S₀`). PROVED. -/
theorem presPrimeS_bijective (hpl : Function.Injective P.pl) (s : ℕ) :
    Function.Bijective (fun w => (⟨presPrime C.K (P.S₀ s) (P.S s) (P.place s) w,
      presPrimeS_mem P s w⟩ : Places C.K (P.S s))) := by
  refine ⟨?_, fun v => ?_⟩
  · rintro (v | j) (v' | j') h
    · have h' : v.1 = v'.1 := congrArg (fun p : Places C.K (P.S s) => p.1) h
      exact congrArg Sum.inl (Subtype.ext h')
    · have h' : v.1 = P.pl j' := congrArg (fun p : Places C.K (P.S s) => p.1) h
      exact absurd (h' ▸ v.2 : P.pl j' ∈ P.S₀ s) (P.hw s j')
    · have h' : P.pl j = v'.1 := congrArg (fun p : Places C.K (P.S s) => p.1) h
      exact absurd (h'.symm ▸ v'.2 : P.pl j ∈ P.S₀ s) (P.hw s j)
    · have h' : P.pl j = P.pl j' := congrArg (fun p : Places C.K (P.S s) => p.1) h
      exact congrArg Sum.inr (hpl h')
  · rcases v.2 with hv | ⟨j, hj⟩
    · exact ⟨Sum.inl ⟨v.1, hv⟩, rfl⟩
    · exact ⟨Sum.inr j, Subtype.ext hj⟩

attribute [local instance] SlotView.alphaDS_isOpenKer SlotView.mcoefDSModule
  SlotView.mcoefDSSMulComm SlotView.mcoefDSContinuousConstSMul SlotView.mcoefDSFree
  SlotView.famXDS_continuousSMul SlotView.famXDS_free SlotView.tateDSModule
  SlotView.tateDSSMulComm SlotView.tateDSContinuousConstSMul

variable (hPT : PoitouTateH2Tail)
  (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
  (hK : IsTotallyComplex C.K) (hfin : ∀ s, (P.S s).Finite)
  (h2 : ∀ s (v : HeightOneSpectrum (𝓞 C.K)), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S s)
  (hpl : Function.Injective P.pl)

/-- **The cone trace input of the stage `s` at a chain address** (definition). -/
def stageConeInputSP (s : ℕ) (hs : 0 < s) :
    ConeTraceInput (resS (StageRing s) (GKS C.K (P.S s))
      (presGv C.K (P.S₀ s) (P.S s) (P.place s)) (presLoc C.K (P.S₀ s) (P.S s) (P.place s))
      (tateDS P s s)) :=
  haveI : HasTwoPowerRoots C.K (P.S₀ s) :=
    hasTwoPowerRoots_of_fullTwoTorsion C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K)
  haveI : HasTwoPowerRoots C.K (P.S s) := hasTwoPowerRoots_mono (P.hS s)
  stageConeInputS C.K (P.S s) (P.hS s) s (hmuS P s s) (HasTwoPowerRoots.roots s)
    (cycS_inflMap (P.hS s) (hmuS P s s) (HasTwoPowerRoots.roots s)) hPT hGD hK (hfin s) (h2 s) hs
    (presPrime C.K (P.S₀ s) (P.S s) (P.place s)) (presPrimeS_mem P s) (presPrimeS_bijective P hpl s)

/-- The truncated pair data at a chain address (`pairDS P s I` is its `toSelPairData`). -/
abbrev stagePairTruncS (s : ℕ) (I : IsoS P s) :=
  genuinePairDataTrunc (StageRing s) (GKS C.K (P.S s))
    (presGv C.K (P.S₀ s) (P.S s) (P.place s)) (presLoc C.K (P.S₀ s) (P.S s) (P.place s))
    (betaDS P s s) (betaDS_smul P s s) (betaDS_continuous P s s) (presCondDS P s) (condsES P s) I

/-- The stage trace at a chain address, `s > 0` (definition). -/
def stageTraceSPos (s : ℕ) (I : IsoS P s) (hs : 0 < s) :
    ↑((coneCx (pairDS P s I).resE).X 3) →ₗ[StageRing s] StageRing s :=
  (stagePairTruncS P s I).trT
    ((stageConeInputSP P hPT hGD hK hfin h2 hpl s hs).trace (stageRing_baer s))
    ((stageConeInputSP P hPT hGD hK hfin h2 hpl s hs).trace_closed (stageRing_baer s))

/-- **The stage trace at a chain address** (definition; zero at the zero ring `s = 0`). -/
def stageTraceS (s : ℕ) (I : IsoS P s) :
    ↑((coneCx (pairDS P s I).resE).X 3) →ₗ[StageRing s] StageRing s :=
  if hs : 0 < s then stageTraceSPos P hPT hGD hK hfin h2 hpl s I hs else 0

/-- **It is closed** (`StagePinS.htr`). PROVED. -/
theorem stageTraceS_closed (s : ℕ) (I : IsoS P s) (y : ↑((coneCx (pairDS P s I).resE).X 2)) :
    stageTraceS P hPT hGD hK hfin h2 hpl s I (((coneCx (pairDS P s I).resE).d 2 3 rfl) y) = 0 := by
  unfold stageTraceS
  by_cases hs : 0 < s
  · simp only [hs, ↓reduceDIte]
    exact (stagePairTruncS P s I).trT_kills _ _ y
  · simp only [hs, ↓reduceDIte]
    rfl

/-- **It induces `H³ ≅ StageRing s`** (`StagePinS.hiso`). PROVED. -/
theorem stageTraceS_inducesIsoH3 (s : ℕ) (I : IsoS P s) :
    InducesIsoH3 (stageTraceS P hPT hGD hK hfin h2 hpl s I) := by
  unfold stageTraceS
  by_cases hs : 0 < s
  · simp only [hs, ↓reduceDIte]
    exact inducesIsoH3_trT (stagePairTruncS P s I) _ _
      ((stageConeInputSP P hPT hGD hK hfin h2 hpl s hs).trace_inducesIsoH3 (stageRing_baer s))
  · simp only [hs, ↓reduceDIte]
    obtain rfl : s = 0 := by omega
    have := stageRing_zero_subsingleton
    refine ⟨fun z _ _ => ⟨0, (Module.subsingleton (StageRing 0) _).elim _ _⟩,
      ⟨0, map_zero _, Subsingleton.elim _ _⟩⟩

/-- **The stage objects of the start pin at a chain address** (definition): a1-I's staged
isotropy and the stage trace. -/
def stagePinS (hML : MilneLocalDualityPrintLevelwiseSign) (s : ℕ) : StagePinS P s :=
  ⟨stagedIsotropy P hML s, stageTraceS P hPT hGD hK hfin h2 hpl s (stagedIsotropy P hML s),
    stageTraceS_closed P hPT hGD hK hfin h2 hpl s _,
    stageTraceS_inducesIsoH3 P hPT hGD hK hfin h2 hpl s _⟩

include hPT hGD hK hfin h2 hpl in
/-- **`StagePinS P s` is inhabited at every stage** (rule 7; in particular at `s = 1`, where the
untruncated isotropy is empty). PROVED. -/
theorem stagePinS_nonempty (hML : MilneLocalDualityPrintLevelwiseSign) (s : ℕ) :
    Nonempty (StagePinS P s) :=
  ⟨stagePinS P hPT hGD hK hfin h2 hpl hML s⟩

end Trace

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
