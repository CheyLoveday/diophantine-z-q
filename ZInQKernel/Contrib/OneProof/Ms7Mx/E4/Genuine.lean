import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Chain
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StagePin

/-!
# Genuine stage comparisons for `StageMapsInput` (Lemma 8.8, the stage maps)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3904–3986) and the comparison (5.7c)
(tex 5315–5335).

The stage comparison `ιₛ : C_K ⊗ ℤ/2^s → (fibre t = 0 of the stage Selmer cone)` is built at
every retained stage from genuine cochain maps:

* inflation from `G_{K,S}` to `G_{K,S s}` with the coefficient map `y ↦ 1 ⊗ (y mod 2^s)`;
* the Kummer conditions at the places above `2N`, the full conditions at the other old places;
* the unramified conditions at the places of the chain.

It is the chain map of a genuine map of Selmer data, so it satisfies lane E4's predicate,
restated here as `StageMapsFromSelDataMx`.

Hypotheses:
* `StageKummerSupport` (route B): `P_K ⊆ S ⊆ S s`, with the places of the chain in `S`.
  With the chain places outside `S`, no genuine map is a strict map of Selmer data: the
  unramified condition is a 2-term complex.
* `ChainKummerUnramified`: the hypothesis (c2) at the places of the chain (supplied by the guarded
  leaf `KummerUnramifiedGoodOdd` and the guard `ChainGoodOdd`, `GoodOdd.lean`).

At the address `0`, `h_0 = 1` is automatic (`Family.h_zero`).

Kinds: definitions and PROVED; two hypothesis predicates.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx SelData.bc Rz stageFibreData selBcEquiv)
open ZInQ.Contrib.OneProof.Ms3StageMaps (StageMapsInput)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-! ### The zero map of Selmer data -/

section Zero

variable {R : Type} [CommRing R]

/-- The zero chain map. Definition. -/
def zeroGHomE4 (X Y : GCx R) : GHom X Y where
  f _ _ _ := 0
  comm _ _ _ _ _ _ _ _ x := by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **The zero map of Selmer data** (used at the stage `0`, over the zero ring `ℤ/2⁰`).
Definition. -/
def SelDataHom.zero (D D' : SelData R) : SelDataHom D D' where
  φG := zeroGHomE4 _ _
  φU := zeroGHomE4 _ _
  φL := zeroGHomE4 _ _
  κ := zeroGHomE4 _ _
  hι _ _ _ _ := by
    change D'.ι.f _ _ _ 0 = 0
    exact map_zero _
  hres _ _ _ _ := by
    change D'.res.f _ _ _ 0 = 0 + D'.ι.f _ _ _ 0
    rw [map_zero, map_zero, zero_add]

end Zero

/-! ### The genuine stage maps -/

section Genuine

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
variable (P S) in
/-- Hypothesis predicate (route B; tex 4005–4018, 5315–5318). **The Kummer support contains the
places above `2N` and the places of the chain, inside every retained stage's support.** -/
def StageKummerSupport (G : Set ℕ) : Prop :=
  ∀ s ∈ G, P.Pk ⊆ S ∧ S ⊆ P.S s ∧ ∀ j, P.pl j ∈ S

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
variable (P hFull) in
/-- Hypothesis predicate (the hypothesis (c2) at the places of the chain; supplied by
`chainKummerUnramified_of_goodOdd` from the guarded leaf at good places of odd residue
characteristic, Milne, *Abelian Varieties* (1986), Cor. 20.8). -/
def ChainKummerUnramified : Prop :=
  ∀ j, TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **Piece (d) holds at every stage** (`stageCoef_kummer_mem`). PROVED. -/
theorem kummerPkInput_of (hh : Fam.h x = 1) (n : ℕ) : KummerPkInput P hFull n :=
  fun v₀ hP _ Q =>
    haveI := ZInQ.Manuscript.RC.KummerMaps.isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ZInQ.Manuscript.RC.KummerMaps.ne_zero_of_sqrt (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1)))
      v₀.1
    stageCoef_kummer_mem P hFull (n + 1) hh hP v₀.2 Q

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **Piece (c) at every stage** (`chainCondModT`, `chainCondModT_ι`). Definition. -/
def chainInput_of (hh : Fam.h x = 1) (n : ℕ) (hSs : S ⊆ P.S (n + 1)) (hpl : ∀ j, P.pl j ∈ S)
    (hleaf : ChainKummerUnramified P hFull) : ChainInput P hFull n hh hSs where
  F j := chainCondModT P hFull (n + 1) hh hSs j (hpl j) (hleaf j)
  hι j i u := chainCondModT_ι P hFull (n + 1) hh hSs j (hpl j) (hleaf j) i u

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The genuine maps of Selmer data at the retained stages** (tex 3912–3938, 5315–5324):
`stageHom` at a stage `n + 1`, the zero map at the stage `0` (over the zero ring). Definition. -/
def genuineSelDataHom (hh : Fam.h x = 1) (hSupp : StageKummerSupport P S G)
    (hleaf : ChainKummerUnramified P hFull) :
    ∀ s, s ∈ G → SelDataHom (SelData.bc (Rz s) (tateKummerSelData S (curveOver ℓ C.K) hFull))
      (stageFibreData P s)
  | 0, _ => SelDataHom.zero _ _
  | n + 1, hs =>
    stageHom P hFull n hh (hSupp _ hs).2.1 (hSupp _ hs).2.2 (hSupp _ hs).1
      (kummerPkInput_of hh n) (chainInput_of hh n (hSupp _ hs).2.1 (hSupp _ hs).2.2 hleaf)

/-- **The genuine stage comparisons** (tex 3951–3968, 5315–5335): `ιₛ` is the chain map of
`genuineSelDataHom` through the identification `ℤ/2^s ⊗ C_K ≅ C_K ⊗ ℤ/2^s` of Selmer cones.
Definition. -/
def genuineStageMaps (Q : GenuineStageSTURS P h28 hI hInj U hU G HC) (hh : Fam.h x = 1)
    (hSupp : StageKummerSupport P S G) (hleaf : ChainKummerUnramified P hFull) :
    StageMapsInput Q C.K S hFull where
  ι s hs := SelDataHom.ghComp (genuineSelDataHom hh hSupp hleaf s hs).toGHom (selBcGHom (Rz s) _)

/-- Lane E4's predicate `StageMapsFromSelData` (tex 3933–3938, 5315–5324), restated: at every
retained stage, `ιₛ` is the chain map of a map of Selmer data through `selBcEquiv`.
Definition (Prop). -/
def StageMapsFromSelDataMx {Q : GenuineStageSTURS P h28 hI hInj U hU G HC}
    (I : StageMapsInput Q C.K S hFull) : Prop :=
  ∀ s (hs : s ∈ G), ∃ Φ : SelDataHom (SelData.bc (Rz s) (tateKummerSelData S (curveOver ℓ C.K) hFull))
      (stageFibreData P s),
    ∀ (n : ℤ) (c : (bcCx (Rz s) (selCx (tateKummerSelData S (curveOver ℓ C.K) hFull))).X n),
      (I.ι s hs).f n n rfl c = Φ.toGHom.f n n rfl (selBcEquiv (Rz s) _ n c)

/-- **The genuine stage comparisons are induced by genuine maps of Selmer data.** PROVED. -/
theorem stageMapsFromSelData_genuine (Q : GenuineStageSTURS P h28 hI hInj U hU G HC)
    (hh : Fam.h x = 1) (hSupp : StageKummerSupport P S G) (hleaf : ChainKummerUnramified P hFull) :
    StageMapsFromSelDataMx (genuineStageMaps Q hh hSupp hleaf) :=
  fun s hs => ⟨genuineSelDataHom hh hSupp hleaf s hs, fun _ _ => rfl⟩

end Genuine

end ZInQ.Contrib.OneProof.Ms7Mx.E4
