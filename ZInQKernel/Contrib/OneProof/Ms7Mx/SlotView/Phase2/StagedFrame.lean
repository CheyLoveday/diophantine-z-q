import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.PinFrame
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Staged

/-!
# The staged frame: the start pin's complexes on the staged `C_∅` of a chain address

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3724,
3765–3767: "Unused good primes in the primitive constituent retain the unramified condition and
its orthogonal comparison"), Lemma `ex:arith-common-coordinate` (tex 4142–4166: the primitive
complex has the places above the unused primes with the unramified condition), the dual twist and
the orthogonal and transported conditions (tex 2794–2813, 3808–3810, 3837–3848).

At an address with an unused prime the chain starts from the staged complex
`stagedCx P s (chainT P.pidx 0)` over the staged support `P.S s = P.S₀ s ∪ range P.pl`. This file
builds, over that support and with the staged presentation's own objects, the three Selmer data of
the start pin and its comparison, exactly as `SPF` does over `S₀`:

* `alphaDS`, `famMDS` (definitions): the dual character `α^{-1}` and the dual module `M(α^{-1})`
  over `G_{K, S s}`; `famXDS`, `famEUDS` (definitions): its unramified representations and genuine
  splits at the places of the chain (the staged presentation's construction, for the dual module);
* `oldPlace`, `condKDS`, `CondPairS`, `condPairS`, `famCondsDS`, `famCondsTS` (definitions): at an
  old place, Kummer for the dual twist above `2N` on both sides with the identity, zero in full
  elsewhere;
* **`selES`** (definition) with `selES_cx` (PROVED, `rfl`): `C_∅`'s datum is the staged complex at
  `T = ∅`; **`selDS`**, **`selTS`**, **`jDS`** (definitions): the orthogonal and transported data and
  the comparison; at the places of the chain the two conditions are the same unramified condition
  and the inclusion is the identity (`presHomDTS_chain`, PROVED, `rfl`);
* `hmuS`, `tateDS`, **`betaDS`** (definitions; `betaDS_smul`, `betaDS_continuous` PROVED), `condsES`,
  **`pairDS`** (definitions): the Weil cup-product pair data over `τ≥2`;
* **`StagePinS`** (data), **`stagedFrame P`** (definition): the frame of the staged presentation.

Local instances only. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom zeroGHom)
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage isLocallyQuadAt_stage)
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (pairedFun)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)

/-! ### The dual module over the staged support -/

/-- **The dual character** `α^{-1}` at the precision `s'` (tex 2794–2805). Definition. -/
abbrev alphaDS (s s' : ℕ) : GKS C.K (P.S₀ s) →* (Acoef s')ˣ :=
  charInv (P.alphaF s s')

/-- The dual character has open kernel. PROVED. -/
local instance alphaDS_isOpenKer (s s' : ℕ) : IsOpenKer (alphaDS P s s') :=
  isOpenKer_charInv _

/-- The dual coefficient module over the stage ring. Definition. -/
local instance mcoefDSModule (s s' : ℕ) :
    Module (StageRing s') (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s')) :=
  stageCompModule s' (alphaDS P s s') _

/-- The Galois action commutes with the stage ring. PROVED. -/
local instance mcoefDSSMulComm (s s' : ℕ) : SMulCommClass (GKS C.K (P.S₀ s)) (StageRing s')
    (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s')) :=
  stageComp_smulCommClass s' (alphaDS P s s') _

/-- The stage ring acts continuously (discrete module). PROVED. -/
local instance mcoefDSContinuousConstSMul (s s' : ℕ) : ContinuousConstSMul (StageRing s')
    (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s')) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- The rank-two stage basis of the dual module. Definition. -/
def mcoefDSBasis (s s' : ℕ) : Module.Basis (Fin 2) (StageRing s')
    (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s')) :=
  Module.Basis.ofEquivFun ((stageCoefEquiv s' _ (alphaDS P s s')).trans
    (stageBasis (tateBasis (K := C.K) (S := P.S₀ s) (W := (Ecurve ℓ).baseChange C.K)) s'))

/-- The dual module is free over the stage ring. PROVED. -/
local instance mcoefDSFree (s s' : ℕ) : Module.Free (StageRing s')
    (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s')) :=
  Module.Free.of_basis (mcoefDSBasis P s s')

/-- **The dual coefficient modules** `M(α^{-1})` of the stage `s`, over `G_{K, S s}`
(tex 2794–2805, 3455–3463). Definition. -/
abbrev famMDS (s : ℕ) : ℕ → Type := fun s' =>
  MinS (P.hS s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s')

/-- **The unramified representations of the dual module at the places of the chain**
(tex 3470–3498, 3765–3767). Definition. -/
abbrev famXDS (s s' : ℕ) : (j : P.ι × Bool) →
    TopRep.{0} (StageRing s') (GUr C.K (P.place s j).1) :=
  urChainRep (P.place s) (P.hwp s)
    (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s'))

/-- They are discrete modules. PROVED. -/
local instance famXDS_continuousSMul (s s' : ℕ) (j : P.ι × Bool) :
    ContinuousSMul (GUr C.K (P.place s j).1) (famXDS P s s' j).V :=
  urRep_continuousSMul (StageRing s')
    (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s'))
    (newPlace (P.place s j) (P.hwp s j))

/-- They are free over the stage ring. PROVED. -/
local instance famXDS_free (s s' : ℕ) (j : P.ι × Bool) :
    Module.Free (StageRing s') (famXDS P s s' j).V :=
  inferInstanceAs (Module.Free (StageRing s')
    (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s')))

/-- The genuine splits of the dual module exist (`exists_genuineSplitsS`). PROVED. -/
theorem famEUDS_exists (s s' : ℕ) :
    ∃ EU : ∀ j, SplitInclusion
        (genuineUq C.K (P.S s) (StageRing s') (P.place s j) (famXDS P s s' j))
        (genuineLq C.K (P.S s) (StageRing s') (famMDS P s s') (P.place s j)),
      ∀ j, (EU j).i = genuineιq C.K (P.S s) (StageRing s') (famMDS P s s') (P.place s j)
        (famXDS P s s' j)
        (urId (P.hS s) (StageRing s')
          (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s'))
          (newPlace (P.place s j) (P.hwp s j)))
        (urId_compat (P.hS s) (StageRing s')
          (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P s s')) (P.place s j)
          (P.hwp s j)) :=
  exists_genuineSplitsS C.K (P.S s) (StageRing s') (famMDS P s s') (P.place s) (famXDS P s s')
    _ _ (fun j => (urId_bijective (StageRing s') _ (P.hS s)
      (newPlace (P.place s j) (P.hwp s j))).1)

/-- **The genuine splits of the dual module** along `urId`. Definition. -/
def famEUDS (s s' : ℕ) (j : P.ι × Bool) :
    SplitInclusion (genuineUq C.K (P.S s) (StageRing s') (P.place s j) (famXDS P s s' j))
      (genuineLq C.K (P.S s) (StageRing s') (famMDS P s s') (P.place s j)) :=
  Classical.choose (famEUDS_exists P s s') j

/-! ### The conditions at the old places -/

/-- An old place as a place of the staged support. Definition. -/
abbrev oldPlace (s : ℕ) (v : Places C.K (P.S₀ s)) : Places C.K (P.S s) :=
  ⟨v.1, P.hS s v.2⟩

open Classical in
/-- **The Kummer condition of the dual twist** at a place above `2N` (tex 2810–2813, 3808–3810).
Definition. -/
def condKDS (s s' : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    CondAt C.K (P.S s) (StageRing (s' + 1)) (famMDS P s (s' + 1)) v :=
  letI := acoefTop (s' + 1)
  haveI := acoefTop_discrete (s' + 1)
  haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (P.sh s) (P.hs s) (P.hs0 s)) v.1
  kummerAt v _ (2 ^ (s' + 1))
    (kummerIotaS (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s)
      (P.hs s) (P.hs0 s) (alphaDS P s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v)
    (kummerIotaS_smul (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1)
      (P.sh s) (P.hs s) (P.hs0 s) (alphaDS P s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (isLocallyQuadAt_charInv (isLocallyQuadAt_stage (s' + 1) (P.sh s) (P.hs s) (P.hs0 s)
        (P.ξ s) (P.ψf s (s' + 1)) (P.hΨ s (s' + 1)) v.1 hP)))

/-- **The orthogonal and the transported condition at a place, with the inclusion** (as
`SPF.CondPair`). Definition (data). -/
structure CondPairS (s s' : ℕ) (v : Places C.K (P.S s)) : Type 1 where
  /-- the orthogonal condition -/
  cD : CondAt C.K (P.S s) (StageRing (s' + 1)) (famMDS P s (s' + 1)) v
  /-- the transported condition -/
  cT : CondAt C.K (P.S s) (StageRing (s' + 1)) (famMDS P s (s' + 1)) v
  /-- the inclusion of the orthogonal condition in the transported one -/
  f : GHom cD.U cT.U
  /-- it commutes with the maps to the local cochains -/
  hf : ∀ (i : ℤ) (u : ↑(cD.U.X i)), (cT.i.f i i rfl) ((f.f i i rfl) u) = (cD.i.f i i rfl) u

open Classical in
/-- **The conditions at an old place**: above `2N` the Kummer condition of the dual twist on both
sides with the identity; elsewhere zero (orthogonal) in full (transported). Definition. -/
def condPairS (s s' : ℕ) (v : Places C.K (P.S s)) : CondPairS P s s' v :=
  if hP : v.1 ∈ P.Pk then
    ⟨condKDS P s s' v hP, condKDS P s s' v hP, idGHom _, fun _ _ => rfl⟩
  else
    ⟨zeroAt C.K (P.S s) (StageRing (s' + 1)) (famMDS P s (s' + 1)) v,
      fullAt C.K (P.S s) (StageRing (s' + 1)) (famMDS P s (s' + 1)) v, zeroGHom _ _,
      fun _ _ => rfl⟩

/-- **Above `2N` the two conditions are the Kummer condition of the dual twist, with the
identity** (the place kind `twoN`). PROVED. -/
theorem condPairS_of_mem (s s' : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    condPairS P s s' v =
      ⟨condKDS P s s' v hP, condKDS P s s' v hP, idGHom _, fun _ _ => rfl⟩ := by
  unfold condPairS
  rw [dite_eq_left_of_eq_true (eq_true hP)]

/-- **At the other old places, zero in full** (the place kind `old`). PROVED. -/
theorem condPairS_of_not_mem (s s' : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∉ P.Pk) :
    condPairS P s s' v =
      ⟨zeroAt C.K (P.S s) (StageRing (s' + 1)) (famMDS P s (s' + 1)) v,
        fullAt C.K (P.S s) (StageRing (s' + 1)) (famMDS P s (s' + 1)) v, zeroGHom _ _,
        fun _ _ => rfl⟩ := by
  unfold condPairS
  rw [dite_eq_right_of_eq_false (eq_false hP)]

/-- **The orthogonal local conditions at the old places** (strict at the zero ring).
Definition. -/
def famCondsDS (s : ℕ) : (s' : ℕ) → LocalConditions (StageRing s') (GKS C.K (P.S s))
    (fun v : Places C.K (P.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
    (famMDS P s s')
  | 0 => strictConditions (StageRing 0) (GKS C.K (P.S s))
      (fun v : Places C.K (P.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
      (famMDS P s 0)
  | s' + 1 =>
    { U := fun v => (condPairS P s s' (oldPlace P s v)).cD.U
      i := fun v => (condPairS P s s' (oldPlace P s v)).cD.i }

/-- **The transported local conditions at the old places** (full at the zero ring).
Definition. -/
def famCondsTS (s : ℕ) : (s' : ℕ) → LocalConditions (StageRing s') (GKS C.K (P.S s))
    (fun v : Places C.K (P.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
    (famMDS P s s')
  | 0 => relaxedConditions (StageRing 0) (GKS C.K (P.S s))
      (fun v : Places C.K (P.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
      (famMDS P s 0)
  | s' + 1 =>
    { U := fun v => (condPairS P s s' (oldPlace P s v)).cT.U
      i := fun v => (condPairS P s s' (oldPlace P s v)).cT.i }

/-! ### The three data and the comparison -/

/-- **`C_∅`'s datum at a chain address**: the staged presentation's datum at `T = ∅`.
Definition. -/
abbrev selES (s : ℕ) : SelData (StageRing s) :=
  suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s) (P.place s)
    (famX P s s) (famEU P s s) (chainT P.pidx 0)

/-- **Its complex is the staged complex at `T = ∅`**: the chain's own start complex (one model).
PROVED (`rfl`). -/
theorem selES_cx [∀ s, DecidableEq (Places C.K (P.S₀ s))] (s : ℕ) :
    selCx (selES P s) = stagedCx P s (chainT P.pidx 0) :=
  rfl

/-- The orthogonal presentation conditions. Definition. -/
abbrev presCondDS (s : ℕ) :=
  presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famMDS P s s) (famCondsDS P s s) (P.place s)
    (famXDS P s s) (famEUDS P s s) (chainT P.pidx 0)

/-- The transported presentation conditions. Definition. -/
abbrev presCondTS (s : ℕ) :=
  presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famMDS P s s) (famCondsTS P s s) (P.place s)
    (famXDS P s s) (famEUDS P s s) (chainT P.pidx 0)

/-- **The orthogonal Selmer datum** `C_{∅^⊥}(M(α^{-1}))` at a chain address. Definition. -/
abbrev selDS (s : ℕ) : SelData (StageRing s) :=
  suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famMDS P s s) (famCondsDS P s s) (P.place s)
    (famXDS P s s) (famEUDS P s s) (chainT P.pidx 0)

/-- **The conjugate datum** `τ^*C_∅` at a chain address. Definition. -/
abbrev selTS (s : ℕ) : SelData (StageRing s) :=
  suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famMDS P s s) (famCondsTS P s s) (P.place s)
    (famXDS P s s) (famEUDS P s s) (chainT P.pidx 0)

/-- **The inclusions of the orthogonal presentation conditions in the transported ones**: at the
old places as `condPairS`, the identity at the places of the chain. Definition. -/
def presHomDTS : (s : ℕ) → ∀ v, GHom ((presCondDS P s).U v) ((presCondTS P s).U v)
  | 0, Sum.inl _ => zeroGHom _ _
  | s' + 1, Sum.inl v => (condPairS P (s' + 1) s' (oldPlace P (s' + 1) v)).f
  | _, Sum.inr _ => idGHom _

/-- The inclusions commute with the maps to the local cochains. PROVED. -/
theorem presHomDTS_compat : (s : ℕ) →
    ∀ (v) (i : ℤ) (u : ↑(((presCondDS P s).U v).X i)),
      (((presCondTS P s).i v).f i i rfl) (((presHomDTS P s v).f i i rfl) u) =
        (((presCondDS P s).i v).f i i rfl) u
  | 0, Sum.inl _ => fun _ _ => rfl
  | s' + 1, Sum.inl v => (condPairS P (s' + 1) s' (oldPlace P (s' + 1) v)).hf
  | 0, Sum.inr _ => fun _ _ => rfl
  | _ + 1, Sum.inr _ => fun _ _ => rfl

/-- **At the places of the chain the inclusion is the identity** (the unramified condition on both
sides, tex 3765–3767). PROVED (`rfl`). -/
theorem presHomDTS_chain (s : ℕ) (j : P.ι × Bool) :
    presHomDTS P s (Sum.inr j) = idGHom _ := by
  cases s <;> rfl

/-- **The comparison** `j : C_{∅^⊥} → τ^*C_∅` at a chain address (tex 3837–3848). Definition. -/
def jDS (s : ℕ) : GHom (selCx (selDS P s)) (selCx (selTS P s)) :=
  condMap (presCondDS P s) (presCondTS P s) (presHomDTS P s) (presHomDTS_compat P s)

/-! ### The pairing -/

/-- `μ_{2^{s'}} ⊆ K_{S₀(s)}`, from the full two-power torsion. PROVED. -/
theorem hmuS (s s' : ℕ) : HasRootsOfUnity C.K (P.S₀ s) (2 ^ s') :=
  hasRootsOfUnity_of_fullTorsion C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) (2 ^ s')
    (HasFullTwoTorsion.full s')

/-- **The coefficient `A_{s'}(1)`** over `G_{K, S s}`. Definition. -/
abbrev tateDS (s s' : ℕ) : Type :=
  InflMod (P.hS s) (Tate1 (S := P.S₀ s) (Acoef s') (hmuS P s s'))

/-- `A_{s'}(1)` over the stage ring. Definition. -/
local instance tateDSModule (s s' : ℕ) : Module (StageRing s') (tateDS P s s') :=
  Module.compHom _ (stageEquiv s').toRingHom

/-- The Galois action on `A_{s'}(1)` commutes with the stage ring. PROVED. -/
local instance tateDSSMulComm (s s' : ℕ) :
    SMulCommClass (GKS C.K (P.S s)) (StageRing s') (tateDS P s s') :=
  ⟨fun g c m => smul_comm g (stageEquiv s' c) m⟩

/-- The stage ring acts continuously on `A_{s'}(1)`. PROVED. -/
local instance tateDSContinuousConstSMul (s s' : ℕ) :
    ContinuousConstSMul (StageRing s') (tateDS P s s') :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- **The coefficient pairing** `M(α^{-1}) × M(α) → A_{s'}(1)` over `G_{K, S s}`: the inflated
Weil pairing (tex 2768–2772, 2794–2805). Definition. -/
def betaDS (s s' : ℕ) :
    famMDS P s s' →ₗ[StageRing s'] famM P s s' →ₗ[StageRing s'] tateDS P s s' :=
  LinearMap.mk₂ (StageRing s')
    (fun a b => orthInflPair (P.hS s) (Acoef s')
      (weilPairingM ((Ecurve ℓ).baseChange C.K) (hmuS P s s') (Acoef s') (P.alphaF s s')) b a)
    (fun a a' b => by simp only [map_add])
    (fun c a b => LinearMap.map_smul (orthInflPair (P.hS s) (Acoef s')
      (weilPairingM ((Ecurve ℓ).baseChange C.K) (hmuS P s s') (Acoef s') (P.alphaF s s')) b)
      (stageEquiv s' c) a)
    (fun a b b' => by simp only [map_add, LinearMap.add_apply])
    (fun c a b => (congrArg (fun f => f a) (LinearMap.map_smul (orthInflPair
      (P.hS s) (Acoef s')
      (weilPairingM ((Ecurve ℓ).baseChange C.K) (hmuS P s s') (Acoef s') (P.alphaF s s')))
      (stageEquiv s' c) b)).trans (LinearMap.smul_apply _ _ _))

/-- **The coefficient pairing is Galois equivariant.** PROVED. -/
theorem betaDS_smul (s s' : ℕ) (g : GKS C.K (P.S s)) (a : famMDS P s s') (b : famM P s s') :
    betaDS P s s' (g • a) (g • b) = g • betaDS P s s' a b := by
  let _ := acoefTop s'
  have _ := acoefTop_discrete s'
  exact orthInflPair_smul (P.hS s) (Acoef s') _
    (weilPairingM_smul ((Ecurve ℓ).baseChange C.K) (hmuS P s s') (Acoef s') (P.alphaF s s')) g b a

/-- The coefficient pairing is continuous (discrete modules). PROVED. -/
theorem betaDS_continuous (s s' : ℕ) :
    Continuous fun p : famMDS P s s' × famM P s s' => betaDS P s s' p.1 p.2 :=
  continuous_of_discreteTopology

/-- **`C_∅`'s presentation conditions** at a chain address. Definition. -/
abbrev condsES (s : ℕ) :=
  presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s) (P.place s)
    (famX P s s) (famEU P s s) (chainT P.pidx 0)

/-- The isotropy homotopies into `τ≥2` for the orthogonal datum and `C_∅`. Definition. -/
abbrev IsoS (s : ℕ) : Type :=
  TruncIsotropyData (StageRing s) (GKS C.K (P.S s)) (presGv C.K (P.S₀ s) (P.S s) (P.place s))
    (presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (betaDS P s s) (betaDS_smul P s s)
    (betaDS_continuous P s s) (presCondDS P s) (condsES P s)

/-- **The Weil cup-product pair data** of the orthogonal datum with `C_∅`'s datum at a chain
address, over `τ≥2` (tex 3705–3711, 3821–3833). Definition. -/
def pairDS (s : ℕ) (I : IsoS P s) : SelPairData (selDS P s) (selES P s) :=
  genuinePairDataT (StageRing s) (GKS C.K (P.S s)) (presGv C.K (P.S₀ s) (P.S s) (P.place s))
    (presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (betaDS P s s) (betaDS_smul P s s)
    (betaDS_continuous P s s) (presCondDS P s) (condsES P s) I

/-- **The stage objects of the start pin at a chain address** (as `SPF.StagePin`): Nekovář's
isotropy homotopies into `τ≥2` and the global trace on the cone, closed and inducing an
isomorphism on `H³`. Definition (data). -/
structure StagePinS (s : ℕ) : Type 1 where
  /-- the isotropy homotopies, into the truncation `τ≥2` of the local complexes -/
  I : IsoS P s
  /-- the global trace on the cone of the pair data -/
  tr : ↑((coneCx (pairDS P s I).resE).X 3) →ₗ[StageRing s] StageRing s
  /-- it is closed -/
  htr : ∀ y : ↑((coneCx (pairDS P s I).resE).X 2),
    tr (((coneCx (pairDS P s I).resE).d 2 3 rfl) y) = 0
  /-- it induces an isomorphism on `H³` -/
  hiso : InducesIsoH3 tr

/-- **The frame of the staged presentation of a chain address**: `C_∅` the staged complex at
`T = ∅`, its orthogonal and conjugate data on the dual module, the comparison, the stage objects
and the duality. Definition. -/
abbrev stagedFrame : PinFrame where
  E := selES P
  D := selDS P
  T := selTS P
  j := jDS P
  Obj := StagePinS P
  pair := fun s Q y w => pairedFun (pairDS P s Q.I) Q.tr y w

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
