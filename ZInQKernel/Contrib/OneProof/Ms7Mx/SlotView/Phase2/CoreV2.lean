import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.UnitV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.SlotV2
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate18RetainedChain
import ZInQKernel.Contrib.CloudB3E1Torsion.KmLamUnit
import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.Core

/-!
# The class-level core at a chain address (`ChainCoreV`), its end comparison and its unit

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194, in particular
4185–4194: "replacing them by the retained homotopy equivalent free models contributes only
determinants of unit disks ... `Λ`-units"), Lemma `ex:limits-inner-limit` (tex 4385–4451).

The core reads no base datum. At a chain address it carries the staged presentation, the genuine
stage chain data `cd` with the class parts `bw` (the stage functionals are zero: `μ = 0` and
`zeroFun`), the class part of the identities at `U`-many stages, the class start, and the
retained models `RM` of the staged full-support complex with their minimal ranks and orientation,
as `AddrCore` (its rank-minimality pin `hmin` is not carried: the comparison does not read it). The end comparison is the limit of the stage comparisons to the retained
models (`retainedF`, the field-level tie of one model); the end functional is the derived one.

* **`ChainCoreV`** (data), `ChainCoreV.toData` (definition; its chain data), `uP` (definition);
* `ChainCoreV.cxA_eq` (PROVED): the first model of the limit comparison is the class-level
  chain's cone model of the full support;
* **`ChainCoreV.uRet`**, **`uT`** (definitions): `η_x` times the Knudsen–Mumford coordinate of the
  retained model at the transported class and the derived end functional;
* **`ChainCoreV.uRet_unit`** (PROVED, `kmCoordComparisonLamUnit`): `u_rel = ε · v_n`;
  **`ChainCoreV.exists_unit`** (PROVED): `uT = ε · uP`, `ε ∈ Λ^×` (with `exists_unit_end`);
* **`ChainCoreV.toView`** (definition): the chain view given the two pins;
* **`CoreSlotV2`** (data), `uP`, `uT`, **`toSlot`**, `toSlot_uPrim` (PROVED),
  `CoreSlotV2.exists_unit_chain` (PROVED).

Local instances only. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (σBlock)
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.CloudB3E1Torsion (kmCoordComparisonLamUnit)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-! ### Blocks of chain matrices with the same differentials and step blocks -/

section Congr

variable {R : Type} [CommRing R] {m0 m1 m2 : ℕ}

/-- The models in degrees `0 → 1` depend only on `d0`. PROVED. -/
theorem blk0_congr {c c' : ChainMat R m0 m1 m2} (h : c.d0 = c'.d0) :
    ∀ i, c.blk0 i = c'.blk0 i
  | 0 => h
  | i + 1 => by
    change (fromRows (c.blk0 i) (0 : Matrix NS (Fin m0) R)).submatrix _ id =
      (fromRows (c'.blk0 i) (0 : Matrix NS (Fin m0) R)).submatrix _ id
    rw [blk0_congr h i]

/-- The models in degrees `1 → 2` depend only on `d1`, `Q`, `B`. PROVED. -/
theorem blk1_congr {c c' : ChainMat R m0 m1 m2} (h : c.d1 = c'.d1) (hQ : c.Q = c'.Q)
    (hB : c.B = c'.B) : ∀ i, c.blk1 i = c'.blk1 i
  | 0 => h
  | i + 1 => by
    change (fromBlocks (c.blk1 i) (c.Q i) 0 (c.B i)).submatrix _ _ =
      (fromBlocks (c'.blk1 i) (c'.Q i) 0 (c'.B i)).submatrix _ _
    rw [blk1_congr h hQ hB i, hQ, hB]

/-- The models in degrees `2 → 3` depend only on `d2`, `V`. PROVED. -/
theorem blk2_congr {c c' : ChainMat R m0 m1 m2} (h : c.d2 = c'.d2) (hV : c.V = c'.V) :
    ∀ i, c.blk2 i = c'.blk2 i
  | 0 => h
  | i + 1 => by
    change (fromCols (c.blk2 i) (c.V i)).submatrix id _ =
      (fromCols (c'.blk2 i) (c'.V i)).submatrix id _
    rw [blk2_congr h hV i, hV]

end Congr

/-- **The class-level core at a chain address** (tex 4142–4194, 4385–4451; as `AddrCore`, with
the class part only): the staged presentation, the genuine stage chain data with the class parts
of the steps, the class part of the identities with zero stage functionals at `U`-many stages,
the class start on the limit model of `C_∅` tied to the limit class, and the retained models of
the staged full-support complex with their minimal ranks and orientation. Reads no base datum.
Definition (data). -/
structure ChainCoreV (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) : Type 1 where
  /-- the staged presentation of the address -/
  P : StagedPresentation C D F x Ψ.toFamily
  /-- decidable equality of the old places -/
  [dec : ∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))]
  /-- the address has an unused prime -/
  hne : (unusedAt F x).Nonempty
  /-- the graph primes are primes of good reduction -/
  hgood : ∀ q ∈ F.Q, Nonvanishing.GoodAt (Ecurve ℓ) q
  /-- the stages of the chain -/
  Gs : Set ℕ
  /-- they are `U`-many -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs
  /-- the ranks of the model of `C_∅` -/
  m0 : ℕ
  /-- the middle rank -/
  m1 : ℕ
  /-- the top rank -/
  m2 : ℕ
  /-- the genuine stage chain data on the staged complexes -/
  cd : ∀ s, s ∈ Gs → CMChainData (stagedCx P s) (stagedSw P s) m0 m1 m2 P.pidx P.ps.length
  /-- the class parts of the steps -/
  bw : ∀ s i, ↑((stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 0)
  /-- the class part of the identities, zero stage functionals, at `U`-many stages -/
  hclass : ∀ᶠ s in (U : Filter ℕ),
    ClassHolds (zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) (stageIdeal s)
      (leafFrobΛ C F x P.ps) P.ps.length
  /-- the class start on the limit model of `C_∅` -/
  start : ClassStart (limCxOf (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) hU
    (leafFrobΛ C F x P.ps) P.ps.length
    (hclass.mono fun _ h => holds_of_classHolds_funZero h (funZero_zeroFun _)))
  /-- its class is the limit class -/
  hz : start.z = (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) U).zP0
  /-- the ranks of the retained models -/
  r : Fin 4 → ℕ
  /-- the retained models of the staged full-support complex -/
  RM : ∀ s (_ : s ∈ Gs), RetainedModel (stagedCx P s (chainT P.pidx P.ps.length))
    (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))
  /-- the orientation of the retained basis -/
  σB : (Fin (r 0) ⊕ Unit) ⊕ Fin (r 2) ≃ Fin (r 1) ⊕ (Fin (r 3) ⊕ Unit)

attribute [local instance] ChainCoreV.dec

namespace ChainCoreV

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} (K : ChainCoreV C D F x Ψ U hU)

/-- The stage matrices (zero retention functional). -/
abbrev stageMats : ℕ → ChainMat LamI K.m0 K.m1 K.m2 :=
  stageMatsOn K.Gs K.cd K.bw (fun _ _ => 0)

/-- The stage matrices with zero functional entries. -/
abbrev model : ℕ → ChainMat LamI K.m0 K.m1 K.m2 := fun s => zeroFun (K.stageMats s)

/-- Their identities hold at `U`-many stages. PROVED. -/
theorem hs : ∀ᶠ s in (U : Filter ℕ),
    (K.model s).Holds (stageIdeal s) (leafFrobΛ C F x K.P.ps) K.P.ps.length :=
  K.hclass.mono fun _ h => holds_of_classHolds_funZero h (funZero_zeroFun _)

/-- **The chain data of the core.** Definition. -/
def toData : ChainData C F x U hU where
  hne := K.hne
  hprime := K.P.hprime
  hgood := K.hgood
  ps := K.P.ps
  hnd := K.P.hnd
  hps := K.P.hps
  f := leafFrobΛ C F x K.P.ps
  hf := leafFrob_leafFrobΛ C F x K.P.hprime K.P.hps
  m0 := K.m0
  m1 := K.m1
  m2 := K.m2
  model := K.model
  hs := K.hs
  hlam := fun _ => funZero_zeroFun _
  start := K.start
  hz := K.hz

/-- **The primitive limit coordinate of the core**: the first value. Definition. -/
def uP : FractionRing Lambda := K.toData.uPrim

/-- The limit comparison to the retained models over `Frac Λ`. -/
abbrev E := retainedF K.Gs K.cd K.RM U

/-- It is exact. PROVED. -/
theorem hE : K.E.Holds ⊥ := retainedF_holds K.Gs K.cd K.RM hU K.hG

/-- The class-level chain's blocks at the end are the stage matrices' (degree 0). PROVED. -/
theorem blk0_eq : K.toData.chain.blk0 K.P.ps.length =
    (fracChain K.stageMats U).blk0 K.P.ps.length :=
  (withFun_blk0 (fracChain K.model U) ((leafFrobΛ C F x K.P.ps).map lamToF) K.start.genRep
    K.P.ps.length).trans (blk0_congr (c := fracChain K.model U) (c' := fracChain K.stageMats U) rfl _)

/-- (degree 1). PROVED. -/
theorem blk1_eq : K.toData.chain.blk1 K.P.ps.length =
    (fracChain K.stageMats U).blk1 K.P.ps.length :=
  (withFun_blk1 (fracChain K.model U) ((leafFrobΛ C F x K.P.ps).map lamToF) K.start.genRep
    K.P.ps.length).trans (blk1_congr (c := fracChain K.model U) (c' := fracChain K.stageMats U) rfl rfl rfl _)

/-- (degree 2). PROVED. -/
theorem blk2_eq : K.toData.chain.blk2 K.P.ps.length =
    (fracChain K.stageMats U).blk2 K.P.ps.length :=
  (withFun_blk2 (fracChain K.model U) ((leafFrobΛ C F x K.P.ps).map lamToF) K.start.genRep
    K.P.ps.length).trans (blk2_congr (c := fracChain K.model U) (c' := fracChain K.stageMats U) rfl rfl _)

/-- **One model**: the first model of the limit comparison is the class-level chain's cone model
of the full support. PROVED. -/
theorem cxA_eq : K.E.cxA K.hE =
    (K.toData.chain.blockAt K.toData.holds K.P.ps.length le_rfl).toFour :=
  fourCx_eq ((retainedF_dA0 K.Gs K.cd K.RM K.bw (fun _ _ => 0) hU K.hG).trans K.blk0_eq.symm)
    ((retainedF_dA1 K.Gs K.cd K.RM K.bw (fun _ _ => 0) hU K.hG).trans K.blk1_eq.symm)
    ((retainedF_dA2 K.Gs K.cd K.RM K.bw (fun _ _ => 0) hU K.hG).trans K.blk2_eq.symm)

/-- The class at the end is a cycle of the first model. PROVED. -/
theorem hzE : K.E.dA1 *ᵥ K.toData.chain.zP K.P.ps.length = 0 := by
  rw [(retainedF_dA1 K.Gs K.cd K.RM K.bw (fun _ _ => 0) hU K.hG).trans K.blk1_eq.symm]
  exact K.toData.chain.blockAt_cycle K.toData.holds _ le_rfl

/-- The derived end functional is closed on the first model. PROVED. -/
theorem hlE : K.toData.chain.lP K.P.ps.length ᵥ* K.E.dA1 = 0 := by
  rw [(retainedF_dA1 K.Gs K.cd K.RM K.bw (fun _ _ => 0) hU K.hG).trans K.blk1_eq.symm]
  exact K.toData.chain.blockAt_closed K.toData.holds _ le_rfl

/-- **The end coordinate in the retained basis** (tex 3886–3888, 4189–4193: `u_rel`): the
Knudsen–Mumford coordinate of the retained model at the transported class and the transported
derived end functional, oriented by `σ_B`. Definition. -/
def uRet : FracLam :=
  K.E.retainedKm K.hE K.hzE K.hlE K.σB

/-- **The corrected limit coordinate of the core**: `η_x u_rel` (tex 4147–4152). Definition. -/
def uT : FractionRing Lambda := etaF ℓ F x * K.uRet

/-- **The end comparison** (tex 4189–4193; `kmCoordComparisonLamUnit`): `u_rel = ε · v_n` with
`ε ∈ Λ^×`. PROVED. -/
theorem uRet_unit : ∃ ε : Lambdaˣ, K.uRet = lamToF (ε : Lambda) * K.toData.vals K.P.ps.length := by
  obtain ⟨ε, hε⟩ := kmCoordComparisonLamUnit _ _ _ _ _ _ _ _
    (limitHE (retainedSeq K.Gs K.cd K.RM) U) (retained_limit_holds K.Gs K.cd K.RM hU K.hG)
    K.hE _ _ K.hzE K.hlE (σBlock K.m0 (K.m1 + 4 * K.P.ps.length) K.m2) K.σB
  refine ⟨ε, hε.trans ?_⟩
  congr 1
  rw [K.toData.vals_eq]
  refine (kmCoord_congr_cx K.cxA_eq _ _ _ _
    (K.toData.chain.blockAt_cycle K.toData.holds _ le_rfl)
    (K.toData.chain.blockAt_closed K.toData.holds _ le_rfl) _).trans ?_
  refine (K.toData.chain.vPrim_eq_chainV K.toData.holds _ le_rfl).trans ?_
  rw [chainSign_eq_one, Units.val_one, Int.cast_one, one_mul]
  rfl

/-- `uT` is a `Λ`-unit times `η_x v_n`. PROVED. -/
theorem uT_unit_end : ∃ ε : Lambdaˣ,
    K.uT = lamToF (ε : Lambda) * (etaF ℓ F x * K.toData.vals K.P.ps.length) := by
  obtain ⟨ε, hε⟩ := K.uRet_unit
  refine ⟨ε, ?_⟩
  unfold uT
  rw [hε]
  ring

/-- **The unit identity of the core** (tex 4147–4152, 4185–4194): `uT = ε · uP`, `ε ∈ Λ^×`.
PROVED. -/
theorem exists_unit : ∃ ε : Lambdaˣ, K.uT = lamToF (ε : Lambda) * K.uP := by
  obtain ⟨ε₁, h₁⟩ := K.uT_unit_end
  obtain ⟨ε₂, h₂⟩ := K.toData.exists_unit_end
  have h₂' : etaF ℓ F x * K.toData.vals K.P.ps.length = lamToF (ε₂ : Lambda) * K.uP := h₂
  refine ⟨ε₁ * ε₂, ?_⟩
  rw [h₁, h₂', Units.val_mul, map_mul]
  ring

/-- **The chain view of the core, given the two pins.** Definition. -/
def toView (hp : IsTExpansion K.uP (D.uPrim F x)) (ht : IsTExpansion K.uT (D.uTilde F x)) :
    ChainView C D F x U hU :=
  { K.toData with
    hprim := hp
    htildeE := by
      obtain ⟨ε, hε⟩ := K.uT_unit_end
      exact ⟨ε, hε ▸ ht⟩ }

/-- Its primitive coordinate is the core's. PROVED (`rfl`). -/
theorem toView_uPrim (hp : IsTExpansion K.uP (D.uPrim F x))
    (ht : IsTExpansion K.uT (D.uTilde F x)) : (K.toView hp ht).uPrim = K.uP :=
  rfl

end ChainCoreV

/-- **The core slot, phase 2**: the class-level core at a chain address, the no-chain core
elsewhere. Definition (data). -/
inductive CoreSlotV2 (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) : Type 1
  | chain (K : ChainCoreV C D F x Ψ U hU)
  | noChain (N : NoChainCoreV C F x U hU)

namespace CoreSlotV2

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite}

/-- The primitive limit coordinate of a core slot. Definition. -/
def uP : CoreSlotV2 C D F x Ψ U hU → FractionRing Lambda
  | .chain K => K.uP
  | .noChain N => N.uP

/-- The corrected limit coordinate of a core slot. Definition. -/
def uT : CoreSlotV2 C D F x Ψ U hU → FractionRing Lambda
  | .chain K => K.uT
  | .noChain N => N.uT

/-- **The slot of a core slot, given the two pins.** Definition. -/
def toSlot : (A : CoreSlotV2 C D F x Ψ U hU) → IsTExpansion A.uP (D.uPrim F x) →
    IsTExpansion A.uT (D.uTilde F x) → AddrSlotV2 C D F x U hU
  | .chain K, hp, ht => .chain (K.toView hp ht)
  | .noChain N, hp, ht => .noChain (N.toView hp ht)

/-- The unit identity at a chain core slot. PROVED. -/
theorem exists_unit_chain (K : ChainCoreV C D F x Ψ U hU) :
    ∃ ε : Lambdaˣ, (CoreSlotV2.chain (D := D) K).uT = lamToF (ε : Lambda) *
      (CoreSlotV2.chain (D := D) K).uP :=
  K.exists_unit

end CoreSlotV2

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
