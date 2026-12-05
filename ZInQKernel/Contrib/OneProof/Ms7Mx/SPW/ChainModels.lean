import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.StagedFrame

/-!
# The chain instance of the comparison's δ-inverse (S2-chain, lane a3-iii)

Manuscript `diophantine_zq.tex`, tex 3729–3735, 3756–3779, 3837–3842, 3765–3767 (unused primes
retain the unramified condition and its orthogonal comparison). At a chain address (SV2's
`stagedFrame P`) the comparison `jDS P s : C_{∅^⊥} → τ^*C_∅` is the identity above `2N` and at the
chain places (`presHomDTS_chain`), and zero into full at the other old places. Given a local
contraction of the full local complex at every old place, `jDS P s` has a δ-inverse in degrees
`≤ 1`; with a3-i's frame-generic layers (`CompJCochain`, `Models`' product of scalars) this is
a3-i's no-chain construction (`CompJNC`, `Models`) at the chain frame:

* `pairDeltaS`, `OldContrS`, **`locDeltaS`** (definitions): the per-place δ-inverse (identity at the
  chain places, `LocDelta.ofId`);
* `OldPlaceS`, `δAtS`, `eAtS`, `uAtS`, `δProdS`, `oldContrOfS`, `δProdS_spec` (R3 at the chain
  frame);
* `kZS`, `kOS`, `hOS`, `δFS` with `kOS_d`, `kOS_cycle`, `kOS_j`, `δS_sub_jk` (PROVED): the stage
  families that a3-i's `CompJ.lim_jinj` / `lim_surj_core` consume.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] SlotView.alphaDS_isOpenKer SlotView.mcoefDSModule
  SlotView.mcoefDSSMulComm SlotView.mcoefDSContinuousConstSMul SlotView.mcoefDSFree
  SlotView.famXDS_continuousSMul SlotView.famXDS_free

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)

/-- **The local δ-inverse at an old place of the staged support**: the identity above `2N`; from
a local contraction of the full local complex elsewhere. Kind: definition. -/
def pairDeltaS (s s' : ℕ) (v : Places C.K (P.S s)) (δ : StageRing (s' + 1))
    (LCv : v.1 ∉ P.Pk →
      LocalContraction (Gloc C.K v.1) (ResMod (locMap C.K (P.S s) v.1) (famMDS P s (s' + 1))) δ) :
    LocDelta (condPairS P s s' v).cD.U (condPairS P s s' v).cT.U
      (locAt C.K (P.S s) (StageRing (s' + 1)) (famMDS P s (s' + 1)) v)
      (condPairS P s s' v).cD.i (condPairS P s s' v).cT.i (condPairS P s s' v).f δ := by
  unfold condPairS
  by_cases hP : v.1 ∈ P.Pk
  · rw [dite_eq_left hP]
    exact LocDelta.ofId _ _ _ δ
  · rw [dite_eq_right hP]
    exact LocDelta.ofZeroFull (LCv hP)

/-- **Old-place contractions at a stage of the chain frame**: a common scalar and, at every old
place of `S₀(s'+1)` outside `2N`, a local contraction with that scalar (tex 3729–3735). -/
structure OldContrS (s' : ℕ) where
  /-- the common scalar -/
  δ : StageRing (s' + 1)
  /-- the local contractions -/
  LC : ∀ v : Places C.K (P.S₀ (s' + 1)), v.1 ∉ P.Pk →
    LocalContraction (Gloc C.K v.1)
      (ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) δ

/-- **The per-place δ-inverse of `jDS P (s'+1)`**: old places as `pairDeltaS`, the identity at the
chain places (the unramified condition on both sides). Kind: definition. -/
def locDeltaS {s' : ℕ} (O : OldContrS P s') :
    ∀ v, LocDelta ((presCondDS P (s' + 1)).U v) ((presCondTS P (s' + 1)).U v)
      (localCx (StageRing (s' + 1)) (GKS C.K (P.S (s' + 1)))
        (presGv C.K (P.S₀ (s' + 1)) (P.S (s' + 1)) (P.place (s' + 1)))
        (presLoc C.K (P.S₀ (s' + 1)) (P.S (s' + 1)) (P.place (s' + 1)))
        (famMDS P (s' + 1) (s' + 1)) v)
      ((presCondDS P (s' + 1)).i v) ((presCondTS P (s' + 1)).i v) (presHomDTS P (s' + 1) v) O.δ
  | Sum.inl v => pairDeltaS P (s' + 1) s' (oldPlace P (s' + 1) v) O.δ (O.LC v)
  | Sum.inr j => LocDelta.ofId ((presCondDS P (s' + 1)).U (Sum.inr j)) _
      ((presCondDS P (s' + 1)).i (Sum.inr j)) O.δ

/-- **The contraction at one old place of the chain frame** (as a3-i's `OldPlace`): scalar
`δ ≡ X^e · u (mod 2)`, `u` a unit. -/
structure OldPlaceS (s' : ℕ) (v : Places C.K (P.S₀ (s' + 1))) where
  /-- the `X`-adic order of the scalar modulo `2` -/
  e : ℕ
  /-- the scalar -/
  δ : StageRing (s' + 1)
  /-- the unit part modulo `2` -/
  u : (StageRing (s' + 1))ˣ
  /-- the scalar modulo `2` -/
  hδ : δ - stX (s' + 1) ^ e * ↑u ∈ Ideal.span {(2 : StageRing (s' + 1))}
  /-- the local contraction -/
  LC : LocalContraction (Gloc C.K v.1)
    (ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) δ

variable {P}

section Product

variable {s' : ℕ} [Fintype (Places C.K (P.S₀ (s' + 1)))]
  (OP : ∀ v : Places C.K (P.S₀ (s' + 1)), v.1 ∉ P.Pk → OldPlaceS P s' v)

/-- The per-place scalar, `1` above `2N`. -/
def δAtS (v : Places C.K (P.S₀ (s' + 1))) : StageRing (s' + 1) :=
  if h : v.1 ∉ P.Pk then (OP v h).δ else 1

/-- The per-place order, `0` above `2N`. -/
def eAtS (v : Places C.K (P.S₀ (s' + 1))) : ℕ :=
  if h : v.1 ∉ P.Pk then (OP v h).e else 0

/-- The per-place unit, `1` above `2N`. -/
def uAtS (v : Places C.K (P.S₀ (s' + 1))) : (StageRing (s' + 1))ˣ :=
  if h : v.1 ∉ P.Pk then (OP v h).u else 1

omit [(Ecurve ℓ).IsElliptic] [Fintype (Places C.K (P.S₀ (s' + 1)))] in
theorem δAtS_spec (v : Places C.K (P.S₀ (s' + 1))) :
    δAtS OP v - stX (s' + 1) ^ eAtS OP v * ↑(uAtS OP v) ∈ Ideal.span {(2 : StageRing (s' + 1))} := by
  unfold δAtS eAtS uAtS
  by_cases h : v.1 ∉ P.Pk
  · simp only [h, not_false_eq_true, dite_true]
    exact (OP v h).hδ
  · simp only [h, dite_false, pow_zero, Units.val_one, mul_one, sub_self]
    exact Ideal.zero_mem _

/-- **The common stage scalar** `δ_s = ∏_v δ_v`. -/
def δProdS : StageRing (s' + 1) := ∏ v, δAtS OP v

/-- **The rescaled old-place contractions** with the common scalar. Kind: definition. -/
def oldContrOfS : OldContrS P s' where
  δ := δProdS OP
  LC v hv := by
    have hmem : v ∈ (Finset.univ : Finset (Places C.K (P.S₀ (s' + 1)))) := Finset.mem_univ v
    have he : (∏ w ∈ Finset.univ.erase v, δAtS OP w) * (OP v hv).δ = δProdS OP := by
      rw [mul_comm, δProdS, ← Finset.mul_prod_erase _ _ hmem, δAtS, dite_eq_left hv]
    exact he ▸ (OP v hv).LC.smul (∏ w ∈ Finset.univ.erase v, δAtS OP w)

omit [(Ecurve ℓ).IsElliptic] in
/-- **R3 at the chain frame**: `δ_s ≡ X^{Σ e_v} · unit (mod 2)`. PROVED. -/
theorem δProdS_spec :
    δProdS OP - stX (s' + 1) ^ (∑ v, eAtS OP v) * ↑(∏ v, uAtS OP v) ∈
      Ideal.span {(2 : StageRing (s' + 1))} := by
  rw [← Ideal.Quotient.eq]
  have h : ∀ v, Ideal.Quotient.mk (Ideal.span {(2 : StageRing (s' + 1))}) (δAtS OP v) =
      Ideal.Quotient.mk _ (stX (s' + 1) ^ eAtS OP v * ↑(uAtS OP v)) :=
    fun v => Ideal.Quotient.eq.mpr (δAtS_spec OP v)
  rw [δProdS, map_prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Units.coe_prod,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end Product

section Stage

variable (OC : ∀ s', OldContrS P s')

/-- The stage `k⁰` (`0` at the stage `0`). -/
def kZS : ∀ s, ↑((selCx (selTS P s)).X 0) →ₗ[StageRing s] ↑((selCx (selDS P s)).X 0)
  | 0 => 0
  | s' + 1 => kZero (locDeltaS P (OC s'))

/-- The stage `k¹` (`0` at the stage `0`). -/
def kOS : ∀ s, ↑((selCx (selTS P s)).X 1) →ₗ[StageRing s] ↑((selCx (selDS P s)).X 1)
  | 0 => 0
  | s' + 1 => kOne (locDeltaS P (OC s'))

/-- The stage homotopy (`0` at the stage `0`). -/
def hOS : ∀ s, ↑((selCx (selTS P s)).X 1) →ₗ[StageRing s] ↑((selCx (selTS P s)).X 0)
  | 0 => 0
  | s' + 1 => hOne (locDeltaS P (OC s'))

/-- The stage scalar (`0` at the stage `0`). -/
def δFS : ∀ s, StageRing s
  | 0 => 0
  | s' + 1 => (OC s').δ

theorem kOS_d : ∀ s z, kOS OC s ((selCx (selTS P s)).d 0 1 rfl z) =
    (selCx (selDS P s)).d 0 1 rfl (kZS OC s z)
  | 0, _ => (map_zero _).symm
  | _ + 1, z => kOne_d _ z

theorem kOS_cycle : ∀ s z, (selCx (selTS P s)).d 1 2 rfl z = 0 →
    (selCx (selDS P s)).d 1 2 rfl (kOS OC s z) = 0
  | 0, _, _ => map_zero _
  | _ + 1, z, hz => kOne_cycle _ z hz

theorem kOS_j : ∀ s y, kOS OC s ((jDS P s).f 1 1 rfl y) = δFS OC s • y
  | 0, y => (zero_smul (StageRing 0) y).symm
  | s' + 1, y => kOne_j _ (presHomDTS_compat P (s' + 1)) y

theorem δS_sub_jk : ∀ s z, (selCx (selTS P s)).d 1 2 rfl z = 0 →
    δFS OC s • z - (jDS P s).f 1 1 rfl (kOS OC s z) = (selCx (selTS P s)).d 0 1 rfl (hOS OC s z)
  | 0, z, _ => by
    change (0 : StageRing 0) • z - (jDS P 0).f 1 1 rfl 0 = (selCx (selTS P 0)).d 0 1 rfl 0
    rw [map_zero, map_zero, sub_zero]
    exact zero_smul (StageRing 0) z
  | s' + 1, z, hz => delta_sub_jk _ (presHomDTS_compat P (s' + 1)) z hz

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
