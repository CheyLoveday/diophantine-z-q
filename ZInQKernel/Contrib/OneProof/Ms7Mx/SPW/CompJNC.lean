import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CompJ
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CompJCochain

/-!
# The no-chain instance: the per-place δ-inverse of `jD` from old-place contractions

Manuscript `diophantine_zq.tex`, tex 3837–3842: over `S` the only differences between the
transported conditions and their orthogonal ones are at the old places (zero into full); above
`2N` the inclusion is the identity. Given a local contraction of the full local complex at every
old place (`LocalContraction`, tex 3729–3735, 3756–3779), `jD N s` has a δ-inverse in degrees
`≤ 1` on cochains.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **The local δ-inverse at one place of `S₀(s)`**: the identity above `2N`; from a local
contraction of the full local complex at an old place. Kind: definition. -/
def pairDelta (s s' : ℕ) (v : Places C.K (N.S₀ s)) (δ : StageRing (s' + 1))
    (LCv : v.1 ∉ placesTwoN C.K ℓ →
      LocalContraction (Gloc C.K v.1) (ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (s' + 1))) δ) :
    LocDelta (condPair N s s' v).cD.U (condPair N s s' v).cT.U
      (locAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v)
      (condPair N s s' v).cD.i (condPair N s s' v).cT.i (condPair N s s' v).f δ := by
  unfold condPair
  by_cases hP : v.1 ∈ placesTwoN C.K ℓ
  · rw [dite_eq_left hP]
    exact LocDelta.ofId _ _ _ δ
  · rw [dite_eq_right hP]
    exact LocDelta.ofZeroFull (LCv hP)

/-- **Old-place contractions at a stage**: a common scalar `δ` and, at every old place of
`S₀(s'+1)` (outside `2N`), a local contraction of the full local complex of the dual module with
scalar `δ` (tex 3729–3735). -/
structure OldContr (s' : ℕ) where
  /-- the common scalar -/
  δ : StageRing (s' + 1)
  /-- the local contractions -/
  LC : ∀ v : Places C.K (N.S₀ (s' + 1)), v.1 ∉ placesTwoN C.K ℓ →
    LocalContraction (Gloc C.K v.1)
      (ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) δ

/-- **The per-place δ-inverse of `jD N (s'+1)`.** Kind: definition. -/
def locDeltaNC {s' : ℕ} (O : OldContr N s') :
    ∀ v, LocDelta ((presCondD N (s' + 1)).U v) ((presCondT N (s' + 1)).U v)
      (localCx (StageRing (s' + 1)) (GKS C.K (N.S₀ (s' + 1)))
        (presGv C.K (N.S₀ (s' + 1)) (N.S₀ (s' + 1)) (placeE N (s' + 1)))
        (presLoc C.K (N.S₀ (s' + 1)) (N.S₀ (s' + 1)) (placeE N (s' + 1)))
        (famMD N (s' + 1) (s' + 1)) v)
      ((presCondD N (s' + 1)).i v) ((presCondT N (s' + 1)).i v) (presHomDT N (s' + 1) v) O.δ
  | Sum.inl v => pairDelta N (s' + 1) s' v O.δ (O.LC v)
  | Sum.inr j => j.1.elim

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
