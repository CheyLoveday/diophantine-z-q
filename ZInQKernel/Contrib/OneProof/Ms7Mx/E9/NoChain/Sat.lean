import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Core

/-!
# Satisfiability of the start pin, and its weakness

Manuscript `diophantine_zq.tex`, the start pairing (tex 3705–3876) and tex 4150.

The named input `StartPin0 N s` (kind M) is the tree's `Ms7E9.StartPairing0` with a closed
paired class. The cup products of a `SelPairData` are data, not the genuine Selmer cup product,
so the input does not exclude the zero pairing. This file makes that explicit:

* `zeroGCx`, `zeroPairData` (definitions): the zero complex and the zero pairing data;
* **`startPin0_zero`** (definition): a start pin at every stage of every no-chain presentation,
  with the zero pairing, hence the zero retained functional. In particular the input is
  satisfiable at `ℓ = 11` (`startPin0_eleven`).

So the retained functional of `noChainGenuineOf` is as genuine as the pins passed in: the
faithful choice is the text's pairing `PD(−, j⁻¹c(z))` of tex 3705–3876, which the tree does not
yet construct. Kind: definitions (a weakness record, not a proof of the text's pairing).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom GPair SelData SelPairData selCx)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE famXE famEUE)
open scoped Classical
open scoped PowerSeries.WithPiTopology

/-- The zero complex. Kind: definition. -/
def zeroGCx (S : Type) [CommRing S] : GCx S where
  X := fun _ => ModuleCat.of S PUnit
  d := fun _ _ _ => 0
  d_d := fun _ _ _ _ _ _ => rfl

/-- **The zero pairing data** between any two Selmer data: zero target complexes, zero cup
products and zero homotopies. Kind: definition. -/
def zeroPairData {S : Type} [CommRing S] (D D' : SelData S) : SelPairData D D' where
  E := zeroGCx S
  EL := zeroGCx S
  resE := ⟨fun _ _ _ => 0, by intros; rfl⟩
  cupG := ⟨fun _ _ _ _ => 0, by intros; rfl⟩
  cupL := ⟨fun _ _ _ _ => 0, by intros; rfl⟩
  compat := by intros; rfl
  hU := fun _ _ _ _ => 0
  isotropy := by intros; rfl

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **A start pin with the zero pairing** at every stage (the input does not exclude it).
Kind: definition. -/
def startPin0_zero (N : NoChainPres C D F x G.toFamily) (s : ℕ) : StartPin0 N s where
  R :=
    { DPp := suppDataS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famM0 N s s) (famConds0 N s s)
        (placeE N s) (famXE N s s) (famEUE N s s) ∅
      Q := zeroPairData _ _
      tr := 0
      htr := fun _ => rfl
      zP := 0 }
  hzP := map_zero _

/-- **The start pin is satisfiable at `ℓ = 11`.** Kind: PROVED. -/
theorem startPin0_eleven {C : TateCoef (Ecurve 11)} {D : RCData 11} {F : Family} {x : Addr F.b}
    {G : GenuineFamilyMovingCharacter C.K 11 F.Q} [(Ecurve 11).IsElliptic]
    (N : NoChainPres C D F x G.toFamily) (s : ℕ) : Nonempty (StartPin0 N s) :=
  ⟨startPin0_zero N s⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E9
