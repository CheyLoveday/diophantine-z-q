import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoVfRep
import ZInQKernel.Contrib.OneProof.K16KatoDSCons

/-!
# Kato's lattice `V_{O_λ}(f)` as a lattice of the newform representation

For Kato's `V_{F_λ}(f)` packaged as `Vf : KatoVfRep Nf a`, the lattice `Vf.T` (Kato's `V_{O_λ}(f)`, (8.1.3), p. 180)
is a `KatoLattice` of the newform representation `KatoNewformRep.ofDS (Vf.toRep₀ …) …` built from `Vf`. The
space, its module structures and the representation of that newform representation are `Vf`'s by definition, so
the lattice and its four properties are `Vf`'s fields unchanged (`KatoVfRep.katoLattice`, with
`KatoVfRep.katoLattice_L` by `rfl`).

The definition adds nothing to Kato's lattice: a finitely generated, Galois-stable `ℤ₂`-submodule spanning `V` over
`ℚ₂`, which is what `KatoLattice` asks for.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.K16KatoDS ZInQ.Contrib.K16KatoModular ZInQ.Contrib.K16KatoTwist

attribute [local instance] KatoVfRep.acg KatoVfRep.modQ KatoVfRep.modZ KatoVfRep.tower KatoVfRep.fin

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

/-- **Kato's lattice `V_{O_λ}(f)` as a lattice of the newform representation built from `Vf`**: the lattice is
`Vf.T` (Kato (8.1.3), p. 180), with `Vf`'s finiteness, spanning and stability. -/
def KatoVfRep.katoLattice {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {Nf : ℕ} {a : ℕ → ℤ}
    (Vf : KatoVfRep Nf a) (hNf : 0 < Nf)
    (ha : ∀ (Wz : WeierstrassCurve ℤ), Wz.map (Int.castRingHom ℚ) = E' →
      ∀ (p : ℕ), Nat.Prime p → ¬ (p : ℤ) ∣ Wz.Δ → a p = ellTraceOfFrob Wz p)
    (hDS : DeligneSerre32) (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E') (hE : EllNoCMQbar E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic] (hWz : Wz.map (Int.castRingHom ℚ) = E')
    (S : Finset ℕ) (h2 : 2 ∈ S) (hΔ : ∀ p, Nat.Prime p → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) :
    KatoLattice (KatoNewformRep.ofDS (Vf.toRep₀ hNf ha) hDS hS hE Wz hWz S h2 hΔ hTr h81) where
  L := Vf.T
  fg := Vf.T_fg
  span_eq := Vf.T_span
  stable := Vf.T_stable

/-- The lattice of `KatoVfRep.katoLattice` is `Vf.T` (by definition). -/
theorem KatoVfRep.katoLattice_L {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {Nf : ℕ} {a : ℕ → ℤ}
    (Vf : KatoVfRep Nf a) (hNf : 0 < Nf)
    (ha : ∀ (Wz : WeierstrassCurve ℤ), Wz.map (Int.castRingHom ℚ) = E' →
      ∀ (p : ℕ), Nat.Prime p → ¬ (p : ℤ) ∣ Wz.Δ → a p = ellTraceOfFrob Wz p)
    (hDS : DeligneSerre32) (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E') (hE : EllNoCMQbar E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic] (hWz : Wz.map (Int.castRingHom ℚ) = E')
    (S : Finset ℕ) (h2 : 2 ∈ S) (hΔ : ∀ p, Nat.Prime p → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) :
    (Vf.katoLattice hNf ha hDS hS hE Wz hWz S h2 hΔ hTr h81).L = Vf.T :=
  rfl

end ZInQ.Manuscript.RC.Even.ExpStar
