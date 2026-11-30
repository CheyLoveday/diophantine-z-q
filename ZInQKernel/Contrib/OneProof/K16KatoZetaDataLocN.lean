import ZInQKernel.Contrib.OneProof.K16KatoZetaDataLocW

/-!
# The native `zloc`, stated without any forgetful map

`KatoZetaDataLoc.zloc` (`K16KatoZetaDataLoc`) is defined through the superseded `toZetaData`
(harmless: it only reads `L` and `z`). Here the same object is written directly from `Z.L` and
`Z.z`, with no forgetful map at all:

* `katoLA L D`, `katoLt L D`, `katoLA_tors L D`: the coefficient tower of `L(1) ⊗ ℤ₂[(ℤ/D)ˣ]`;
* `KatoZetaDataLoc.zlocN Z D := 1 ⊗ katoLocOfTower (Z.z D)` in `katoH1locNatL Z.L D`;
* `zloc_eq_zlocN`, `zlocAt_eq_zlocN` (both `rfl`): the existing `zloc` / `zlocAt` are this object;
* `zlocN_layer`: the `m`-th integral layer is `loc₂` of the descended global class of `Z.z D`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-- The coefficient tower of `L(1) ⊗ ℤ₂[(ℤ/D)ˣ]`. -/
abbrev katoLA (L : KatoLattice W) (D : ℕ+) :=
  katoNATA (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont D (katoL1Cont L))

/-- Its transitions. -/
abbrev katoLt (L : KatoLattice W) (D : ℕ+) :=
  katoNATτ (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont D (katoL1Cont L))

/-- Its torsion. -/
abbrev katoLA_tors (L : KatoLattice W) (D : ℕ+) :=
  katoNATA_tors (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D)
    (katoShapCont D (katoL1Cont L))

namespace KatoZetaDataLoc

variable (Z : KatoZetaDataLoc W M Pd)

/-- **The native localization at `2` of `Z.z D`**, written from `Z.L` and `Z.z` only. -/
def zlocN (D : ℕ+) : katoH1locNatL Z.L D :=
  (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] katoLocOfTower 1 (katoLA_tors Z.L D) M (Z.z D)

theorem zloc_eq_zlocN (D : ℕ+) : Z.zloc D = Z.zlocN D := rfl

theorem zlocAt_eq_zlocN (m : ℕ) : Z.zlocAt m = Z.zlocN (Nat.toPNat' m) := rfl

/-- **The `m`-th integral layer of `zlocN` is `loc₂` of the descended global class.** -/
theorem zlocN_layer (D : ℕ+) (m : ℕ) :
    ((katoLocOfTower 1 (katoLA_tors Z.L D) M (Z.z D) :
      katoLocLim 1 (katoLA Z.L D) (katoLt Z.L D) (katoLA_tors Z.L D)) :
        katoLocPi 1 (katoLA Z.L D) (katoLA_tors Z.L D)) m =
      (katoLocRes2 M 1 (katoLA Z.L D m)).hom
        (katoGlobDesc M 1 m ((Z.z D : katoKOH M 1 (katoLA Z.L D) (katoLt Z.L D)).1 0 m)) :=
  katoLocOfTower_apply 1 (katoLA_tors Z.L D) M (Z.z D) m

end KatoZetaDataLoc

end ZInQ.Manuscript.RC.KatoSupport
