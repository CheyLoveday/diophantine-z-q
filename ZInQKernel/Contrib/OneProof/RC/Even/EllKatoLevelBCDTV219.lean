import ZInQKernel.Contrib.OneProof.RC.Even.EllKatoLevelBCDT
import ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridgeV219

/-!
# App E v2.19: `EllKatoLevelBCDT` with the newform provider

Each theorem here is the theorem of the same name without the suffix `_v219` in
`ZInQKernel.Contrib.OneProof.RC.Even.EllKatoLevelBCDT`, with the binder `hNP :
NewformProvider.TwistNewformProviderE1` in place of `bcdtThmAPrinted : BCDTThmAPrinted` (Theorem A
of Breuil–Conrad–Diamond–Taylor) and the App E theorems it uses replaced by their `_v219` editions.
Statements and proofs are otherwise those of the original; no earlier file is changed.
-/

namespace ZInQ.Manuscript.RC.Even.LevelBCDT

open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.Even.NewformLevel
open ZInQ.Manuscript.RC.Even.KatoLS

/-- App E v2.19 edition of `katoLevelBCDT_of_level` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllKatoLevelBCDT`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem katoLevelBCDT_of_level_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a)
    (serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a)
    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3)
    (serre1972Sec41Rem2Trace : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2)
    (tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (ℓ : ℕ) (hAdm : Adm ℓ) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve ℓ) N w)
    (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep (Ecurve ℓ)) (hW : W.N = ellNW hFE) :
    ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT W := by
  obtain ⟨M, -, -, -, hiff, -, hMeq⟩ := newform_level_eq_ellNW_badSet_adm_v219 hNP
    ddtProp212a serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
    carayolThmAFrob ℓ hAdm hNFE hM94
  have hWM : W.N = M := hW.trans hMeq.symm
  intro p hp
  rw [hWM, hiff p hp, ellGoodAt_iff_not_mem_ellBadSet hAdm hp, not_not]

end ZInQ.Manuscript.RC.Even.LevelBCDT
