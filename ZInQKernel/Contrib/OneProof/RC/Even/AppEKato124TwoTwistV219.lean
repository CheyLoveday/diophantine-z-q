import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato124TwoTwist
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistNewformV219

/-!
# App E v2.19: `AppEKato124TwoTwist` with the newform provider

Each theorem here is the theorem of the same name without the suffix `_v219` in
`ZInQKernel.Contrib.OneProof.RC.Even.AppEKato124TwoTwist`, with the binder `hNP :
NewformProvider.TwistNewformProviderE1` in place of `bcdtThmAPrinted : BCDTThmAPrinted` (Theorem A
of Breuil–Conrad–Diamond–Taylor) and the App E theorems it uses replaced by their `_v219` editions.
Statements and proofs are otherwise those of the original; no earlier file is changed.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.Even.Kato124Two

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoDS ZInQ.Contrib.K16KatoModular ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.CloudB3RC53

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic

/-- App E v2.19 edition of `kato1242Eta_twCurve` (module
`ZInQKernel.Contrib.OneProof.RC.Even.AppEKato124TwoTwist`): the same statement and proof, with
the binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem kato1242Eta_twCurve_v219 (hK : KatoThm124TwoNF)
    (hNP : NewformProvider.TwistNewformProviderE1) (hDS : DeligneSerre32)
    (ℓ : ℕ) [NeZero ℓ] (hℓodd : Odd (ℓ : ℤ))
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hOpen : EllNoCMOpen)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ)) {N : ℕ} :
    ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)) :=
  kato1242Eta_twCurve_of hK hDS ℓ hSerre hOpen hTr fun h hh0 hodd _ =>
    TwistNewform.newform_qtwist_ecurve_of_odd_v219 hNP ℓ hℓodd h hh0 hodd

end ZInQ.Manuscript.RC.Even.Kato124Two
