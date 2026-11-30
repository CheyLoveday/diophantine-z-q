import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV214Chain
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneTrOfCount
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2SelfDual

/-! # Appendix E, version 2.14: pins for the headline binders (interim)

The v2.14 headline replaces some binders of v2.12 by guarded or narrowed forms. These lemmas
recover the forms the assembly chain consumes:
* the degree and point-count binders are guarded by `Δ(E_ℓ) ≠ 0` and discharged by
  `ecurveZ_Δ_ne_zero`;
* Milne's Prop. 8.3 for the integral model `ecurveZ ℓ` then follows from the reduction comparison,
  the degree clause and the point count (`milneEC2Prop83Tr_of_count`, `milneEC2Prop83C_of_points_red`);
* the Hodge–Tate leaf at `ellE ℓ 1` follows from its weight-`1` half through Milne's Prop. 8.3 and
  `TateSenH1` (`v2HodgeTateLeaf_ecurve_of_one`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AssembledV2

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.PAdicHodge

variable (ℓ : ℕ) [NeZero ℓ]

/-- The guarded degree binder at `E_ℓ`, discharged by `Δ(E_ℓ) ≠ 0`. -/
theorem ellDeg_of_guard
    (hDegG : (ecurveZ ℓ).Δ ≠ 0 → MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ)) :
    MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ) :=
  hDegG ecurveZ_Δ_ne_zero

/-- The guarded point-count binder at `E_ℓ`, discharged by `Δ(E_ℓ) ≠ 0`. -/
theorem ellCount_of_guard
    (hCountG : (ecurveZ ℓ).Δ ≠ 0 → MilneAV191Count (ecurveZ ℓ) (ellBadSet ℓ)) :
    MilneAV191Count (ecurveZ ℓ) (ellBadSet ℓ) :=
  hCountG ecurveZ_Δ_ne_zero

/-- Milne's Prop. 8.3, trace clause, at `E_ℓ` from the guarded binders. -/
theorem ellTr_of_guards
    (hDegG : (ecurveZ ℓ).Δ ≠ 0 → MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hCountG : (ecurveZ ℓ).Δ ≠ 0 → MilneAV191Count (ecurveZ ℓ) (ellBadSet ℓ)) :
    MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ) :=
  milneEC2Prop83Tr_of_count (ecurveZ ℓ) (ellBadSet ℓ) (milneEC2Red83_proved _ _)
    (ellDeg_of_guard ℓ hDegG) (ellCount_of_guard ℓ hCountG)

/-- Milne's Prop. 8.3 at `E_ℓ` from the guarded binders. -/
theorem ell83_of_guards
    (hDegG : (ecurveZ ℓ).Δ ≠ 0 → MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hCountG : (ecurveZ ℓ).Δ ≠ 0 → MilneAV191Count (ecurveZ ℓ) (ellBadSet ℓ)) :
    MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ) :=
  milneEC2Prop83C_of_points_red (ecurveZ ℓ) (ellBadSet ℓ) (ellTr_of_guards ℓ hDegG hCountG)
    (ellDeg_of_guard ℓ hDegG)

/-- The Hodge–Tate leaf at `ellE ℓ 1` from its weight-`1` half (the narrowed headline binder). -/
theorem ellHodgeTate_of_one [(ellE ℓ 1).IsElliptic]
    (hDegG : (ecurveZ ℓ).Δ ≠ 0 → MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hCountG : (ecurveZ ℓ).Δ ≠ 0 → MilneAV191Count (ecurveZ ℓ) (ellBadSet ℓ))
    (hTS : TateSenH1) (hD1 : V2HodgeTateLeaf1 (ellE ℓ 1)) : V2HodgeTateLeaf (ellE ℓ 1) :=
  v2HodgeTateLeaf_ecurve_of_one ℓ (ell83_of_guards ℓ hDegG hCountG) hTS (ellE_one_eq ℓ) hD1

end ZInQ.Manuscript.RC.Even.AssembledV2
