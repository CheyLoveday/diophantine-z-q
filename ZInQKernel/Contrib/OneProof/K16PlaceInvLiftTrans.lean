import ZInQKernel.Contrib.OneProof.K16PlaceInvLift

/-!
# Transitions of the K16-place level identifications, `InvLift` discharged

Setting of `K16PlaceInvLift`. With `πₙ = tateRed ρT hT n : T/2ⁿ⁺¹T ⟶ T/2ⁿT`:

* `k16Place_badLevelCohEquiv_trans`: `k16Place_badLevelCohEquiv` is compatible with `πₙ` and
  `pwTrans` (from `badLevelCohEquiv_trans`);
* `k16Place_badLevelCohZ2Equiv`, `k16Place_badLevelCohZ2Equiv_trans`: the concrete form landing in
  the `ℤ₂`-module `invNSub N' T ⧸ frobRangeSub N' F T` (for a `ℤ₂`-linear action), `InvLift`
  discharged.

Local instances: `D` compact, Hausdorff, totally disconnected, and the two algebra instances of the
base files.
-/

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory IsLocalRing ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.TwistedCoefficients

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

attribute [local instance] k16Place_compactSpace k16Place_t2Space
  k16Place_totallyDisconnectedSpace

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  (ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)

/-- **Transitions of `k16Place_badLevelCohEquiv`** along `T/2ⁿ⁺¹T ⟶ T/2ⁿT`. -/
theorem k16Place_badLevelCohEquiv_trans [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ)
    (w : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (tateLevel ρT hT (n + 1))).obj.V) :
    k16Place_badLevelCohEquiv K v Ω Ω' ρT hT hρ b n
        (((subgroupCohFunctor (katoOddPlaceI K v Ω Ω') 1).map (tateRed ρT hT n)).hom.hom.hom w) =
      pwTrans _ n (k16Place_badLevelCohEquiv K v Ω Ω' ρT hT hρ b (n + 1) w) :=
  badLevelCohEquiv_trans (katoOddPlaceI K v Ω Ω') (k16Place_hq K v Ω Ω') (tateRed ρT hT n)
    (k16TateRed_isLevelReduction ρT hT hρ _ (n + 1)) (k16TateRed_isLevelReduction ρT hT hρ _ n)
    (k16Tate_isDiscreteAction _ (tateLevel ρT hT (n + 1)))
    (k16Tate_isDiscreteAction _ (tateLevel ρT hT n)) (k16Tate_two_torsion_free b)
    (k16Place_invLift_red K v Ω Ω' ρT hT hρ b (n + 1))
    (k16Place_invLift_red K v Ω Ω' ρT hT hρ b n) (fun _ => rfl) w

/-- **The concrete level identification at the K16 place**:
`subgroupCoh I_v 1 (T/2ⁿT) ≃+ W₂ ⧸ 2ⁿW₂` with `W₂ = invNSub N' T ⧸ frobRangeSub N' F T`, for a
`ℤ₂`-linear action, `InvLift` discharged. -/
def k16Place_badLevelCohZ2Equiv [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) :
    (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (tateLevel ρT hT n)).obj.V ≃+
      (invNSub (k16PlaceN' K v Ω Ω') T ⧸ frobRangeSub (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T) ⧸
        pw (invNSub (k16PlaceN' K v Ω Ω') T ⧸
          frobRangeSub (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T) n :=
  badLevelCohZ2Equiv (katoOddPlaceI K v Ω Ω') (k16Place_hq K v Ω Ω') (tateLevel ρT hT n)
    (k16TateRed_isLevelReduction ρT hT hρ _ n) (k16Tate_isDiscreteAction _ (tateLevel ρT hT n))
    (k16Tate_two_torsion_free b) (k16Place_invLift_red K v Ω Ω' ρT hT hρ b n)

/-- **Transitions of the concrete level identification at the K16 place.** -/
theorem k16Place_badLevelCohZ2Equiv_trans [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ)
    (w : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (tateLevel ρT hT (n + 1))).obj.V) :
    k16Place_badLevelCohZ2Equiv K v Ω Ω' ρT hT hρ b n
        (((subgroupCohFunctor (katoOddPlaceI K v Ω Ω') 1).map (tateRed ρT hT n)).hom.hom.hom w) =
      pwTrans _ n (k16Place_badLevelCohZ2Equiv K v Ω Ω' ρT hT hρ b (n + 1) w) :=
  badLevelCohZ2Equiv_trans (katoOddPlaceI K v Ω Ω') (k16Place_hq K v Ω Ω') (tateRed ρT hT n)
    (k16TateRed_isLevelReduction ρT hT hρ _ (n + 1)) (k16TateRed_isLevelReduction ρT hT hρ _ n)
    (k16Tate_isDiscreteAction _ (tateLevel ρT hT (n + 1)))
    (k16Tate_isDiscreteAction _ (tateLevel ρT hT n)) (k16Tate_two_torsion_free b)
    (k16Place_invLift_red K v Ω Ω' ρT hT hρ b (n + 1))
    (k16Place_invLift_red K v Ω Ω' ρT hT hρ b n) (fun _ => rfl) w

end ZInQ.Contrib.K16LocalCone
