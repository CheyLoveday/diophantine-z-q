import ZInQKernel.Contrib.OneProof.K16PlaceInvLiftLevels
import ZInQKernel.Contrib.OneProof.K16PlaceFrobLiftLevel
import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxBridge

/-!
# `InvLift` at the K16 odd place, unconditionally

Setting of `K16PlaceFrobLift` (at universe `0`, the universe of `K16CurveInputs`):
`D = katoOddPlaceD`, `I = katoOddPlaceI`, `N' = k16PlaceN'`, `F = k16PlaceF` with
`k16Place_hq : HasTwoAdicFrobenius N' F`.

For `T` free over `ℤ₂` with a finite basis and a `2`-adically continuous action
`ρT : D →* AddMonoid.End T`:

* **`k16Place_invLift`**: every level-`n` reduction `red : T →+ Mₙ` (for the action of `I`)
  satisfies `InvLift N' red`; `k16Place_invLift_red` for `T → T/2ⁿT = tateLevel ρT hT n`;
* `k16Place_invLift_ofCurve`, `k16Place_invLift_red_ofCurve`: the same, consuming a
  `K16CurveInputs` value (`cont` for continuity, `Module.Free.chooseBasis` for the basis; the field
  `rank` is not needed);
* `k16Place_badLevelH1Equiv`: `H¹(I, T/2ⁿT) ≃+ W ⧸ 2ⁿW` (`badLevelH1Equiv`, `InvLift` discharged);
* `k16Place_badLevelCohEquiv`: `subgroupCoh I 1 (T/2ⁿT) ≃+ W ⧸ 2ⁿW` (`badLevelCohEquivOfBasis` at
  the K16 place, all hypotheses discharged except the data `T`, `b`, `ρT`, continuity);
  `k16Place_badLevelCohEquiv_ofCurve`.

Here `W = badCoker N' F T = T^{N'} ⧸ (F - 1) T^{N'}`. Local instances: `D` compact, Hausdorff,
totally disconnected (`k16Place_compactSpace`, `k16Place_t2Space`,
`k16Place_totallyDisconnectedSpace`), and the two algebra instances of the base files.
-/

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory IsLocalRing ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois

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

section General

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  (ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)

include hT in
/-- **`InvLift` at the K16 place, unconditionally.** For `T` free over `ℤ₂` with a finite basis
`b` and a `2`-adically continuous action of `D_v` (through `ρT`), every level-`n` reduction
`red : T →+ Mₙ` for the action of `I_v` satisfies `InvLift N' red` with `N' = k16PlaceN'`. -/
theorem k16Place_invLift [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T)
    {Mn : Type} [AddCommGroup Mn] [DistribMulAction (katoOddPlaceI K v Ω Ω') Mn] {n : ℕ}
    {red : T →+ Mn} (hr : IsLevelReduction (G := katoOddPlaceI K v Ω Ω') n red) :
    InvLift (k16PlaceN' K v Ω Ω') red :=
  k16Tate_invLift ρT hT hρ (k16Place_hq K v Ω Ω') b hr

/-- `InvLift` at the K16 place for the reduction `T → T/2ⁿT = tateLevel ρT hT n`. -/
theorem k16Place_invLift_red [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) :
    InvLift (k16PlaceN' K v Ω Ω') (k16TateRed ρT hT n) :=
  k16Tate_invLift_red ρT hT hρ (k16Place_hq K v Ω Ω') b n

/-- **`badLevelH1Equiv` at the K16 place**: `H¹(I_v, T/2ⁿT) ≃+ W ⧸ 2ⁿW`, `InvLift` discharged. -/
def k16Place_badLevelH1Equiv [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) :
    contH1 (katoOddPlaceI K v Ω Ω') (tateLevel ρT hT n).obj.V ≃+
      badCoker (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T ⧸
        pw (badCoker (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T) n :=
  k16Tate_badLevelH1Equiv ρT hT hρ (k16Place_hq K v Ω Ω') b n

/-- **`badLevelCohEquivOfBasis` at the K16 place**:
`subgroupCoh I_v 1 (T/2ⁿT) ≃+ W ⧸ 2ⁿW`, with the levels `T/2ᵏT`, their finiteness (P1), their
discreteness and the absence of `2`-torsion in `T` discharged. -/
def k16Place_badLevelCohEquiv [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) :
    (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (tateLevel ρT hT n)).obj.V ≃+
      badCoker (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T ⧸
        pw (badCoker (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T) n :=
  haveI : ∀ k, Finite (tateLevel ρT hT k).obj.V := fun k => k16Tate_finite_level ρT hT b k
  badLevelCohEquivOfBasis (katoOddPlaceI K v Ω Ω') (k16Place_hq K v Ω Ω') b
    (fun k => (tateLevel ρT hT k).obj.V) (k16TateRed ρT hT)
    (fun k => k16TateRed_isLevelReduction ρT hT hρ _ k)
    (fun k => k16Tate_isDiscreteAction _ (tateLevel ρT hT k)) (tateLevel ρT hT n)
    (k16TateRed_isLevelReduction ρT hT hρ _ n) (k16Tate_isDiscreteAction _ (tateLevel ρT hT n))
    (k16Tate_two_torsion_free b)

/-- `k16Place_badLevelCohEquiv` is `badLevelCohEquiv` with the `InvLift` of
`k16Place_invLift_red`. -/
theorem k16Place_badLevelCohEquiv_eq [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) :
    k16Place_badLevelCohEquiv K v Ω Ω' ρT hT hρ b n =
      badLevelCohEquiv (katoOddPlaceI K v Ω Ω') (k16Place_hq K v Ω Ω') (tateLevel ρT hT n)
        (k16TateRed_isLevelReduction ρT hT hρ _ n)
        (k16Tate_isDiscreteAction _ (tateLevel ρT hT n)) (k16Tate_two_torsion_free b)
        (k16Place_invLift_red K v Ω Ω' ρT hT hρ b n) := rfl

end General

section Curve

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {q : ℕ}
  {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop} {ε : katoOddPlaceD K v Ω Ω' →* ℤˣ}

variable {K v Ω Ω'}

/-- **`InvLift` at the K16 place from the curve inputs**, for any level-`n` reduction. -/
theorem k16Place_invLift_ofCurve (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
    {Mn : Type} [AddCommGroup Mn] [DistribMulAction (katoOddPlaceI K v Ω Ω') Mn] {n : ℕ}
    {red : T →+ Mn} (hr : IsLevelReduction (G := katoOddPlaceI K v Ω Ω') n red) :
    InvLift (k16PlaceN' K v Ω Ω') red :=
  k16Place_invLift K v Ω Ω' ρT h.cont hρ (Module.Free.chooseBasis ℤ_[2] T) hr

/-- **`InvLift` at the K16 place from the curve inputs**, for `T → T/2ⁿT` with the action of
`D_v` on `T` through `ρT`. -/
theorem k16Place_invLift_red_ofCurve (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (n : ℕ) :
    letI := k16TateAction ρT
    InvLift (k16PlaceN' K v Ω Ω') (k16TateRed ρT h.cont n) :=
  letI := k16TateAction ρT
  k16Place_invLift_red K v Ω Ω' ρT h.cont (fun _ _ => rfl) (Module.Free.chooseBasis ℤ_[2] T) n

/-- `subgroupCoh I_v 1 (T/2ⁿT) ≃+ W ⧸ 2ⁿW` from the curve inputs. -/
def k16Place_badLevelCohEquiv_ofCurve (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    [DistribMulAction (katoOddPlaceD K v Ω Ω') T]
    (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t) (n : ℕ) :
    (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (tateLevel ρT h.cont n)).obj.V ≃+
      badCoker (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T ⧸
        pw (badCoker (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T) n :=
  k16Place_badLevelCohEquiv K v Ω Ω' ρT h.cont hρ (Module.Free.chooseBasis ℤ_[2] T) n

end Curve

end ZInQ.Contrib.K16LocalCone
