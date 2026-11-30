import ZInQKernel.Contrib.OneProof.K16InvLiftComplete
import ZInQKernel.Contrib.OneProof.K16CurveInputs

/-!
# The level modules `T/2ⁿT` are finite discrete, and `InvLift` for them

Let `D` be a topological group, `T` an abelian group with an action `ρT : D →* AddMonoid.End T`
that is continuous for the `2`-adic topology (`IsTwoAdicContinuous ρT`), and `I ≤ D` a subgroup.

P1 (finiteness).
* `k16Tate_finite_quot`: for `T` free over `ℤ₂` with a finite basis `b`, `T ⧸ 2ⁿT` is finite
  (through `tateCoordEquiv b n : T ⧸ 2ⁿT ≃+ (ι → ZMod 2ⁿ)`); `k16Tate_finite_quot_of_free` for
  `Module.Free` and `Module.Finite`;
* `k16Tate_finite_level`: hence `(tateLevel ρT hT n).obj.V` is finite;
* `k16Tate_isDiscreteAction`: the restriction to `I` of a discrete `D`-module is a discrete
  `I`-module in the sense of `IsDiscreteAction` (open stabilisers in `I`).

P2 (abstract `InvLift`).
* `k16TateRed n : T →+ (tateLevel ρT hT n).obj.V`, the quotient map, is a level-`n` reduction for
  the action of `I` (`k16TateRed_isLevelReduction`), for any `D`-action on `T` agreeing with `ρT`
  (`hρ : ∀ g t, g • t = ρT g t`);
* `k16Tate_invLift`: under `HasTwoAdicFrobenius N' F` (on `I`), every level-`n` reduction
  `red : T →+ Mₙ` satisfies `InvLift N' red`, with hypotheses only: a finite `ℤ₂`-basis of `T` and
  `IsTwoAdicContinuous ρT` (no `ℤ₂`-linearity of the action is needed);
* `k16Tate_two_torsion_free`: a free `ℤ₂`-module has no `2`-torsion (the `h2` hypothesis of
  `badLevelH1Equiv`);
* `k16Tate_badLevelH1Equiv`: `badLevelH1Equiv` for `Mₙ = T/2ⁿT` with `InvLift` discharged.
* `k16TateAction ρT`: the action of `D` on `T` through `ρT`, as a definition (no instance), with
  `k16TateAction_smul`.
-/

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory ZInQ.Contrib.TwoAdicCohomology ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.EtaleFieldGalois

/-! ### P1: finiteness of the levels -/

section Finite

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]

/-- `T ⧸ 2ⁿT` is finite for `T` free over `ℤ₂` with a finite basis. -/
theorem k16Tate_finite_quot {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) :
    Finite (T ⧸ twoPowSub T n) := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  exact Finite.of_equiv _ (tateCoordEquiv b n).symm.toEquiv

/-- `T ⧸ 2ⁿT` is finite for `T` finite free over `ℤ₂`. -/
theorem k16Tate_finite_quot_of_free [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] (n : ℕ) :
    Finite (T ⧸ twoPowSub T n) :=
  k16Tate_finite_quot (Module.Free.chooseBasis ℤ_[2] T) n

variable {D : Type} [Group D] [TopologicalSpace D] (ρT : D →* AddMonoid.End T)
  (hT : IsTwoAdicContinuous ρT)

/-- **P1.** The level module `tateLevel ρT hT n = T/2ⁿT` is finite. -/
theorem k16Tate_finite_level {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) :
    Finite (tateLevel ρT hT n).obj.V :=
  k16Tate_finite_quot b n

end Finite

section Discrete

variable {D : Type} [Group D] [TopologicalSpace D]

/-- The restriction to a subgroup `I` of a discrete `D`-module is discrete: every stabiliser in
`I` is open. -/
theorem k16Tate_isDiscreteAction (I : Subgroup D) (N : DiscMod D) :
    IsDiscreteAction I N.obj.V := fun m =>
  (N.isOpen_stab m).preimage continuous_subtype_val

end Discrete

/-! ### The action through `ρT` and the reductions -/

section Action

variable {D : Type} [Group D] {T : Type} [AddCommGroup T] (ρT : D →* AddMonoid.End T)

/-- The action of `D` on `T` through `ρT` (a definition; use with `letI`). -/
@[reducible] def k16TateAction : DistribMulAction D T := DistribMulAction.compHom T ρT

theorem k16TateAction_smul (g : D) (t : T) :
    (k16TateAction ρT).toSMul.smul g t = ρT g t := rfl

variable [TopologicalSpace D] (hT : IsTwoAdicContinuous ρT)

/-- The quotient map `T → T/2ⁿT = tateLevel ρT hT n`. -/
def k16TateRed (n : ℕ) : T →+ (tateLevel ρT hT n).obj.V :=
  QuotientAddGroup.mk' (twoPowSub T n)

theorem k16TateRed_apply (n : ℕ) (t : T) :
    k16TateRed ρT hT n t = (t : T ⧸ twoPowSub T n) := rfl

/-- **`T → T/2ⁿT` is a level-`n` reduction** for the action of a subgroup `I ≤ D`, for any
`D`-action on `T` agreeing with `ρT`. -/
theorem k16TateRed_isLevelReduction [DistribMulAction D T] (hρ : ∀ (g : D) (t : T), g • t = ρT g t)
    (I : Subgroup D) (n : ℕ) : IsLevelReduction (G := I) n (k16TateRed ρT hT n) where
  equivariant g t := by
    change (((g : D) • t : T) : T ⧸ twoPowSub T n) = ((ρT g t : T) : T ⧸ twoPowSub T n)
    rw [hρ]
  surjective := QuotientAddGroup.mk'_surjective _
  ker t := by
    change (t : T ⧸ twoPowSub T n) = (0 : T ⧸ twoPowSub T n) ↔ _
    rw [QuotientAddGroup.eq_zero_iff, mem_twoPowSub]
    exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩

end Action

/-! ### P2: `InvLift` for the Tate levels -/

section InvLift

variable {D : Type} [Group D] [TopologicalSpace D] {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  (ρT : D →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)

/-- A module with a `ℤ₂`-basis has no `2`-torsion. -/
theorem k16Tate_two_torsion_free {ι : Type} (b : Module.Basis ι ℤ_[2] T) :
    ∀ t : T, 2 • t = 0 → t = 0 := by
  intro t ht
  have h2 : (2 : ℤ_[2]) • t = 0 := by rw [ofNat_smul_eq_nsmul ℤ_[2] 2 t, ht]
  apply b.repr.injective
  refine Finsupp.ext fun i => ?_
  have h := congrArg (fun x => b.repr x i) h2
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h
  rw [map_zero, Finsupp.zero_apply]
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

include hT in
/-- **P2, abstract form.** Let `I ≤ D` carry `HasTwoAdicFrobenius N' F`, let `T` be free over `ℤ₂`
with a finite basis, and let the action of `D` on `T` (through `ρT`) be `2`-adically continuous.
Then every level-`n` reduction `red : T →+ Mₙ` (for the action of `I`) satisfies `InvLift N' red`.
The levels used are `tateLevel ρT hT k = T/2ᵏT` (finite by P1, discrete by
`tateLevelAction_isDiscrete`). -/
theorem k16Tate_invLift [DistribMulAction D T] (hρ : ∀ (g : D) (t : T), g • t = ρT g t)
    {I : Subgroup D} {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T)
    {Mn : Type} [AddCommGroup Mn] [DistribMulAction I Mn] {n : ℕ} {red : T →+ Mn}
    (hr : IsLevelReduction (G := I) n red) : InvLift N' red := by
  have : ∀ k, Finite (tateLevel ρT hT k).obj.V := fun k => k16Tate_finite_level ρT hT b k
  exact invLift_of_hasTwoAdicFrobenius_of_basis hq b (fun k => (tateLevel ρT hT k).obj.V)
    (k16TateRed ρT hT) (fun k => k16TateRed_isLevelReduction ρT hT hρ I k)
    (fun k => k16Tate_isDiscreteAction I (tateLevel ρT hT k)) hr

/-- `InvLift` for the reduction `T → T/2ⁿT` itself. -/
theorem k16Tate_invLift_red [DistribMulAction D T] (hρ : ∀ (g : D) (t : T), g • t = ρT g t)
    {I : Subgroup D} {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) :
    InvLift N' (k16TateRed ρT hT n) :=
  k16Tate_invLift ρT hT hρ hq b (k16TateRed_isLevelReduction ρT hT hρ I n)

/-- **`badLevelH1Equiv` for `Mₙ = T/2ⁿT`, `InvLift` discharged**:
`H¹(I, T/2ⁿT) ≃+ W ⧸ 2ⁿW` with `W = badCoker N' F T`. -/
def k16Tate_badLevelH1Equiv [IsTopologicalGroup D] [DistribMulAction D T]
    (hρ : ∀ (g : D) (t : T), g • t = ρT g t)
    {I : Subgroup D} {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) :
    contH1 I (tateLevel ρT hT n).obj.V ≃+ badCoker N' F T ⧸ pw (badCoker N' F T) n :=
  badLevelH1Equiv hq (k16TateRed_isLevelReduction ρT hT hρ I n)
    (k16Tate_isDiscreteAction I (tateLevel ρT hT n)) (k16Tate_two_torsion_free b)
    (k16Tate_invLift_red ρT hT hρ hq b n)

end InvLift

end ZInQ.Contrib.K16LocalCone
