import ZInQKernel.Contrib.OneProof.K16CoeffFrobenius
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateAddEnd
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateLevelsTwist
import ZInQKernel.Contrib.OneProof.K16BadPlaceFrobTLevel
import ZInQKernel.Contrib.OneProof.K16DeletedPlaceSpecialGood
import ZInQKernel.Contrib.OneProof.K16CurveInputs
import ZInQKernel.Contrib.OneProof.K16PlaceInvLiftLevels

/-! # The Tate module at a deleted odd place: L4's `T`-side inputs

`T = ellTate E Qbar` is the `2`-adic Tate module, with `ρT = (ellTateRepAddEnd E Qbar).comp ρ_v` for
embedding data `Em` (L4's plug-in shape). Write `χ_v = χ ∘ ρ_v`.

* `concρT`, with `concρT_cont : IsTwoAdicContinuous (concρT …)`.
* `concTateAct`: the `D_v`-module structure `g • t = ρT g t` (`concTateAct_hρ'`, L4's `hρ`), as a
  `def`. Its `ℤ₂`-compatibility is `concTateAct_smulComm`. `concTateActI` restricts it to `I_v`,
  and `concTateActI_smulComm` is L4's `[SMulCommClass I_v ℤ₂ T]`.
* `concTateTwist`: the twisted structure `g • t = χ_v(g) • ρT g t`, also a `def`. It has:
  - `concTateTwist_smulComm`: `ℤ₂`-compatibility;
  - `concTateTwist_hact`: the form `((χ g : ℤ_[2]ˣ) : ℤ_[2]) • ρT g t` with `χ = concχZ2`;
  - `concTateTwist_hactInt`: the form `((ε g : ℤˣ) : ℤ) • ρT g t` with `ε = concχD`.
  Restricted to `I_v` (`concTateTwistI`, with `concTateTwistI_smulComm`), these give L4's `hact`
  shapes (`concTateTwistI_hact`, `concTateTwistI_hactInt`). `conc_isTwoAdicDiscrete` gives
  `IsTwoAdicDiscrete I_v T`.
* `concFr₀ := ellTateRep (ρ_v Φ)` and `concχq := χ_v(Φ) ∈ ℤ₂`, with `concχq_sq : χq ^ 2 = 1`.
  `concFrobT_eq` says that `t ↦ Φ • t` (twisted) equals `χq • Fr₀`. `isInducedFrob_badCokerFrobZ2`
  says that L4's `badCokerFrobZ2` with `FrT = frobTOfAction Φ` is induced by `FrT`. Together,
  `conc_isInducedFrob` gives `IsInducedFrob (χq • Fr₀) (badCokerFrobZ2 …)`.
* `concRed k = ellTateProjTwist k χ : T →+ N_k`, where `N_k = res A_k`. It satisfies:
  - `concRed_isLevelReduction`: L4's `IsLevelReduction` for the twisted `I_v`-action;
  - `concRed_hπr`: compatibility with the transitions;
  - `concRed_hred`: `Φ`-equivariance for `FrT = frobTOfAction Φ`.
* `twoPowSubmodule_toAddSubgroup`: `((2 : ℤ_[2]) ^ n • ⊤).toAddSubgroup = twoPowSub T n`.
  `concEN b n : N_n ≃+ (ι → ZMod 2ⁿ)` is `ellTateLevelEquivTwist⁻¹` followed by that
  identification and L4's `tateCoordEquiv b n`. `concEN_red` gives its value on `concRed n t`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IsLocalRing NumberField
open scoped Pointwise
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section TwoPow

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]

/-- `2ⁿ • ⊤` as a submodule is L4's `twoPowSub`. -/
theorem twoPowSubmodule_toAddSubgroup (n : ℕ) :
    ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] T).toAddSubgroup = twoPowSub T n := by
  ext x
  rw [Submodule.mem_toAddSubgroup, mem_twoPowSub, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, by rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, Submodule.mem_top, by rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat]⟩

end TwoPow

section Induced

variable {G : Type} [Group G] [TopologicalSpace G] {N : Subgroup G} {F : G}
  {T : Type} [AddCommGroup T] [DistribMulAction G T] [Module ℤ_[2] T] [SMulCommClass G ℤ_[2] T]

/-- L4's `badCokerFrobZ2` is induced by its `FrT`. -/
theorem isInducedFrob_badCokerFrobZ2 (hN : N.Normal) (hT : IsTwoAdicDiscrete G T) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (FrT : T →ₗ[ℤ_[2]] T)
    (hFr : ∀ (g : G) (t : T), FrT (ψ g • t) = g • FrT t) (q : ℕ)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) :
    IsInducedFrob FrT (badCokerFrobZ2 hN hT hψN FrT hFr q htame) := by
  intro x hx
  rw [badCokerFrobZ2_mk]

end Induced

section Tate

variable (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  {M : ℕ} [NeZero M] {v : oddClosedSupport ℚ M}
  {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing ℚ v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (katoOddPlaceStrict ℚ v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict ℚ v Ω) (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  (Em : OddPlaceEmbedding v Ω Ω' Qb)

/-- `ρT = (Tate representation) ∘ ρ_v`. -/
abbrev concρT : katoOddPlaceD ℚ v Ω Ω' →* AddMonoid.End (ellTate E Qb) :=
  (ellTateRepAddEnd E Qb).comp Em.ρ

theorem concρT_cont : IsTwoAdicContinuous (concρT E Em) :=
  fun n x => ellTateRepAddEnd_comp_twoAdicOpen E Qb Em.ρ Em.hρ n x

/-- `χ_v = χ ∘ ρ_v`, with values in `ℤˣ`. -/
abbrev concχD : katoOddPlaceD ℚ v Ω Ω' →* ℤˣ := χ.comp Em.ρ

/-- `χ_v` with values in `ℤ₂ˣ`. -/
abbrev concχZ2 : katoOddPlaceD ℚ v Ω Ω' →* ℤ_[2]ˣ :=
  (Units.map (Int.castRingHom ℤ_[2]).toMonoidHom).comp (concχD χ Em)

/-- **The `D_v`-module `T`**: `g • t = ρT g t`. -/
@[instance_reducible]
def concTateAct : DistribMulAction (katoOddPlaceD ℚ v Ω Ω') (ellTate E Qb) where
  smul g t := concρT E Em g t
  one_smul t := by
    change concρT E Em 1 t = t
    rw [map_one]
    rfl
  mul_smul g h t := by
    change concρT E Em (g * h) t = concρT E Em g (concρT E Em h t)
    rw [map_mul]
    rfl
  smul_zero g := map_zero (concρT E Em g)
  smul_add g s t := map_add (concρT E Em g) s t

theorem concTateAct_hρ (g : katoOddPlaceD ℚ v Ω Ω') (t : ellTate E Qb) :
    (concTateAct E Em).toSMul.smul g t = concρT E Em g t := rfl

theorem concTateAct_smulComm :
    letI := concTateAct E Em
    SMulCommClass (katoOddPlaceD ℚ v Ω Ω') ℤ_[2] (ellTate E Qb) :=
  letI := concTateAct E Em
  ⟨fun g c t => ellTateRepAddEnd_comp_map_smul E Qb Em.ρ g c t⟩

/-- The untwisted action restricted to `I_v`. -/
@[instance_reducible]
def concTateActI : DistribMulAction (katoOddPlaceI ℚ v Ω Ω') (ellTate E Qb) :=
  letI := concTateAct E Em
  DistribMulAction.compHom _ (katoOddPlaceI ℚ v Ω Ω').subtype

/-- **L4's `[SMulCommClass I_v ℤ₂ T]`** for the untwisted action. -/
theorem concTateActI_smulComm :
    letI := concTateActI E Em
    SMulCommClass (katoOddPlaceI ℚ v Ω Ω') ℤ_[2] (ellTate E Qb) :=
  letI := concTateActI E Em
  ⟨fun g c t => ellTateRepAddEnd_comp_map_smul E Qb Em.ρ g c t⟩

/-- **L4's `hρ`**: `g • t = ρT g t` for the untwisted `D_v`-action. -/
theorem concTateAct_hρ' :
    letI := concTateAct E Em
    ∀ (g : katoOddPlaceD ℚ v Ω Ω') (t : ellTate E Qb), g • t = concρT E Em g t :=
  fun _ _ => rfl

/-- **The twisted `D_v`-module `T(χ)`**: `g • t = χ_v(g) • ρT g t`. -/
@[instance_reducible]
def concTateTwist : DistribMulAction (katoOddPlaceD ℚ v Ω Ω') (ellTate E Qb) where
  smul g t := ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g t
  one_smul t := by
    change ((concχD χ Em 1 : ℤˣ) : ℤ) • concρT E Em 1 t = t
    rw [map_one, map_one, Units.val_one, one_smul]
    rfl
  mul_smul g h t := by
    change ((concχD χ Em (g * h) : ℤˣ) : ℤ) • concρT E Em (g * h) t =
      ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g (((concχD χ Em h : ℤˣ) : ℤ) • concρT E Em h t)
    rw [map_mul, map_mul, Units.val_mul, map_zsmul, mul_smul]
    rfl
  smul_zero g := by
    change ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g 0 = 0
    rw [map_zero, smul_zero]
  smul_add g s t := by
    change ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g (s + t) =
      ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g s + ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g t
    rw [map_add, smul_add]

theorem concTateTwist_smul (g : katoOddPlaceD ℚ v Ω Ω') (t : ellTate E Qb) :
    (concTateTwist E χ Em).toSMul.smul g t = ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g t := rfl

theorem concTateTwist_smulComm :
    letI := concTateTwist E χ Em
    SMulCommClass (katoOddPlaceD ℚ v Ω Ω') ℤ_[2] (ellTate E Qb) :=
  letI := concTateTwist E χ Em
  ⟨fun g c t => by
    change ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g (c • t) =
      c • (((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g t)
    rw [ellTateRepAddEnd_comp_map_smul E Qb Em.ρ g c t, smul_comm]⟩

/-- **L4's `hact` (ℤ₂-unit form)** on `I_v`, for the twisted action. -/
theorem concTateTwist_hact :
    letI := concTateTwist E χ Em
    ∀ (g : katoOddPlaceI ℚ v Ω Ω') (t : ellTate E Qb),
      g • t = ((concχZ2 χ Em (g : katoOddPlaceD ℚ v Ω Ω') : ℤ_[2]ˣ) : ℤ_[2]) • concρT E Em g t := by
  intro g t
  change ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g t = _
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]]
  rfl

/-- **L4's `hact` (ℤ-unit form, `ε = χ_v`)** on `I_v`, for the twisted action. -/
theorem concTateTwist_hactInt :
    letI := concTateTwist E χ Em
    ∀ (g : katoOddPlaceI ℚ v Ω Ω') (t : ellTate E Qb),
      g • t = ((concχD χ Em (g : katoOddPlaceD ℚ v Ω Ω') : ℤˣ) : ℤ) • concρT E Em g t := by
  intro g t
  rfl

/-- The twisted action restricted to `I_v`. -/
@[instance_reducible]
def concTateTwistI : DistribMulAction (katoOddPlaceI ℚ v Ω Ω') (ellTate E Qb) :=
  letI := concTateTwist E χ Em
  DistribMulAction.compHom _ (katoOddPlaceI ℚ v Ω Ω').subtype

theorem concTateTwistI_smulComm :
    letI := concTateTwistI E χ Em
    SMulCommClass (katoOddPlaceI ℚ v Ω Ω') ℤ_[2] (ellTate E Qb) :=
  letI := concTateTwistI E χ Em
  ⟨fun g c t => by
    change ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g (c • t) =
      c • (((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g t)
    rw [ellTateRepAddEnd_comp_map_smul E Qb Em.ρ g c t, smul_comm]⟩

/-- **L4's `hact` (ℤ₂-unit form)** for the `I_v`-action `concTateTwistI`. -/
theorem concTateTwistI_hact :
    letI := concTateTwistI E χ Em
    ∀ (g : katoOddPlaceI ℚ v Ω Ω') (t : ellTate E Qb),
      g • t = ((concχZ2 χ Em (g : katoOddPlaceD ℚ v Ω Ω') : ℤ_[2]ˣ) : ℤ_[2]) • concρT E Em g t := by
  intro g t
  change ((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g t = _
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]]
  rfl

/-- **L4's `hact` (ℤ-unit form, `ε = χ_v`)** for the `I_v`-action `concTateTwistI`. -/
theorem concTateTwistI_hactInt :
    letI := concTateTwistI E χ Em
    ∀ (g : katoOddPlaceI ℚ v Ω Ω') (t : ellTate E Qb),
      g • t = ((concχD χ Em (g : katoOddPlaceD ℚ v Ω Ω') : ℤˣ) : ℤ) • concρT E Em g t := by
  intro g t
  rfl

/-- `Fr₀ = ρT Φ` as a `ℤ₂`-linear map. -/
abbrev concFr₀ (Φ : katoOddPlaceD ℚ v Ω Ω') : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb :=
  (ellTateRep E Qb (Em.ρ Φ)).toLinearMap

theorem concFr₀_apply (Φ : katoOddPlaceD ℚ v Ω Ω') (t : ellTate E Qb) :
    concFr₀ E Em Φ t = concρT E Em Φ t := rfl

/-- `χq = χ_v(Φ) ∈ ℤ₂`. -/
abbrev concχq (Φ : katoOddPlaceD ℚ v Ω Ω') : ℤ_[2] := ((concχZ2 χ Em Φ : ℤ_[2]ˣ) : ℤ_[2])

theorem concχq_sq (Φ : katoOddPlaceD ℚ v Ω Ω') : concχq χ Em Φ ^ 2 = 1 := by
  change (((concχD χ Em Φ : ℤˣ) : ℤ) : ℤ_[2]) ^ 2 = 1
  rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]

/-- **The twisted Frobenius is `χq • Fr₀`.** -/
theorem concFrobT_eq (Φ : katoOddPlaceD ℚ v Ω Ω') :
    letI := concTateTwist E χ Em
    letI := concTateTwist_smulComm E χ Em
    frobTOfAction (T := ellTate E Qb) Φ = concχq χ Em Φ • concFr₀ E Em Φ := by
  apply LinearMap.ext
  intro t
  change ((concχD χ Em Φ : ℤˣ) : ℤ) • concρT E Em Φ t = concχq χ Em Φ • concρT E Em Φ t
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]]
  rfl

/-- **`IsInducedFrob (χq • Fr₀) FrW`** for `FrW = badCokerFrobZ2` of the twisted Frobenius
(with `I_v` acting by `concTateTwistI`). -/
theorem conc_isInducedFrob {N : Subgroup (katoOddPlaceI ℚ v Ω Ω')} {F : katoOddPlaceI ℚ v Ω Ω'}
    (Φ : katoOddPlaceD ℚ v Ω Ω') :
    letI := concTateTwist E χ Em
    letI := concTateTwist_smulComm E χ Em
    letI := concTateTwistI E χ Em
    letI := concTateTwistI_smulComm E χ Em
    ∀ (hN : N.Normal) (hT : IsTwoAdicDiscrete (katoOddPlaceI ℚ v Ω Ω') (ellTate E Qb))
      (hψN : ∀ m ∈ N, conjInv (katoOddPlaceI ℚ v Ω Ω') Φ m ∈ N) (q : ℕ)
      (htame : ∀ U : Subgroup (katoOddPlaceI ℚ v Ω Ω'), IsOpen (U : Set (katoOddPlaceI ℚ v Ω Ω')) →
        F⁻¹ * conjInv (katoOddPlaceI ℚ v Ω Ω') Φ F ^ q ∈ N ⊔ U),
      IsInducedFrob (concχq χ Em Φ • concFr₀ E Em Φ)
        (badCokerFrobZ2 hN hT hψN (frobTOfAction (T := ellTate E Qb) Φ)
          (fun g t => frobTOfAction_equivariant (katoOddPlaceI ℚ v Ω Ω') Φ g t) q htame) := by
  let _ := concTateTwist E χ Em
  have _ := concTateTwist_smulComm E χ Em
  let _ := concTateTwistI E χ Em
  have _ := concTateTwistI_smulComm E χ Em
  intro hN hT hψN q htame
  rw [← concFrobT_eq E χ Em Φ]
  exact isInducedFrob_badCokerFrobZ2 hN hT hψN _ _ q htame

end Tate

section Levels

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
  {M : ℕ} [NeZero M] {v : oddClosedSupport ℚ M}
  {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing ℚ v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (katoOddPlaceStrict ℚ v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict ℚ v Ω) (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω]
  (Em : OddPlaceEmbedding v Ω Ω' Qb)

/-- **The level reductions** `red k = ellTateProjTwist k χ : T →+ N_k = res A_k`. -/
def concRed (k : ℕ) : ellTate E Qb →+ (concN E χ hχ Em k).obj.V :=
  ellTateProjTwist E Qb k χ

omit [E.IsElliptic] [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
theorem concRed_apply (k : ℕ) (t : ellTate E Qb) :
    concRed E χ hχ Em k t = ellTateProjTwist E Qb k χ t := rfl

omit [E.IsElliptic] [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hπr`**: the reductions are compatible with the transitions `πN = res τA`. -/
theorem concRed_hπr (k : ℕ) (t : ellTate E Qb) :
    (concπN E χ hχ Em k).hom.hom.hom (concRed E χ hχ Em (k + 1) t) = concRed E χ hχ Em k t :=
  ellTorsionTwistTransition_ellTateProjTwist E Qb k χ t

omit [E.IsElliptic] [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- Equivariance of the reductions for the twisted action, for every `g ∈ D_v`. -/
theorem concRed_twist (k : ℕ) (g : katoOddPlaceD ℚ v Ω Ω') (t : ellTate E Qb) :
    concRed E χ hχ Em k (((concχD χ Em g : ℤˣ) : ℤ) • concρT E Em g t) =
      ((concN E χ hχ Em k).obj.ρ g).asHom.hom (concRed E χ hχ Em k t) :=
  ellTateProjTwist_twist E Qb k χ (Em.ρ g) t

omit [E.IsElliptic] [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hred`**: the reductions are `Φ`-equivariant for `FrT = frobTOfAction Φ` (twisted). -/
theorem concRed_hred (Φ : katoOddPlaceD ℚ v Ω Ω') (k : ℕ) (t : ellTate E Qb) :
    letI := concTateTwist E χ Em
    letI := concTateTwist_smulComm E χ Em
    concRed E χ hχ Em k (frobTOfAction (T := ellTate E Qb) Φ t) =
      ((concN E χ hχ Em k).obj.ρ Φ).asHom.hom (concRed E χ hχ Em k t) :=
  concRed_twist E χ hχ Em k Φ t

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`IsLevelReduction`** for the twisted `I_v`-action. -/
theorem concRed_isLevelReduction (k : ℕ) :
    letI := concTateTwistI E χ Em
    IsLevelReduction (G := katoOddPlaceI ℚ v Ω Ω') k (concRed E χ hχ Em k) := by
  let _ := concTateTwistI E χ Em
  refine ⟨fun g t => concRed_twist E χ hχ Em k g t, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := (ellTateLevelEquivTwist E Qb k χ).surjective y
    induction x using Submodule.Quotient.induction_on with
    | H t =>
      exact ⟨t, (ellTateLevelEquivTwist_mk E Qb k χ t).symm.trans hx⟩
  · intro t
    have h0 : concRed E χ hχ Em k t = 0 ↔
        (Submodule.Quotient.mk t : ellTate E Qb ⧸
          ((2 : ℤ_[2]) ^ k • ⊤ : Submodule ℤ_[2] (ellTate E Qb))) = 0 := by
      rw [← (ellTateLevelEquivTwist E Qb k χ).map_eq_zero_iff, ellTateLevelEquivTwist_mk]
      rfl
    rw [h0, Submodule.Quotient.mk_eq_zero, ← Submodule.mem_toAddSubgroup,
      twoPowSubmodule_toAddSubgroup, mem_twoPowSub]
    exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩

/-- **`eN`**: coordinates of `N_n = res A_n` (via `ellTateLevelEquivTwist` and L4's
`tateCoordEquiv`). -/
def concEN {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] (ellTate E Qb)) (n : ℕ) :
    (concN E χ hχ Em n).obj.V ≃+ (ι → ZMod (2 ^ n)) :=
  ((ellTateLevelEquivTwist E Qb n χ).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (twoPowSubmodule_toAddSubgroup (T := ellTate E Qb) n))).trans
    (tateCoordEquiv b n)

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
theorem concEN_red {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] (ellTate E Qb)) (n : ℕ)
    (t : ellTate E Qb) :
    concEN E χ hχ Em b n (concRed E χ hχ Em n t) = tateCoordHom b n t := by
  have h : (ellTateLevelEquivTwist E Qb n χ).symm (concRed E χ hχ Em n t) =
      Submodule.Quotient.mk t := by
    rw [concRed_apply, ← ellTateLevelEquivTwist_mk, AddEquiv.symm_apply_apply]
  change tateCoordEquiv b n (QuotientAddGroup.quotientAddEquivOfEq
    (twoPowSubmodule_toAddSubgroup (T := ellTate E Qb) n)
    ((ellTateLevelEquivTwist E Qb n χ).symm (concRed E χ hχ Em n t))) = _
  rw [h]
  rfl

include hχ in
omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`IsTwoAdicDiscrete`** for the twisted `I_v`-action on `T`. -/
theorem conc_isTwoAdicDiscrete {ι : Type} (b : Module.Basis ι ℤ_[2] (ellTate E Qb)) :
    letI := concTateTwistI E χ Em
    IsTwoAdicDiscrete (katoOddPlaceI ℚ v Ω Ω') (ellTate E Qb) := by
  let _ := concTateTwistI E χ Em
  exact isTwoAdicDiscrete_of_basis b (fun k => (concN E χ hχ Em k).obj.V) (concRed E χ hχ Em)
    (concRed_isLevelReduction E χ hχ Em)
    (fun k => k16Tate_isDiscreteAction (katoOddPlaceI ℚ v Ω Ω') (concN E χ hχ Em k))

end Levels

end ZInQ.Contrib.K16CoeffSheaf
