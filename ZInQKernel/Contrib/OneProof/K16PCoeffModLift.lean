import ZInQKernel.Contrib.OneProof.K16PCoeffModAlgebra
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCycTrans

/-!
# P-coefficients modulo `2ⁿ`: the integral lift and the twist isomorphism

Setting of `K16LocalConeLevelCoh`: `D` profinite, `I ⊴ D`, `W(M) = subgroupCoh I 1 M`.

## Route
The level isomorphisms of the base tree (`levelCohEquiv`, `levelCycEquiv`, `badTwistLevel`) need a
coefficient module `P` that is finite free over `ℤ`; the concrete coefficient
`P_n = ℤ/2ⁿ[Γ_n]` (inverse deck action) is not. We take route (i): for `N` killed by `2ⁿ`,
`N ⊗ ℤ[Γ_n] ≅ N ⊗ ℤ/2ⁿ[Γ_n]` as discrete `D`-modules, so every consumer transfers along
`W(N ⊗ P_int) ≅ W(N ⊗ P_mod)`.

## Generic part (any integral lift)
For `P_int, P_mod : DiscMod (D ⧸ I)` with coordinates `eP : P_int ≃+ ℤ[Γ_n]`,
`ePmod : P_mod ≃+ ℤ/2ⁿ[Γ_n]` and a morphism `f : P_int ⟶ P_mod` that is the reduction in
coordinates (`IsPCoeffReduction`):
* `levelTwistModIso I f N … : levelTwist I P_int N ≅ levelTwist I P_mod N` (hom `N ⊗ f`);
* `levelCohModEquiv`: the induced `W(N ⊗ P_int) ≃+ W(N ⊗ P_mod)`, with `levelCohModEquiv_ρ`
  (equivariance for `D ⧸ I`, hence Frobenius) and `levelCohModEquiv_trans` (transitions
  `levelTwistMap`).

## The integral deck lift
For a function `γ : G → Γ_n` such that `P_mod` carries the inverse deck action through `γ`
(`hdeck : ePmod (g • ePmod.symm y) = [γ g]⁻¹ y`, the shape of `cycLevelDeck`):
* `pcoeffDeckGamma`: `γ` is a homomorphism (`pcoeffDeckGamma_apply`), with open kernel
  (`isOpen_ker_pcoeffDeckGamma`); both are derived from `P_mod` itself.
* `deckIntLift G n γ hγ : DiscMod G` on `ULift ℤ[Γ_n]` with `g • x = [γ g]⁻¹ x`, finite free
  (`deckIntLift_free`, `deckIntLift_finite`).
* `deckIntToMod : deckIntLift ⟶ P_mod`, the reduction, with `isPCoeffReduction_deckIntToMod`.
* Transitions: `pcoeffDeckGamma_reduction` (from `hcPmod`), `deckIntLiftRed`, and the square
  `deckIntToMod_red`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

section Generic

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]

/-- `f : P_int ⟶ P_mod` is the coefficient reduction `ℤ[Γ_n] → ℤ/2ⁿ[Γ_n]` in the coordinates
`eP`, `ePmod`. -/
def IsPCoeffReduction (n : ℕ) {Pint Pmod : DiscMod (D ⧸ I)}
    (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (f : Pint ⟶ Pmod) : Prop :=
  ∀ p, ePmod (f.hom.hom.hom p) = intToLevel n (eP p)

variable {I} {n : ℕ} {Pint Pmod : DiscMod (D ⧸ I)}
  {eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)} {ePmod : Pmod.obj.V ≃+ cycLevel n}
  {f : Pint ⟶ Pmod}

/-- The map `N ⊗ f` is bijective when `N` is killed by `2ⁿ`. -/
theorem levelTwistMod_bijective (hf : IsPCoeffReduction I n eP ePmod f) (N : DiscMod D)
    (hN : ∀ m : N.obj.V, 2 ^ n • m = 0) :
    Function.Bijective (tensMapRight N ((inflationFunctor I).map f)).hom.hom.hom :=
  pcoeffMod_lTensor_bijective n hN eP ePmod f.hom.hom.hom hf

variable (I f)

/-- **`N ⊗ P_int ≅ N ⊗ P_mod`** as discrete `D`-modules, for `N` killed by `2ⁿ` (hom `N ⊗ f`). -/
def levelTwistModIso (hf : IsPCoeffReduction I n eP ePmod f) (N : DiscMod D)
    (hN : ∀ m : N.obj.V, 2 ^ n • m = 0) : levelTwist I Pint N ≅ levelTwist I Pmod N :=
  ObjectProperty.isoMk _ (Action.mkIso
    (AddEquiv.ofBijective (tensMapRight N ((inflationFunctor I).map f)).hom.hom.hom
      (levelTwistMod_bijective hf N hN)).toAddCommGrpIso
    (fun g => (tensMapRight N ((inflationFunctor I).map f)).hom.comm g))

theorem levelTwistModIso_hom (hf : IsPCoeffReduction I n eP ePmod f) (N : DiscMod D)
    (hN : ∀ m : N.obj.V, 2 ^ n • m = 0) :
    (levelTwistModIso I f hf N hN).hom = tensMapRight N ((inflationFunctor I).map f) := by
  ext x
  rfl

/-- **`W(N ⊗ P_int) ≃+ W(N ⊗ P_mod)`**, induced by `levelTwistModIso`. -/
def levelCohModEquiv (hf : IsPCoeffReduction I n eP ePmod f) (N : DiscMod D)
    (hN : ∀ m : N.obj.V, 2 ^ n • m = 0) :
    (subgroupCoh I 1 (levelTwist I Pint N)).obj.V ≃+ (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V :=
  ((forgetV (D ⧸ I)).mapIso
    ((subgroupCohFunctor I 1).mapIso (levelTwistModIso I f hf N hN))).addCommGroupIsoToAddEquiv

theorem levelCohModEquiv_apply (hf : IsPCoeffReduction I n eP ePmod f) (N : DiscMod D)
    (hN : ∀ m : N.obj.V, 2 ^ n • m = 0) (x : (subgroupCoh I 1 (levelTwist I Pint N)).obj.V) :
    levelCohModEquiv I f hf N hN x =
      ((subgroupCohFunctor I 1).map (tensMapRight N ((inflationFunctor I).map f))).hom.hom.hom x := by
  rw [← levelTwistModIso_hom I f hf N hN]
  rfl

/-- **Equivariance**: `levelCohModEquiv` commutes with the action of `D ⧸ I` (in particular with
the Frobenius). -/
theorem levelCohModEquiv_ρ (hf : IsPCoeffReduction I n eP ePmod f) (N : DiscMod D)
    (hN : ∀ m : N.obj.V, 2 ^ n • m = 0) (g : D ⧸ I)
    (x : (subgroupCoh I 1 (levelTwist I Pint N)).obj.V) :
    levelCohModEquiv I f hf N hN (((subgroupCoh I 1 (levelTwist I Pint N)).obj.ρ g).asHom.hom x) =
      ((subgroupCoh I 1 (levelTwist I Pmod N)).obj.ρ g).asHom.hom (levelCohModEquiv I f hf N hN x) := by
  rw [levelCohModEquiv_apply, levelCohModEquiv_apply]
  exact hom_ρ_apply ((subgroupCohFunctor I 1).map (tensMapRight N ((inflationFunctor I).map f))).hom
    g x

theorem levelCohModEquiv_symm_ρ (hf : IsPCoeffReduction I n eP ePmod f) (N : DiscMod D)
    (hN : ∀ m : N.obj.V, 2 ^ n • m = 0) (g : D ⧸ I)
    (y : (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V) :
    (levelCohModEquiv I f hf N hN).symm
        (((subgroupCoh I 1 (levelTwist I Pmod N)).obj.ρ g).asHom.hom y) =
      ((subgroupCoh I 1 (levelTwist I Pint N)).obj.ρ g).asHom.hom
        ((levelCohModEquiv I f hf N hN).symm y) := by
  rw [AddEquiv.symm_apply_eq, levelCohModEquiv_ρ, AddEquiv.apply_symm_apply]

/-- The square of discrete `D`-modules behind the transitions: `N ⊗ f` commutes with
`levelTwistMap πN πP` when `f` commutes with the coefficient transitions. -/
theorem levelTwistMap_tensMapRight {Pint' Pmod' : DiscMod (D ⧸ I)} {N N' : DiscMod D}
    (f' : Pint' ⟶ Pmod') (πN : N' ⟶ N) (πPint : Pint' ⟶ Pint) (πPmod : Pmod' ⟶ Pmod)
    (hsq : πPint ≫ f = f' ≫ πPmod) :
    levelTwistMap I πN πPint ≫ tensMapRight N ((inflationFunctor I).map f) =
      tensMapRight N' ((inflationFunctor I).map f') ≫ levelTwistMap I πN πPmod := by
  apply tensObj_hom_ext
  intro m p
  have h := congrArg (fun φ : Pint' ⟶ Pmod => φ.hom.hom.hom p) hsq
  change πN.hom.hom.hom m ⊗ₜ f.hom.hom.hom (πPint.hom.hom.hom p) =
    πN.hom.hom.hom m ⊗ₜ πPmod.hom.hom.hom (f'.hom.hom.hom p)
  exact congrArg (fun z => πN.hom.hom.hom m ⊗ₜ[ℤ] z) h

/-- **Transitions**: `levelCohModEquiv` intertwines `W(πN ⊗ πP_int)` and `W(πN ⊗ πP_mod)`. -/
theorem levelCohModEquiv_trans {Pint' Pmod' : DiscMod (D ⧸ I)}
    {eP' : Pint'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1))} {ePmod' : Pmod'.obj.V ≃+ cycLevel (n + 1)}
    (f' : Pint' ⟶ Pmod') (hf : IsPCoeffReduction I n eP ePmod f)
    (hf' : IsPCoeffReduction I (n + 1) eP' ePmod' f') {N N' : DiscMod D} (πN : N' ⟶ N)
    (πPint : Pint' ⟶ Pint) (πPmod : Pmod' ⟶ Pmod) (hsq : πPint ≫ f = f' ≫ πPmod)
    (hN : ∀ m : N.obj.V, 2 ^ n • m = 0) (hN' : ∀ m : N'.obj.V, 2 ^ (n + 1) • m = 0)
    (x : (subgroupCoh I 1 (levelTwist I Pint' N')).obj.V) :
    levelCohModEquiv I f hf N hN
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πPint)).hom.hom.hom x) =
      ((subgroupCohFunctor I 1).map (levelTwistMap I πN πPmod)).hom.hom.hom
        (levelCohModEquiv I f' hf' N' hN' x) := by
  rw [levelCohModEquiv_apply, levelCohModEquiv_apply]
  have h := congrArg (fun φ => ((subgroupCohFunctor I 1).map φ).hom.hom.hom x)
    (levelTwistMap_tensMapRight I f f' πN πPint πPmod hsq)
  simp only [Functor.map_comp] at h
  exact h

theorem levelCohModEquiv_symm_trans {Pint' Pmod' : DiscMod (D ⧸ I)}
    {eP' : Pint'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1))} {ePmod' : Pmod'.obj.V ≃+ cycLevel (n + 1)}
    (f' : Pint' ⟶ Pmod') (hf : IsPCoeffReduction I n eP ePmod f)
    (hf' : IsPCoeffReduction I (n + 1) eP' ePmod' f') {N N' : DiscMod D} (πN : N' ⟶ N)
    (πPint : Pint' ⟶ Pint) (πPmod : Pmod' ⟶ Pmod) (hsq : πPint ≫ f = f' ≫ πPmod)
    (hN : ∀ m : N.obj.V, 2 ^ n • m = 0) (hN' : ∀ m : N'.obj.V, 2 ^ (n + 1) • m = 0)
    (y : (subgroupCoh I 1 (levelTwist I Pmod' N')).obj.V) :
    (levelCohModEquiv I f hf N hN).symm
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πPmod)).hom.hom.hom y) =
      ((subgroupCohFunctor I 1).map (levelTwistMap I πN πPint)).hom.hom.hom
        ((levelCohModEquiv I f' hf' N' hN').symm y) := by
  rw [AddEquiv.symm_apply_eq, levelCohModEquiv_trans I f f' hf hf' πN πPint πPmod hsq hN hN',
    AddEquiv.apply_symm_apply]

end Generic

section DeckGamma

variable {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ}
  (Pmod : DiscMod G) (ePmod : Pmod.obj.V ≃+ cycLevel n) (γ : G → CycGroup n)

/-- The inverse deck action through `γ` on `P_mod ≅ ℤ/2ⁿ[Γ_n]`, in the shape of
`cycLevelDeck`: `ePmod (g • ePmod.symm y) = [γ g]⁻¹ y`. -/
def IsModDeckAction : Prop :=
  ∀ g y, ePmod ((Pmod.obj.ρ g).asHom.hom (ePmod.symm y)) = MonoidAlgebra.single (γ g)⁻¹ 1 * y

variable {Pmod ePmod γ}

theorem isModDeckAction_apply (hdeck : IsModDeckAction Pmod ePmod γ) (g : G) (p : Pmod.obj.V) :
    ePmod ((Pmod.obj.ρ g).asHom.hom p) = MonoidAlgebra.single (γ g)⁻¹ 1 * ePmod p := by
  rw [← hdeck g (ePmod p), AddEquiv.symm_apply_apply]

theorem isModDeckAction_one_elt (hdeck : IsModDeckAction Pmod ePmod γ) (g : G) :
    ePmod ((Pmod.obj.ρ g).asHom.hom (ePmod.symm 1)) = MonoidAlgebra.single (γ g)⁻¹ 1 := by
  rw [hdeck, mul_one]

theorem modDeck_gamma_mul (hdeck : IsModDeckAction Pmod ePmod γ) (g h : G) :
    γ (g * h) = γ g * γ h := by
  have e := isModDeckAction_one_elt hdeck (g * h)
  rw [rho_mul_apply, isModDeckAction_apply hdeck, isModDeckAction_one_elt hdeck,
    MonoidAlgebra.single_mul_single, one_mul] at e
  have := pcoeffMod_single_one_injective n e.symm
  rw [← mul_inv] at this
  exact inv_injective this

theorem modDeck_gamma_one (hdeck : IsModDeckAction Pmod ePmod γ) : γ 1 = 1 := by
  have e := isModDeckAction_one_elt hdeck 1
  rw [rho_one_apply, AddEquiv.apply_symm_apply, MonoidAlgebra.one_def] at e
  have := pcoeffMod_single_one_injective n e.symm
  exact inv_eq_one.mp this

/-- **`γ` as a homomorphism**, derived from the deck action on `P_mod`. -/
def pcoeffDeckGamma (hdeck : IsModDeckAction Pmod ePmod γ) : G →* CycGroup n where
  toFun := γ
  map_one' := modDeck_gamma_one hdeck
  map_mul' := modDeck_gamma_mul hdeck

theorem pcoeffDeckGamma_apply (hdeck : IsModDeckAction Pmod ePmod γ) (g : G) :
    pcoeffDeckGamma hdeck g = γ g := rfl

/-- **`γ` has open kernel**: it is the stabilizer of `ePmod.symm 1` in the discrete module
`P_mod`. -/
theorem isOpen_ker_pcoeffDeckGamma (hdeck : IsModDeckAction Pmod ePmod γ) :
    IsOpen ((pcoeffDeckGamma hdeck).ker : Set G) := by
  have h := DiscMod.isOpen_stab Pmod (ePmod.symm 1)
  convert h using 1
  ext g
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, pcoeffDeckGamma_apply, Set.mem_ofPred_eq]
  constructor
  · intro hg
    apply ePmod.injective
    rw [isModDeckAction_one_elt hdeck, hg, inv_one, AddEquiv.apply_symm_apply,
      MonoidAlgebra.one_def]
  · intro hg
    have e := isModDeckAction_one_elt hdeck g
    rw [hg, AddEquiv.apply_symm_apply, MonoidAlgebra.one_def] at e
    exact inv_eq_one.mp (pcoeffMod_single_one_injective n e.symm)

end DeckGamma

section DeckLift

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ)

/-- Multiplication by `[c]⁻¹` on `ULift ℤ[Γ_n]`. -/
def deckIntMul (c : CycGroup n) :
    ULift.{u} (MonoidAlgebra ℤ (CycGroup n)) →+ ULift.{u} (MonoidAlgebra ℤ (CycGroup n)) :=
  (AddEquiv.ulift.symm : MonoidAlgebra ℤ (CycGroup n) ≃+ ULift.{u} _).toAddMonoidHom.comp
    ((AddMonoidHom.mulLeft (MonoidAlgebra.single c⁻¹ (1 : ℤ))).comp
      (AddEquiv.ulift : ULift.{u} (MonoidAlgebra ℤ (CycGroup n)) ≃+ _).toAddMonoidHom)

theorem deckIntMul_down (c : CycGroup n) (x : ULift.{u} (MonoidAlgebra ℤ (CycGroup n))) :
    (deckIntMul n c x).down = MonoidAlgebra.single c⁻¹ 1 * x.down := rfl

variable {G}

/-- `ℤ[Γ_n]` (lifted to `Type u`) as a `G`-module, `g • x = [γ g]⁻¹ x`. -/
def deckIntAction (γ : G →* CycGroup n) : Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of (ULift.{u} (MonoidAlgebra ℤ (CycGroup n)))
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom (deckIntMul n (γ g)))
      map_one' := by
        refine End.ext (AddCommGrpCat.ext fun (x : ULift.{u} (MonoidAlgebra ℤ (CycGroup n))) => ?_)
        apply ULift.ext
        change MonoidAlgebra.single (γ 1)⁻¹ 1 * x.down = x.down
        rw [map_one, inv_one, ← MonoidAlgebra.one_def, one_mul]
      map_mul' := fun g h => by
        refine End.ext (AddCommGrpCat.ext fun (x : ULift.{u} (MonoidAlgebra ℤ (CycGroup n))) => ?_)
        apply ULift.ext
        change MonoidAlgebra.single (γ (g * h))⁻¹ 1 * x.down =
          MonoidAlgebra.single (γ g)⁻¹ 1 * (MonoidAlgebra.single (γ h)⁻¹ 1 * x.down)
        rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, map_mul, mul_inv,
          mul_comm (γ g)⁻¹] }

theorem deckIntAction_isDiscrete (γ : G →* CycGroup n) (hγ : IsOpen (γ.ker : Set G)) :
    IsDiscreteAction G (deckIntAction n γ) := by
  intro (x : ULift.{u} (MonoidAlgebra ℤ (CycGroup n)))
  refine isOpen_stab_of_le hγ ?_
  intro g hg
  apply ULift.ext
  change MonoidAlgebra.single (γ g)⁻¹ 1 * x.down = x.down
  rw [MonoidHom.mem_ker.mp hg, inv_one, ← MonoidAlgebra.one_def, one_mul]

/-- **The integral deck lift** `ℤ[Γ_n]` (lifted to `Type u`) as a discrete `G`-module with the
inverse deck action `g • x = [γ g]⁻¹ x`. -/
def deckIntLift (γ : G →* CycGroup n) (hγ : IsOpen (γ.ker : Set G)) : DiscMod G :=
  DiscMod.mk (deckIntAction n γ) (deckIntAction_isDiscrete n γ hγ)

/-- The coordinates of the integral lift: `ULift ℤ[Γ_n] ≃+ ℤ[Γ_n]`. -/
def deckIntLiftEquiv (γ : G →* CycGroup n) (hγ : IsOpen (γ.ker : Set G)) :
    (deckIntLift n γ hγ).obj.V ≃+ MonoidAlgebra ℤ (CycGroup n) :=
  AddEquiv.ulift

theorem deckIntLift_ρ (γ : G →* CycGroup n) (hγ : IsOpen (γ.ker : Set G)) (g : G)
    (x : (deckIntLift n γ hγ).obj.V) :
    deckIntLiftEquiv n γ hγ (((deckIntLift n γ hγ).obj.ρ g).asHom.hom x) =
      MonoidAlgebra.single (γ g)⁻¹ 1 * deckIntLiftEquiv n γ hγ x := rfl

/-- The coordinates as a `ℤ`-linear equivalence with `Γ_n →₀ ℤ`. -/
def deckIntLiftLinearEquiv (γ : G →* CycGroup n) (hγ : IsOpen (γ.ker : Set G)) :
    (deckIntLift n γ hγ).obj.V ≃ₗ[ℤ] (CycGroup n →₀ ℤ) :=
  (deckIntLiftEquiv n γ hγ).toIntLinearEquiv.trans (MonoidAlgebra.coeffLinearEquiv ℤ)

theorem deckIntLift_free (γ : G →* CycGroup n) (hγ : IsOpen (γ.ker : Set G)) :
    Module.Free ℤ (deckIntLift n γ hγ).obj.V :=
  Module.Free.of_equiv (deckIntLiftLinearEquiv n γ hγ).symm

theorem deckIntLift_finite (γ : G →* CycGroup n) (hγ : IsOpen (γ.ker : Set G)) :
    Module.Finite ℤ (deckIntLift n γ hγ).obj.V := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  exact Module.Finite.equiv (deckIntLiftLinearEquiv n γ hγ).symm

variable {n}
variable {Pmod : DiscMod G} {ePmod : Pmod.obj.V ≃+ cycLevel n} {γ : G → CycGroup n}

/-- The reduction map `ℤ[Γ_n] → P_mod`, `x ↦ ePmod⁻¹ (x mod 2ⁿ)`. -/
def deckIntToModHom (ePmod : Pmod.obj.V ≃+ cycLevel n) :
    ULift.{u} (MonoidAlgebra ℤ (CycGroup n)) →+ Pmod.obj.V :=
  ePmod.symm.toAddMonoidHom.comp ((intToLevel n).toAddMonoidHom.comp
    (AddEquiv.ulift : ULift.{u} (MonoidAlgebra ℤ (CycGroup n)) ≃+ _).toAddMonoidHom)

/-- **The reduction `ℤ[Γ_n] ⟶ P_mod`** as a morphism of discrete `G`-modules (for the deck lift of
the homomorphism `pcoeffDeckGamma hdeck`). -/
def deckIntToMod (hdeck : IsModDeckAction Pmod ePmod γ) :
    deckIntLift n (pcoeffDeckGamma hdeck) (isOpen_ker_pcoeffDeckGamma hdeck) ⟶ Pmod :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (deckIntToModHom ePmod)
      comm := fun g => AddCommGrpCat.ext fun (x : ULift.{u} (MonoidAlgebra ℤ (CycGroup n))) => by
        change ePmod.symm (intToLevel n (MonoidAlgebra.single (γ g)⁻¹ 1 * x.down)) =
          (Pmod.obj.ρ g).asHom.hom (ePmod.symm (intToLevel n x.down))
        apply ePmod.injective
        rw [AddEquiv.apply_symm_apply, hdeck, map_mul, intToLevel_single, Int.cast_one] }

theorem deckIntToMod_apply (hdeck : IsModDeckAction Pmod ePmod γ)
    (x : ULift.{u} (MonoidAlgebra ℤ (CycGroup n))) :
    ePmod ((deckIntToMod hdeck).hom.hom.hom x) = intToLevel n x.down := by
  change ePmod (ePmod.symm (intToLevel n x.down)) = _
  rw [AddEquiv.apply_symm_apply]

end DeckLift

end ZInQ.Contrib.K16LocalCone
