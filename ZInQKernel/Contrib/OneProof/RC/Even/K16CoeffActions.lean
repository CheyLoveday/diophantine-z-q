import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing
import ZInQKernel.Contrib.OneProof.RC.Even.KatoFullIwasawa

/-!
# Theorem 5.3, Lane RC11-even: the Galois modules of the (K16) coefficient system

The coefficient of the constituent `x` is `T ⊗ Λ[G](χ₀ψκ⁻¹)` (tex (K1)). At level `n` it is
`A_n ⊗ P_n`:

* `A_n = T/2ⁿ(χ)`: the torsion `E[2ⁿ]` with the Galois action twisted by the quadratic character
  `χ = χ_x`;
* `P_n = ℤ/2ⁿ[Γ_n]` with the inverse deck action `g • x = [κ_n g]⁻¹ x` (tex 6838: "The action on the
  cyclotomic group-ring coefficient is the inverse deck action").

This file gives both as discrete modules over `Gal(Qbar/ℚ)`, i.e. `DistribMulAction`s with open
stabilizers. All PROVED:

* `ellTorsionTwist E Qbar n χ`, with `isOpen_stabilizer_ellTorsionTwist`;
* `cycLevelDeck Qbar n`, with `isOpen_stabilizer_cycLevelDeck`;
* `cycLevelMul n g`: multiplication by `[g]`, the `ℤ/2ⁿ[Γ_n]`-action, which is Galois equivariant
  (`cycLevelMul_smul`);
* the transitions `ellTorsionTwistTransition` (`P ↦ 2P`) and `cycLevelDeckTransition` (`cycTransition`),
  both Galois equivariant, and `cycCharLevel_transition` (`κ` is compatible with the reductions);
* `cycCharLevel_eq_one_of_fix`: an element fixing a primitive `2^{n+2}`-th root of unity acts
  trivially on `P_n`. This is the input for unramifiedness of `P_n` at odd places, where inertia
  fixes the roots of unity of order prime to the residue characteristic.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript.RC.IwasawaLimit

section Twist

variable (E : WeierstrassCurve ℚ) (Qbar : Type*) [Field Qbar] [CharZero Qbar] [DecidableEq Qbar]

/-! ## `A_n = T/2ⁿ(χ)` -/

/-- The torsion `E[2ⁿ]`, with the Galois action to be twisted by `χ`. -/
def ellTorsionTwist (n : ℕ) (_χ : Gal(Qbar/ℚ) →* ℤˣ) : Type _ := ellTorsion E Qbar n

variable {E Qbar}

/-- The underlying torsion point. -/
def ellTorsionTwist.pt {n : ℕ} {χ : Gal(Qbar/ℚ) →* ℤˣ} (P : ellTorsionTwist E Qbar n χ) :
    ellTorsion E Qbar n := P

/-- A torsion point, viewed in the twisted module. -/
def ellTorsionTwist.mk {n : ℕ} {χ : Gal(Qbar/ℚ) →* ℤˣ} (P : ellTorsion E Qbar n) :
    ellTorsionTwist E Qbar n χ := P

theorem ellTorsionTwist.ext {n : ℕ} {χ : Gal(Qbar/ℚ) →* ℤˣ} {P Q : ellTorsionTwist E Qbar n χ}
    (h : ((P.pt : ellTorsion E Qbar n) : ellPoints E Qbar) = (Q.pt : ellPoints E Qbar)) : P = Q :=
  Subtype.ext h

instance (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) : AddCommGroup (ellTorsionTwist E Qbar n χ) :=
  inferInstanceAs (AddCommGroup (ellTorsion E Qbar n))

theorem ellTorsionTwist.coe_pt_add {n : ℕ} {χ : Gal(Qbar/ℚ) →* ℤˣ} (P Q : ellTorsionTwist E Qbar n χ) :
    (((P + Q).pt : ellTorsion E Qbar n) : ellPoints E Qbar) =
      ((P.pt : ellTorsion E Qbar n) : ellPoints E Qbar) + (Q.pt : ellPoints E Qbar) :=
  rfl

theorem ellTorsionTwist.coe_pt_zero {n : ℕ} {χ : Gal(Qbar/ℚ) →* ℤˣ} :
    (((0 : ellTorsionTwist E Qbar n χ).pt : ellTorsion E Qbar n) : ellPoints E Qbar) = 0 :=
  rfl

theorem smul_mem_ellTorsion (n : ℕ) (σ : Gal(Qbar/ℚ)) (k : ℤ) (P : ellTorsion E Qbar n) :
    k • (σ • (P : ellPoints E Qbar)) ∈ ellTorsion E Qbar n := by
  rw [Submodule.mem_torsionBy_iff]
  have hP := (Submodule.mem_torsionBy_iff _ _).mp P.2
  rw [smul_comm, ← ellPointMap_apply, ← map_zsmul, hP, map_zero, smul_zero]

/-- The twisted action `σ ⋆ P = χ(σ) (σ P)`. -/
instance (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) : DistribMulAction Gal(Qbar/ℚ) (ellTorsionTwist E Qbar n χ) where
  smul σ P := ellTorsionTwist.mk ⟨((χ σ : ℤˣ) : ℤ) • (σ • ((P.pt : ellTorsion E Qbar n) : ellPoints E Qbar)),
    smul_mem_ellTorsion n σ _ P.pt⟩
  one_smul P := by
    apply ellTorsionTwist.ext
    change ((χ 1 : ℤˣ) : ℤ) • ((1 : Gal(Qbar/ℚ)) • ((P.pt : ellTorsion E Qbar n) : ellPoints E Qbar)) = _
    rw [map_one, Units.val_one, one_smul, one_smul]
  mul_smul σ τ P := by
    apply ellTorsionTwist.ext
    change ((χ (σ * τ) : ℤˣ) : ℤ) • ((σ * τ) • ((P.pt : ellTorsion E Qbar n) : ellPoints E Qbar)) =
      ((χ σ : ℤˣ) : ℤ) • (σ • (((χ τ : ℤˣ) : ℤ) • (τ • ((P.pt : ellTorsion E Qbar n) : ellPoints E Qbar))))
    rw [map_mul, Units.val_mul, mul_smul, ← ellPointMap_apply E Qbar σ (((χ τ : ℤˣ) : ℤ) • _),
      map_zsmul, ellPointMap_apply, mul_smul]
  smul_zero σ := by
    apply ellTorsionTwist.ext
    change ((χ σ : ℤˣ) : ℤ) • (σ • (0 : ellPoints E Qbar)) = 0
    rw [← ellPointMap_apply, map_zero, smul_zero]
  smul_add σ P Q := by
    apply ellTorsionTwist.ext
    change ((χ σ : ℤˣ) : ℤ) • (σ • (((P.pt : ellTorsion E Qbar n) : ellPoints E Qbar) +
        ((Q.pt : ellTorsion E Qbar n) : ellPoints E Qbar))) =
      ((χ σ : ℤˣ) : ℤ) • (σ • ((P.pt : ellTorsion E Qbar n) : ellPoints E Qbar)) +
        ((χ σ : ℤˣ) : ℤ) • (σ • ((Q.pt : ellTorsion E Qbar n) : ellPoints E Qbar))
    rw [← ellPointMap_apply, map_add, smul_add]
    rfl

theorem coe_smul_ellTorsionTwist (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) (σ : Gal(Qbar/ℚ))
    (P : ellTorsionTwist E Qbar n χ) :
    (((σ • P : ellTorsionTwist E Qbar n χ).pt : ellTorsion E Qbar n) : ellPoints E Qbar) =
      ((χ σ : ℤˣ) : ℤ) • (σ • ((P.pt : ellTorsion E Qbar n) : ellPoints E Qbar)) :=
  rfl

/-- **`T/2ⁿ(χ)` is a discrete module** (PROVED): stabilizers are open when `χ` has open kernel. -/
theorem isOpen_stabilizer_ellTorsionTwist [IsAlgClosure ℚ Qbar] (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set Gal(Qbar/ℚ))) (P : ellTorsionTwist E Qbar n χ) :
    IsOpen (MulAction.stabilizer Gal(Qbar/ℚ) P : Set Gal(Qbar/ℚ)) := by
  have h1 := isOpen_stabilizer_ellTorsion E Qbar n P.pt
  refine Subgroup.isOpen_mono (H₁ := χ.ker ⊓ MulAction.stabilizer Gal(Qbar/ℚ) P.pt)
    ?_ (by rw [Subgroup.coe_inf]; exact hχ.inter h1)
  rintro σ ⟨hσχ, hσP⟩
  have hχ1 : χ σ = 1 := hσχ
  have hP1 : σ • P.pt = P.pt := hσP
  rw [MulAction.mem_stabilizer_iff]
  apply ellTorsionTwist.ext
  rw [coe_smul_ellTorsionTwist, hχ1, Units.val_one, one_smul, ← coe_smul_ellTorsion, hP1]

/-! ## `P_n = ℤ/2ⁿ[Γ_n]` with the inverse deck action -/

theorem two_smul_mem_ellTorsion (n : ℕ) (P : ellTorsion E Qbar (n + 1)) :
    (2 : ℤ) • (P : ellPoints E Qbar) ∈ ellTorsion E Qbar n := by
  rw [Submodule.mem_torsionBy_iff, smul_smul]
  have hP := (Submodule.mem_torsionBy_iff _ _).mp P.2
  have h2 : ((2 ^ n : ℕ) : ℤ) * 2 = ((2 ^ (n + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h2, hP]

/-- **`τA`: the transition `T/2^{n+1}(χ) → T/2ⁿ(χ)`, `P ↦ 2P`.** -/
def ellTorsionTwistTransition (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) :
    ellTorsionTwist E Qbar (n + 1) χ →+ ellTorsionTwist E Qbar n χ where
  toFun P := ellTorsionTwist.mk ⟨(2 : ℤ) • ((P.pt : ellTorsion E Qbar (n + 1)) : ellPoints E Qbar),
    two_smul_mem_ellTorsion n P.pt⟩
  map_zero' := ellTorsionTwist.ext (by
    change (2 : ℤ) • (0 : ellPoints E Qbar) = 0
    rw [smul_zero])
  map_add' P Q := ellTorsionTwist.ext (by
    change (2 : ℤ) • (((P.pt : ellTorsion E Qbar (n + 1)) : ellPoints E Qbar) +
        ((Q.pt : ellTorsion E Qbar (n + 1)) : ellPoints E Qbar)) =
      (2 : ℤ) • ((P.pt : ellTorsion E Qbar (n + 1)) : ellPoints E Qbar) +
        (2 : ℤ) • ((Q.pt : ellTorsion E Qbar (n + 1)) : ellPoints E Qbar)
    rw [smul_add])

/-- **`τA` is Galois equivariant** (PROVED). -/
theorem ellTorsionTwistTransition_smul (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) (σ : Gal(Qbar/ℚ))
    (P : ellTorsionTwist E Qbar (n + 1) χ) :
    ellTorsionTwistTransition n χ (σ • P) = σ • ellTorsionTwistTransition n χ P := by
  apply ellTorsionTwist.ext
  change (2 : ℤ) • (((χ σ : ℤˣ) : ℤ) • (σ • ((P.pt : ellTorsion E Qbar (n + 1)) : ellPoints E Qbar))) =
    ((χ σ : ℤˣ) : ℤ) • (σ • ((2 : ℤ) • ((P.pt : ellTorsion E Qbar (n + 1)) : ellPoints E Qbar)))
  rw [← ellPointMap_apply E Qbar σ ((2 : ℤ) • _), map_zsmul, ellPointMap_apply, smul_comm]

end Twist

section Deck

variable {Qbar : Type*} [Field Qbar] [CharZero Qbar] [IsAlgClosed Qbar]

/-- `ℤ/2ⁿ[Γ_n]`, with the Galois action to be the inverse deck action. -/
def cycLevelDeck (_Qbar : Type*) [Field _Qbar] [CharZero _Qbar] [IsAlgClosed _Qbar] (n : ℕ) :
    Type := cycLevel n

/-- The underlying group-ring element. -/
def cycLevelDeck.val {n : ℕ} (x : cycLevelDeck Qbar n) : cycLevel n := x

/-- A group-ring element, viewed in `P_n`. -/
def cycLevelDeck.mk {n : ℕ} (x : cycLevel n) : cycLevelDeck Qbar n := x

@[simp] theorem cycLevelDeck.val_mk {n : ℕ} (x : cycLevel n) :
    (cycLevelDeck.mk (Qbar := Qbar) x).val = x := rfl

theorem cycLevelDeck.ext {n : ℕ} {x y : cycLevelDeck Qbar n} (h : x.val = y.val) : x = y := h

instance (n : ℕ) : AddCommGroup (cycLevelDeck Qbar n) := inferInstanceAs (AddCommGroup (cycLevel n))

@[simp] theorem cycLevelDeck.val_add {n : ℕ} (x y : cycLevelDeck Qbar n) :
    (x + y).val = x.val + y.val := rfl

@[simp] theorem cycLevelDeck.val_zero {n : ℕ} : (0 : cycLevelDeck Qbar n).val = 0 := rfl

/-- The inverse deck action `g • x = [κ_n g]⁻¹ x`. -/
instance (n : ℕ) : DistribMulAction Gal(Qbar/ℚ) (cycLevelDeck Qbar n) where
  smul g x := cycLevelDeck.mk (MonoidAlgebra.single (cycCharLevel Qbar n g)⁻¹ 1 * x.val)
  one_smul x := by
    apply cycLevelDeck.ext
    change MonoidAlgebra.single (cycCharLevel Qbar n 1)⁻¹ 1 * x.val = x.val
    rw [map_one, inv_one, ← MonoidAlgebra.one_def, one_mul]
  mul_smul g h x := by
    apply cycLevelDeck.ext
    change MonoidAlgebra.single (cycCharLevel Qbar n (g * h))⁻¹ 1 * x.val =
      MonoidAlgebra.single (cycCharLevel Qbar n g)⁻¹ 1 *
        (MonoidAlgebra.single (cycCharLevel Qbar n h)⁻¹ 1 * x.val)
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, map_mul, mul_inv, mul_comm
      (cycCharLevel Qbar n g)⁻¹]
  smul_zero g := by
    apply cycLevelDeck.ext
    exact mul_zero (MonoidAlgebra.single (cycCharLevel Qbar n g)⁻¹ (1 : ZMod (2 ^ n)))
  smul_add g x y := by
    apply cycLevelDeck.ext
    exact mul_add (MonoidAlgebra.single (cycCharLevel Qbar n g)⁻¹ (1 : ZMod (2 ^ n))) x.val y.val

theorem smul_cycLevelDeck (n : ℕ) (g : Gal(Qbar/ℚ)) (x : cycLevelDeck Qbar n) :
    (g • x).val = MonoidAlgebra.single (cycCharLevel Qbar n g)⁻¹ 1 * x.val :=
  rfl

/-- **`P_n` is a discrete module** (PROVED): stabilizers contain the open kernel of `κ_n`. -/
theorem isOpen_stabilizer_cycLevelDeck [Algebra.IsIntegral ℚ Qbar] (n : ℕ) (x : cycLevelDeck Qbar n) :
    IsOpen (MulAction.stabilizer Gal(Qbar/ℚ) x : Set Gal(Qbar/ℚ)) := by
  refine Subgroup.isOpen_mono (H₁ := (cycCharLevel Qbar n).ker) ?_ (isOpen_ker_cycCharLevel Qbar n)
  intro g hg
  have hg1 : cycCharLevel Qbar n g = 1 := hg
  rw [MulAction.mem_stabilizer_iff]
  apply cycLevelDeck.ext
  rw [smul_cycLevelDeck, hg1, inv_one, ← MonoidAlgebra.one_def, one_mul]

/-- Multiplication by `[γ]`: the action of `ℤ/2ⁿ[Γ_n]` on `P_n`. -/
def cycLevelMul (n : ℕ) (γ : CycGroup n) : cycLevelDeck Qbar n →+ cycLevelDeck Qbar n where
  toFun x := cycLevelDeck.mk (MonoidAlgebra.single γ 1 * x.val)
  map_zero' := cycLevelDeck.ext (by
    rw [cycLevelDeck.val_mk, cycLevelDeck.val_zero, mul_zero])
  map_add' x y := cycLevelDeck.ext (by
    rw [cycLevelDeck.val_mk, cycLevelDeck.val_add, cycLevelDeck.val_add, cycLevelDeck.val_mk,
      cycLevelDeck.val_mk, mul_add])

theorem cycLevelMul_apply (n : ℕ) (γ : CycGroup n) (x : cycLevelDeck Qbar n) :
    (cycLevelMul n γ x).val = MonoidAlgebra.single γ 1 * x.val :=
  rfl

/-- **The `ℤ/2ⁿ[Γ_n]`-action commutes with the Galois action** (PROVED). -/
theorem cycLevelMul_smul (n : ℕ) (γ : CycGroup n) (g : Gal(Qbar/ℚ)) (x : cycLevelDeck Qbar n) :
    cycLevelMul n γ (g • x) = g • cycLevelMul n γ x := by
  apply cycLevelDeck.ext
  rw [cycLevelMul_apply, smul_cycLevelDeck, smul_cycLevelDeck, cycLevelMul_apply, ← mul_assoc,
    ← mul_assoc, mul_comm (MonoidAlgebra.single γ (1 : ZMod (2 ^ n)))]

omit [IsAlgClosed Qbar] in
/-- **`κ_n` is compatible with the reductions** (PROVED). -/
theorem cycCharLevel_transition (n : ℕ) (g : Gal(Qbar/ℚ)) :
    cycGroupReduction n (cycCharLevel Qbar (n + 1) g) = cycCharLevel Qbar n g := by
  have h : fullGroupReduction n (cycCharMod Qbar (n + 1) g) = cycCharMod Qbar n g := by
    apply Units.ext
    rw [coe_fullGroupReduction, cycCharMod_coe, cycCharMod_coe]
    exact PadicInt.cast_toZModPow (n + 2) (n + 1 + 2) (by omega) _
  rw [cycCharLevel, cycCharLevel, MonoidHom.comp_apply, MonoidHom.comp_apply,
    cycGroupReduction_cycProjHom, h]

/-- **`τP`: the transition `P_{n+1} → P_n`** (`cycTransition` on the group rings). -/
def cycLevelDeckTransition (n : ℕ) : cycLevelDeck Qbar (n + 1) →+ cycLevelDeck Qbar n where
  toFun x := cycLevelDeck.mk (cycTransition n x.val)
  map_zero' := cycLevelDeck.ext (by
    rw [cycLevelDeck.val_mk, cycLevelDeck.val_zero, map_zero, cycLevelDeck.val_zero])
  map_add' x y := cycLevelDeck.ext (by
    rw [cycLevelDeck.val_mk, cycLevelDeck.val_add, cycLevelDeck.val_add, cycLevelDeck.val_mk,
      cycLevelDeck.val_mk, map_add])

theorem cycLevelDeckTransition_apply (n : ℕ) (x : cycLevelDeck Qbar (n + 1)) :
    (cycLevelDeckTransition n x).val = cycTransition n x.val :=
  rfl

theorem cycTransition_single_one (n : ℕ) (γ : CycGroup (n + 1)) :
    cycTransition n (MonoidAlgebra.single γ 1) = MonoidAlgebra.single (cycGroupReduction n γ) 1 := by
  simp only [cycTransition, RingHom.coe_comp, Function.comp_apply, MonoidAlgebra.mapRingHom_single,
    map_one, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- **`τP` is Galois equivariant** (PROVED). -/
theorem cycLevelDeckTransition_smul (n : ℕ) (g : Gal(Qbar/ℚ)) (x : cycLevelDeck Qbar (n + 1)) :
    cycLevelDeckTransition n (g • x) = g • cycLevelDeckTransition n x := by
  apply cycLevelDeck.ext
  rw [cycLevelDeckTransition_apply, smul_cycLevelDeck, smul_cycLevelDeck,
    cycLevelDeckTransition_apply, map_mul, cycTransition_single_one, map_inv,
    cycCharLevel_transition]

/-- **`τP` commutes with the `O`-actions** (PROVED). -/
theorem cycLevelDeckTransition_mul (n : ℕ) (γ : CycGroup (n + 1)) (x : cycLevelDeck Qbar (n + 1)) :
    cycLevelDeckTransition n (cycLevelMul (n + 1) γ x) =
      cycLevelMul n (cycGroupReduction n γ) (cycLevelDeckTransition n x) := by
  apply cycLevelDeck.ext
  rw [cycLevelDeckTransition_apply, cycLevelMul_apply, cycLevelMul_apply,
    cycLevelDeckTransition_apply, map_mul, cycTransition_single_one]

/-- **`P_n` is finite** (PROVED). -/
instance (n : ℕ) : Finite (cycLevelDeck Qbar n) := by
  exact Finite.of_injective (fun x : cycLevelDeck Qbar n => x.val.coeff)
    (fun x y h => cycLevelDeck.ext (MonoidAlgebra.coeff_injective h))

/-- **Fixing a primitive `2^{n+2}`-th root of unity implies trivial action on `P_n`** (PROVED). -/
theorem cycCharLevel_eq_one_of_fix (n : ℕ) (σ : Gal(Qbar/ℚ)) {ζ : Qbar}
    (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) (hσ : σ ζ = ζ) : cycCharLevel Qbar n σ = 1 := by
  have hσ' : σ ζ = ζ ^ (1 : ℕ) := by rw [pow_one]; exact hσ
  have h := cycCharMod_eq_of_frob Qbar n σ hζ 1 hσ'
  have h1 : cycCharMod Qbar n σ = 1 := Units.ext (by rw [h, Nat.cast_one, Units.val_one])
  rw [cycCharLevel, MonoidHom.comp_apply, h1, map_one]

end Deck

end ZInQ.Manuscript.RC.Even
