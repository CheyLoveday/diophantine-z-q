import ZInQKernel.Contrib.OneProof.IwasawaLimitCycKappa
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycFrob

/-!
# K16 local cones at finite level: `N ⊗_ℤ ℤ[Γ_n] ≃+ ι → ℤ/2ⁿ[Γ_n]` (algebra)

Pure algebra for the identification of the level module `N ⊗_ℤ P` of the local cone
cohomology with lane L3's coordinate model `cycConeLevel ι n = ι → ℤ/2ⁿ[Γ_n]`.

Inputs: abelian groups `A`, `B` with `eN : A ≃+ (ι → ZMod (2 ^ n))` (coordinates of
`N = T/2ⁿT` in a basis of `T`) and `eP : B ≃+ ℤ[Γ_n]` (`ℤ[Γ_n] = MonoidAlgebra ℤ (CycGroup n)`).

* `intToLevel n : ℤ[Γ_n] →+* ℤ/2ⁿ[Γ_n]`, reduction of the coefficients.
* `cycTensEquiv n eN eP : A ⊗[ℤ] B ≃+ cycConeLevel ι n`, with
  `cycTensEquiv_tmul : cycTensEquiv n eN eP (a ⊗ₜ b) i = [eN a i] * intToLevel n (eP b)`
  (`[c] = single 1 c`).
* `cycTensEquiv_map`: if `fA` acts in coordinates by a matrix `M` over `ZMod (2 ^ n)` and `fB`
  acts (after reduction) by multiplication by `s ∈ ℤ/2ⁿ[Γ_n]`, then `fA ⊗ fB` corresponds to
  `y ↦ s • [M] y`.
* `frModMatrix b Fr n`: the matrix of `Fr` reduced mod `2ⁿ`; `cycFrMatrix_map_proj`: lane L3's
  level matrix `(cycFrMatrix b Fr).map proj_n` is `[frModMatrix b Fr n]`.
* `cycTensEquiv_map_sub`: hence `(fA ⊗ fB) - 1` corresponds to `-cycConeN b Fr σ n` when
  `M = frModMatrix b Fr n` and `s = proj_n σ⁻¹`.
* `cycTensEquiv_trans`: compatibility with the transitions (`cycConeTrans`) for coefficient
  reduction maps `A' → A`, `B' → B` that are reductions in coordinates.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

section Basics

/-- Reduction of coefficients `ℤ[Γ_n] →+* ℤ/2ⁿ[Γ_n]`. -/
def intToLevel (n : ℕ) : MonoidAlgebra ℤ (CycGroup n) →+* cycLevel n :=
  MonoidAlgebra.mapRingHom (CycGroup n) (Int.castRingHom (ZMod (2 ^ n)))

lemma intToLevel_coeff (n : ℕ) (y : MonoidAlgebra ℤ (CycGroup n)) (g : CycGroup n) :
    (intToLevel n y).coeff g = ((y.coeff g : ℤ) : ZMod (2 ^ n)) := by
  simp only [intToLevel, MonoidAlgebra.coeff_mapRingHom, eq_intCast]

lemma intToLevel_single (n : ℕ) (g : CycGroup n) (c : ℤ) :
    intToLevel n (MonoidAlgebra.single g c) = MonoidAlgebra.single g (c : ZMod (2 ^ n)) := by
  simp only [intToLevel, MonoidAlgebra.mapRingHom_single, eq_intCast]

/-- The scalar embedding `c ↦ [c] = single 1 c` of `ZMod (2 ^ n)` into `ℤ/2ⁿ[Γ_n]`. -/
abbrev levelScalar (n : ℕ) : ZMod (2 ^ n) →+* cycLevel n :=
  MonoidAlgebra.singleOneRingHom

lemma levelScalar_apply (n : ℕ) (c : ZMod (2 ^ n)) :
    levelScalar n c = MonoidAlgebra.single 1 c := rfl

end Basics

section Equiv

variable {ι : Type} [Fintype ι] {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- Swapping the two arguments of a function of two variables, as an additive equivalence. -/
def piSwapAddEquiv (G : Type) (Z : Type) [AddCommGroup Z] :
    (G → ι → Z) ≃+ (ι → G → Z) where
  toFun f i g := f g i
  invFun f g i := f i g
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `G → ZMod (2^n)` as `ℤ/2ⁿ[Γ_n]` (finitely supported coefficients). -/
def funToLevel (n : ℕ) : (CycGroup n → ZMod (2 ^ n)) ≃+ cycLevel n :=
  (Finsupp.linearEquivFunOnFinite ℤ (ZMod (2 ^ n)) (CycGroup n)).symm.toAddEquiv.trans
    MonoidAlgebra.coeffAddEquiv.symm

lemma funToLevel_coeff (n : ℕ) (f : CycGroup n → ZMod (2 ^ n)) (g : CycGroup n) :
    (funToLevel n f).coeff g = f g := rfl

/-- **The level identification** `A ⊗_ℤ B ≃+ ι → ℤ/2ⁿ[Γ_n]` from coordinates
`eN : A ≃+ (ι → ZMod (2 ^ n))` and `eP : B ≃+ ℤ[Γ_n]`: `B` is free with basis `Γ_n`, so
`A ⊗ B ≃ (Γ_n →₀ A) ≃ (Γ_n → ι → ZMod 2ⁿ) ≃ (ι → Γ_n → ZMod 2ⁿ) ≃ (ι → ℤ/2ⁿ[Γ_n])`. -/
def cycTensEquiv (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) : A ⊗[ℤ] B ≃+ cycConeLevel ι n :=
  (TensorProduct.congr eN.toIntLinearEquiv
      (eP.toIntLinearEquiv.trans (MonoidAlgebra.coeffLinearEquiv ℤ))).toAddEquiv.trans
    ((TensorProduct.finsuppScalarRight ℤ ℤ (ι → ZMod (2 ^ n)) (CycGroup n)).toAddEquiv.trans
      ((Finsupp.linearEquivFunOnFinite ℤ (ι → ZMod (2 ^ n)) (CycGroup n)).toAddEquiv.trans
        ((piSwapAddEquiv (CycGroup n) (ZMod (2 ^ n))).trans
          (AddEquiv.piCongrRight fun _ => funToLevel n))))

omit [Fintype ι] in
lemma cycTensEquiv_tmul_coeff (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (a : A) (b : B) (i : ι) (g : CycGroup n) :
    (cycTensEquiv n eN eP (a ⊗ₜ b) i).coeff g = (((eP b).coeff g : ℤ) : ZMod (2 ^ n)) * eN a i := by
  simp only [cycTensEquiv, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv,
    AddEquiv.piCongrRight_apply, funToLevel_coeff]
  change ((TensorProduct.finsuppScalarRight ℤ ℤ (ι → ZMod (2 ^ n)) (CycGroup n))
      (eN a ⊗ₜ (eP b).coeff)) g i = _
  rw [TensorProduct.finsuppScalarRight_apply_tmul_apply, Pi.smul_apply, zsmul_eq_mul]

omit [Fintype ι] in
/-- **The identification on pure tensors**: `a ⊗ b ↦ ([eN a i] · (eP b mod 2ⁿ))_i`. -/
theorem cycTensEquiv_tmul (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (a : A) (b : B) (i : ι) :
    cycTensEquiv n eN eP (a ⊗ₜ b) i = levelScalar n (eN a i) * intToLevel n (eP b) := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [cycTensEquiv_tmul_coeff, levelScalar_apply, MonoidAlgebra.coeff_single_one_mul,
    intToLevel_coeff, mul_comm]

/-- **Endomorphisms**: if `fA` acts in the coordinates `eN` by the matrix `M` and `fB` acts on
`eP` (after reduction mod `2ⁿ`) by multiplication by `s`, then under `cycTensEquiv` the map
`fA ⊗ fB` is `y ↦ s • [M] y`. -/
theorem cycTensEquiv_map (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (fA : A →ₗ[ℤ] A) (fB : B →ₗ[ℤ] B)
    (M : Matrix ι ι (ZMod (2 ^ n))) (s : cycLevel n)
    (hA : ∀ a, eN (fA a) = M.mulVec (eN a))
    (hB : ∀ b, intToLevel n (eP (fB b)) = s * intToLevel n (eP b)) (t : A ⊗[ℤ] B) :
    cycTensEquiv n eN eP (TensorProduct.map fA fB t) =
      s • (M.map (levelScalar n)).mulVec (cycTensEquiv n eN eP t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul]
    funext i
    rw [Pi.smul_apply, smul_eq_mul, cycTensEquiv_tmul, hA, hB, Matrix.mulVec, dotProduct,
      Matrix.mulVec, dotProduct, map_sum]
    simp only [Matrix.map_apply, cycTensEquiv_tmul, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add, smul_add]

end Equiv

section Cone

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℤ_[2] W]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W)

/-- The matrix of `Fr` in the basis `b`, reduced mod `2ⁿ`. -/
def frModMatrix (n : ℕ) : Matrix ι ι (ZMod (2 ^ n)) :=
  (LinearMap.toMatrix b b Fr).map (PadicInt.toZModPow n)

/-- Lane L3's level matrix `(cycFrMatrix b Fr).map proj_n` is `[Fr mod 2ⁿ]`. -/
theorem cycFrMatrix_map_proj (n : ℕ) :
    (cycFrMatrix b Fr).map (seqRingLimProj cycTransition n) =
      (frModMatrix b Fr n).map (levelScalar n) := by
  ext i j
  simp only [cycFrMatrix, frModMatrix, Matrix.map_apply, cycProj_algebraMap, levelScalar_apply]

/-- Lane L3's level cone in the form `y ↦ y - proj_n σ⁻¹ • [Fr mod 2ⁿ] y`. -/
theorem cycConeN_apply' (σ : cycIwasawaRingˣ) (n : ℕ) (y : cycConeLevel ι n) :
    cycConeN b Fr σ n y = y - seqRingLimProj cycTransition n
      ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) •
        ((frModMatrix b Fr n).map (levelScalar n)).mulVec y := by
  rw [← cycFrMatrix_map_proj]
  rfl

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- **`fA ⊗ fB - 1` is `-cycConeN`**: if `fA` acts in the coordinates `eN` by `Fr mod 2ⁿ` and
`fB` acts (mod `2ⁿ`) by `proj_n σ⁻¹`, then under `cycTensEquiv`,
`(fA ⊗ fB) - 1 ↦ -cycConeN b Fr σ n`. -/
theorem cycTensEquiv_map_sub (σ : cycIwasawaRingˣ) (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (fA : A →ₗ[ℤ] A) (fB : B →ₗ[ℤ] B)
    (hA : ∀ a, eN (fA a) = (frModMatrix b Fr n).mulVec (eN a))
    (hB : ∀ y, intToLevel n (eP (fB y)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP y))
    (t : A ⊗[ℤ] B) :
    cycTensEquiv n eN eP (TensorProduct.map fA fB t - t) =
      -cycConeN b Fr σ n (cycTensEquiv n eN eP t) := by
  rw [map_sub, cycTensEquiv_map n eN eP fA fB _ _ hA hB, cycConeN_apply', neg_sub]

end Cone

section Trans

variable {ι : Type} {A B A' B' : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup A'] [AddCommGroup B']

/-- Reduction `ℤ[Γ_{n+1}] →+* ℤ[Γ_n]` along `Γ_{n+1} → Γ_n`. -/
def intGroupReduction (n : ℕ) :
    MonoidAlgebra ℤ (CycGroup (n + 1)) →+* MonoidAlgebra ℤ (CycGroup n) :=
  MonoidAlgebra.mapDomainRingHom ℤ (cycGroupReduction n)

lemma cycTransition_intToLevel (n : ℕ) (y : MonoidAlgebra ℤ (CycGroup (n + 1))) :
    cycTransition n (intToLevel (n + 1) y) = intToLevel n (intGroupReduction n y) := by
  have h : (cycTransition n).comp (intToLevel (n + 1)) =
      (intToLevel n).comp (intGroupReduction n) := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, intToLevel_single, cycTransition_single,
        intGroupReduction, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        map_one, map_intCast]
    · intro g
      simp only [RingHom.coe_comp, Function.comp_apply, intToLevel_single,
        cycTransition_single, intGroupReduction, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single, Int.cast_one, map_one]
  exact congrArg (fun φ : MonoidAlgebra ℤ (CycGroup (n + 1)) →+* cycLevel n => φ y) h

/-- **Transitions**: for maps `πA : A' → A`, `πB : B' → B` that are the coefficient reductions in
coordinates, `cycTensEquiv` intertwines `πA ⊗ πB` with `cycConeTrans ι n`. -/
theorem cycTensEquiv_trans (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (eN' : A' ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : B' ≃+ MonoidAlgebra ℤ (CycGroup (n + 1))) (πA : A' →ₗ[ℤ] A) (πB : B' →ₗ[ℤ] B)
    (hA : ∀ a i, eN (πA a) i = cycCoeffReduction n (eN' a i))
    (hB : ∀ y, eP (πB y) = intGroupReduction n (eP' y)) (t : A' ⊗[ℤ] B') :
    cycTensEquiv n eN eP (TensorProduct.map πA πB t) =
      cycConeTrans ι n (cycTensEquiv (n + 1) eN' eP' t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    rw [TensorProduct.map_tmul]
    funext i
    rw [cycConeTrans_apply, cycTensEquiv_tmul, cycTensEquiv_tmul, map_mul,
      cycTransition_intToLevel, hA, hB, levelScalar_apply, levelScalar_apply,
      cycTransition_single, map_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Trans

end ZInQ.Contrib.K16LocalCone
