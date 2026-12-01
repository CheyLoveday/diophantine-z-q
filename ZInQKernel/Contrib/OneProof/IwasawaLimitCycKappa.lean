import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing
import ZInQKernel.Contrib.OneProof.KatoK16IwasawaPowerSeries
import ZInQKernel.Contrib.OneProof.IwasawaLimitConeLimits
import ZInQKernel.Contrib.OneProof.K16LocalConeDeterminant
import ZInQKernel.Contrib.OneProof.KatoK16ShapiroLocalize
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Lane L3, edition 5: `κ` over the pinned ring and nonvanishing of the cone determinant

Notation: `Λ = cycIwasawaRing = lim_n ℤ/2ⁿ[Γ_n]` (`IwasawaLimitCycRing.lean`).

## Structure
* The `ℤ₂`-algebra structure on `Λ` is the integration lane's `instAlgebraPadicIntCycIwasawaRing`
  (`KatoK16IwasawaPowerSeries.lean`, read-only); no second instance is defined here.
* `cycLevelModule n`: `Λ` acts on `cycLevel n = ℤ/2ⁿ[Γ_n]` through the projection.
* `cycTransLin n`: `cycTransition n` is `Λ`-linear; `cycSelfEquiv : Λ ≃ₗ[Λ] lim_n cycLevel n`.

## `κ` (target 1)
For a finite free `ℤ₂`-module `W` with basis `b : Basis ι ℤ₂ W`, an endomorphism `Fr` and a unit
`σ ∈ Λˣ`:
* the levels are `cycConeLevel ι n = ι → cycLevel n` (the coordinate form of
  `W/2ⁿW ⊗ ℤ/2ⁿ[Γ_n]` given by `b`), with transitions `cycConeTrans` (`cycTransition` in each
  coordinate);
* `cycCone b Fr σ = 1 - σ⁻¹ • Fr.baseChange Λ` on `Λ ⊗[ℤ₂] W`, and at level `n`
  `cycConeN b Fr σ n = 1 - [σ_n]⁻¹ Fr_n` (`Fr_n` the matrix of `Fr` reduced mod `2ⁿ`);
* `cycKappa b : Λ ⊗[ℤ₂] W ≃ₗ[Λ] lim_n cycConeLevel ι n`, with
  `cycKappa_cone : cycKappa b (cycCone b Fr σ x) =
     seqLimMap _ _ (cycConeN b Fr σ) (cycConeN_isSeqHom b Fr σ) (cycKappa b x)`
  (the shape of the `(κ, hκ)` arguments of `K16ConeData.ofEtale`), and `cycConeLevel_finite`.

## Determinant and nonvanishing (target 2)
* `cycCone_det` (rank 2): `det (cycCone b Fr σ) = 1 - a σ⁻¹ + q σ⁻²` when
  `Fr.charpoly = X² - C a X + C q`; this is L4's `det_one_sub_smul_baseChange` with `B = Λ`,
  `t = σ⁻¹`, the same normal form as `coneDet_rational_inactive`.
* `cyc_D_ne_zero`: `1 - a σ⁻¹ + q σ⁻² ≠ 0` in `Λ` for any `a q ∈ ℤ₂`, if `σ` has level images
  `σ_n ∈ Γ_n` and `σ_n² ≠ 1` for some `n ≥ 1` (the identity coefficient of the level-`n` image is
  `1`).
* `cycCone_hφ`: for a domain `R` with `Λ → R` injective, `R ⊗ cycCone` is injective (L2c's
  `injective_iff_det_ne_zero`), i.e. the `hφ` argument of `K16ConeData.ofEtale`.
* `cycGammaUnit`: `cycGamma` is a unit with level images `γ_n`, and `γ_2² ≠ 1`.
-/

noncomputable section

open TensorProduct Polynomial

namespace ZInQ.Manuscript.RC.IwasawaLimit

section Padic

/-- The level images of `algebraMap ℤ₂ Λ` (the integration lane's
`instAlgebraPadicIntCycIwasawaRing`). -/
theorem cycProj_algebraMap (n : ℕ) (x : ℤ_[2]) :
    seqRingLimProj cycTransition n (algebraMap ℤ_[2] cycIwasawaRing x) =
      MonoidAlgebra.single 1 (PadicInt.toZModPow n x) :=
  ZInQ.Manuscript.RC.K16Shapiro.algebraMap_cycIwasawaRing_apply_coe x n

end Padic

section Levels

/-- `Λ` acts on `ℤ/2ⁿ[Γ_n]` through the projection. -/
instance cycLevelModule (n : ℕ) : Module cycIwasawaRing (cycLevel n) :=
  (seqRingLimProj cycTransition n).toModule

theorem cycLevel_smul (n : ℕ) (l : cycIwasawaRing) (x : cycLevel n) :
    l • x = seqRingLimProj cycTransition n l * x :=
  rfl

/-- `cycTransition n` is `Λ`-linear. -/
def cycTransLin (n : ℕ) : cycLevel (n + 1) →ₗ[cycIwasawaRing] cycLevel n where
  toFun := cycTransition n
  map_add' := map_add _
  map_smul' l x := by
    rw [cycLevel_smul, cycLevel_smul, RingHom.id_apply, map_mul, seqRingLimProj_compat]

/-- `Λ ≃ₗ[Λ] lim_n ℤ/2ⁿ[Γ_n]`. -/
def cycSelfEquiv : cycIwasawaRing ≃ₗ[cycIwasawaRing] seqLim cycTransLin where
  toFun l := ⟨(l : ∀ n, cycLevel n), (mem_seqLim _).mpr fun n => l.2 n⟩
  invFun x := ⟨(x : ∀ n, cycLevel n), fun n => (mem_seqLim _).mp x.2 n⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem cycLevel_finite (n : ℕ) : Finite (cycLevel n) :=
  Finite.of_injective (fun x : cycLevel n => (⇑x.coeff : CycGroup n → ZMod (2 ^ n)))
    (DFunLike.coe_injective.comp MonoidAlgebra.coeff_injective)

end Levels

section Kappa

variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module ℤ_[2] W]
  (b : Module.Basis ι ℤ_[2] W)

variable (ι) in
/-- The level-`n` cochains `ι → ℤ/2ⁿ[Γ_n]`, the coordinate form of `W/2ⁿW ⊗ ℤ/2ⁿ[Γ_n]`. -/
abbrev cycConeLevel (n : ℕ) : Type := ι → cycLevel n

variable (ι) in
/-- The transitions: `cycTransition` in each coordinate. -/
def cycConeTrans (n : ℕ) : cycConeLevel ι (n + 1) →ₗ[cycIwasawaRing] cycConeLevel ι n :=
  piTrans (P := fun (_ : ι) n => cycLevel n) (fun _ => cycTransLin) n

omit [Fintype ι] in
theorem cycConeTrans_apply (n : ℕ) (x : cycConeLevel ι (n + 1)) (i : ι) :
    cycConeTrans ι n x i = cycTransition n (x i) :=
  rfl

theorem cycConeLevel_finite (n : ℕ) : Finite (cycConeLevel ι n) :=
  @Pi.finite ι (fun _ => cycLevel n) _ fun _ => cycLevel_finite n

/-- **`κ`**: `Λ ⊗[ℤ₂] W ≃ₗ[Λ] lim_n (ι → ℤ/2ⁿ[Γ_n])`. -/
def cycKappa : (TensorProduct ℤ_[2] cycIwasawaRing W) ≃ₗ[cycIwasawaRing]
    seqLim (cycConeTrans ι) :=
  (Algebra.TensorProduct.basis cycIwasawaRing b).equivFun ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => cycSelfEquiv) ≪≫ₗ
    (seqLimPiEquiv (P := fun (_ : ι) n => cycLevel n) fun _ => cycTransLin).symm

theorem cycKappa_apply (x : TensorProduct ℤ_[2] cycIwasawaRing W) (n : ℕ) (i : ι) :
    ((cycKappa b x : seqLim (cycConeTrans ι)) : ∀ n, cycConeLevel ι n) n i =
      seqRingLimProj cycTransition n ((Algebra.TensorProduct.basis cycIwasawaRing b).equivFun x i) :=
  rfl

/-- The level cone `x ↦ x - s • N x` on `ι → ℤ/2ⁿ[Γ_n]`, `Λ`-linear. -/
def cycLevelCone (n : ℕ) (s : cycLevel n) (N : Matrix ι ι (cycLevel n)) :
    cycConeLevel ι n →ₗ[cycIwasawaRing] cycConeLevel ι n where
  toFun x := x - s • N.mulVec x
  map_add' x y := by
    rw [Matrix.mulVec_add, smul_add]
    abel
  map_smul' l x := by
    have h1 : ∀ y : cycConeLevel ι n, l • y = (seqRingLimProj cycTransition n l) • y :=
      fun _ => rfl
    rw [RingHom.id_apply, h1, h1, Matrix.mulVec_smul, smul_sub, smul_comm s]

theorem cycLevelCone_apply (n : ℕ) (s : cycLevel n) (N : Matrix ι ι (cycLevel n))
    (x : cycConeLevel ι n) (i : ι) :
    cycLevelCone n s N x i = x i - s * N.mulVec x i :=
  rfl

variable [DecidableEq ι] (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)

/-- The matrix of `Fr` over `Λ`. -/
def cycFrMatrix : Matrix ι ι cycIwasawaRing :=
  (LinearMap.toMatrix b b Fr).map (algebraMap ℤ_[2] cycIwasawaRing)

/-- **The limit cone** `1 - σ⁻¹ • Fr` on `Λ ⊗[ℤ₂] W`. -/
def cycCone : Module.End cycIwasawaRing (TensorProduct ℤ_[2] cycIwasawaRing W) :=
  1 - ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) • Fr.baseChange cycIwasawaRing

/-- **The level cones** `1 - [σ_n]⁻¹ Fr_n` on `ι → ℤ/2ⁿ[Γ_n]`. -/
def cycConeN (n : ℕ) : cycConeLevel ι n →ₗ[cycIwasawaRing] cycConeLevel ι n :=
  cycLevelCone n (seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing))
    ((cycFrMatrix b Fr).map (seqRingLimProj cycTransition n))

theorem cycConeN_isSeqHom : IsSeqHom (cycConeTrans ι) (cycConeTrans ι) (cycConeN b Fr σ) := by
  intro n x
  funext i
  simp only [cycConeN, cycConeTrans_apply, cycLevelCone_apply, map_sub, map_mul,
    seqRingLimProj_compat, RingHom.map_mulVec, Matrix.map_map]
  congr 3
  · ext j k
    simp only [Matrix.map_apply, Function.comp_apply, seqRingLimProj_compat]

/-- The coordinates of `Fr ⊗ Λ` are given by the matrix of `Fr`. -/
theorem cycBasis_equivFun_baseChange (x : TensorProduct ℤ_[2] cycIwasawaRing W) :
    (Algebra.TensorProduct.basis cycIwasawaRing b).equivFun (Fr.baseChange cycIwasawaRing x) =
      (cycFrMatrix b Fr).mulVec ((Algebra.TensorProduct.basis cycIwasawaRing b).equivFun x) := by
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    ← LinearMap.toMatrix_mulVec_repr (Algebra.TensorProduct.basis cycIwasawaRing b)
      (Algebra.TensorProduct.basis cycIwasawaRing b), LinearMap.toMatrix_baseChange]
  rfl

/-- **`hκ`**: `κ` intertwines the limit cone with the limit of the level cones. -/
theorem cycKappa_cone (x : TensorProduct ℤ_[2] cycIwasawaRing W) :
    cycKappa b (cycCone Fr σ x) =
      seqLimMap (cycConeTrans ι) (cycConeTrans ι) (cycConeN b Fr σ) (cycConeN_isSeqHom b Fr σ)
        (cycKappa b x) := by
  apply Subtype.ext
  funext n i
  rw [seqLimMap_apply_coe, cycKappa_apply, cycConeN, cycLevelCone_apply]
  simp only [cycCone, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
    map_sub, map_smul, cycBasis_equivFun_baseChange, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, RingHom.map_mulVec]
  rfl

end Kappa

section Det

variable {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [Module.Free ℤ_[2] W]
  [Module.Finite ℤ_[2] W] (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)

/-- **The rank-2 cone determinant** (L4's normal form, `t = σ⁻¹`). -/
theorem cycCone_det (b : Module.Basis (Fin 2) ℤ_[2] W) (a q : ℤ_[2]) (hchar : Fr.charpoly = X ^ 2 - C a * X + C q) :
    LinearMap.det (cycCone Fr σ) =
      1 - algebraMap ℤ_[2] cycIwasawaRing a * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
        algebraMap ℤ_[2] cycIwasawaRing q * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 :=
  ZInQ.Contrib.K16LocalCone.det_one_sub_smul_baseChange b Fr a q hchar _

end Det

section NonZero

/-- Level images of a unit. -/
theorem cycProj_inv (σ : cycIwasawaRingˣ) (σg : ∀ n, CycGroup n)
    (hσ : ∀ n, seqRingLimProj cycTransition n (σ : cycIwasawaRing) =
      MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (σg n)) (n : ℕ) :
    seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) =
      MonoidAlgebra.single (σg n)⁻¹ 1 := by
  have h1 : seqRingLimProj cycTransition n (σ : cycIwasawaRing) *
      MonoidAlgebra.single (σg n)⁻¹ (1 : ZMod (2 ^ n)) = 1 := by
    rw [hσ, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]
    rfl
  calc seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing)
      = seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
          (seqRingLimProj cycTransition n (σ : cycIwasawaRing) *
            MonoidAlgebra.single (σg n)⁻¹ 1) := by rw [h1, mul_one]
    _ = MonoidAlgebra.single (σg n)⁻¹ 1 := by
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem zmod_two_pow_one_ne_zero {n : ℕ} (hn : 1 ≤ n) : (1 : ZMod (2 ^ n)) ≠ 0 := by
  have h : (2 ^ n : ℕ) ≠ 1 := by
    have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hn)
    omega
  have instNT : Nontrivial (ZMod (2 ^ n)) := ZMod.nontrivial_iff.mpr h
  exact one_ne_zero

/-- **`D ≠ 0`.** For `a q ∈ ℤ₂` and a unit `σ` with level images `σ_n`, if `σ_n² ≠ 1` for some
`n ≥ 1`, then `1 - a σ⁻¹ + q σ⁻² ≠ 0` in `Λ`. -/
theorem cyc_D_ne_zero (σ : cycIwasawaRingˣ) (σg : ∀ n, CycGroup n)
    (hσ : ∀ n, seqRingLimProj cycTransition n (σ : cycIwasawaRing) =
      MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (σg n))
    (a q : ℤ_[2]) (n : ℕ) (hn : 1 ≤ n) (h2 : σg n ^ 2 ≠ 1) :
    (1 - algebraMap ℤ_[2] cycIwasawaRing a * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
      algebraMap ℤ_[2] cycIwasawaRing q * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 :
        cycIwasawaRing) ≠ 0 := by
  intro hD
  have hP := congrArg (seqRingLimProj cycTransition n) hD
  rw [map_add, map_sub, map_one, map_mul, map_mul, map_pow, cycProj_algebraMap,
    cycProj_algebraMap, cycProj_inv σ σg hσ n, map_zero, MonoidAlgebra.single_pow,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul,
    mul_one, one_pow, mul_one] at hP
  have hc := congrArg (fun z : cycLevel n => z.coeff 1) hP
  have hne1 : (σg n)⁻¹ ≠ 1 := by
    intro h
    apply h2
    rw [inv_eq_one.mp h, one_pow]
  have hne2 : (σg n)⁻¹ ^ 2 ≠ 1 := by
    rw [inv_pow]
    exact fun h => h2 (inv_eq_one.mp h)
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_one_one,
    MonoidAlgebra.coeff_single, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
    Finsupp.single_apply, hne1, hne2, ite_false, sub_zero, add_zero, MonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at hc
  exact zmod_two_pow_one_ne_zero hn hc

variable {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [Module.Free ℤ_[2] W]
  [Module.Finite ℤ_[2] W] (Fr : W →ₗ[ℤ_[2]] W)

/-- **`hφ`** for the rank-2 cone: for a domain `R` with `Λ → R` injective, `R ⊗ cycCone` is
injective, given the characteristic polynomial of `Fr` and a level `n ≥ 1` with `σ_n² ≠ 1`. -/
theorem cycCone_hφ (b : Module.Basis (Fin 2) ℤ_[2] W) (σ : cycIwasawaRingˣ) (σg : ∀ n, CycGroup n)
    (hσ : ∀ n, seqRingLimProj cycTransition n (σ : cycIwasawaRing) =
      MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (σg n))
    (a q : ℤ_[2]) (hchar : Fr.charpoly = X ^ 2 - C a * X + C q) (n : ℕ) (hn : 1 ≤ n)
    (h2 : σg n ^ 2 ≠ 1) (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) :
    Function.Injective ((cycCone Fr σ).baseChange R) := by
  refine (ZInQ.Manuscript.RC.K16Shapiro.injective_iff_det_ne_zero _).mpr ?_
  rw [LinearMap.det_baseChange, cycCone_det Fr σ b a q hchar]
  exact (map_ne_zero_iff _ hR).mpr (cyc_D_ne_zero σ σg hσ a q n hn h2)

end NonZero

section Gamma

theorem cycGroupReduction_inv_generator (n : ℕ) :
    cycTransition n (MonoidAlgebra.single (cycGenerator (n + 1))⁻¹ 1) =
      MonoidAlgebra.single (cycGenerator n)⁻¹ 1 := by
  simp only [cycTransition, RingHom.coe_comp, Function.comp_apply,
    MonoidAlgebra.mapRingHom_single, map_one, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, map_inv, cycGroupReduction_generator]

/-- `γ⁻¹ = ([γ_n⁻¹])_n`. -/
def cycGammaInv : cycIwasawaRing :=
  ⟨fun n => MonoidAlgebra.single (cycGenerator n)⁻¹ 1, fun n => cycGroupReduction_inv_generator n⟩

/-- **`γ` is a unit.** -/
def cycGammaUnit : cycIwasawaRingˣ where
  val := cycGamma
  inv := cycGammaInv
  val_inv := Subtype.ext (funext fun n => by
    change MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (cycGenerator n) *
      MonoidAlgebra.single (cycGenerator n)⁻¹ 1 = 1
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]
    rfl)
  inv_val := Subtype.ext (funext fun n => by
    change MonoidAlgebra.single (cycGenerator n)⁻¹ 1 *
      MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (cycGenerator n) = 1
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]
    rfl)

theorem cycGammaUnit_proj (n : ℕ) :
    seqRingLimProj cycTransition n (cycGammaUnit : cycIwasawaRing) =
      MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (cycGenerator n) :=
  rfl

theorem cycGenerator_two_sq_ne_one : cycGenerator 2 ^ 2 ≠ 1 := by
  decide

end Gamma

end ZInQ.Manuscript.RC.IwasawaLimit
