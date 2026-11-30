import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCoeff
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing
import ZInQKernel.Contrib.OneProof.KatoK16IwasawaPowerSeries
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamGroup

/-!
# Appendix E: the coefficient tower `(R_k, M_k)` of the positive complex

The coefficient module of the positive complex is `T ⊗ Λ[G](χ₀ψκ⁻¹)` with `Λ = ℤ₂[[Γ]]` and
`G = (ℤ/2)^{nb}`; `G_S` acts on the group-ring factor through the group-like element
`χ₀(σ)·[ψ(σ)]·[κ(σ)]⁻¹`. This file builds its finite levels, generically in the data
`PosTowerData S nb` (the characters `κ`, `ψ`, `χ₀` and the levels `T_k = T/2^{k+1}`).

* `towR nb k = (ℤ/2^{k+1})[Γ_{k+1}][G]`: finite, noetherian and local (`isLocalRing_towR`).
* `towM D k = T_k ⊗ R_k` (the twisted tensor product `TwTensor`), with
  `σ(t ⊗ r) = σt ⊗ χ₀(σ)[ψ(σ)][κ_k(σ)]⁻¹ r` (`towM_gsmul_tmul`); free of rank two over `R_k`
  (`free_towM`, `finrank_towM`).
* Transitions `towRho`, `towMu` (equivariant, semilinear, surjective), compatible bases
  (`towM_compatBasis`), the kernel `towMu_ker` and the base change `towM_baseChange`.
* `towLam : Λ[G] → R_k` (`X ↦ [γ] - 1` coefficientwise) and `towLamLimEquiv : Λ[G] ≃+* lim_k R_k`.
* The real place (`towM_real_smul`) and the `x`-specialization (`towSpecEquiv`).

No instance is declared globally. Consumers activate the instances of this file with

```
attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx
```
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open TensorProduct

section TwTensor

variable (G Z T A : Type) [Monoid G] [CommRing Z] [AddCommGroup T] [Module Z T]
  [CommRing A] [Algebra Z A]

/-- Multiplication on the right factor of `T ⊗_Z A`. -/
def twRAct : A →+* Module.End Z (TensorProduct Z T A) where
  toFun a := LinearMap.lTensor T (LinearMap.mulLeft Z a)
  map_one' := by ext t b; simp
  map_mul' a b := by ext t c; simp
  map_zero' := by ext t b; simp
  map_add' a b := by ext t c; simp [add_mul, TensorProduct.tmul_add]

/-- The twisted tensor product `T ⊗_Z A`: `A` acts on the right factor and `G` acts by
`σ(t ⊗ a) = σt ⊗ w(σ)a` (see `TwTensor.gsmul_tmul`). -/
def TwTensor (_w : G →* A) : Type := TensorProduct Z T A

variable {G T A} (w : G →* A)

/-- The additive group of `TwTensor` (a local instance). -/
@[instance_reducible] def TwTensor.instAddCommGroup : AddCommGroup (TwTensor G Z T A w) :=
  inferInstanceAs (AddCommGroup (TensorProduct Z T A))

attribute [local instance] TwTensor.instAddCommGroup

/-- The `Z`-module structure of `TwTensor` (a local instance). -/
@[instance_reducible] def TwTensor.instModule : Module Z (TwTensor G Z T A w) :=
  inferInstanceAs (Module Z (TensorProduct Z T A))

attribute [local instance] TwTensor.instModule

/-- `A` acts on the right factor of `TwTensor` (a local instance). -/
@[instance_reducible] def TwTensor.instModuleRight : Module A (TwTensor G Z T A w) :=
  Module.compHom (TensorProduct Z T A) (twRAct Z T A)

attribute [local instance] TwTensor.instModuleRight

/-- The discrete topology on `TwTensor` (a local instance). -/
@[instance_reducible] def TwTensor.instTopologicalSpace : TopologicalSpace (TwTensor G Z T A w) := ⊥

attribute [local instance] TwTensor.instTopologicalSpace

theorem TwTensor.instDiscreteTopology : DiscreteTopology (TwTensor G Z T A w) := ⟨rfl⟩

attribute [local instance] TwTensor.instDiscreteTopology

theorem TwTensor.instContinuousSMulRight [TopologicalSpace A] [DiscreteTopology A] :
    ContinuousSMul A (TwTensor G Z T A w) :=
  ⟨continuous_of_discreteTopology⟩

attribute [local instance] TwTensor.instContinuousSMulRight

/-- Pure tensors of the twisted tensor product. -/
def TwTensor.tmul (t : T) (a : A) : TwTensor G Z T A w := t ⊗ₜ[Z] a

theorem TwTensor.smul_tmul (a : A) (t : T) (b : A) :
    a • TwTensor.tmul Z w t b = TwTensor.tmul Z w t (a * b) := rfl

theorem TwTensor.tmul_add (t : T) (a b : A) :
    TwTensor.tmul Z w t (a + b) = TwTensor.tmul Z w t a + TwTensor.tmul Z w t b :=
  TensorProduct.tmul_add t a b

theorem TwTensor.add_tmul (t u : T) (a : A) :
    TwTensor.tmul Z w (t + u) a = TwTensor.tmul Z w t a + TwTensor.tmul Z w u a :=
  TensorProduct.add_tmul t u a

theorem TwTensor.zsmul_tmul (z : Z) (t : T) (a : A) :
    z • TwTensor.tmul Z w t a = TwTensor.tmul Z w (z • t) a := rfl

theorem TwTensor.tmul_zsmul (z : Z) (t : T) (a : A) :
    TwTensor.tmul Z w (z • t) a = TwTensor.tmul Z w t (z • a) :=
  TensorProduct.smul_tmul z t a

/-- Induction principle on pure tensors. -/
theorem TwTensor.induction {P : TwTensor G Z T A w → Prop} (x : TwTensor G Z T A w)
    (tmul : ∀ t a, P (TwTensor.tmul Z w t a)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  TensorProduct.inductionOn (motive := P) x tmul add

variable (T A) in
theorem comm_twRAct (a : A) (x : TensorProduct Z T A) :
    TensorProduct.comm Z T A (twRAct Z T A a x) = a • TensorProduct.comm Z T A x := by
  induction x using TensorProduct.inductionOn with
  | tmul t b => simp [twRAct, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- `T ⊗_Z A ≅ A ⊗_Z T`, `A`-linearly. -/
def TwTensor.commEquiv : TwTensor G Z T A w ≃ₗ[A] TensorProduct Z A T where
  toFun x := TensorProduct.comm Z T A x
  invFun y := (TensorProduct.comm Z T A).symm y
  left_inv x := (TensorProduct.comm Z T A).symm_apply_apply x
  right_inv y := (TensorProduct.comm Z T A).apply_symm_apply y
  map_add' x y := map_add (TensorProduct.comm Z T A) x y
  map_smul' a x := comm_twRAct Z T A a x

/-- A `Z`-basis of `T` gives an `A`-basis `t_i ⊗ 1` of `T ⊗_Z A`. -/
def TwTensor.basis {ι : Type} (b : Module.Basis ι Z T) : Module.Basis ι A (TwTensor G Z T A w) :=
  (Algebra.TensorProduct.basis A b).map (TwTensor.commEquiv Z w).symm

theorem TwTensor.basis_apply {ι : Type} (b : Module.Basis ι Z T) (i : ι) :
    TwTensor.basis Z w b i = TwTensor.tmul Z w (b i) 1 := by
  rw [TwTensor.basis, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  exact TensorProduct.comm_symm_tmul Z T A (b i) 1

theorem TwTensor.instFinite [Finite Z] [Finite T] [Finite A] : Finite (TwTensor G Z T A w) :=
  Module.finite_of_finite Z (M := TensorProduct Z T A)

attribute [local instance] TwTensor.instFinite

variable [DistribMulAction G T] [SMulCommClass G Z T]

variable (T) in
/-- The twisted action `σ(t ⊗ a) = σt ⊗ w(σ)a` on `T ⊗_Z A`. -/
def twRep : G →* Module.End Z (TensorProduct Z T A) where
  toFun g := TensorProduct.map (DistribMulAction.toModuleEnd Z T g) (LinearMap.mulLeft Z (w g))
  map_one' := by ext t b; simp
  map_mul' g h := by ext t b; simp [mul_smul]

/-- The twisted action of `G` on `TwTensor` (a local instance). -/
@[instance_reducible] def TwTensor.instDistribMulAction : DistribMulAction G (TwTensor G Z T A w) :=
  DistribMulAction.compHom (TensorProduct Z T A) (twRep Z T w)

attribute [local instance] TwTensor.instDistribMulAction

theorem TwTensor.gsmul_tmul (g : G) (t : T) (b : A) :
    g • TwTensor.tmul Z w t b = TwTensor.tmul Z w (g • t) (w g * b) := rfl

theorem TwTensor.instSMulCommClass : SMulCommClass G A (TwTensor G Z T A w) where
  smul_comm g a x := by
    induction x using TwTensor.induction with
    | tmul t b => simp only [TwTensor.smul_tmul, TwTensor.gsmul_tmul, mul_left_comm]
    | add x y hx hy => simp only [smul_add, hx, hy]

attribute [local instance] TwTensor.instSMulCommClass

theorem TwTensor.continuousSMul [TopologicalSpace G] [TopologicalSpace T] [DiscreteTopology T]
    [ContinuousSMul G T] [TopologicalSpace A] [DiscreteTopology A]
    (hw : Continuous w) : ContinuousSMul G (TwTensor G Z T A w) := by
  have hadd : ContinuousAdd (TwTensor G Z T A w) := ⟨continuous_of_discreteTopology⟩
  have key : ∀ x : TwTensor G Z T A w, Continuous fun g : G => g • x := by
    intro x
    induction x using TwTensor.induction with
    | tmul t b =>
      have h1 : Continuous fun g : G => (g • t, w g) :=
        (continuous_id.smul continuous_const).prodMk hw
      exact ((continuous_of_discreteTopology
        (f := fun p : T × A => TwTensor.tmul Z w p.1 (p.2 * b))).comp h1).congr
          fun g => (TwTensor.gsmul_tmul Z w g t b).symm
    | add x y hx hy => exact (hx.add hy).congr fun g => (smul_add g x y).symm
  exact ⟨continuous_prod_of_discrete_right.mpr key⟩

end TwTensor

attribute [local instance] TwTensor.instAddCommGroup TwTensor.instModule TwTensor.instModuleRight
  TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology TwTensor.instContinuousSMulRight
  TwTensor.instFinite TwTensor.instDistribMulAction TwTensor.instSMulCommClass


section MapCoeff

variable {G Z T A A' : Type} [Monoid G] [CommRing Z] [AddCommGroup T] [Module Z T]
  [CommRing A] [Algebra Z A] [CommRing A'] [Algebra Z A']

/-- Change of coefficients along a `Z`-algebra map `f : A → A'`. -/
def TwTensor.mapCoeff (w : G →* A) (w' : G →* A') (f : A →ₐ[Z] A') :
    TwTensor G Z T A w →+ TwTensor G Z T A' w' :=
  (LinearMap.lTensor T f.toLinearMap).toAddMonoidHom

variable (w : G →* A) (w' : G →* A') (f : A →ₐ[Z] A')

theorem TwTensor.mapCoeff_tmul (t : T) (a : A) :
    TwTensor.mapCoeff w w' f (TwTensor.tmul Z w t a) = TwTensor.tmul Z w' t (f a) := rfl

theorem TwTensor.mapCoeff_smul (a : A) (x : TwTensor G Z T A w) :
    TwTensor.mapCoeff w w' f (a • x) = f a • TwTensor.mapCoeff w w' f x := by
  induction x using TwTensor.induction with
  | tmul t b => simp only [TwTensor.smul_tmul, TwTensor.mapCoeff_tmul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem TwTensor.mapCoeff_surjective (hf : Function.Surjective f) :
    Function.Surjective (TwTensor.mapCoeff (T := T) w w' f) := by
  intro y
  induction y using TwTensor.induction with
  | tmul t a =>
    obtain ⟨b, rfl⟩ := hf a
    exact ⟨TwTensor.tmul Z w t b, TwTensor.mapCoeff_tmul w w' f t b⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ x' y'⟩

theorem TwTensor.mapCoeff_basis {ι : Type} (b : Module.Basis ι Z T) (i : ι) :
    TwTensor.mapCoeff w w' f (TwTensor.basis Z w b i) = TwTensor.basis Z w' b i := by
  rw [TwTensor.basis_apply, TwTensor.basis_apply, TwTensor.mapCoeff_tmul, map_one]

variable [DistribMulAction G T] [SMulCommClass G Z T]

theorem TwTensor.mapCoeff_gsmul (hw : ∀ g, w' g = f (w g)) (g : G)
    (x : TwTensor G Z T A w) :
    TwTensor.mapCoeff w w' f (g • x) = g • TwTensor.mapCoeff w w' f x := by
  induction x using TwTensor.induction with
  | tmul t b => simp only [TwTensor.gsmul_tmul, TwTensor.mapCoeff_tmul, map_mul, hw]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

end MapCoeff

section BaseChange

variable {R R' M M' ι : Type} [CommRing R] [CommRing R'] [Algebra R R'] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R' M'] [Fintype ι]

/-- The base change `R' ⊗_R M ≅ M'` identified through compatible bases. -/
def bcEquiv (B : Module.Basis ι R M) (B' : Module.Basis ι R' M') :
    TensorProduct R R' M ≃ₗ[R'] M' :=
  (Algebra.TensorProduct.basis R' B).equiv B' (Equiv.refl ι)

theorem bcEquiv_tmul (B : Module.Basis ι R M) (B' : Module.Basis ι R' M') (μ : M →+ M')
    (hμ : ∀ (c : R) (m : M), μ (c • m) = algebraMap R R' c • μ m) (hB : ∀ i, μ (B i) = B' i)
    (r : R') (m : M) : bcEquiv B B' (r ⊗ₜ[R] m) = r • μ m := by
  conv_lhs => rw [← B.sum_repr m]
  conv_rhs => rw [← B.sum_repr m]
  rw [TensorProduct.tmul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : r ⊗ₜ[R] (B.repr m i • B i) =
      (algebraMap R R' (B.repr m i) * r) • Algebra.TensorProduct.basis R' B i := by
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
  rw [h1, map_smul, bcEquiv, Module.Basis.equiv_apply, Equiv.refl_apply, hμ, hB, smul_smul,
    mul_comm]

end BaseChange

section Nil

theorem isNilpotent_sub_one_of_pow_two_pow {R : Type} [CommRing R] (h2 : IsNilpotent (2 : R))
    {u : R} {m : ℕ} (hu : u ^ 2 ^ m = 1) : IsNilpotent (u - 1) := by
  have key : ∀ j : ℕ, ∃ y : R, (u - 1) ^ 2 ^ j = (u ^ 2 ^ j - 1) + 2 * y := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨1 - u ^ 2 ^ j + 2 * y * (u ^ 2 ^ j - 1) + 2 * y ^ 2, ?_⟩
      rw [pow_succ, pow_mul, pow_mul, hy]
      ring
  obtain ⟨y, hy⟩ := key m
  rw [hu, sub_self, zero_add] at hy
  exact IsNilpotent.of_pow (hy ▸ (Commute.all 2 y).isNilpotent_mul_right h2)

theorem isNilpotent_two_of_algebra (k : ℕ) (R : Type) [CommRing R]
    [Algebra (ZMod (2 ^ (k + 1))) R] : IsNilpotent (2 : R) := by
  refine ⟨k + 1, ?_⟩
  have h : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) = 0 := ZMod.natCast_self _
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← map_ofNat (algebraMap (ZMod (2 ^ (k + 1))) R) 2, ← map_pow, h, map_zero]

theorem zmod_isNilpotent_or (k : ℕ) (b : ZMod (2 ^ (k + 1))) :
    IsNilpotent b ∨ IsNilpotent (1 - b) := by
  have h2 : IsNilpotent (2 : ZMod (2 ^ (k + 1))) := isNilpotent_two_of_algebra k _
  rw [← ZMod.natCast_zmod_val b]
  rcases Nat.even_or_odd b.val with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    rw [hr, Nat.cast_add, ← two_mul]
    exact (Commute.all _ _).isNilpotent_mul_right h2
  · right
    have : (1 : ZMod (2 ^ (k + 1))) - ((2 * r + 1 : ℕ) : ZMod (2 ^ (k + 1))) = -(2 * r) := by
      push_cast; ring
    rw [hr, this]
    exact ((Commute.all _ _).isNilpotent_mul_right h2).neg

end Nil


/-! ### The coefficient rings `R_k` -/

open ZInQ.Contrib.GaloisPT

/-- `R_k = (ℤ/2^{k+1})[Γ_{k+1}][G]`, with `Γ_n = ℤ/2^n` and `G = (ℤ/2)^{nb}`. -/
abbrev towR (nb k : ℕ) : Type :=
  AddMonoidAlgebra (IwasawaLimit.cycLevel (k + 1)) (Fin nb → ZMod 2)

/-- `1 < 2^{k+1}` (a local instance; it makes `ZMod (2^{k+1})` nontrivial). -/
theorem fact_one_lt_two_pow (k : ℕ) : Fact (1 < 2 ^ (k + 1)) :=
  ⟨Nat.one_lt_two_pow (Nat.succ_ne_zero k)⟩

attribute [local instance] fact_one_lt_two_pow

/-- The discrete topology on `R_k` (a local instance). -/
@[instance_reducible] def towRTop (nb k : ℕ) : TopologicalSpace (towR nb k) := ⊥

attribute [local instance] towRTop

theorem discreteTopology_towR (nb k : ℕ) : DiscreteTopology (towR nb k) := ⟨rfl⟩

attribute [local instance] discreteTopology_towR

theorem finite_finsupp {α M : Type} [Zero M] [Finite α] [Finite M] : Finite (α →₀ M) :=
  Finite.of_injective _ DFunLike.coe_injective

theorem finite_cycLevel (n : ℕ) : Finite (IwasawaLimit.cycLevel n) :=
  have : Finite (IwasawaLimit.CycGroup n →₀ ZMod (2 ^ n)) := finite_finsupp
  Finite.of_equiv _ MonoidAlgebra.coeffEquiv.symm

attribute [local instance] finite_cycLevel

theorem finite_towR (nb k : ℕ) : Finite (towR nb k) :=
  have : Finite ((Fin nb → ZMod 2) →₀ IwasawaLimit.cycLevel (k + 1)) := finite_finsupp
  Finite.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm

attribute [local instance] finite_towR

theorem isNoetherianRing_towR (nb k : ℕ) : IsNoetherianRing (towR nb k) := inferInstance

theorem two_pow_succ_eq_zero (k : ℕ) : (2 : ZMod (2 ^ (k + 1))) ^ (k + 1) = 0 := by
  have h : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) = 0 := ZMod.natCast_self _
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

theorem cycGroup_pow_two_pow (n : ℕ) (γ : IwasawaLimit.CycGroup n) : γ ^ 2 ^ n = 1 := by
  have h : ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 := ZMod.natCast_self _
  rw [← ofAdd_toAdd γ, ← ofAdd_nsmul, nsmul_eq_mul, h, zero_mul, ofAdd_zero]

theorem sq_eq_one_of_two (nb : ℕ) (g : Multiplicative (Fin nb → ZMod 2)) : g ^ 2 = 1 := by
  rw [pow_two]
  show Multiplicative.ofAdd (Multiplicative.toAdd g + Multiplicative.toAdd g) =
    Multiplicative.ofAdd 0
  congr 1
  funext i
  exact CharTwo.add_self_eq_zero _

theorem cycLevel_decomp (n : ℕ) (c : IwasawaLimit.cycLevel (n + 1)) :
    ∃ b : ZMod (2 ^ (n + 1)), IsNilpotent (c - algebraMap _ _ b) := by
  have h2 := isNilpotent_two_of_algebra n (IwasawaLimit.cycLevel (n + 1))
  induction c using MonoidAlgebra.induction_on with
  | of γ =>
    refine ⟨1, ?_⟩
    rw [map_one]
    refine isNilpotent_sub_one_of_pow_two_pow h2 (m := n + 1) ?_
    rw [← map_pow, cycGroup_pow_two_pow, map_one]
  | add f g hf hg =>
    obtain ⟨b₁, h₁⟩ := hf
    obtain ⟨b₂, h₂⟩ := hg
    refine ⟨b₁ + b₂, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (Commute.all _ _).isNilpotent_add h₁ h₂
  | smul r f hf =>
    obtain ⟨b, hb⟩ := hf
    refine ⟨r * b, ?_⟩
    rw [map_mul, Algebra.smul_def, ← mul_sub]
    exact (Commute.all _ _).isNilpotent_mul_left hb

theorem towR_decomp (nb k : ℕ) (a : towR nb k) :
    ∃ b : ZMod (2 ^ (k + 1)), IsNilpotent (a - algebraMap _ _ b) := by
  have h2 := isNilpotent_two_of_algebra k (towR nb k)
  induction a using AddMonoidAlgebra.induction_on with
  | of g =>
    refine ⟨1, ?_⟩
    rw [map_one]
    refine isNilpotent_sub_one_of_pow_two_pow h2 (m := 1) ?_
    rw [← map_pow, pow_one, sq_eq_one_of_two, map_one]
  | add f g hf hg =>
    obtain ⟨b₁, h₁⟩ := hf
    obtain ⟨b₂, h₂⟩ := hg
    refine ⟨b₁ + b₂, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (Commute.all _ _).isNilpotent_add h₁ h₂
  | smul r f hf =>
    obtain ⟨b, hb⟩ := hf
    obtain ⟨b', hb'⟩ := cycLevel_decomp k r
    refine ⟨b' * b, ?_⟩
    have e : r • f - algebraMap (ZMod (2 ^ (k + 1))) (towR nb k) (b' * b) =
        algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k) r * (f - algebraMap _ _ b) +
          algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k) (r - algebraMap _ _ b') *
            algebraMap _ (towR nb k) b := by
      rw [Algebra.smul_def, map_mul, map_sub, ← IsScalarTower.algebraMap_apply]
      ring
    rw [e]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_left hb)
      ((Commute.all _ _).isNilpotent_mul_right (hb'.map _))

/-- **`R_k` is local** (PROVED): every element is a nilpotent plus a scalar of `ℤ/2^{k+1}`, so the
augmentation to `ℤ/2` has nilpotent kernel. -/
theorem isLocalRing_towR (nb k : ℕ) : IsLocalRing (towR nb k) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨b, hb⟩ := towR_decomp nb k a
  rcases zmod_isNilpotent_or k b with h | h
  · right
    have := (Commute.all _ _).isNilpotent_add hb
      (h.map (algebraMap (ZMod (2 ^ (k + 1))) (towR nb k)))
    rw [sub_add_cancel] at this
    exact this.isUnit_one_sub
  · left
    have := (Commute.all _ _).isNilpotent_add
      (h.map (algebraMap (ZMod (2 ^ (k + 1))) (towR nb k))) hb.neg
    rw [map_sub, map_one, neg_sub, sub_add_sub_cancel] at this
    simpa using this.isUnit_one_sub

attribute [local instance] isLocalRing_towR

/-! ### The data of the tower -/

/-- The data of the coefficient tower: the cyclotomic character `κ` at the finite levels, the
character `ψ` of `G_S` with values in `G`, the sign character `χ₀`, and the levels `T k = T/2^{k+1}`
of `T`, free of rank two over `ℤ/2^{k+1}`, with the reductions `τ k : T (k+1) → T k`. -/
structure PosTowerData (S : Finset ℕ) (nb : ℕ) where
  /-- `κ` at level `k`, with values in `Γ_{k+1}`. -/
  κ : ∀ k : ℕ, GS S →* IwasawaLimit.CycGroup (k + 1)
  κ_cont : ∀ k, Continuous (κ k)
  κ_comp : ∀ k, (IwasawaLimit.cycGroupReduction (k + 1)).comp (κ (k + 1)) = κ k
  /-- `ψ : G_S → G`. -/
  ψ : GS S →* Multiplicative (Fin nb → ZMod 2)
  ψ_cont : Continuous ψ
  /-- The sign character `χ₀`. -/
  χ₀ : GS S →* ℤˣ
  χ₀_cont : Continuous χ₀
  /-- The level `T/2^{k+1}`. -/
  T : ℕ → Type
  [instAddCommGroup : ∀ k, AddCommGroup (T k)]
  [instModule : ∀ k, Module (ZMod (2 ^ (k + 1))) (T k)]
  [instTopologicalSpace : ∀ k, TopologicalSpace (T k)]
  [instDiscreteTopology : ∀ k, DiscreteTopology (T k)]
  [instDistribMulAction : ∀ k, DistribMulAction (GS S) (T k)]
  [instSMulCommClass : ∀ k, SMulCommClass (GS S) (ZMod (2 ^ (k + 1))) (T k)]
  [instContinuousSMul : ∀ k, ContinuousSMul (GS S) (T k)]
  [instFinite : ∀ k, Finite (T k)]
  T_free : ∀ k, Module.Free (ZMod (2 ^ (k + 1))) (T k)
  T_rank : ∀ k, Module.finrank (ZMod (2 ^ (k + 1))) (T k) = 2
  /-- The reduction `T/2^{k+2} → T/2^{k+1}`. -/
  τ : ∀ k, T (k + 1) →+ T k
  τ_smul : ∀ k (c : ZMod (2 ^ (k + 1 + 1))) (t : T (k + 1)),
    τ k (c • t) = IwasawaLimit.cycCoeffReduction (k + 1) c • τ k t
  τ_gsmul : ∀ k (σ : GS S) (t : T (k + 1)), τ k (σ • t) = σ • τ k t
  τ_surjective : ∀ k, Function.Surjective (τ k)
  τ_ker : ∀ k (t : T (k + 1)), τ k t = 0 →
    ∃ u : T (k + 1), t = (2 ^ (k + 1) : ZMod (2 ^ (k + 1 + 1))) • u

attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule
  PosTowerData.instTopologicalSpace PosTowerData.instDiscreteTopology
  PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass
  PosTowerData.instContinuousSMul PosTowerData.instFinite PosTowerData.T_free

namespace PosTowerData

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

/-- The group-like weight `χ₀(σ)·[ψ(σ)]·[κ_k(σ)]⁻¹ ∈ R_k` of the inverse deck action. -/
def wt (k : ℕ) : GS S →* towR nb k where
  toFun σ := ((D.χ₀ σ : ℤ) : towR nb k) *
    AddMonoidAlgebra.of (IwasawaLimit.cycLevel (k + 1)) (Fin nb → ZMod 2) (D.ψ σ) *
      algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
        (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1)) (D.κ k σ)⁻¹)
  map_one' := by simp only [map_one, Units.val_one, Int.cast_one, inv_one, mul_one]
  map_mul' σ τ := by
    simp only [map_mul, Units.val_mul, Int.cast_mul, mul_inv]
    ring

theorem wt_apply (k : ℕ) (σ : GS S) :
    D.wt k σ = ((D.χ₀ σ : ℤ) : towR nb k) *
      AddMonoidAlgebra.of (IwasawaLimit.cycLevel (k + 1)) (Fin nb → ZMod 2) (D.ψ σ) *
        algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
          (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1)) (D.κ k σ)⁻¹) :=
  rfl

theorem wt_continuous (k : ℕ) : Continuous (D.wt k) := by
  have h : Continuous fun σ : GS S => (((D.χ₀ σ : ℤˣ) : ℤ), D.ψ σ, D.κ k σ) :=
    (Units.continuous_val.comp D.χ₀_cont).prodMk (D.ψ_cont.prodMk (D.κ_cont k))
  exact ((continuous_of_discreteTopology (f := fun p : ℤ × Multiplicative (Fin nb → ZMod 2) ×
      IwasawaLimit.CycGroup (k + 1) => ((p.1 : towR nb k) *
        AddMonoidAlgebra.of (IwasawaLimit.cycLevel (k + 1)) (Fin nb → ZMod 2) p.2.1 *
          algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
            (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1)) p.2.2⁻¹)))).comp
    h).congr fun σ => (D.wt_apply k σ).symm

end PosTowerData

/-! ### The modules `M_k` -/

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

/-- `M_k = T_k ⊗ R_k`, with `G_S` acting by `σ(t ⊗ r) = σt ⊗ χ₀(σ)[ψ(σ)][κ_k(σ)]⁻¹ r` and `R_k`
acting on the right factor. -/
abbrev towM (k : ℕ) : Type :=
  TwTensor (GS S) (ZMod (2 ^ (k + 1))) (D.T k) (towR nb k) (D.wt k)

/-- The action of `G_S` on `M_k` is smooth (a local instance). -/
theorem continuousSMul_towM (k : ℕ) : ContinuousSMul (GS S) (towM D k) :=
  TwTensor.continuousSMul _ (D.wt k) (D.wt_continuous k)

attribute [local instance] continuousSMul_towM

theorem towM_gsmul_tmul (k : ℕ) (σ : GS S) (t : D.T k) (r : towR nb k) :
    σ • TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (σ • t) (D.wt k σ * r) :=
  TwTensor.gsmul_tmul _ _ σ t r

/-- `M_k` is killed by `2^{k+1}`. -/
theorem towM_two_pow_smul (k : ℕ) (m : towM D k) : (2 ^ (k + 1) : ℕ) • m = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (k + 1))), ZMod.natCast_self, zero_smul]

/-- The positive complex of `M_k`. -/
abbrev towPosC (k : ℕ) : CochainComplex (ModuleCat (towR nb k)) ℤ :=
  posC S (towR nb k) (towM D k)

/-- A basis of `T_k`. -/
def towBasisT (k : ℕ) : Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (D.T k) :=
  Module.finBasisOfFinrankEq _ _ (D.T_rank k)

/-- The basis `t_i ⊗ 1` of `M_k` over `R_k`. -/
def towBasis (k : ℕ) : Module.Basis (Fin 2) (towR nb k) (towM D k) :=
  TwTensor.basis _ (D.wt k) (towBasisT D k)

/-- **`M_k` is free over `R_k`** (PROVED). -/
theorem free_towM (k : ℕ) : Module.Free (towR nb k) (towM D k) :=
  Module.Free.of_basis (towBasis D k)

/-- **`M_k` has rank two over `R_k`** (PROVED). -/
theorem finrank_towM (k : ℕ) : Module.finrank (towR nb k) (towM D k) = 2 := by
  rw [Module.finrank_eq_card_basis (towBasis D k), Fintype.card_fin]

/-! ### Transitions -/

theorem cycTransition_of (n : ℕ) (γ : IwasawaLimit.CycGroup (n + 1)) :
    IwasawaLimit.cycTransition n (MonoidAlgebra.of _ _ γ) =
      MonoidAlgebra.of _ _ (IwasawaLimit.cycGroupReduction n γ) := by
  rw [IwasawaLimit.cycTransition, RingHom.comp_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapRingHom_single, map_one, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, MonoidAlgebra.of_apply]

theorem cycTransition_algebraMap (n : ℕ) (c : ZMod (2 ^ (n + 1))) :
    IwasawaLimit.cycTransition n (algebraMap _ _ c) =
      algebraMap _ _ (IwasawaLimit.cycCoeffReduction n c) := by
  rw [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Function.comp_apply, Algebra.algebraMap_self, Algebra.algebraMap_self, RingHom.id_apply,
    RingHom.id_apply, IwasawaLimit.cycTransition, RingHom.comp_apply,
    MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, map_one]

theorem cycTransition_surjective (n : ℕ) : Function.Surjective (IwasawaLimit.cycTransition n) := by
  intro y
  obtain ⟨f, rfl⟩ := K16Shapiro.iwasawaLevelMap_surjective n y
  exact ⟨K16Shapiro.iwasawaLevelMap (n + 1) f, K16Shapiro.cycTransition_iwasawaLevelMap n f⟩

/-- `ρ : R_{k+1} → R_k`, coefficientwise `cycTransition`. -/
def towRho (nb k : ℕ) : towR nb (k + 1) →+* towR nb k :=
  AddMonoidAlgebra.mapRingHom (Fin nb → ZMod 2) (IwasawaLimit.cycTransition (k + 1))

theorem towRho_single (nb k : ℕ) (g : Fin nb → ZMod 2) (c : IwasawaLimit.cycLevel (k + 1 + 1)) :
    towRho nb k (AddMonoidAlgebra.single g c) =
      AddMonoidAlgebra.single g (IwasawaLimit.cycTransition (k + 1) c) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

theorem towRho_surjective (nb k : ℕ) : Function.Surjective (towRho nb k) := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | single g c =>
    obtain ⟨c', rfl⟩ := cycTransition_surjective (k + 1) c
    exact ⟨_, towRho_single nb k g c'⟩

/-- `ρ` is a local homomorphism (a local instance). -/
theorem isLocalHom_towRho (nb k : ℕ) : IsLocalHom (towRho nb k) :=
  IsLocalHom.of_surjective _ (towRho_surjective nb k)

attribute [local instance] isLocalHom_towRho

theorem towRho_algebraMap' (nb k : ℕ) (a : IwasawaLimit.cycLevel (k + 1 + 1)) :
    towRho nb k (algebraMap _ (towR nb (k + 1)) a) =
      algebraMap _ (towR nb k) (IwasawaLimit.cycTransition (k + 1) a) := by
  rw [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Function.comp_apply, Algebra.algebraMap_self, Algebra.algebraMap_self, RingHom.id_apply,
    RingHom.id_apply, towRho_single]

theorem towRho_algebraMap (nb k : ℕ) (c : ZMod (2 ^ (k + 1 + 1))) :
    towRho nb k (algebraMap _ (towR nb (k + 1)) c) =
      algebraMap _ (towR nb k) (IwasawaLimit.cycCoeffReduction (k + 1) c) := by
  rw [IsScalarTower.algebraMap_apply (ZMod (2 ^ (k + 1 + 1))) (IwasawaLimit.cycLevel (k + 1 + 1)),
    towRho_algebraMap', cycTransition_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem towRho_smul (nb k : ℕ) (c : ZMod (2 ^ (k + 1 + 1))) (r : towR nb (k + 1)) :
    towRho nb k (c • r) = IwasawaLimit.cycCoeffReduction (k + 1) c • towRho nb k r := by
  rw [Algebra.smul_def, map_mul, towRho_algebraMap, ← Algebra.smul_def]

theorem towRho_of (nb k : ℕ) (g : Multiplicative (Fin nb → ZMod 2)) :
    towRho nb k (AddMonoidAlgebra.of _ _ g) = AddMonoidAlgebra.of _ _ g := by
  rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.of_apply, towRho_single, map_one]

theorem towRho_wt (k : ℕ) (σ : GS S) :
    towRho nb k (D.wt (k + 1) σ) = D.wt k σ := by
  have hκ : IwasawaLimit.cycGroupReduction (k + 1) (D.κ (k + 1) σ) = D.κ k σ :=
    DFunLike.congr_fun (D.κ_comp k) σ
  rw [PosTowerData.wt_apply, PosTowerData.wt_apply, map_mul, map_mul, map_intCast, towRho_of,
    towRho_algebraMap', cycTransition_of, map_inv, hκ]

/-- `μ : M_{k+1} → M_k`, `t ⊗ r ↦ τ t ⊗ ρ r`. -/
def towMu (k : ℕ) : towM D (k + 1) →+ towM D k :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun r => TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (D.τ k t) (towRho nb k r))
        (fun r s => by rw [map_add, TwTensor.tmul_add]))
      (fun t u => AddMonoidHom.ext fun r => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, TwTensor.add_tmul]))
    (fun c t r => by
      simp only [AddMonoidHom.mk'_apply]
      rw [D.τ_smul, towRho_smul]
      exact TwTensor.tmul_zsmul _ _ _ _ _)

theorem towMu_tmul (k : ℕ) (t : D.T (k + 1)) (r : towR nb (k + 1)) :
    towMu D k (TwTensor.tmul (ZMod (2 ^ (k + 1 + 1))) (D.wt (k + 1)) t r) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (D.τ k t) (towRho nb k r) :=
  TensorProduct.liftAddHom_tmul _ _ _ _

/-- `towMu` is `towRho`-semilinear. -/
theorem towMu_smul (k : ℕ) (r : towR nb (k + 1)) (x : towM D (k + 1)) :
    towMu D k (r • x) = towRho nb k r • towMu D k x := by
  induction x using TwTensor.induction with
  | tmul t s => rw [TwTensor.smul_tmul, towMu_tmul, towMu_tmul, map_mul, TwTensor.smul_tmul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- `towMu` is `G_S`-equivariant. -/
theorem towMu_gsmul (k : ℕ) (σ : GS S) (x : towM D (k + 1)) :
    towMu D k (σ • x) = σ • towMu D k x := by
  induction x using TwTensor.induction with
  | tmul t s =>
    rw [TwTensor.gsmul_tmul, towMu_tmul, towMu_tmul, map_mul, towRho_wt, D.τ_gsmul,
      TwTensor.gsmul_tmul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem towMu_surjective (k : ℕ) : Function.Surjective (towMu D k) := by
  intro y
  induction y using TwTensor.induction with
  | tmul t r =>
    obtain ⟨t', rfl⟩ := D.τ_surjective k t
    obtain ⟨r', rfl⟩ := towRho_surjective nb k r
    exact ⟨_, towMu_tmul D k t' r'⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩

namespace PosTowerData

theorem tau_linearIndependent (k : ℕ)
    (b : Module.Basis (Fin 2) (ZMod (2 ^ (k + 1 + 1))) (D.T (k + 1))) :
    LinearIndependent (ZMod (2 ^ (k + 1))) (fun i => D.τ k (b i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose g' hg' using fun j =>
    ZMod.ringHom_surjective (IwasawaLimit.cycCoeffReduction (k + 1)) (g j)
  have h0 : D.τ k (∑ j, g' j • b j) = 0 := by
    rw [map_sum]
    simp only [D.τ_smul, hg']
    exact hg
  obtain ⟨u, hu⟩ := D.τ_ker k _ h0
  have hc : g' i = 2 ^ (k + 1) * b.repr u i := by
    have h1 := congrArg (fun v => b.repr v i) hu
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [b.repr_sum_self] at h1
    exact h1
  rw [← hg' i, hc, map_mul, map_pow, map_ofNat, two_pow_succ_eq_zero, zero_mul]

theorem tau_span (k : ℕ) (b : Module.Basis (Fin 2) (ZMod (2 ^ (k + 1 + 1))) (D.T (k + 1))) :
    ⊤ ≤ Submodule.span (ZMod (2 ^ (k + 1))) (Set.range fun i => D.τ k (b i)) := by
  intro y _
  obtain ⟨x, rfl⟩ := D.τ_surjective k y
  rw [← b.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [D.τ_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The image under `τ` of a basis of `T_{k+1}` is a basis of `T_k`. -/
def tauBasis (k : ℕ) (b : Module.Basis (Fin 2) (ZMod (2 ^ (k + 1 + 1))) (D.T (k + 1))) :
    Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (D.T k) :=
  Module.Basis.mk (D.tau_linearIndependent k b) (D.tau_span k b)

theorem tauBasis_apply (k : ℕ) (b : Module.Basis (Fin 2) (ZMod (2 ^ (k + 1 + 1))) (D.T (k + 1)))
    (i : Fin 2) : D.tauBasis k b i = D.τ k (b i) :=
  Module.Basis.mk_apply _ _ _

end PosTowerData

/-- The basis of `M_k` compatible with `towBasis D (k + 1)` under `towMu`. -/
def towBasis' (k : ℕ) : Module.Basis (Fin 2) (towR nb k) (towM D k) :=
  TwTensor.basis _ (D.wt k) (D.tauBasis k (towBasisT D (k + 1)))

theorem towMu_basis (k : ℕ) (i : Fin 2) : towMu D k (towBasis D (k + 1) i) = towBasis' D k i := by
  rw [towBasis, towBasis', TwTensor.basis_apply, TwTensor.basis_apply, towMu_tmul, map_one,
    PosTowerData.tauBasis_apply]

/-- **Compatible bases** (PROVED): `towMu` maps an `R_{k+1}`-basis of `M_{k+1}` onto an `R_k`-basis
of `M_k`. -/
theorem towM_compatBasis (k : ℕ) :
    ∃ (B : Module.Basis (Fin 2) (towR nb (k + 1)) (towM D (k + 1)))
      (B' : Module.Basis (Fin 2) (towR nb k) (towM D k)), ∀ i, towMu D k (B i) = B' i :=
  ⟨_, _, towMu_basis D k⟩

theorem towMu_eq_sum (k : ℕ) (y : towM D (k + 1)) :
    towMu D k y = ∑ i, towRho nb k ((towBasis D (k + 1)).repr y i) • towBasis' D k i := by
  conv_lhs => rw [← (towBasis D (k + 1)).sum_repr y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [towMu_smul, towMu_basis]

/-- **The kernel of `towMu`** (PROVED): `ker μ = (ker ρ) M_{k+1}`; with `towMu_surjective` this is
`M_k ≅ R_k ⊗_{R_{k+1}} M_{k+1}`. -/
theorem towMu_ker (k : ℕ) (x : towM D (k + 1)) :
    towMu D k x = 0 ↔
      x ∈ (RingHom.ker (towRho nb k)) • (⊤ : Submodule (towR nb (k + 1)) (towM D (k + 1))) := by
  constructor
  · intro hx
    have hc : ∀ i, towRho nb k ((towBasis D (k + 1)).repr x i) = 0 := by
      intro i
      have h1 := congrArg (fun v => (towBasis' D k).repr v i) ((towMu_eq_sum D k x).symm.trans hx)
      simp only [map_zero, Finsupp.zero_apply] at h1
      rw [(towBasis' D k).repr_sum_self] at h1
      exact h1
    rw [← (towBasis D (k + 1)).sum_repr x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hc i) Submodule.mem_top
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr n _ => ?_) (fun a b ha hb => ?_)
    · rw [towMu_smul, RingHom.mem_ker.mp hr, zero_smul]
    · rw [map_add, ha, hb, add_zero]

/-- **Base change** (PROVED): for any algebra structure on `R_k` over `R_{k+1}` given by `towRho`,
`R_k ⊗_{R_{k+1}} M_{k+1} ≅ M_k`, `r ⊗ m ↦ r • towMu m` (`towM_baseChange_tmul`). -/
def towM_baseChange (k : ℕ) [Algebra (towR nb (k + 1)) (towR nb k)] :
    TensorProduct (towR nb (k + 1)) (towR nb k) (towM D (k + 1)) ≃ₗ[towR nb k] towM D k :=
  bcEquiv (towBasis D (k + 1)) (towBasis' D k)

theorem towM_baseChange_tmul (k : ℕ) [Algebra (towR nb (k + 1)) (towR nb k)]
    (h : algebraMap (towR nb (k + 1)) (towR nb k) = towRho nb k) (r : towR nb k)
    (m : towM D (k + 1)) : towM_baseChange D k (r ⊗ₜ m) = r • towMu D k m :=
  bcEquiv_tmul _ _ (towMu D k) (fun c m => by rw [h]; exact towMu_smul D k c m) (towMu_basis D k)
    r m

/-! ### The real place -/

/-- **The real place** (PROVED): if `ψ(c) = 1` and `κ_k(c) = 1`, then `c` acts on `M_k` by
`t ⊗ r ↦ c t ⊗ χ₀(c) r`. -/
theorem towM_real_smul (k : ℕ) {c : GS S} (_hc : c ∈ HrealS S) (hψ : D.ψ c = 1)
    (hκ : D.κ k c = 1) (t : D.T k) (r : towR nb k) :
    c • TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (c • t) (((D.χ₀ c : ℤˣ) : ℤ) • r) := by
  rw [TwTensor.gsmul_tmul, PosTowerData.wt_apply, hψ, hκ, inv_one, map_one, map_one, map_one,
    mul_one, mul_one, zsmul_eq_mul]

/-! ### `Λ[G]` and the limit of the `R_k` -/

/-- `Λ[G] → R_k`: coefficientwise the level map `Λ → ℤ/2^{k+1}[Γ_{k+1}]`, which sends `X` to
`[γ] - 1` for the generator `γ` (`iwasawaLevelMap_X'`). -/
def towLam (nb k : ℕ) : Outer.LamGroupRing nb →+* towR nb k :=
  AddMonoidAlgebra.mapRingHom (Fin nb → ZMod 2) (K16Shapiro.iwasawaLevelMap (k + 1))

theorem iwasawaLevelMap_X' (k : ℕ) :
    K16Shapiro.iwasawaLevelMap (k + 1) PowerSeries.X =
      MonoidAlgebra.single (IwasawaLimit.cycGenerator (k + 1)) 1 - 1 := by
  rw [K16Shapiro.iwasawaLevelMap_X, K16Shapiro.iwasawaT.eq_1, MonoidAlgebra.of_apply]

theorem towLam_single (nb k : ℕ) (g : Fin nb → ZMod 2) (f : PowerSeries ℤ_[2]) :
    towLam nb k (AddMonoidAlgebra.single g f) =
      AddMonoidAlgebra.single g (K16Shapiro.iwasawaLevelMap (k + 1) f) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

/-- `towLam` sends `X` (in degree `0`) to `[γ] - 1`. -/
theorem towLam_X (nb k : ℕ) :
    towLam nb k (AddMonoidAlgebra.single 0 PowerSeries.X) =
      AddMonoidAlgebra.single 0 (MonoidAlgebra.single (IwasawaLimit.cycGenerator (k + 1)) 1 - 1) := by
  rw [towLam_single, iwasawaLevelMap_X']

/-- **Compatibility** (PROVED): `ρ ∘ towLam (k + 1) = towLam k`. -/
theorem towRho_comp_towLam (nb k : ℕ) :
    (towRho nb k).comp (towLam nb (k + 1)) = towLam nb k := by
  rw [towRho, towLam, towLam, ← AddMonoidAlgebra.mapRingHom_comp]
  congr 1
  exact RingHom.ext fun f => K16Shapiro.cycTransition_iwasawaLevelMap (k + 1) f

theorem towRho_towLam (nb k : ℕ) (f : Outer.LamGroupRing nb) :
    towRho nb k (towLam nb (k + 1) f) = towLam nb k f :=
  DFunLike.congr_fun (towRho_comp_towLam nb k) f

theorem towLam_surjective (nb k : ℕ) : Function.Surjective (towLam nb k) := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | single g c =>
    obtain ⟨f, rfl⟩ := K16Shapiro.iwasawaLevelMap_surjective (k + 1) c
    exact ⟨_, towLam_single nb k g f⟩

/-- `lim_k R_k`: the families compatible under `towRho`. -/
abbrev towRLim (nb : ℕ) : Subring (∀ k, towR nb k) := IwasawaLimit.seqRingLim (towRho nb)

/-- `Λ[G] → lim_k R_k`. -/
def towLamLim (nb : ℕ) : Outer.LamGroupRing nb →+* towRLim nb :=
  (RingHom.pi fun k => towLam nb k).codRestrict (towRLim nb) fun f k => towRho_towLam nb k f

theorem towLamLim_apply (nb : ℕ) (f : Outer.LamGroupRing nb) (k : ℕ) :
    (towLamLim nb f : ∀ k, towR nb k) k = towLam nb k f := rfl

/-- The coefficients at `g` of a family `x`, extended to level `0`. -/
def towCoeffFamily (nb : ℕ) (x : ∀ k, towR nb k) (g : Fin nb → ZMod 2) :
    ∀ n, IwasawaLimit.cycLevel n
  | 0 => IwasawaLimit.cycTransition 0 ((x 0).coeff g)
  | k + 1 => (x k).coeff g

/-- **`Λ[G] → lim_k R_k` is bijective** (PROVED, from `K16Shapiro.iwasawaEquiv`,
`Λ ≅ lim_n ℤ/2ⁿ[Γ_n]`, applied to each coefficient; `G` is finite). -/
theorem towLamLim_bijective (nb : ℕ) : Function.Bijective (towLamLim nb) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    have hk : ∀ (k : ℕ) (g : Fin nb → ZMod 2),
        K16Shapiro.iwasawaLevelMap (k + 1) (f.coeff g) = 0 := by
      intro k g
      have h1 : towLam nb k f = 0 := congrArg (fun y : towRLim nb => (y : ∀ k, towR nb k) k) hf
      have h2 := congrArg (fun r : towR nb k => r.coeff g) h1
      simp only [towLam, AddMonoidAlgebra.coeff_mapRingHom] at h2
      exact h2.trans rfl
    apply AddMonoidAlgebra.coeff_inj.mp
    ext g
    have h0 : K16Shapiro.iwasawaEquiv (f.coeff g) = 0 := by
      apply Subtype.ext
      funext n
      rcases n with _ | n
      · rw [K16Shapiro.iwasawaEquiv_apply_coe, ← K16Shapiro.cycTransition_iwasawaLevelMap 0,
          hk 0 g, map_zero]
        rfl
      · rw [K16Shapiro.iwasawaEquiv_apply_coe, hk n g]
        rfl
    rw [(map_eq_zero_iff _ K16Shapiro.iwasawaEquiv.injective).mp h0]
    rfl
  · rintro ⟨x, hx⟩
    have hc : ∀ k g, IwasawaLimit.cycTransition (k + 1) ((x (k + 1)).coeff g) = (x k).coeff g := by
      intro k g
      have h1 := congrArg (fun r : towR nb k => r.coeff g) (hx k)
      simpa only [towRho, AddMonoidAlgebra.coeff_mapRingHom] using h1
    let y : (Fin nb → ZMod 2) → IwasawaLimit.cycIwasawaRing := fun g =>
      ⟨towCoeffFamily nb x g, fun n => by
        rcases n with _ | n
        · rfl
        · exact hc n g⟩
    refine ⟨AddMonoidAlgebra.ofCoeff
      (Finsupp.equivFunOnFinite.symm fun g => K16Shapiro.iwasawaEquiv.symm (y g)), ?_⟩
    apply Subtype.ext
    funext k
    apply AddMonoidAlgebra.coeff_inj.mp
    ext g
    rw [towLamLim_apply, towLam, AddMonoidAlgebra.coeff_mapRingHom,
      AddMonoidAlgebra.coeff_ofCoeff, Finsupp.equivFunOnFinite_symm_apply_apply,
      ← K16Shapiro.iwasawaEquiv_apply_coe, RingEquiv.apply_symm_apply]
    rfl

/-- **`Λ[G] ≃+* lim_k R_k`** (PROVED). -/
def towLamLimEquiv (nb : ℕ) : Outer.LamGroupRing nb ≃+* towRLim nb :=
  RingEquiv.ofBijective (towLamLim nb) (towLamLim_bijective nb)

theorem towLamLimEquiv_apply (nb : ℕ) (f : Outer.LamGroupRing nb) (k : ℕ) :
    (towLamLimEquiv nb f : ∀ k, towR nb k) k = towLam nb k f := rfl

/-! ### The `x`-specialization -/

/-- The discrete topology on `ℤ/2ⁿ[Γ_n]` (a local instance). -/
@[instance_reducible] def cycLevelTop (n : ℕ) : TopologicalSpace (IwasawaLimit.cycLevel n) := ⊥

attribute [local instance] cycLevelTop

theorem discreteTopology_cycLevel (n : ℕ) : DiscreteTopology (IwasawaLimit.cycLevel n) := ⟨rfl⟩

attribute [local instance] discreteTopology_cycLevel

/-- The sign `g ↦ (-1)^{x·g}` of `G`. -/
def sgnChar (x : Fin nb → ZMod 2) : Multiplicative (Fin nb → ZMod 2) →* ℤˣ where
  toFun g := (-1) ^ (x ⬝ᵥ Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g h := by
    rw [toAdd_mul, dotProduct_add, ZMod.val_add, ← Int.units_pow_eq_pow_mod_two, pow_add]

/-- The character `[g] ↦ (-1)^{x·g}` of `R_k`, as a `ℤ/2^{k+1}`-algebra map. -/
def charTowAlg (x : Fin nb → ZMod 2) (k : ℕ) :
    towR nb k →ₐ[ZMod (2 ^ (k + 1))] IwasawaLimit.cycLevel (k + 1) :=
  ((AddMonoidAlgebra.lift (IwasawaLimit.cycLevel (k + 1)) (IwasawaLimit.cycLevel (k + 1))
    (Fin nb → ZMod 2)) ((Units.coeHom _).comp
      ((Units.map (Int.castRingHom (IwasawaLimit.cycLevel (k + 1))).toMonoidHom).comp
        (sgnChar x)))).restrictScalars (ZMod (2 ^ (k + 1)))

/-- `charTow x k : R_k → ℤ/2^{k+1}[Γ_{k+1}]`, `[g] ↦ (-1)^{x·g}`. -/
def charTow (x : Fin nb → ZMod 2) (k : ℕ) : towR nb k →+* IwasawaLimit.cycLevel (k + 1) :=
  (charTowAlg x k).toRingHom

theorem charTow_of (x : Fin nb → ZMod 2) (k : ℕ) (g : Multiplicative (Fin nb → ZMod 2)) :
    charTow x k (AddMonoidAlgebra.of _ _ g) =
      (((sgnChar x g : ℤˣ) : ℤ) : IwasawaLimit.cycLevel (k + 1)) :=
  AddMonoidAlgebra.lift_of _ g

theorem charTow_algebraMap (x : Fin nb → ZMod 2) (k : ℕ) (a : IwasawaLimit.cycLevel (k + 1)) :
    charTow x k (algebraMap _ (towR nb k) a) = a :=
  (AlgHom.commutes (AddMonoidAlgebra.lift (IwasawaLimit.cycLevel (k + 1))
    (IwasawaLimit.cycLevel (k + 1)) (Fin nb → ZMod 2) _) a).trans rfl

theorem charTow_surjective (x : Fin nb → ZMod 2) (k : ℕ) : Function.Surjective (charTow x k) :=
  fun a => ⟨algebraMap _ _ a, charTow_algebraMap x k a⟩

namespace PosTowerData

/-- The specialized weight `χ₀(σ)·(-1)^{x·ψ(σ)}·[κ_k(σ)]⁻¹`. -/
def wtx (x : Fin nb → ZMod 2) (k : ℕ) : GS S →* IwasawaLimit.cycLevel (k + 1) :=
  (charTow x k).toMonoidHom.comp (D.wt k)

theorem wtx_apply (x : Fin nb → ZMod 2) (k : ℕ) (σ : GS S) :
    D.wtx x k σ = ((D.χ₀ σ : ℤ) : IwasawaLimit.cycLevel (k + 1)) *
      (((sgnChar x (D.ψ σ) : ℤˣ) : ℤ) : IwasawaLimit.cycLevel (k + 1)) *
        MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1)) (D.κ k σ)⁻¹ := by
  show charTow x k (D.wt k σ) = _
  rw [wt_apply, map_mul, map_mul, map_intCast, charTow_of, charTow_algebraMap]

theorem wtx_continuous (x : Fin nb → ZMod 2) (k : ℕ) : Continuous (D.wtx x k) :=
  (continuous_of_discreteTopology (f := charTow x k)).comp (D.wt_continuous k)

end PosTowerData

/-- The `x`-specialized module `T_k ⊗ ℤ/2^{k+1}[Γ_{k+1}]`, with `G_S` acting through
`χ₀ (-1)^{x·ψ} κ_k⁻¹` (`towMx_gsmul_tmul`). -/
abbrev towMx (x : Fin nb → ZMod 2) (k : ℕ) : Type :=
  TwTensor (GS S) (ZMod (2 ^ (k + 1))) (D.T k) (IwasawaLimit.cycLevel (k + 1)) (D.wtx x k)

/-- The action of `G_S` on the specialized module is smooth (a local instance). -/
theorem continuousSMul_towMx (x : Fin nb → ZMod 2) (k : ℕ) : ContinuousSMul (GS S) (towMx D x k) :=
  TwTensor.continuousSMul _ (D.wtx x k) (D.wtx_continuous x k)

attribute [local instance] continuousSMul_towMx

theorem towMx_gsmul_tmul (x : Fin nb → ZMod 2) (k : ℕ) (σ : GS S) (t : D.T k)
    (a : IwasawaLimit.cycLevel (k + 1)) :
    σ • TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) t a =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (σ • t)
        (((D.χ₀ σ : ℤ) : IwasawaLimit.cycLevel (k + 1)) *
          (((sgnChar x (D.ψ σ) : ℤˣ) : ℤ) : IwasawaLimit.cycLevel (k + 1)) *
            MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1)) (D.κ k σ)⁻¹ *
              a) := by
  rw [TwTensor.gsmul_tmul, PosTowerData.wtx_apply]

/-- The specialization `M_k → T_k ⊗ ℤ/2^{k+1}[Γ_{k+1}]`, `t ⊗ r ↦ t ⊗ charTow x k r`. -/
def towSpec (x : Fin nb → ZMod 2) (k : ℕ) : towM D k →+ towMx D x k :=
  TwTensor.mapCoeff (D.wt k) (D.wtx x k) (charTowAlg x k)

theorem towSpec_tmul (x : Fin nb → ZMod 2) (k : ℕ) (t : D.T k) (r : towR nb k) :
    towSpec D x k (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) t (charTow x k r) :=
  TwTensor.mapCoeff_tmul _ _ _ _ _

theorem towSpec_smul (x : Fin nb → ZMod 2) (k : ℕ) (r : towR nb k) (m : towM D k) :
    towSpec D x k (r • m) = charTow x k r • towSpec D x k m :=
  TwTensor.mapCoeff_smul _ _ _ r m

theorem towSpec_gsmul (x : Fin nb → ZMod 2) (k : ℕ) (σ : GS S) (m : towM D k) :
    towSpec D x k (σ • m) = σ • towSpec D x k m :=
  TwTensor.mapCoeff_gsmul _ _ _ (fun _ => rfl) σ m

theorem towSpec_surjective (x : Fin nb → ZMod 2) (k : ℕ) : Function.Surjective (towSpec D x k) :=
  TwTensor.mapCoeff_surjective _ _ _ (charTow_surjective x k)

/-- **The `x`-specialization** (PROVED): for any algebra structure on `ℤ/2^{k+1}[Γ_{k+1}]` over
`R_k` given by `charTow x k`, the base change of `M_k` is the specialized module,
`a ⊗ m ↦ a • towSpec m` (`towSpecEquiv_tmul`), compatibly with `G_S` (`towSpecEquiv_gsmul`). -/
def towSpecEquiv (x : Fin nb → ZMod 2) (k : ℕ) [Algebra (towR nb k) (IwasawaLimit.cycLevel (k + 1))] :
    TensorProduct (towR nb k) (IwasawaLimit.cycLevel (k + 1)) (towM D k) ≃ₗ[IwasawaLimit.cycLevel (k + 1)]
      towMx D x k :=
  bcEquiv (towBasis D k) (TwTensor.basis _ (D.wtx x k) (towBasisT D k))

theorem towSpecEquiv_tmul (x : Fin nb → ZMod 2) (k : ℕ)
    [Algebra (towR nb k) (IwasawaLimit.cycLevel (k + 1))]
    (h : algebraMap (towR nb k) (IwasawaLimit.cycLevel (k + 1)) = charTow x k)
    (a : IwasawaLimit.cycLevel (k + 1)) (m : towM D k) :
    towSpecEquiv D x k (a ⊗ₜ m) = a • towSpec D x k m :=
  bcEquiv_tmul _ _ (towSpec D x k) (fun c m => by rw [h]; exact towSpec_smul D x k c m)
    (fun i => TwTensor.mapCoeff_basis _ _ _ _ i) a m

theorem towSpecEquiv_gsmul (x : Fin nb → ZMod 2) (k : ℕ)
    [Algebra (towR nb k) (IwasawaLimit.cycLevel (k + 1))]
    (h : algebraMap (towR nb k) (IwasawaLimit.cycLevel (k + 1)) = charTow x k) (σ : GS S)
    (a : IwasawaLimit.cycLevel (k + 1)) (m : towM D k) :
    towSpecEquiv D x k (a ⊗ₜ (σ • m)) = σ • towSpecEquiv D x k (a ⊗ₜ m) := by
  rw [towSpecEquiv_tmul D x k h, towSpecEquiv_tmul D x k h, towSpec_gsmul]
  exact (smul_comm σ a _).symm

end ZInQ.Manuscript.RC.Even.AppE
