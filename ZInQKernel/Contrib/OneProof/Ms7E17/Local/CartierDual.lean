import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Cochains

/-!
# The Cartier dual `M^D = Hom(M, K_s^×)` of a finite discrete Galois module

Milne, *Arithmetic Duality Theorems*, 2nd ed. (pp. vii, 28 and 4): for a `G_K`-module `M`,
`M^D = Hom(M, K_s^×)`, with `G_K` acting by `(σφ)(m) = σ(φ(σ⁻¹m))`.

Here `K = F` is any field, `K_s = AlgebraicClosure F` and `G_F = Field.absoluteGaloisGroup F`.

* `CDual F M`: `Hom(M, K_s^×)` (written multiplicatively in `K_s^×`, additively as a group);
* its `G_F`-action, discrete topology, and the continuity of the action when `M` is finite and
  discrete (`CDual.continuousSMul`);
* finiteness for finite `M` in characteristic zero (`CDual.finite`), and **biduality**
  `M ≃ (M^D)^D`, `G_F`-equivariantly (`CDual.bidual`, `CDual.bidual_smul`), from Mathlib's
  duality of finite abelian groups with enough roots of unity;
* `contCohomologyAddEquivOfEquiv`: a `G`-equivariant isomorphism of discrete modules induces
  isomorphisms on continuous cohomology.

All declarations are definitions or proved statements.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex

variable (F : Type) [Field F]

/-- **Milne's `M^D = Hom(M, K_s^×)`** (ADT, pp. vii and 28), for `K_s = AlgebraicClosure F`: the
homomorphisms from `M` (written multiplicatively) to the units of `K_s`, as an additive group. -/
def CDual (M : Type) [AddCommGroup M] : Type :=
  Additive (Multiplicative M →* (AlgebraicClosure F)ˣ)

namespace CDual

variable {F} (M : Type) [AddCommGroup M]

instance : AddCommGroup (CDual F M) :=
  inferInstanceAs (AddCommGroup (Additive (Multiplicative M →* (AlgebraicClosure F)ˣ)))

/-- The underlying homomorphism `M → K_s^×` of an element of `M^D`. -/
def toHom : CDual F M ≃ (Multiplicative M →* (AlgebraicClosure F)ˣ) := Additive.toMul

/-- An element of `M^D` from a homomorphism `M → K_s^×`. -/
def ofHom : (Multiplicative M →* (AlgebraicClosure F)ˣ) ≃ CDual F M := Additive.ofMul

variable {M}

@[simp] theorem toHom_ofHom (φ : Multiplicative M →* (AlgebraicClosure F)ˣ) :
    toHom M (ofHom M φ) = φ := rfl

@[simp] theorem ofHom_toHom (φ : CDual F M) : ofHom M (toHom M φ) = φ := rfl

@[ext] theorem ext {φ ψ : CDual F M}
    (h : ∀ m : M, ((toHom M φ (Multiplicative.ofAdd m) : (AlgebraicClosure F)ˣ) :
      AlgebraicClosure F) = (toHom M ψ (Multiplicative.ofAdd m) : AlgebraicClosure F)) :
    φ = ψ := by
  have : toHom M φ = toHom M ψ := MonoidHom.ext fun m => Units.ext (h (Multiplicative.toAdd m))
  exact (toHom M).injective this

@[simp] theorem toHom_add (φ ψ : CDual F M) (m : Multiplicative M) :
    toHom M (φ + ψ) m = toHom M φ m * toHom M ψ m := rfl

@[simp] theorem toHom_zero (m : Multiplicative M) : toHom M (0 : CDual F M) m = 1 := rfl

section Action

/-- An element of `G_F`, read as an automorphism of `K_s` (the definition of `G_F`). -/
def gal (σ : Field.absoluteGaloisGroup F) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := σ

@[simp] theorem gal_one : gal (1 : Field.absoluteGaloisGroup F) = 1 := rfl

theorem gal_mul (σ τ : Field.absoluteGaloisGroup F) : gal (σ * τ) = gal σ * gal τ := rfl

theorem gal_inv (σ : Field.absoluteGaloisGroup F) : gal σ⁻¹ = (gal σ)⁻¹ := rfl

variable [DistribMulAction (Field.absoluteGaloisGroup F) M]

/-- The homomorphism `σφ : m ↦ σ(φ(σ⁻¹m))`. -/
def actHom (σ : Field.absoluteGaloisGroup F) (φ : Multiplicative M →* (AlgebraicClosure F)ˣ) :
    Multiplicative M →* (AlgebraicClosure F)ˣ :=
  (Units.map ((gal σ : AlgebraicClosure F ≃* AlgebraicClosure F) :
      AlgebraicClosure F →* AlgebraicClosure F)).comp
    (φ.comp (AddMonoidHom.toMultiplicative (DistribSMul.toAddMonoidHom M σ⁻¹)))

theorem actHom_apply (σ : Field.absoluteGaloisGroup F)
    (φ : Multiplicative M →* (AlgebraicClosure F)ˣ) (m : M) :
    ((actHom σ φ (Multiplicative.ofAdd m) : (AlgebraicClosure F)ˣ) : AlgebraicClosure F) =
      gal σ (φ (Multiplicative.ofAdd (σ⁻¹ • m)) : AlgebraicClosure F) := rfl

/-- **The Galois action on `M^D`**: `(σφ)(m) = σ(φ(σ⁻¹m))` (ADT, p. 4). -/
instance : SMul (Field.absoluteGaloisGroup F) (CDual F M) :=
  ⟨fun σ φ => ofHom M (actHom σ (toHom M φ))⟩

theorem smul_apply (σ : Field.absoluteGaloisGroup F) (φ : CDual F M) (m : M) :
    ((toHom M (σ • φ) (Multiplicative.ofAdd m) : (AlgebraicClosure F)ˣ) : AlgebraicClosure F) =
      gal σ (toHom M φ (Multiplicative.ofAdd (σ⁻¹ • m)) : AlgebraicClosure F) := rfl

instance : DistribMulAction (Field.absoluteGaloisGroup F) (CDual F M) where
  one_smul φ := by
    ext m
    rw [smul_apply, inv_one, one_smul]
    rfl
  mul_smul σ τ φ := by
    ext m
    rw [smul_apply, smul_apply, smul_apply, mul_inv_rev, mul_smul]
    rfl
  smul_zero σ := by
    ext m
    rw [smul_apply, toHom_zero, toHom_zero, Units.val_one, map_one]
  smul_add σ φ ψ := by
    ext m
    rw [smul_apply, toHom_add, toHom_add, Units.val_mul, Units.val_mul, map_mul, smul_apply,
      smul_apply]

end Action

/-- `M^D` carries the discrete topology. -/
instance : TopologicalSpace (CDual F M) := ⊥

instance : DiscreteTopology (CDual F M) := ⟨rfl⟩

/-- **The Galois action on `M^D` is continuous** when `M` is a finite discrete Galois module:
the stabilizer of `φ` contains the open subgroup fixing every `m ∈ M` and every value `φ(m)`. -/
theorem continuousSMul [DistribMulAction (Field.absoluteGaloisGroup F) M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup F) M] [Finite M] :
    ContinuousSMul (Field.absoluteGaloisGroup F) (CDual F M) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro φ
  let Gal := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
  let H : M → Subgroup (Field.absoluteGaloisGroup F) := fun m =>
    MulAction.stabilizer (Field.absoluteGaloisGroup F) m ⊓
      (MulAction.stabilizer Gal
        ((toHom M φ (Multiplicative.ofAdd m) : (AlgebraicClosure F)ˣ) : AlgebraicClosure F) :
          Subgroup Gal)
  have hopen : IsOpen ((⨅ m, H m : Subgroup (Field.absoluteGaloisGroup F)) :
      Set (Field.absoluteGaloisGroup F)) := by
    rw [Subgroup.coe_iInf]
    refine isOpen_iInter_of_finite fun m => ?_
    exact (stabilizer_isOpen _ m).inter (stabilizer_isOpen_of_isIntegral (K := F) _)
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) hopen
  rw [MulAction.mem_stabilizer_iff]
  ext m
  have hm := Subgroup.mem_iInf.mp hσ m
  have h1 : σ • m = m := (Subgroup.mem_inf.mp hm).1
  have h2 : gal σ ((toHom M φ (Multiplicative.ofAdd m) : (AlgebraicClosure F)ˣ) :
      AlgebraicClosure F) = (toHom M φ (Multiplicative.ofAdd m) : AlgebraicClosure F) :=
    (Subgroup.mem_inf.mp hm).2
  have h1' : σ⁻¹ • m = m := by rw [inv_smul_eq_iff, h1]
  rw [smul_apply, h1']
  exact h2

/-- In characteristic zero, `K_s` has enough roots of unity for a finite group. -/
theorem hasEnoughRootsOfUnity [CharZero F] (A : Type) [CommGroup A] [Finite A] :
    HasEnoughRootsOfUnity (AlgebraicClosure F) (Monoid.exponent A) := by
  have hne : Monoid.exponent A ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have : NeZero ((Monoid.exponent A : ℕ) : AlgebraicClosure F) := ⟨Nat.cast_ne_zero.mpr hne⟩
  exact IsSepClosed.hasEnoughRootsOfUnity _ _

/-- `M^D` is finite for finite `M` in characteristic zero. -/
theorem finite [CharZero F] [Finite M] : Finite (CDual F M) := by
  have := hasEnoughRootsOfUnity (F := F) (Multiplicative M)
  exact (inferInstance : Finite (Multiplicative M →* (AlgebraicClosure F)ˣ))

/-- `#M^D = #M` for finite `M` in characteristic zero. -/
theorem natCard [CharZero F] [Finite M] : Nat.card (CDual F M) = Nat.card M := by
  have := hasEnoughRootsOfUnity (F := F) (Multiplicative M)
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative M) (AlgebraicClosure F)

/-- The evaluation pairing, read in `(M^D)^D`: `m ↦ (φ ↦ φ(m))`. -/
def evalHom (m : M) : Multiplicative (CDual F M) →* (AlgebraicClosure F)ˣ where
  toFun φ := toHom M (Multiplicative.toAdd φ) (Multiplicative.ofAdd m)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation `M → (M^D)^D` as an additive map. -/
def evAdd : M →+ CDual F (CDual F M) where
  toFun m := ofHom (CDual F M) (evalHom m)
  map_zero' := by
    ext φ
    change ((toHom M φ 1 : (AlgebraicClosure F)ˣ) : AlgebraicClosure F) = 1
    rw [map_one, Units.val_one]
  map_add' m m' := by
    ext φ
    change ((toHom M φ (Multiplicative.ofAdd m * Multiplicative.ofAdd m') :
      (AlgebraicClosure F)ˣ) : AlgebraicClosure F) = _
    rw [map_mul]
    rfl

theorem evAdd_apply (m : M) (φ : CDual F M) :
    toHom (CDual F M) (evAdd (F := F) m) (Multiplicative.ofAdd φ) =
      toHom M φ (Multiplicative.ofAdd m) := rfl

theorem evAdd_bijective [CharZero F] [Finite M] :
    Function.Bijective (evAdd (F := F) (M := M)) := by
  have := hasEnoughRootsOfUnity (F := F) (Multiplicative M)
  have hfin : Finite (CDual F M) := finite
  have hinj : Function.Injective (evAdd (F := F) (M := M)) := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    by_contra hne
    have hne' : Multiplicative.ofAdd m ≠ 1 := fun h => hne (by
      simpa using congrArg Multiplicative.toAdd h)
    obtain ⟨φ, hφ⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative M)
        (AlgebraicClosure F) hne'
    apply hφ
    exact congrArg (fun ψ : CDual F (CDual F M) =>
      toHom (CDual F M) ψ (Multiplicative.ofAdd (ofHom M φ))) hm
  have hcard : Nat.card (CDual F (CDual F M)) = Nat.card M := by
    rw [natCard (F := F) (M := CDual F M), natCard]
  have : Finite (CDual F (CDual F M)) := finite
  exact hinj.bijective_of_nat_card_le hcard.le

/-- **Biduality** `M ≃ (M^D)^D` for finite `M` in characteristic zero, by evaluation. -/
def bidual [CharZero F] [Finite M] : M ≃+ CDual F (CDual F M) :=
  AddEquiv.ofBijective evAdd evAdd_bijective

theorem bidual_apply [CharZero F] [Finite M] (m : M) : bidual (F := F) m = evAdd m := rfl

/-- Biduality is `G_F`-equivariant. -/
theorem bidual_smul [CharZero F] [Finite M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
    (σ : Field.absoluteGaloisGroup F) (m : M) :
    bidual (F := F) (σ • m) = σ • bidual (F := F) m := by
  ext φ
  rw [smul_apply, bidual_apply, bidual_apply]
  change ((toHom M φ (Multiplicative.ofAdd (σ • m)) : (AlgebraicClosure F)ˣ) :
      AlgebraicClosure F) =
    gal σ ((toHom M (σ⁻¹ • φ) (Multiplicative.ofAdd m) : (AlgebraicClosure F)ˣ) :
      AlgebraicClosure F)
  rw [smul_apply, inv_inv]
  change _ = (gal σ * gal σ⁻¹) _
  rw [← gal_mul, mul_inv_cancel, gal_one]
  rfl

end CDual

/-! ### Equivariant isomorphisms induce isomorphisms on continuous cohomology -/

section Transport

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
  [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousSMul G M] [ContinuousSMul G N]

/-- The cochain isomorphism `C^•_cont(G, M) ≅ C^•_cont(G, N)` of a `G`-equivariant isomorphism
`e : M ≃ N` of discrete modules. -/
def contCochainsIsoOfEquiv (e : M ≃+ N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    contCochains ℤ G M ≅ contCochains ℤ G N where
  hom := contCochainsMap (ContinuousMonoidHom.id G) e.toIntLinearEquiv.toLinearMap
    continuous_of_discreteTopology (fun g m => he g m)
  inv := contCochainsMap (ContinuousMonoidHom.id G) e.symm.toIntLinearEquiv.toLinearMap
    continuous_of_discreteTopology (fun g n => by
      apply e.injective
      change e (e.symm (g • n)) = e (g • e.symm n)
      rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
  hom_inv_id := by
    ext n c
    apply Subtype.ext
    funext x
    exact e.symm_apply_apply _
  inv_hom_id := by
    ext n c
    apply Subtype.ext
    funext x
    exact e.apply_symm_apply _

/-- **`Hⁿ(G, M) ≅ Hⁿ(G, N)`** for a `G`-equivariant isomorphism of discrete modules. -/
def contCohomologyAddEquivOfEquiv (e : M ≃+ N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m)
    (n : ℕ) : contCohomology ℤ G M n ≃+ contCohomology ℤ G N n :=
  (HomologicalComplex.homologyMapIso (contCochainsIsoOfEquiv e he) n).toLinearEquiv.toAddEquiv

end Transport

end ZInQ.Contrib.OneProof.Ms7E17
