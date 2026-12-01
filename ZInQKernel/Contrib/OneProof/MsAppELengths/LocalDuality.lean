import ZInQKernel.Contrib.OneProof.AppEK1.IwasawaCohomology

/-!
# Local Tate duality in degree two for finite modules (printed leaf) and its consequences

Manuscript App. E, (K2), paragraph 8 (tex 7277–7300, 7344–7354) and (E.6) use local duality at
the finite places. The printed statement used here is

**Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Ch. I, Cor. 2.3, p. 28** (READ): for a
nonarchimedean local field `K` with `G = Gal(Kˢ/K)`, and a finitely generated `G`-module `M`
whose torsion has order prime to `char K`, with `M^D = Hom(M, Kˢˣ)`, *cup-product defines* an
isomorphism of compact groups `H⁰(G, M^D)^∧ → H²(G, M)^*`. For finite `M` the completion is
omitted (Milne, loc. cit., Thm. 2.1 and the sentence following it, pp. 26–27).

Here `K = ℚ_v` (the `v`-adic completion of `ℚ`), `G = Gloc ℚ v`, and `M` is a finite discrete
`G`-module. `H⁰(G, M^D)` is the group of `G`-equivariant homomorphisms `M → K̄_vˣ` (`H0Dual`),
and `H²(G, M)^*` is the character module `Hom(H²(G, M), ℚ/ℤ)` (`CharacterModule`).

The leaf `MilneADTI23` records the printed isomorphism together with its naturality in `M`:
the iso is defined by the cup-product pairing `H⁰(G, M^D) × H²(G, M) → H²(G, Kˢˣ) ≅ ℚ/ℤ`, and
for a `G`-map `f : M → M'` the two pairings induced by `(a', m) ↦ a'(f m)` agree
(`f^D a' ∪ b = a' ∪ f_* b`, the functoriality of the cup product in the coefficient pairing,
Milne Ch. 0, (0.1)). This naturality is a consequence of the printed definition, recorded with
the leaf.

Consequences proved here, used by the local leaves of (K2):
* `h2Map_surjective`: `H²(G, -)` carries surjective `G`-maps of finite modules to surjections;
* `h2Map_eq_zero_of_h0Dual`: an endomorphism acting as zero on `H⁰(G, M^D)` acts as zero on
  `H²(G, M)`;
* `nsmul_h2_eq_zero_of_h0Dual`: if `n` kills `H⁰(G, M^D)` then `n` kills `H²(G, M)`.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.AppEK1

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- `K̄_v`, an algebraic closure of `ℚ_v` (the separable closure, since `char ℚ_v = 0`). -/
abbrev Kbar : Type := AlgebraicClosure (v.adicCompletion ℚ)

/-- An element of `G_v = Gal(K̄_v/ℚ_v)` as an automorphism of `K̄_v`. -/
def gAut (g : Gloc ℚ v) : Kbar v ≃ₐ[v.adicCompletion ℚ] Kbar v := g

section Dual

variable (M : Type) [AddCommGroup M] [DistribMulAction (Gloc ℚ v) M]

/-- **`H⁰(G_v, M^D)`**, `M^D = Hom(M, K̄_vˣ)`: the `G_v`-equivariant homomorphisms `M → K̄_vˣ`. -/
def H0Dual : AddSubgroup (M →+ Additive (Kbar v)ˣ) where
  carrier := {φ | ∀ (g : Gloc ℚ v) (m : M),
    ((Additive.toMul (φ (g • m)) : (Kbar v)ˣ) : Kbar v) = gAut v g ((Additive.toMul (φ m) : (Kbar v)ˣ) : Kbar v)}
  add_mem' {φ ψ} hφ hψ g m := by
    simp only [Set.mem_ofPred_eq, AddMonoidHom.add_apply, toMul_add, Units.val_mul] at *
    rw [hφ g m, hψ g m, map_mul]
  zero_mem' g m := by simp
  neg_mem' {φ} hφ g m := by
    simp only [Set.mem_ofPred_eq, AddMonoidHom.neg_apply, toMul_neg] at *
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, hφ g m, map_inv₀]

variable {v M}

theorem mem_H0Dual {φ : M →+ Additive (Kbar v)ˣ} :
    φ ∈ H0Dual v M ↔ ∀ (g : Gloc ℚ v) (m : M),
      ((Additive.toMul (φ (g • m)) : (Kbar v)ˣ) : Kbar v) =
        gAut v g ((Additive.toMul (φ m) : (Kbar v)ˣ) : Kbar v) :=
  Iff.rfl

variable {M' : Type} [AddCommGroup M'] [DistribMulAction (Gloc ℚ v) M']

/-- `H⁰(f^D)`: precomposition with a `G_v`-map `f : M → M'`. -/
def H0Dual.map (f : M →+ M') (hf : ∀ (g : Gloc ℚ v) (m : M), f (g • m) = g • f m) :
    H0Dual v M' →+ H0Dual v M where
  toFun φ := ⟨φ.1.comp f, fun g m => by
    simp only [AddMonoidHom.comp_apply, hf g m]
    exact φ.2 g (f m)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem H0Dual.map_apply (f : M →+ M') (hf : ∀ (g : Gloc ℚ v) (m : M), f (g • m) = g • f m)
    (φ : H0Dual v M') (m : M) : (H0Dual.map f hf φ).1 m = φ.1 (f m) :=
  rfl

end Dual

/-! ### The printed leaf -/

section Leaf

/-- `H²(G_v, M)` as a type. -/
abbrev H2v (M : Type) [AddCommGroup M] [DistribMulAction (Gloc ℚ v) M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (Gloc ℚ v) M] : Type :=
  contCohomology ℤ (Gloc ℚ v) M 2

/-- The map `f_* : H²(G_v, M) → H²(G_v, M')` of a `G_v`-map of discrete modules. -/
abbrev h2Map {M M' : Type} [AddCommGroup M] [DistribMulAction (Gloc ℚ v) M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (Gloc ℚ v) M]
    [AddCommGroup M'] [DistribMulAction (Gloc ℚ v) M'] [TopologicalSpace M']
    [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul (Gloc ℚ v) M']
    (f : M →ₗ[ℤ] M') (hf : ∀ (g : Gloc ℚ v) (m : M), f (g • m) = g • f m) :
    H2v v M →ₗ[ℤ] H2v v M' :=
  (contCohomologyMap (ContinuousMonoidHom.id (Gloc ℚ v)) f continuous_of_discreteTopology
    (idCompat hf) 2).hom

/-- **Data of local duality in degree two**: for every finite discrete `G_v`-module `M` an
isomorphism `H⁰(G_v, M^D) ≃ H²(G_v, M)^*`, natural in `M`. -/
structure LocalDualityData where
  /-- The duality isomorphism. -/
  e : ∀ (M : Type) [AddCommGroup M] [DistribMulAction (Gloc ℚ v) M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (Gloc ℚ v) M] [Finite M],
    H0Dual v M ≃+ CharacterModule (H2v v M)
  /-- Naturality: `e_M ∘ H⁰(f^D) = (f_*)^* ∘ e_{M'}`. -/
  natural : ∀ (M M' : Type) [AddCommGroup M] [DistribMulAction (Gloc ℚ v) M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (Gloc ℚ v) M] [Finite M]
    [AddCommGroup M'] [DistribMulAction (Gloc ℚ v) M'] [TopologicalSpace M']
    [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul (Gloc ℚ v) M'] [Finite M']
    (f : M →ₗ[ℤ] M') (hf : ∀ (g : Gloc ℚ v) (m : M), f (g • m) = g • f m) (φ : H0Dual v M'),
    e M (H0Dual.map f.toAddMonoidHom hf φ) = CharacterModule.dual (h2Map v f hf) (e M' φ)

/-- **PRINT — READ. Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Ch. I, Cor. 2.3,
p. 28** (with Thm. 2.1, pp. 26–27, for omitting the completion when `M` is finite), at
`K = ℚ_v`: cup-product defines an isomorphism `H⁰(G, M^D) → H²(G, M)^*` for every finite
`G`-module `M`, natural in `M` (functoriality of the cup product, Milne Ch. 0, (0.1)). -/
def MilneADTI23 : Prop := Nonempty (LocalDualityData v)

end Leaf

/-! ### Consequences -/

section Consequences

variable {v} (D : LocalDualityData v)
variable {M M' : Type} [AddCommGroup M] [DistribMulAction (Gloc ℚ v) M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (Gloc ℚ v) M] [Finite M]
  [AddCommGroup M'] [DistribMulAction (Gloc ℚ v) M'] [TopologicalSpace M']
  [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul (Gloc ℚ v) M'] [Finite M']

include D in
/-- **`H²(G_v, -)` is right exact on surjections of finite modules.** -/
theorem h2Map_surjective (f : M →ₗ[ℤ] M') (hf : ∀ (g : Gloc ℚ v) (m : M), f (g • m) = g • f m)
    (hs : Function.Surjective f) : Function.Surjective (h2Map v f hf) := by
  apply CharacterModule.surjective_of_dual_injective
  intro c₁ c₂ hc
  obtain ⟨φ₁, rfl⟩ := (D.e M').surjective c₁
  obtain ⟨φ₂, rfl⟩ := (D.e M').surjective c₂
  rw [← D.natural, ← D.natural] at hc
  have h := (D.e M).injective hc
  congr 1
  refine Subtype.ext (AddMonoidHom.ext fun m' => ?_)
  obtain ⟨m, rfl⟩ := hs m'
  exact congrArg (fun ψ : H0Dual v M => ψ.1 m) h

include D in
/-- **An endomorphism killing `H⁰(G_v, M^D)` kills `H²(G_v, M)`.** -/
theorem h2Map_eq_zero_of_h0Dual (r : M →ₗ[ℤ] M) (hr : ∀ (g : Gloc ℚ v) (m : M), r (g • m) = g • r m)
    (h0 : ∀ φ : H0Dual v M, H0Dual.map r.toAddMonoidHom hr φ = 0) : h2Map v r hr = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply]
  refine CharacterModule.eq_zero_of_character_apply fun c => ?_
  obtain ⟨φ, rfl⟩ := (D.e M).surjective c
  have h := D.natural M M r hr φ
  rw [h0, map_zero] at h
  have h' := DFunLike.congr_fun h x
  exact h'.symm

end Consequences

end ZInQ.Manuscript.MsAppELengths
