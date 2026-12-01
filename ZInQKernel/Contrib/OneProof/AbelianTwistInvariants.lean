module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.GroupTheory.Commutator.Basic

/-! # Invariants of a tensor product with a representation factoring through an abelian quotient

Let `k` be a field, `G` a group and `ρV`, `ρW` representations of `G` on `k`-vector spaces
`V`, `W`. Suppose that `G` acts on `W` through an abelian quotient, i.e. the commutator
subgroup `[G, G]` acts trivially on `W`. Then for `c ∈ [G, G]` the diagonal action on
`V ⊗ W` is `ρV c ⊗ id`, and writing a tensor uniquely as `t = ∑ᵢ vᵢ ⊗ wᵢ` along a basis
`(wᵢ)` of `W` shows

  `(V ⊗ W)^G ⊆ (V ⊗ W)^{[G,G]} = V^{[G,G]} ⊗ W`.

In particular, if `V^{[G,G]} = 0` then `(V ⊗ W)^G = 0`. No finiteness hypothesis on `W`
is needed: the coordinates are taken in `ι →₀ V` for an arbitrary basis.

Main statements:

* `abelian_commutator_trivial`: if the operators `ρW g` pairwise commute, then `ρW c = 1`
  for every `c` in the commutator subgroup;
* `map_invariants_eq_zero`: an abstract version for arbitrary families of linear
  endomorphisms `σV`, `σW` indexed by a set `S`, over any commutative semiring with `W`
  free: if `σW c = id` on `S` and `V` has no nonzero vector fixed by all `σV c`, `c ∈ S`,
  then no nonzero tensor is fixed by all `σV c ⊗ σW c`, `c ∈ S`;
* `tprod_commutatorInvariants_eq_zero` and `tprod_invariants_eq_zero`: the statements for
  `Representation.tprod`, with commutator-invariance resp. `G`-invariance of the tensor.
-/

@[expose] public noncomputable section

universe u v w₁ w₂ w₃

open TensorProduct Module

namespace ZInQ.Contrib.MjTorsionFree

section Abstract

variable {k : Type u} [CommSemiring k]
  {V : Type w₁} {W : Type w₂} [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Coordinates along a basis of the right factor are natural in the left factor: the
`i`-th coordinate of `(f ⊗ id) t` is `f` applied to the `i`-th coordinate of `t`. -/
theorem equivFinsuppOfBasisRight_map_id_apply {ι : Type w₃} [DecidableEq ι]
    (b : Basis ι k W) (f : V →ₗ[k] V) (t : V ⊗[k] W) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map f LinearMap.id t) i =
      f (TensorProduct.equivFinsuppOfBasisRight b t i) := by
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- Abstract form of `(V ⊗ W)^S ⊆ V^S ⊗ W` for `S` acting trivially on `W`, in the
vanishing case. Let `σV c`, `σW c` (`c ∈ S`) be linear endomorphisms of `V`, `W`, with `W`
free. If every `σW c` is the identity and `0` is the only vector of `V` fixed by all
`σV c`, then `0` is the only tensor of `V ⊗ W` fixed by all `σV c ⊗ σW c`. -/
theorem map_invariants_eq_zero [Module.Free k W] {G : Type v} (S : Set G)
    (σV : G → V →ₗ[k] V) (σW : G → W →ₗ[k] W)
    (hW : ∀ c ∈ S, σW c = LinearMap.id)
    (hV : ∀ v : V, (∀ c ∈ S, σV c v = v) → v = 0)
    (t : V ⊗[k] W) (ht : ∀ c ∈ S, TensorProduct.map (σV c) (σW c) t = t) : t = 0 := by
  classical
  have hcoord : ∀ i : Module.Free.ChooseBasisIndex k W,
      TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis k W) t i = 0 := by
    intro i
    apply hV
    intro c hc
    have h1 := congrArg
      (fun x => TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis k W) x i)
      (ht c hc)
    simp only [hW c hc] at h1
    rw [equivFinsuppOfBasisRight_map_id_apply] at h1
    exact h1
  have he : TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis k W) t = 0 :=
    Finsupp.ext hcoord
  exact (LinearEquiv.map_eq_zero_iff _).mp he

end Abstract

section Representation

variable {k : Type u} {G : Type v} [Group G]
  {V : Type w₁} {W : Type w₂}

/-- If the operators `ρW g` pairwise commute (i.e. `G` acts on `W` through an abelian
quotient), then the commutator subgroup `[G, G]` acts trivially on `W`. -/
theorem abelian_commutator_trivial [CommSemiring k] [AddCommMonoid W] [Module k W]
    (ρW : Representation k G W) (hcomm : ∀ g h : G, ρW g * ρW h = ρW h * ρW g) :
    ∀ c ∈ commutator G, ρW c = 1 := by
  have hinv : ∀ g : G, ρW g * ρW g⁻¹ = 1 := fun g => by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hle : commutator G ≤ MonoidHom.ker ρW := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, hcomm g h,
      mul_assoc (ρW h), hinv g, mul_one, hinv h]
  intro c hc
  exact MonoidHom.mem_ker.mp (hle hc)

/-- Variant of `abelian_commutator_trivial` with the hypothesis `ρW (g * h) = ρW (h * g)`. -/
theorem abelian_commutator_trivial' [CommSemiring k] [AddCommMonoid W] [Module k W]
    (ρW : Representation k G W) (hcomm : ∀ g h : G, ρW (g * h) = ρW (h * g)) :
    ∀ c ∈ commutator G, ρW c = 1 :=
  abelian_commutator_trivial ρW fun g h => by rw [← map_mul, ← map_mul, hcomm g h]

variable [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- If `[G, G]` acts trivially on `W` and `V^{[G,G]} = 0`, then `(V ⊗ W)^{[G,G]} = 0`:
a tensor fixed by every commutator under the diagonal action vanishes. -/
theorem tprod_commutatorInvariants_eq_zero (ρV : Representation k G V)
    (ρW : Representation k G W)
    (hW : ∀ c ∈ commutator G, ρW c = 1)
    (hV : ∀ v : V, (∀ c ∈ commutator G, ρV c v = v) → v = 0)
    (t : V ⊗[k] W) (ht : ∀ c ∈ commutator G, (ρV.tprod ρW) c t = t) : t = 0 :=
  map_invariants_eq_zero (commutator G : Set G) (fun g => ρV g) (fun g => ρW g)
    (fun c hc => hW c hc) hV t (fun c hc => ht c hc)

/-- `(V ⊗ W)^G ⊆ V^{[G,G]} ⊗ W` when `G` acts on `W` through an abelian quotient; in the
vanishing case: if `[G, G]` acts trivially on `W` and `V^{[G,G]} = 0`, then
`(V ⊗ W)^G = 0`. -/
theorem tprod_invariants_eq_zero (ρV : Representation k G V) (ρW : Representation k G W)
    (hW : ∀ c ∈ commutator G, ρW c = 1)
    (hV : ∀ v : V, (∀ c ∈ commutator G, ρV c v = v) → v = 0)
    (t : V ⊗[k] W) (ht : ∀ g, (ρV.tprod ρW) g t = t) : t = 0 :=
  tprod_commutatorInvariants_eq_zero ρV ρW hW hV t fun c _ => ht c

/-- Combined form: if the operators `ρW g` pairwise commute and `V^{[G,G]} = 0`, then
`(V ⊗ W)^G = 0`. -/
theorem tprod_invariants_eq_zero_of_comm (ρV : Representation k G V)
    (ρW : Representation k G W) (hcomm : ∀ g h : G, ρW g * ρW h = ρW h * ρW g)
    (hV : ∀ v : V, (∀ c ∈ commutator G, ρV c v = v) → v = 0)
    (t : V ⊗[k] W) (ht : ∀ g, (ρV.tprod ρW) g t = t) : t = 0 :=
  tprod_invariants_eq_zero ρV ρW (abelian_commutator_trivial ρW hcomm) hV t ht

end Representation

end ZInQ.Contrib.MjTorsionFree
