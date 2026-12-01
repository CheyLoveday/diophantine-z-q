import ZInQKernel.Contrib.OneProof.IwasawaLimitExact
import ZInQKernel.Contrib.OneProof.K16LocalConeRational

/-! # Inverse limits of `2`-torsion systems

For an inverse system `(A n, p n)` of modules (lane L3's `seqLim`), all of whose terms are
killed by `2`:

* `twoTorsion_seqLim_two_nsmul`: the inverse limit is killed by `2`;
* `subsingleton_tensor_of_two_nsmul_alg`: for a commutative ring `Λ`, a `Λ`-module `W` killed
  by `2` and a `Λ`-algebra `S` in which `2` is a unit, `S ⊗_Λ W = 0` (the `Λ = ℤ` case is
  `subsingleton_tensor_of_two_nsmul`);
* `seqLim_tensor_subsingleton`: hence `S ⊗_Λ lim A = 0`;
* `seqLim_tensor_subsingleton_int`: the `ℤ`-module form, through
  `subsingleton_tensor_of_two_nsmul`.
-/

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

noncomputable section

universe u v w

namespace ZInQ.Contrib.K16LocalCone

section Lim

variable {R : Type u} [Ring R] {A : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  (p : ∀ n, A (n + 1) →ₗ[R] A n)

/-- **The inverse limit of a system killed by `2` is killed by `2`.** -/
theorem twoTorsion_seqLim_two_nsmul (hA : ∀ n (x : A n), 2 • x = 0) (y : seqLim p) :
    2 • y = 0 := by
  apply Subtype.ext
  funext n
  change (2 • (y : ∀ n, A n)) n = 0
  rw [Pi.smul_apply, hA]

end Lim

/-- `S ⊗_Λ W = 0` when `2 • W = 0` and `2` is a unit in the `Λ`-algebra `S`. -/
theorem subsingleton_tensor_of_two_nsmul_alg {Λ : Type u} [CommRing Λ] {S : Type v} [CommRing S]
    [Algebra Λ S] {W : Type w} [AddCommGroup W] [Module Λ W] (hW : ∀ x : W, 2 • x = 0)
    (h2 : IsUnit (2 : S)) : Subsingleton (S ⊗[Λ] W) := by
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : S ⊗[Λ] W, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s x =>
      obtain ⟨c, hc⟩ := h2
      have hs : s = (↑c⁻¹ * s) + (↑c⁻¹ * s) := by
        rw [← two_mul, ← mul_assoc, ← hc, Units.mul_inv, one_mul]
      rw [hs, TensorProduct.add_tmul, ← TensorProduct.tmul_add, ← two_nsmul, hW,
        TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hz x, hz y]

section LimTensor

variable {Λ : Type u} [CommRing Λ] {A : ℕ → Type v} [∀ n, AddCommGroup (A n)]
  [∀ n, Module Λ (A n)] (p : ∀ n, A (n + 1) →ₗ[Λ] A n)

/-- **`S ⊗_Λ lim A = 0`** for a system killed by `2` and a `Λ`-algebra `S` in which `2` is a
unit. -/
theorem seqLim_tensor_subsingleton (hA : ∀ n (x : A n), 2 • x = 0) {S : Type w} [CommRing S]
    [Algebra Λ S] (h2 : IsUnit (2 : S)) : Subsingleton (S ⊗[Λ] seqLim p) :=
  subsingleton_tensor_of_two_nsmul_alg (twoTorsion_seqLim_two_nsmul p hA) h2

end LimTensor

/-- The `ℤ`-module form: `S ⊗_ℤ (lim A) = 0` for any commutative ring `S` with `2` a unit, the
limit regarded as an abelian group. -/
theorem seqLim_tensor_subsingleton_int {A : ℕ → Type v} [∀ n, AddCommGroup (A n)]
    [∀ n, Module ℤ (A n)] (p : ∀ n, A (n + 1) →ₗ[ℤ] A n) (hA : ∀ n (x : A n), 2 • x = 0)
    {S : Type w} [CommRing S] (h2 : IsUnit (2 : S)) :
    Subsingleton (TensorProduct ℤ S (seqLim p)) :=
  subsingleton_tensor_of_two_nsmul (twoTorsion_seqLim_two_nsmul p hA) h2

end ZInQ.Contrib.K16LocalCone
