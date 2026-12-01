import Mathlib
import ZInQKernel.Contrib.OneProof.Ms7E8.ConjAdapter

/-!
# Arithmetic Frobenius elements under semilinear transport

Let `κ : K ≃+* K` and let `t : E ≃+* E'` be a ring isomorphism of `K`-algebras which is
`κ`-semilinear: `t (a • 1) = κ a • 1`. Conjugation `ρ ↦ t⁻¹ ρ t` sends `K`-automorphisms of `E'`
to `K`-automorphisms of `E` (`conjBetween`), and it carries an arithmetic Frobenius element at a
prime `Q` of `𝓞 E'` to an arithmetic Frobenius element at the prime `t⁻¹ Q` of `𝓞 E`
(`isArithFrobAt_conjBetween`). The two inputs are the semilinear transport of the Galois action
on the rings of integers and the equality of residue cardinalities
`#(𝓞 K ⧸ κ⁻¹ P) = #(𝓞 K ⧸ P)`.

As an application, `semilinearFrobConj` proves the statement `SemilinearFrobConj`: for
`τ : L ≃+* L` restricting to `κ` on `K`, the conjugate `τ σ τ⁻¹` of a Frobenius element `σ` at
`Q` is a Frobenius element at `τ Q`.

The Galois group `Gal(E/K)` acts on `𝓞 E` for all fields; the instance
`smulCommClass_ringOfIntegers` records that this action commutes with the scalar action of
`𝓞 K` (Mathlib provides this only for Galois extensions of number fields), so that
`IsArithFrobAt (𝓞 K)` makes sense for every `K`-automorphism.
-/

noncomputable section

open NumberField

namespace ZInQ.Contrib.OneProof.Ms7E11

section Action

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- The action of `Gal(E/K)` on `𝓞 E` commutes with the scalar action of `𝓞 K`. -/
instance smulCommClass_ringOfIntegers : SMulCommClass (E ≃ₐ[K] E) (𝓞 K) (𝓞 E) where
  smul_comm σ a x := RingOfIntegers.ext <| by
    change σ (algebraMap K E (a : K) * (x : E)) = algebraMap K E (a : K) * σ (x : E)
    rw [map_mul, AlgEquiv.commutes]

end Action

section Conj

variable {K E E' : Type*} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
  (κ : K ≃+* K) (t : E ≃+* E') (ht : ∀ a : K, t (algebraMap K E a) = algebraMap K E' (κ a))

/-- The underlying map of `conjBetween`: `ρ ↦ t⁻¹ ρ t`. -/
def conjBetweenFun (ρ : E' ≃ₐ[K] E') : E ≃ₐ[K] E :=
  AlgEquiv.ofRingEquiv (f := t.trans (ρ.toRingEquiv.trans t.symm)) fun a => by
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, ht, AlgEquiv.commutes]
    exact t.symm_apply_eq.mpr (ht a).symm

include ht in
/-- The inverse `t⁻¹` is `κ⁻¹`-semilinear. -/
theorem symm_algebraMap_of_semilinear (a : K) :
    t.symm (algebraMap K E' a) = algebraMap K E (κ.symm a) :=
  t.symm_apply_eq.mpr (by rw [ht, RingEquiv.apply_symm_apply])

/-- `ρ ↦ t⁻¹ ρ t`. -/
def conjBetween : (E' ≃ₐ[K] E') ≃* (E ≃ₐ[K] E) where
  toFun ρ := conjBetweenFun κ t ht ρ
  invFun σ := conjBetweenFun κ.symm t.symm (symm_algebraMap_of_semilinear κ t ht) σ
  left_inv ρ := by
    apply AlgEquiv.ext
    intro x
    change t.symm.symm (t.symm (ρ (t (t.symm x)))) = ρ x
    rw [RingEquiv.symm_symm, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  right_inv σ := by
    apply AlgEquiv.ext
    intro x
    change t.symm (t.symm.symm (σ (t.symm (t x)))) = σ x
    rw [RingEquiv.symm_symm, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  map_mul' ρ₁ ρ₂ := by
    apply AlgEquiv.ext
    intro x
    change t.symm (ρ₁ (ρ₂ (t x))) = t.symm (ρ₁ (t (t.symm (ρ₂ (t x)))))
    rw [RingEquiv.apply_symm_apply]

theorem conjBetween_apply (ρ : E' ≃ₐ[K] E') (x : E) :
    conjBetween κ t ht ρ x = t.symm (ρ (t x)) := rfl

include ht in
/-- The isomorphism of rings of integers induced by `t` is `κ`-semilinear. -/
theorem mapRingEquiv_algebraMap (a : 𝓞 K) :
    RingOfIntegers.mapRingEquiv t (algebraMap (𝓞 K) (𝓞 E) a) =
      algebraMap (𝓞 K) (𝓞 E') (RingOfIntegers.mapRingEquiv κ a) :=
  RingOfIntegers.ext (ht (a : K))

include ht in
/-- The prime of `𝓞 K` below `t⁻¹ Q` is `κ⁻¹` of the prime below `Q`. -/
theorem under_comap_mapRingEquiv (Q : Ideal (𝓞 E')) :
    (Q.comap (RingOfIntegers.mapRingEquiv t : 𝓞 E →+* 𝓞 E')).under (𝓞 K) =
      (Q.under (𝓞 K)).comap (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K) := by
  ext a
  simp only [Ideal.under, Ideal.mem_comap, RingHom.coe_coe]
  rw [mapRingEquiv_algebraMap κ t ht]

omit [Field E] [Field E'] [Algebra K E] [Algebra K E'] in
/-- Pulling back an ideal of `𝓞 K` along `κ` does not change the residue cardinality. -/
theorem card_quot_comap_mapRingEquiv (P : Ideal (𝓞 K)) :
    Nat.card (𝓞 K ⧸ P.comap (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K)) =
      Nat.card (𝓞 K ⧸ P) :=
  Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv κ)
    (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv κ).surjective P).symm).toEquiv

/-- Semilinear transport of the Galois action on the rings of integers. -/
theorem mapRingEquiv_smul_conjBetween (ρ : E' ≃ₐ[K] E') (x : 𝓞 E) :
    RingOfIntegers.mapRingEquiv t (conjBetween κ t ht ρ • x) =
      ρ • RingOfIntegers.mapRingEquiv t x :=
  RingOfIntegers.ext <| by
    change t (t.symm (ρ (t (x : E)))) = ρ (t (x : E))
    exact t.apply_symm_apply _

/-- `t⁻¹ ρ t` is an arithmetic Frobenius element at `t⁻¹ Q` when `ρ` is one at `Q`. -/
theorem isArithFrobAt_conjBetween {ρ : E' ≃ₐ[K] E'} {Q : Ideal (𝓞 E')}
    (h : IsArithFrobAt (𝓞 K) ρ Q) :
    IsArithFrobAt (𝓞 K) (conjBetween κ t ht ρ)
      (Q.comap (RingOfIntegers.mapRingEquiv t : 𝓞 E →+* 𝓞 E')) := by
  intro x
  have hx := h (RingOfIntegers.mapRingEquiv t x)
  rw [under_comap_mapRingEquiv κ t ht, card_quot_comap_mapRingEquiv κ, Ideal.mem_comap,
    RingHom.coe_coe, map_sub, map_pow, MulSemiringAction.toAlgHom_apply,
    mapRingEquiv_smul_conjBetween]
  rw [MulSemiringAction.toAlgHom_apply] at hx
  exact hx

end Conj

/-- The Galois-side statement that conjugation by a `κ`-semilinear `τ` carries Frobenius
elements at `Q` to Frobenius elements at `τ Q`. -/
def SemilinearFrobConj : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (κ : K ≃+* K) (τ : L ≃+* L) (hτ : ∀ x : K, τ (algebraMap K L x) = algebraMap K L (κ x))
    (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) [Q.IsPrime],
    IsArithFrobAt (𝓞 K) σ Q →
      IsArithFrobAt (𝓞 K) (ZInQ.Contrib.OneProof.Ms7E8.Copy.galConj κ τ hτ σ)
        (Q.map (RingOfIntegers.mapRingEquiv τ : 𝓞 L →+* 𝓞 L))

/-- `SemilinearFrobConj` holds. -/
theorem semilinearFrobConj : SemilinearFrobConj := by
  intro K L _ _ _ _ _ κ τ hτ σ Q _ h
  have ht : ∀ a : K, τ.symm (algebraMap K L a) = algebraMap K L (κ.symm a) :=
    symm_algebraMap_of_semilinear κ τ hτ
  have hconj : ZInQ.Contrib.OneProof.Ms7E8.Copy.galConj κ τ hτ σ =
      conjBetween κ.symm τ.symm ht σ := AlgEquiv.ext fun _ => rfl
  have hQ : Q.map (RingOfIntegers.mapRingEquiv τ : 𝓞 L →+* 𝓞 L) =
      Q.comap (RingOfIntegers.mapRingEquiv τ.symm : 𝓞 L →+* 𝓞 L) := by
    rw [Ideal.map_comap_of_equiv]
    rfl
  rw [hconj, hQ]
  exact isArithFrobAt_conjBetween κ.symm τ.symm ht h

end ZInQ.Contrib.OneProof.Ms7E11
