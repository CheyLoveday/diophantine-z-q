import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseChange
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Selmer
import ZInQKernel.Contrib.OneProof.RC.Limits.FieldModel
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.SupportChange

/-!
# The two local facts of the fibre, modulo a principal kernel

Manuscript `diophantine_zq.tex`, tex 3917–3918: "The equality in global cohomology lifts to the
Selmer cone because the local degree-zero maps are onto and the degree-one maps inject", for the
fibre `t = 0` (tex 3912–3916) of a stage complex.

For a chain map `ι : U → L` of complexes of `A`-modules and a ring map `f : A → B` which is onto
with kernel `(τ)`, the base change `B ⊗_A −` is reduction modulo `τ`. The two local facts for the
base change of `ι` are therefore statements modulo `τ` about `ι` itself:

* `FibreLocal τ ι` (definition): (`onto`) a degree-zero cochain of `L` whose coboundary is
  divisible by `τ` is, modulo `τ`, the image of a degree-zero cochain of `U` whose coboundary is
  divisible by `τ`; (`inj`) a degree-one cochain `u` of `U` whose image is a coboundary modulo `τ`
  is a coboundary modulo `τ`.
* **`FibreLocal.bc_honto`, `FibreLocal.bc_hinj`** (PROVED): from `FibreLocal τ ι`, the two local
  facts for `bcHom B ι`, in exactly the form of the fields of the retained stage.
* **`FibreLocal.pi`** (PROVED): the facts hold for a product of chain maps when they hold for
  every factor (the kernel is principal, so reduction modulo `τ` commutes with products).
* **`FibreLocal.of_surj_pure`** (PROVED): they hold when `ι⁰` is onto and `ι¹` is `τ`-pure
  (`ι¹ u ∈ τ L¹ ⇒ u ∈ τ U¹`); **`FibreLocal.of_splitInclusion`**: for a split inclusion
  (`SplitInclusion`) onto in degree zero; **`FibreLocal.id`**: for the identity.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages

/-! ### Base change along a surjection with principal kernel -/

section Quot

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

/-- **Every element of `B ⊗_A M` is `1 ⊗ m`** when `f : A → B` is onto. PROVED. -/
theorem exists_eq_one_tmul (hf : Function.Surjective f) {M : Type} [AddCommGroup M]
    [Module A M] :
    letI := f.toAlgebra
    ∀ x : B ⊗[A] M, ∃ m : M, x = (1 : B) ⊗ₜ[A] m := by
  let _ := f.toAlgebra
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b m =>
    obtain ⟨a, rfl⟩ := hf b
    refine ⟨a • m, ?_⟩
    rw [← smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', (tmul_add _ _ _).symm⟩

/-- **`1 ⊗ m = 0` in `B ⊗_A M` iff `m ∈ τ M`**, when `f : A → B` is onto with kernel `(τ)`
(`B ⊗_A M ≅ M / τ M`). PROVED. -/
theorem one_tmul_eq_zero_iff (hf : Function.Surjective f) (τ : A)
    (hker : RingHom.ker f = Ideal.span {τ}) {M : Type} [AddCommGroup M] [Module A M] (m : M) :
    letI := f.toAlgebra
    (1 : B) ⊗ₜ[A] m = 0 ↔ ∃ m' : M, m = τ • m' := by
  let _ := f.toAlgebra
  constructor
  · intro h
    have hf' : Function.Surjective (Algebra.ofId A B) := hf
    let e₁ := Ideal.quotientKerAlgEquivOfSurjective hf'
    let E := (TensorProduct.congr e₁.symm.toLinearEquiv (LinearEquiv.refl A M)).trans
      (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker (Algebra.ofId A B)))
    have h1 : E ((1 : B) ⊗ₜ[A] m) = 0 := by rw [h, map_zero]
    have h2 : E ((1 : B) ⊗ₜ[A] m) = Submodule.Quotient.mk ((1 : A) • m) := by
      simp only [E, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      have : e₁.symm.toLinearEquiv (1 : B) = Ideal.Quotient.mk _ (1 : A) := by
        simp
      rw [this, TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
    rw [h2, one_smul, Submodule.Quotient.mk_eq_zero] at h1
    have hk : RingHom.ker (Algebra.ofId A B) = Ideal.span {τ} := hker
    rw [hk, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h1
    obtain ⟨m', -, hm'⟩ := h1
    exact ⟨m', hm'.symm⟩
  · rintro ⟨m', rfl⟩
    have hτ : f τ = 0 := by
      rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
    rw [← smul_tmul, Algebra.smul_def, mul_one]
    change f τ ⊗ₜ[A] m' = 0
    rw [hτ, zero_tmul]

end Quot

/-! ### The two local facts modulo `τ` -/

variable {A : Type} [CommRing A]

/-- **The two local facts of the fibre, modulo `τ`** (tex 3917–3918), for a chain map
`ι : U → L`: (`onto`) a degree-zero cochain `c` of `L` with `dc ∈ τ L¹` is congruent modulo `τ` to
`ι w` for a degree-zero cochain `w` of `U` with `dw ∈ τ U¹`; (`inj`) a degree-one cochain `u` of
`U` with `ι u ≡ dc` modulo `τ` (some `c`) is congruent modulo `τ` to a coboundary `dw`.
Kind: definition. -/
structure FibreLocal (τ : A) {U L : GCx A} (ι : GHom U L) : Prop where
  onto : ∀ c : L.X 0, (∃ ℓ : L.X 1, L.d 0 1 rfl c = τ • ℓ) →
    ∃ w : U.X 0, (∃ u : U.X 1, U.d 0 1 rfl w = τ • u) ∧
      ∃ ℓ : L.X 0, ι.f 0 0 rfl w - c = τ • ℓ
  inj : ∀ u : U.X 1, (∃ c : L.X 0, ∃ ℓ : L.X 1, ι.f 1 1 rfl u - L.d 0 1 rfl c = τ • ℓ) →
    ∃ w : U.X 0, ∃ u' : U.X 1, u - U.d 0 1 rfl w = τ • u'

section BC

variable {B : Type} [CommRing B] (f : A →+* B) (hf : Function.Surjective f) (τ : A)
  (hker : RingHom.ker f = Ideal.span {τ}) {U L : GCx A} {ι : GHom U L}

include hf hker in
/-- **The local degree-zero maps of the fibre are onto** (tex 3917–3918): from `FibreLocal`, the
field `honto` of the retained stage for `bcHom B ι` (`B ⊗_A −` along `f`). PROVED. -/
theorem FibreLocal.bc_honto (h : FibreLocal τ ι) :
    letI := f.toAlgebra
    ∀ c : (bcCx B L).X 0, (bcCx B L).d 0 1 rfl c = 0 →
      ∃ w : (bcCx B U).X 0, (bcCx B U).d 0 1 rfl w = 0 ∧ (bcHom B ι).f 0 0 rfl w = c := by
  let _ := f.toAlgebra
  intro c hc
  obtain ⟨c, rfl⟩ := exists_eq_one_tmul f hf c
  have hc' : (1 : B) ⊗ₜ[A] (L.d 0 1 rfl c) = 0 := hc
  obtain ⟨ℓ, hℓ⟩ := (one_tmul_eq_zero_iff f hf τ hker _).1 hc'
  obtain ⟨w, ⟨u, hu⟩, ⟨ℓ', hℓ'⟩⟩ := h.onto c ⟨ℓ, hℓ⟩
  refine ⟨(1 : B) ⊗ₜ[A] w, ?_, ?_⟩
  · change (1 : B) ⊗ₜ[A] (U.d 0 1 rfl w) = 0
    exact (one_tmul_eq_zero_iff f hf τ hker _).2 ⟨u, hu⟩
  · change (1 : B) ⊗ₜ[A] (ι.f 0 0 rfl w) = (1 : B) ⊗ₜ[A] c
    rw [← sub_eq_zero, ← tmul_sub]
    exact (one_tmul_eq_zero_iff f hf τ hker _).2 ⟨ℓ', hℓ'⟩

include hf hker in
/-- **The local degree-one maps of the fibre inject** (tex 3917–3918): from `FibreLocal`, the
field `hinj` of the retained stage for `bcHom B ι`. PROVED. -/
theorem FibreLocal.bc_hinj (h : FibreLocal τ ι) :
    letI := f.toAlgebra
    ∀ u : (bcCx B U).X 1, (bcCx B U).d 1 2 rfl u = 0 →
      (∃ c : (bcCx B L).X 0, (bcHom B ι).f 1 1 rfl u = (bcCx B L).d 0 1 rfl c) →
      ∃ w : (bcCx B U).X 0, (bcCx B U).d 0 1 rfl w = u := by
  let _ := f.toAlgebra
  intro u _ ⟨c, hc⟩
  obtain ⟨u, rfl⟩ := exists_eq_one_tmul f hf u
  obtain ⟨c, rfl⟩ := exists_eq_one_tmul f hf c
  have hc' : (1 : B) ⊗ₜ[A] (ι.f 1 1 rfl u - L.d 0 1 rfl c) = 0 := by
    rw [tmul_sub, sub_eq_zero]
    exact hc
  obtain ⟨ℓ, hℓ⟩ := (one_tmul_eq_zero_iff f hf τ hker _).1 hc'
  obtain ⟨w, u', hu'⟩ := h.inj u ⟨c, ℓ, hℓ⟩
  refine ⟨(1 : B) ⊗ₜ[A] w, ?_⟩
  change (1 : B) ⊗ₜ[A] (U.d 0 1 rfl w) = (1 : B) ⊗ₜ[A] u
  rw [← sub_eq_zero, ← tmul_sub, ← neg_sub, tmul_neg, neg_eq_zero]
  exact (one_tmul_eq_zero_iff f hf τ hker _).2 ⟨u', hu'⟩

end BC

/-! ### Products, surjective-and-pure maps, split inclusions -/

open ZInQ.Manuscript.RC.SelmerComplex in
/-- **The facts for a product of chain maps** (the local complexes and conditions of a Selmer
datum are products over the places): they hold for `piMap ι` when they hold for every factor.
PROVED. -/
theorem FibreLocal.pi {τ : A} {V : Type} {U L : V → GCx A} {ι : ∀ v, GHom (U v) (L v)}
    (h : ∀ v, FibreLocal τ (ι v)) : FibreLocal τ (piMap ι) where
  onto c := by
    rintro ⟨ℓ, hℓ⟩
    have hv : ∀ v, ∃ w : (U v).X 0, ∃ u : (U v).X 1, ∃ ℓ : (L v).X 0,
        (U v).d 0 1 rfl w = τ • u ∧ (ι v).f 0 0 rfl w - c v = τ • ℓ := fun v => by
      obtain ⟨w, ⟨u, hu⟩, ⟨ℓ', hℓ'⟩⟩ := (h v).onto (c v) ⟨ℓ v, congrFun hℓ v⟩
      exact ⟨w, u, ℓ', hu, hℓ'⟩
    choose w u ℓ' hu hℓ' using hv
    exact ⟨w, ⟨u, funext hu⟩, ⟨ℓ', funext hℓ'⟩⟩
  inj u := by
    rintro ⟨c, ℓ, hℓ⟩
    have hv : ∀ v, ∃ w : (U v).X 0, ∃ u' : (U v).X 1, u v - (U v).d 0 1 rfl w = τ • u' :=
      fun v => (h v).inj (u v) ⟨c v, ℓ v, congrFun hℓ v⟩
    choose w u' hu' using hv
    exact ⟨w, u', funext hu'⟩

/-- **The facts for a chain map onto in degree zero and `τ`-pure in degree one**: if `ι⁰` is onto
and `ι¹ u ∈ τ L¹ ⇒ u ∈ τ U¹`. PROVED. -/
theorem FibreLocal.of_surj_pure {τ : A} {U L : GCx A} (ι : GHom U L)
    (hs : Function.Surjective (ι.f 0 0 rfl))
    (hp : ∀ (u : U.X 1) (ℓ : L.X 1), ι.f 1 1 rfl u = τ • ℓ → ∃ u' : U.X 1, u = τ • u') :
    FibreLocal τ ι where
  onto c := by
    rintro ⟨ℓ, hℓ⟩
    obtain ⟨w, rfl⟩ := hs c
    refine ⟨w, hp _ ℓ ?_, ⟨0, by rw [sub_self, smul_zero]⟩⟩
    rw [ι.comm 0 1 0 1 rfl rfl rfl rfl w, hℓ]
  inj u := by
    rintro ⟨c, ℓ, hℓ⟩
    obtain ⟨w, rfl⟩ := hs c
    refine ⟨w, hp _ ℓ ?_⟩
    rw [map_sub, ι.comm 0 1 0 1 rfl rfl rfl rfl w, hℓ]

/-- **A chain map with a linear retraction in degree one is `τ`-pure there.** PROVED. -/
theorem pure_of_retraction {τ : A} {U L : GCx A} (ι : GHom U L) (r : L.X 1 →ₗ[A] U.X 1)
    (hr : ∀ u, r (ι.f 1 1 rfl u) = u) (u : U.X 1) (ℓ : L.X 1) (h : ι.f 1 1 rfl u = τ • ℓ) :
    ∃ u' : U.X 1, u = τ • u' :=
  ⟨r ℓ, by rw [← hr u, h, map_smul]⟩

open ZInQ.Manuscript.RC.Limits in
/-- **A split inclusion has a linear retraction in every degree** (the projection onto the image
along the chosen complement, followed by the inverse of the inclusion onto its image). PROVED. -/
theorem splitInclusion_exists_retraction {U L : GCx A} (E : SplitInclusion U L) (n : ℤ) :
    ∃ r : L.X n →ₗ[A] U.X n, ∀ u, r (E.i.f n n rfl u) = u := by
  let e := LinearEquiv.ofInjective (E.i.f n n rfl) (E.inj n)
  refine ⟨e.symm.toLinearMap ∘ₗ (LinearMap.range (E.i.f n n rfl)).projectionOnto _ (E.compl n), fun u => ?_⟩
  have h1 : (LinearMap.range (E.i.f n n rfl)).projectionOnto _ (E.compl n) (E.i.f n n rfl u) = e u :=
    Submodule.projectionOnto_apply_left (E.compl n) (e u)
  rw [LinearMap.comp_apply, h1]
  exact e.symm_apply_apply u

open ZInQ.Manuscript.RC.Limits in
/-- **The facts for a split inclusion onto in degree zero** (the unramified conditions at the
places of the chain, tex 3470–3487). PROVED. -/
theorem FibreLocal.of_splitInclusion {τ : A} {U L : GCx A} (E : SplitInclusion U L)
    (hs : Function.Surjective (E.i.f 0 0 rfl)) : FibreLocal τ E.i := by
  obtain ⟨r, hr⟩ := splitInclusion_exists_retraction E 1
  exact FibreLocal.of_surj_pure E.i hs (pure_of_retraction E.i r hr)

open ZInQ.Contrib.CloudB3RC53.SelmerDuality in
/-- **The facts for the identity** (the full local conditions). PROVED. -/
theorem FibreLocal.id (τ : A) (L : GCx A) : FibreLocal τ (idGHom L) :=
  FibreLocal.of_surj_pure (idGHom L) (fun c => ⟨c, rfl⟩) (fun _ ℓ h => ⟨ℓ, h⟩)

end ZInQ.Contrib.OneProof.Ms2Heegner
