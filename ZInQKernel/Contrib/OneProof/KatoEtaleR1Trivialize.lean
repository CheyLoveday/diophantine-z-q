import ZInQKernel.Contrib.OneProof.KatoEtaleK16Trace
import Mathlib.RingTheory.TotallySplit
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Splitting finite étale algebras of constant rank

* `etaleR1_exists_split_cover`: a finite étale `R`-algebra `S` of constant rank `n` is split by
  an étale surjective cover `V ⟶ Spec R`: there are `n` sections `σ i` of
  `V ×_{Spec R} Spec S ⟶ V` and `∐_{Fin n} V ⟶ V ×_{Spec R} Spec S` is an isomorphism.
  We take `V = Spec T` for the faithfully flat finite étale `T` with `T ⊗[R] S ≅ Fin n → T`
  provided by `Algebra.IsFiniteSplit.exists_tensorProduct_of_etale`.
* `etaleR1_rankAtStalk_const`: over a domain, a finite flat algebra has constant rank (the rank
  at every prime equals the rank at the generic point `(0)`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace ZInQ.Manuscript.RC.KatoSupport

/-- Any two subsingleton algebras over a ring are isomorphic. -/
noncomputable def etaleR1_algEquivOfSubsingleton {T A B : Type*} [CommRing T] [CommRing A]
    [CommRing B] [Algebra T A] [Algebra T B] [Subsingleton A] [Subsingleton B] :
    A ≃ₐ[T] B where
  toFun := fun _ => 0
  invFun := fun _ => 0
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _
  map_mul' := fun _ _ => Subsingleton.elim _ _
  map_add' := fun _ _ => Subsingleton.elim _ _
  commutes' := fun _ => Subsingleton.elim _ _

/-- A finite étale algebra of constant rank `n` becomes isomorphic to `Fin n → T` after a
faithfully flat étale base change `R → T`. -/
theorem etaleR1_exists_algEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.Finite R S] {n : ℕ} (hn : Module.rankAtStalk (R := R) S = n) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Module.FaithfullyFlat R T)
      (_ : Algebra.Etale R T), Nonempty (T ⊗[R] S ≃ₐ[T] (Fin n → T)) := by
  obtain ⟨T, iT, aT, iff, ifin, iet, isplit⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hn
  obtain ⟨m, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun T (T ⊗[R] S)
  refine ⟨T, iT, aT, iff, iet, ?_⟩
  rcases subsingleton_or_nontrivial T with hT | hT
  · have hsub : Subsingleton (T ⊗[R] S) := Module.subsingleton T _
    exact ⟨etaleR1_algEquivOfSubsingleton⟩
  · obtain ⟨M, hM⟩ := Ideal.exists_maximal T
    let p : PrimeSpectrum T := ⟨M, hM.isPrime⟩
    have h1 : Module.rankAtStalk (T ⊗[R] S) p = n := by
      rw [Module.rankAtStalk_baseChange, hn]
      rfl
    have h2 : Module.rankAtStalk (T ⊗[R] S) p = m := by
      rw [Module.rankAtStalk_eq_of_equiv e.toLinearEquiv, Module.rankAtStalk_eq_finrank_of_free]
      simp
    obtain rfl : m = n := h2.symm.trans h1
    exact ⟨e⟩

/-- A finite étale algebra of constant rank `n` is split by an étale surjective base change:
`V ×_{Spec R} Spec S ≅ ∐_{Fin n} V` over `V`. -/
theorem etaleR1_exists_split_cover {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.Finite R S] {n : ℕ} (hn : Module.rankAtStalk (R := R) S = n) :
    ∃ (V : Scheme.{u}) (ρ : V ⟶ Spec (CommRingCat.of R)) (_ : Etale ρ) (_ : Surjective ρ)
      (σ : Fin n → (V ⟶ pullback ρ (Spec.map (CommRingCat.ofHom (algebraMap R S))))),
      (∀ i, σ i ≫ pullback.fst _ _ = 𝟙 V) ∧ IsIso (Sigma.desc σ) := by
  obtain ⟨T, iT, aT, iff, iet, ⟨e⟩⟩ := etaleR1_exists_algEquiv hn
  let ψ : Fin n → (CommRingCat.of (T ⊗[R] S) ⟶ CommRingCat.of T) := fun i =>
    CommRingCat.ofHom ((Pi.evalRingHom (fun _ : Fin n => T) i).comp e.toAlgHom.toRingHom)
  refine ⟨Spec (CommRingCat.of T), Spec.map (CommRingCat.ofHom (algebraMap R T)), ?_, ?_,
    fun i => Spec.map (ψ i) ≫ (pullbackSpecIso R T S).inv, ?_, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr iet
  · rw [surjective_iff]
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat
  · intro i
    rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of T)
    ext t
    have h := e.commutes t
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at h
    simp [ψ, h]
  · let φ : CommRingCat.of (T ⊗[R] S) ⟶ CommRingCat.of (ULift.{u} (Fin n) → T) :=
      CommRingCat.ofHom (RingHom.pi fun j => (ψ j.down).hom)
    have hφ : IsIso φ := by
      rw [ConcreteCategory.isIso_iff_bijective]
      constructor
      · intro x y hxy
        apply e.injective
        funext i
        exact congrFun hxy ⟨i⟩
      · intro g
        refine ⟨e.symm (fun i => g ⟨i⟩), ?_⟩
        funext j
        change e (e.symm fun i => g ⟨i⟩) j.down = g j
        simp
    have key : Sigma.desc (fun i => Spec.map (ψ i) ≫ (pullbackSpecIso R T S).inv) =
        (Sigma.reindex Equiv.ulift (fun _ : Fin n => Spec (CommRingCat.of T))).inv ≫
          sigmaSpec (fun _ : ULift.{u} (Fin n) => CommRingCat.of T) ≫ Spec.map φ ≫
            (pullbackSpecIso R T S).inv := by
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc]
      have : Sigma.ι (fun _ : Fin n => Spec (CommRingCat.of T)) i ≫
          (Sigma.reindex Equiv.ulift (fun _ : Fin n => Spec (CommRingCat.of T))).inv =
          Sigma.ι (fun _ : ULift.{u} (Fin n) => Spec (CommRingCat.of T)) ⟨i⟩ :=
        Sigma.ι_reindex_inv Equiv.ulift (fun _ : Fin n => Spec (CommRingCat.of T)) ⟨i⟩
      rw [reassoc_of% this, ι_sigmaSpec_assoc, ← Spec.map_comp_assoc]
      rfl
    rw [key]
    infer_instance


/-- Over a domain, a finite flat algebra has constant rank. -/
theorem etaleR1_rankAtStalk_const {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [Module.Finite R S] [Module.Flat R S] :
    ∃ n : ℕ, Module.rankAtStalk (R := R) S = n := by
  refine ⟨Module.rankAtStalk (R := R) S ⟨⊥, inferInstance⟩, ?_⟩
  funext p
  exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat S (p := ⟨⊥, inferInstance⟩) (q := p)
    bot_le).symm

end ZInQ.Manuscript.RC.KatoSupport
