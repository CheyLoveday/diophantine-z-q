import ZInQKernel.Contrib.OneProof.EtaleGaloisExactECriterion

/-! # Étale covers of `Spec R` for the exactness of `N ↦ F_N`

Generic geometric inputs for the criterion of `EtaleGaloisExactECriterion`, for `U = Spec R`:

* `finiteFiberCover_spec`: every point of an étale `V → Spec R` lies in the image of an affine open
  `Spec A ⊂ V`, whose geometric generic fiber is finite (`finite_fib_spec`: the fiber injects into
  the ring maps `A → Ω` over `R → K → Ω`, which factor through the finite étale `K`-algebra
  `K ⊗_R A`).
* `exists_cover_fix`: for `B` étale over `R` with `Spec B → Spec R` surjective, the base change
  `W ×_{Spec R} Spec B → W` is a surjective étale cover, and an element of `Gal(Ω/K)` stabilizing a
  point of its geometric generic fiber fixes the image of a ring map `B → Ω` pointwise.
* `fiberStab_le_fiberStab_map`: stabilizers grow along fiber maps.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

section Monotone

variable {U : Scheme.{u}} {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ U)
  (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

/-- Stabilizers grow along the fiber map of a morphism of étale `U`-schemes. -/
theorem fiberStab_le_fiberStab_map {W W' : U.Etale} (g : W' ⟶ W)
    (t : Fib K Ω ((etaleBaseChange η).obj W')) :
    (galAction K Ω).fiberStab t ≤
      (galAction K Ω).fiberStab ((point K Ω).fiber.map ((etaleBaseChange η).map g) t) :=
  fun σ hσ => ((galAction K Ω).map_smul _ σ t).symm.trans (congrArg _ hσ)

end Monotone

section Finite

variable {R : Type u} [CommRing R] {K : Type u} [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω]

/-- For `A` étale over `R` and `c : R → K`, there are only finitely many ring maps `A → Ω`
extending `R → K → Ω`. -/
theorem finite_ringHom_of_etale (A : Type u) [CommRing A] [Algebra R A] [Algebra.Etale R A]
    (c : R →+* K) :
    Finite {χ : A →+* Ω // χ.comp (algebraMap R A) = (algebraMap K Ω).comp c} := by
  let : Algebra R K := c.toAlgebra
  let : Algebra R Ω := ((algebraMap K Ω).comp c).toAlgebra
  have : IsScalarTower R K Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.Etale K (TensorProduct R K A) := Algebra.Etale.baseChange R A K
  have : Module.Finite K (TensorProduct R K A) := Algebra.FormallyUnramified.finite_of_free K _
  let F : {χ : A →+* Ω // χ.comp (algebraMap R A) = (algebraMap K Ω).comp c} →
      (TensorProduct R K A →ₐ[K] Ω) := fun χ =>
    Algebra.TensorProduct.lift (Algebra.ofId K Ω)
      { χ.1 with commutes' := fun r => RingHom.congr_fun χ.2 r } (fun _ _ => Commute.all _ _)
  refine Finite.of_injective F ?_
  intro χ χ' h
  apply Subtype.ext
  ext a
  have h1 := congrArg (fun φ : TensorProduct R K A →ₐ[K] Ω => φ ((1 : K) ⊗ₜ[R] a)) h
  simp only [F, Algebra.TensorProduct.lift_tmul, map_one, one_mul] at h1
  exact h1

variable (η : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

/-- **Finite fibers over affine pieces.** For `Spec A → Spec R` étale, the geometric generic fiber
`(Spec A)_K(Ω)` is finite. -/
theorem finite_fib_spec {A : CommRingCat.{u}} (ψ : CommRingCat.of R ⟶ A) [Etale (Spec.map ψ)] :
    Finite (Fib K Ω ((etaleBaseChange η).obj (Scheme.Etale.mk (Spec.map ψ)))) := by
  let := ψ.hom.toAlgebra
  have : Algebra.Etale R A := RingHom.etale_algebraMap.1 (HasRingHomProperty.Spec_iff.1 ‹_›)
  let c : R →+* K := (Spec.preimage η).hom
  have := finite_ringHom_of_etale Ω A c
  let tl : Fib K Ω ((etaleBaseChange η).obj (Scheme.Etale.mk (Spec.map ψ))) →
      (Spec (CommRingCat.of Ω) ⟶ pullback (Spec.map ψ) η) := fun t => t.left
  have hsnd : ∀ t, tl t ≫ pullback.snd (Spec.map ψ) η = geomPt K Ω := fun t => Over.w t
  have key : ∀ t, ψ ≫ Spec.preimage (tl t ≫ pullback.fst (Spec.map ψ) η) =
      Spec.preimage η ≫ CommRingCat.ofHom (algebraMap K Ω) := by
    intro t
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
      pullback.condition, ← Category.assoc, hsnd]
    rfl
  let F : Fib K Ω ((etaleBaseChange η).obj (Scheme.Etale.mk (Spec.map ψ))) →
      {χ : A →+* Ω // χ.comp (algebraMap R A) = (algebraMap K Ω).comp c} := fun t =>
    ⟨(Spec.preimage (tl t ≫ pullback.fst (Spec.map ψ) η)).hom,
      RingHom.ext fun r => congrArg (fun k => k.hom r) (key t)⟩
  refine Finite.of_injective F ?_
  intro t t' h
  have h1 : Spec.preimage (tl t ≫ pullback.fst (Spec.map ψ) η) =
      Spec.preimage (tl t' ≫ pullback.fst (Spec.map ψ) η) :=
    CommRingCat.hom_ext (congrArg Subtype.val h)
  have h2 := congrArg Spec.map h1
  rw [Spec.map_preimage, Spec.map_preimage] at h2
  apply Over.OverMorphism.ext
  exact pullback.hom_ext h2 ((hsnd t).trans (hsnd t').symm)

/-- **Hypothesis (cover)** for `U = Spec R`: affine opens of `V` give the required `W → V`. -/
theorem finiteFiberCover_spec : FiniteFiberCover η Ω := by
  intro V v
  obtain ⟨Uo, hU, hv, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := v) trivial
  have hVe : Etale V.hom := V.prop
  let ψ := Spec.preimage (hU.fromSpec ≫ V.hom)
  have hψ : Spec.map ψ = hU.fromSpec ≫ V.hom := Spec.map_preimage _
  have : Etale (Spec.map ψ) := by
    rw [hψ]
    infer_instance
  refine ⟨Scheme.Etale.mk (Spec.map ψ), MorphismProperty.Over.homMk hU.fromSpec hψ.symm trivial,
    ?_, finite_fib_spec Ω η ψ⟩
  change v ∈ Set.range hU.fromSpec
  rw [hU.range_fromSpec]
  exact hv

end Finite

section Shrink

variable {R : Type u} [CommRing R] {K : Type u} [Field K]
  (η : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B]

/-- **One étale cover.** For `B` étale over `R` with `Spec B → Spec R` surjective, the base change
`W ×_{Spec R} Spec B → W` is a surjective étale cover, and every Galois element stabilizing a
point of its geometric generic fiber fixes the image of some ring map `B → Ω` pointwise. -/
theorem exists_cover_fix (hB : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (W : (Spec (CommRingCat.of R)).Etale) :
    ∃ (W' : (Spec (CommRingCat.of R)).Etale) (g : W' ⟶ W), Function.Surjective g.left ∧
      ∀ t : Fib K Ω ((etaleBaseChange η).obj W'), ∀ σ ∈ (galAction K Ω).fiberStab t,
        ∃ χ : B →+* Ω, ∀ b, σ (χ b) = χ b := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hφ : Etale φ := HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  have hφs : Surjective φ := hB
  have hW : Etale W.hom := W.prop
  refine ⟨Scheme.Etale.mk (pullback.fst W.hom φ ≫ W.hom),
    MorphismProperty.Over.homMk (pullback.fst W.hom φ) rfl trivial, ?_, ?_⟩
  · exact (inferInstance : Surjective (pullback.fst W.hom φ)).surj
  · intro t σ hσ
    let u : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of B) :=
      t.left ≫ pullback.fst (pullback.fst W.hom φ ≫ W.hom) η ≫ pullback.snd W.hom φ
    refine ⟨(Spec.preimage u).hom, fun b => ?_⟩
    have h1 : (galOver σ).left ≫ t.left = t.left := congrArg Over.Hom.left hσ
    have h2 : Spec.map (Spec.preimage u ≫ CommRingCat.ofHom (σ : Ω →+* Ω)) =
        Spec.map (Spec.preimage u) := by
      rw [Spec.map_comp, Spec.map_preimage, ← galOver_left]
      simp only [u]
      rw [← Category.assoc, h1]
    exact congrArg (fun k => k.hom b) (Spec.map_injective h2)

end Shrink

end ZInQ.Contrib.EtaleGaloisComparison
