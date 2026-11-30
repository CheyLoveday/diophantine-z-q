import ZInQKernel.Contrib.OneProof.EtaleGaloisCanonicalMap

/-! # A criterion for the exactness of `N ↦ F_N`

Setting of `KatoEtaleGaloisComparison`: `η : Spec K → U`, `Ω` a separable closure of `K`,
`π : Gal(Ω/K) → H` continuous, `F_N = sModuleSheaf η Ω π hπ N`; the sections of `F_N` over an
étale `V → U` are the `Gal(Ω/K)`-equivariant maps `V_K(Ω) → N`.

* `exists_equivariant_lift`: an equivariant map from a fiber lifts along `M → M'` if every value
  has a preimage whose stabilizer contains the stabilizer of the point (choice of orbit
  representatives).
* `surjective_of_epi`: an epimorphism of discrete `H`-modules is surjective (the quotient by the
  image is a discrete module).
* `sModuleSheaf_preservesFiniteColimits_of`: if every point of every étale `V → U` is hit by an
  étale `W → V` with finite geometric generic fiber (`FiniteFiberCover`), and every étale `W → U`
  has, for every open subgroup `O ≤ H`, a surjective étale cover whose fiber stabilizers lie in
  `π⁻¹ O` (`GaloisShrink`), then `N ↦ F_N` sends surjections to locally surjective maps, hence
  preserves epimorphisms, hence (being left exact) preserves finite colimits.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe w v u

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

section OrbitLift

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {Φ : J.Point.{w}}
  {G : Type w} [Group G] (A : PointAction Φ G)

/-- The orbit relation of the action on a fiber. -/
def orbitSetoid (X : C) : Setoid (Φ.fiber.obj X) where
  r t t' := ∃ σ, A.smul σ t = t'
  iseqv := ⟨fun t => ⟨1, A.smul_one t⟩, fun {t t'} ⟨σ, h⟩ => ⟨σ⁻¹, by
      rw [← h, ← A.smul_mul, inv_mul_cancel, A.smul_one]⟩,
    fun {t t' t''} ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨τ * σ, by rw [A.smul_mul, h, h']⟩⟩

/-- A choice of orbit representatives. -/
theorem exists_orbit_rep (X : C) : ∃ rep : Φ.fiber.obj X → Φ.fiber.obj X,
    (∀ t, ∃ σ, A.smul σ (rep t) = t) ∧ ∀ τ t, rep (A.smul τ t) = rep t := by
  refine ⟨fun t => (Quotient.mk (orbitSetoid A X) t).out, fun t =>
    Quotient.mk_out (s := orbitSetoid A X) t, fun τ t => ?_⟩
  apply congrArg Quotient.out
  apply Quotient.sound
  exact ⟨τ⁻¹, by rw [← A.smul_mul, inv_mul_cancel, A.smul_one]⟩

/-- **Orbitwise lifting.** An equivariant map `s : Φ.fiber.obj X → M'` lifts along
`g : M ⟶ M'` as soon as every value `s t` has a preimage whose stabilizer contains the
stabilizer of `t`. -/
theorem exists_equivariant_lift {M M' : Action AddCommGrpCat.{w} G} (g : M ⟶ M') {X : C}
    (s : A.equivariantMaps M' X)
    (h : ∀ t : Φ.fiber.obj X, ∃ n : M.V, g.hom.hom n = s.1 t ∧ A.fiberStab t ≤ stabSubgroup M n) :
    ∃ ℓ : A.equivariantMaps M X, ∀ t, g.hom.hom (ℓ.1 t) = s.1 t := by
  obtain ⟨rep, hrep, hrepinv⟩ := exists_orbit_rep A X
  choose σt hσt using hrep
  choose n hn hstab using h
  refine ⟨⟨fun t => (M.ρ (σt t)).asHom.hom (n (rep t)), fun τ t => ?_⟩, fun t => ?_⟩
  · change (M.ρ (σt (A.smul τ t))).asHom.hom (n (rep (A.smul τ t))) =
      (M.ρ τ).asHom.hom ((M.ρ (σt t)).asHom.hom (n (rep t)))
    have h1 := hσt (A.smul τ t)
    rw [hrepinv] at h1 ⊢
    rw [← rho_mul_apply]
    apply A.rho_eq_of_smul_eq (rep t) (fun σ hσ => hstab (rep t) hσ)
    rw [h1, A.smul_mul, hσt t]
  · change g.hom.hom ((M.ρ (σt t)).asHom.hom (n (rep t))) = s.1 t
    have hc := congrArg (fun k => k.hom (n (rep t))) (g.comm (σt t))
    change g.hom.hom ((M.ρ (σt t)).asHom.hom (n (rep t))) =
      (M'.ρ (σt t)).asHom.hom (g.hom.hom (n (rep t))) at hc
    rw [hc, hn, ← s.2 (σt t) (rep t), hσt t]

end OrbitLift

section Surj

variable {H : Type u} [Group H] [TopologicalSpace H]

/-- The quotient of a `H`-module by an `H`-stable subgroup. -/
def quotAction (N : Action AddCommGrpCat.{u} H) (R : AddSubgroup N.V)
    (hR : ∀ σ, R ≤ R.comap (N.ρ σ).asHom.hom) : Action AddCommGrpCat.{u} H where
  V := AddCommGrpCat.of (N.V ⧸ R)
  ρ := { toFun := fun σ => End.of (AddCommGrpCat.ofHom (QuotientAddGroup.map R R (N.ρ σ).asHom.hom (hR σ)))
         map_one' := by
           ext1
           ext y
           change ((QuotientAddGroup.mk ((N.ρ 1).asHom.hom y)) : N.V ⧸ R) = QuotientAddGroup.mk y
           rw [rho_one_apply]
         map_mul' := fun σ τ => by
           ext1
           ext y
           change ((QuotientAddGroup.mk ((N.ρ (σ * τ)).asHom.hom y)) : N.V ⧸ R) =
             QuotientAddGroup.mk ((N.ρ σ).asHom.hom ((N.ρ τ).asHom.hom y))
           rw [rho_mul_apply] }

variable [IsTopologicalGroup H]

theorem quotAction_isDiscrete (N : DiscreteModCat H) (R : AddSubgroup N.obj.V)
    (hR : ∀ σ, R ≤ R.comap (N.obj.ρ σ).asHom.hom) : IsDiscreteAction H (quotAction N.obj R hR) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change IsOpen ((stabSubgroup (quotAction N.obj R hR) (QuotientAddGroup.mk y) : Subgroup H) : Set H)
    refine Subgroup.isOpen_mono (H₁ := stabSubgroup N.obj y) (fun g hg => ?_) (N.property y)
    change ((QuotientAddGroup.mk ((N.obj.ρ g).asHom.hom y)) : N.obj.V ⧸ R) = QuotientAddGroup.mk y
    rw [show (N.obj.ρ g).asHom.hom y = y from hg]

/-- **An epimorphism of discrete modules is surjective** on the underlying groups. -/
theorem surjective_of_epi {N N'' : DiscreteModCat H} (f : N ⟶ N'') [Epi f] :
    Function.Surjective f.hom.hom := by
  let R : AddSubgroup N''.obj.V := f.hom.hom.hom.range
  have hR : ∀ σ, R ≤ R.comap (N''.obj.ρ σ).asHom.hom := by
    rintro σ _ ⟨x, rfl⟩
    refine ⟨(N.obj.ρ σ).asHom.hom x, ?_⟩
    exact congrArg (fun k => k.hom x) (f.hom.comm σ)
  let Q : DiscreteModCat H := ⟨quotAction N''.obj R hR, quotAction_isDiscrete N'' R hR⟩
  let p : N'' ⟶ Q := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (QuotientAddGroup.mk' R)
      comm := fun σ => by
        ext y
        rfl }
  let z : N'' ⟶ Q := ObjectProperty.homMk
    { hom := 0
      comm := fun σ => by simp }
  have hpz : f ≫ p = f ≫ z := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    ext x
    change ((QuotientAddGroup.mk (f.hom.hom x)) : N''.obj.V ⧸ R) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨x, rfl⟩
  have hp := (cancel_epi f).1 hpz
  intro y
  have hy := congrArg (fun k : N'' ⟶ Q => k.hom.hom y) hp
  change ((QuotientAddGroup.mk y) : N''.obj.V ⧸ R) = 0 at hy
  rw [QuotientAddGroup.eq_zero_iff] at hy
  exact hy

end Surj

section Criterion

variable {U : Scheme.{u}} {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ U)
  (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (Ω ≃ₐ[K] Ω) →* H) (hπ : Continuous π)

/-- Every point of every étale `V → U` is hit by some étale `W → V` whose geometric generic
fiber `W_K(Ω)` is finite. -/
def FiniteFiberCover : Prop :=
  ∀ (V : U.Etale) (v : V.left), ∃ (W : U.Etale) (g : W ⟶ V), v ∈ Set.range g.left ∧
    Finite (Fib K Ω ((etaleBaseChange η).obj W))

/-- For every étale `W → U` and open subgroup `O` of `H` there is a surjective étale `W' → W`
such that the stabilizer of every point of `W'_K(Ω)` lies in `π⁻¹ O`. -/
def GaloisShrink : Prop :=
  ∀ (W : U.Etale) (O : Subgroup H), IsOpen (O : Set H) → ∃ (W' : U.Etale) (g : W' ⟶ W),
    Function.Surjective g.left ∧ ∀ t : Fib K Ω ((etaleBaseChange η).obj W'),
      (galAction K Ω).fiberStab t ≤ O.comap π

variable {η Ω π}

omit [IsTopologicalGroup H] in
/-- **Local lifting.** Under the two hypotheses, `N ↦ F_N` sends a surjection of discrete modules
to a locally surjective map of sheaves. -/
theorem isLocallySurjective_sModuleSheaf_map (hcov : FiniteFiberCover η Ω)
    (hgal : GaloisShrink η Ω π) {N N'' : DiscreteModCat H} (f : N ⟶ N'')
    (hf : Function.Surjective f.hom.hom) :
    Sheaf.IsLocallySurjective ((sModuleSheaf η Ω π hπ).map f) := by
  constructor
  intro V s
  let s' : (galAction K Ω).equivariantMaps ((inflation π hπ).obj N'').obj
    ((etaleBaseChange η).obj V) := s
  let ι := {p : Σ W : U.Etale, W ⟶ V //
    Presheaf.imageSieve ((sModuleSheaf η Ω π hπ).map f).hom s p.2}
  refine GrothendieckTopology.superset_covering _
    (S := Sieve.ofArrows (fun i : ι => i.1.1) (fun i => i.1.2)) ?_ ?_
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact i.2
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun v => ?_
    obtain ⟨W, g, ⟨w, rfl⟩, hfin⟩ := hcov V v
    have hl : ∀ t : Fib K Ω ((etaleBaseChange η).obj W), ∃ n : N.obj.V,
        f.hom.hom n = s'.1 ((point K Ω).fiber.map ((etaleBaseChange η).map g) t) :=
      fun t => hf _
    choose n hn using hl
    let O : Subgroup H := ⨅ t, stabSubgroup N.obj (n t)
    have hO : IsOpen (O : Set H) := by
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun t => N.property (n t)
    obtain ⟨W', g', hsurj, hstab⟩ := hgal W O hO
    obtain ⟨w', rfl⟩ := hsurj w
    refine Set.mem_iUnion.2 ⟨⟨⟨W', g' ≫ g⟩, ?_⟩, w', ?_⟩
    · have hlift : ∀ t' : (point K Ω).fiber.obj ((etaleBaseChange η).obj W'),
          ∃ m : ((inflation π hπ).obj N).obj.V, ((inflation π hπ).map f).hom.hom m =
            ((galAction K Ω).restrict _ ((etaleBaseChange η).map (g' ≫ g)) s').1 t' ∧
            (galAction K Ω).fiberStab t' ≤ stabSubgroup ((inflation π hπ).obj N).obj m := by
        intro t'
        refine ⟨n ((point K Ω).fiber.map ((etaleBaseChange η).map g') t'), ?_, ?_⟩
        · refine (hn _).trans ?_
          change s'.1 _ = s'.1 _
          rw [Functor.map_comp, Functor.map_comp]
          rfl
        · intro σ hσ
          exact (iInf_le (fun t => stabSubgroup N.obj (n t)) _) (hstab t' hσ)
      obtain ⟨ℓ, hℓ⟩ := exists_equivariant_lift (galAction K Ω) ((inflation π hπ).map f).hom
        ((galAction K Ω).restrict _ ((etaleBaseChange η).map (g' ≫ g)) s') hlift
      refine ⟨ℓ, ?_⟩
      apply Subtype.ext
      funext t'
      exact hℓ t'
    · exact (Scheme.Hom.comp_apply g'.left g.left w').symm

/-- Under the two hypotheses, `N ↦ F_N` preserves epimorphisms. -/
theorem sModuleSheaf_preservesEpimorphisms (hcov : FiniteFiberCover η Ω)
    (hgal : GaloisShrink η Ω π) : (sModuleSheaf η Ω π hπ).PreservesEpimorphisms where
  preserves {N N''} f _ := by
    exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
      ((sModuleSheaf η Ω π hπ).map f)).1
      (isLocallySurjective_sModuleSheaf_map hπ hcov hgal f (surjective_of_epi f))

/-- Under the two hypotheses, `N ↦ F_N` is exact. -/
theorem sModuleSheaf_preservesFiniteColimits_of (hcov : FiniteFiberCover η Ω)
    (hgal : GaloisShrink η Ω π) : PreservesFiniteColimits (sModuleSheaf η Ω π hπ) := by
  have := sModuleSheaf_preservesFiniteLimits η Ω π hπ
  have := sModuleSheaf_additive η Ω π hπ
  have := sModuleSheaf_preservesEpimorphisms hπ hcov hgal
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  have hl := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (sModuleSheaf η Ω π hπ)).mp inferInstance S hS
  have := hS.epi_g
  exact ⟨hl.1, (sModuleSheaf η Ω π hπ).map_epi _⟩

end Criterion

end ZInQ.Contrib.EtaleGaloisComparison
