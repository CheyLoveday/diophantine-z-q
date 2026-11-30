import ZInQKernel.Contrib.OneProof.EtaleGaloisFiberOrbit

/-! # Finite étale covers on which `F_N` becomes constant

Setting: `R` a Dedekind domain with an injective ring map `c : R → ℚ`, `η = Spec c`, `ℚ̄ = Qbar`,
a continuous `π : Gal(ℚ̄/ℚ) → H`, a discrete `H`-module `N` and `F_N = sModuleSheaf η ℚ̄ π N`.

## Constancy on an étale `p : V ⟶ Spec R` (`exists_iso_constantSheaf`)

If the stabilizer of every point of the geometric generic fiber `Fib(V)` acts trivially on `N`,
then `p^* F_N` is isomorphic to the constant sheaf with value `N`. The sections of `p^* F_N` over
`W → V` are the Galois-equivariant maps `Fib(W) → N`. Choosing orbit representatives `rep v` on
`Fib(V)` and `σv v` with `σv v · rep v = v` (`OrbitData`), `n ↦ (t ↦ σv(t̄) · n)` is a morphism from
the constant presheaf `N` (`constHom`). It is locally injective and locally surjective: every point
of `W` lies in an open `Spec A ⊂ W` with `A` a domain (`exists_domain_open`), whose fiber is a
nonempty single Galois orbit (`fib_nonempty`, `fib_transitive`), and there an equivariant map is
determined by one value. Hence it becomes an isomorphism after sheafification.

## The cover (`exists_finite_cover_fix_list`)

For `R ≅ ℤ[1/a]` and fields `L_1, …, L_k` unramified outside `S` (primes dividing `a`), the
iterated base change of the `Spec 𝓞_{L_i}[1/a] → Spec R` is finite, surjective and étale, and the
stabilizers of the points of its geometric generic fiber fix every `L_i` pointwise (the argument
of `exists_cover_fix_list`, with finiteness recorded). -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.GaloisPT

section Sheaf

variable {R : Type} [CommRing R] (c : R →+* ℚ)
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (Qbar ≃ₐ[ℚ] Qbar) →* H) (hπ : Continuous π)
  {V : Scheme.{0}} (p : V ⟶ Spec (CommRingCat.of R)) [Etale p]

/-- The map from an étale `V`-scheme `W`, viewed over `Spec R`, to `V` itself. -/
def toTop (W : V.Etale) : (etalePostcompose p).obj W ⟶ Scheme.Etale.mk p :=
  MorphismProperty.Over.homMk W.hom rfl trivial

theorem toTop_comp {W W' : V.Etale} (g : W' ⟶ W) :
    (etalePostcompose p).map g ≫ toTop p W = toTop p W' := by
  apply MorphismProperty.Over.Hom.ext
  change g.left ≫ W.hom = W'.hom
  exact MorphismProperty.Over.w g

variable (N : DiscreteModCat H)

/-- The fiber map from `Fib(W)` to `Fib(V)`. -/
def fibTop (W : V.Etale) :
    (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj ((etalePostcompose p).obj W)) →
      (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj (Scheme.Etale.mk p)) :=
  fun t => (point ℚ Qbar).fiber.map ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).map
    (toTop p W)) t

theorem fibTop_comp {W W' : V.Etale} (g : W' ⟶ W)
    (t : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      ((etalePostcompose p).obj W'))) :
    fibTop c p W ((point ℚ Qbar).fiber.map ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).map
      ((etalePostcompose p).map g)) t) = fibTop c p W' t := by
  simp only [fibTop]
  rw [← toTop_comp p g, Functor.map_comp, Functor.map_comp]
  rfl

theorem fibTop_smul (W : V.Etale) (τ : Qbar ≃ₐ[ℚ] Qbar)
    (t : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      ((etalePostcompose p).obj W))) :
    fibTop c p W ((galAction ℚ Qbar).smul τ t) = (galAction ℚ Qbar).smul τ (fibTop c p W t) :=
  (galAction ℚ Qbar).map_smul _ τ t

variable {c π hπ p N}

/-- Data on `Fib(V)`: orbit representatives `rep`, elements `σv v` carrying `rep v` to `v`, and
stabilizers acting trivially on `N`. -/
structure OrbitData where
  rep : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj (Scheme.Etale.mk p)) →
    (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj (Scheme.Etale.mk p))
  σv : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj (Scheme.Etale.mk p)) →
    Qbar ≃ₐ[ℚ] Qbar
  smul_rep : ∀ v, (galAction ℚ Qbar).smul (σv v) (rep v) = v
  rep_smul : ∀ τ v, rep ((galAction ℚ Qbar).smul τ v) = rep v
  stab : ∀ v : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk p)), ∀ τ ∈ (galAction ℚ Qbar).fiberStab v, ∀ n : N.obj.V,
    (N.obj.ρ (π τ)).asHom.hom n = n

/-- The section of `F_N` over `W` attached to `n ∈ N`: `t ↦ σv(t̄) · n`. -/
def constSecLC (D : OrbitData (c := c) (π := π) (p := p) (N := N)) (W : V.Etale) :
    N.obj.V →+ (galAction ℚ Qbar).equivariantMaps ((inflation π hπ).obj N).obj
      ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj ((etalePostcompose p).obj W)) where
  toFun n := ⟨fun t => (((inflation π hπ).obj N).obj.ρ (D.σv (fibTop c p W t))).asHom.hom n,
    fun τ t => by
    beta_reduce
    rw [fibTop_smul]
    have hm : n ∈ invariants ((inflation π hπ).obj N).obj
        ((galAction ℚ Qbar).fiberStab (D.rep (fibTop c p W t))) :=
      fun σ hσ => D.stab _ σ hσ n
    have h := (galAction ℚ Qbar).rho_eq_of_smul_eq (D.rep (fibTop c p W t)) hm
      (σ₁ := D.σv ((galAction ℚ Qbar).smul τ (fibTop c p W t)))
      (σ₂ := τ * D.σv (fibTop c p W t)) (by
        rw [(galAction ℚ Qbar).smul_mul, D.smul_rep, ← D.rep_smul τ, D.smul_rep])
    refine h.trans ?_
    exact rho_mul_apply ((inflation π hπ).obj N).obj τ _ n⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' a b := Subtype.ext (funext fun _ => map_add _ a b)

/-- The morphism from the constant presheaf `N` to `p^* F_N` (as the ordinary restriction). -/
def constHom (D : OrbitData (c := c) (π := π) (p := p) (N := N)) :
    (Functor.const V.Etaleᵒᵖ).obj (AddCommGrpCat.of N.obj.V) ⟶
      ((etaleOrdinaryRestriction p AddCommGrpCat.{0}).obj
        ((sModuleSheaf (Spec.map (CommRingCat.ofHom c)) Qbar π hπ).obj N)).obj where
  app W := AddCommGrpCat.ofHom (constSecLC (hπ := hπ) D W.unop)
  naturality W W' g := by
    ext n
    apply Subtype.ext
    funext t
    exact congrArg (fun v => (((inflation π hπ).obj N).obj.ρ (D.σv v)).asHom.hom n)
      (fibTop_comp c p g.unop t).symm

omit [IsTopologicalGroup H] in
theorem constHom_apply (D : OrbitData (c := c) (π := π) (p := p) (N := N)) (W : V.Etale)
    (n : N.obj.V) (t : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      ((etalePostcompose p).obj W))) :
    ((constHom (hπ := hπ) D).app (op W) n :
      (galAction ℚ Qbar).equivariantMaps ((inflation π hπ).obj N).obj
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj ((etalePostcompose p).obj W))).1 t =
      (((inflation π hπ).obj N).obj.ρ (D.σv (fibTop c p W t))).asHom.hom n :=
  rfl

omit [IsTopologicalGroup H] in
theorem rho_injective_aux {G : Type} [Group G] (M : Action AddCommGrpCat.{0} G) (σ : G) :
    Function.Injective (M.ρ σ).asHom.hom := fun x y h => by
  have h1 := congrArg (M.ρ σ⁻¹).asHom.hom h
  rwa [← rho_mul_apply, ← rho_mul_apply, inv_mul_cancel, rho_one_apply, rho_one_apply] at h1

omit [IsTopologicalGroup H] in
/-- Orbit data exist when the stabilizers of the points of `Fib(V)` act trivially on `N`. -/
theorem exists_orbitData
    (hV : ∀ v : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk p)), ∀ τ ∈ (galAction ℚ Qbar).fiberStab v, ∀ n : N.obj.V,
        (N.obj.ρ (π τ)).asHom.hom n = n) :
    Nonempty (OrbitData (c := c) (π := π) (p := p) (N := N)) := by
  obtain ⟨rep, hrep, hrepinv⟩ := exists_orbit_rep (galAction ℚ Qbar)
    ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj (Scheme.Etale.mk p))
  choose σv hσv using hrep
  exact ⟨⟨rep, σv, hσv, hrepinv, hV⟩⟩

variable (c p) in
/-- Every point of an étale `V`-scheme `W` lies in the image of an étale `W' → W` whose geometric
generic fiber (over `Spec R`) is nonempty and a single Galois orbit. -/
theorem exists_good_cover [IsDedekindDomain R] (hc : Function.Injective c) (W : V.Etale)
    (w : W.left) : ∃ (W' : V.Etale) (g : W' ⟶ W), w ∈ Set.range g.left ∧
      Nonempty ((point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
        ((etalePostcompose p).obj W'))) ∧
      ∀ t t' : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
        ((etalePostcompose p).obj W')), ∃ σ, (galAction ℚ Qbar).smul σ t = t' := by
  obtain ⟨A, hA, j, hj, hw⟩ := exists_domain_open ((etalePostcompose p).obj W) w
  have : Etale W.hom := W.prop
  let j' : Spec A ⟶ W.left := j
  have : IsOpenImmersion j' := hj
  refine ⟨Scheme.Etale.mk (j' ≫ W.hom), MorphismProperty.Over.homMk j' rfl trivial, hw, ?_, ?_⟩
  · exact fib_nonempty c hc ((j' ≫ W.hom) ≫ p)
  · intro t t'
    obtain ⟨σ, hσ⟩ := fib_transitive c hc ((j' ≫ W.hom) ≫ p) t t'
    exact ⟨σ, hσ⟩

omit [IsTopologicalGroup H] in
theorem OrbitData.rho_smul (D : OrbitData (c := c) (π := π) (p := p) (N := N))
    (v : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk p))) (τ : Qbar ≃ₐ[ℚ] Qbar) (m : N.obj.V) :
    (((inflation π hπ).obj N).obj.ρ (D.σv ((galAction ℚ Qbar).smul τ v))).asHom.hom m =
      (((inflation π hπ).obj N).obj.ρ τ).asHom.hom
        ((((inflation π hπ).obj N).obj.ρ (D.σv v)).asHom.hom m) := by
  have hm : m ∈ invariants ((inflation π hπ).obj N).obj
      ((galAction ℚ Qbar).fiberStab (D.rep v)) :=
    fun σ hσ => D.stab _ σ hσ m
  have h := (galAction ℚ Qbar).rho_eq_of_smul_eq (D.rep v) hm
    (σ₁ := D.σv ((galAction ℚ Qbar).smul τ v)) (σ₂ := τ * D.σv v) (by
      rw [(galAction ℚ Qbar).smul_mul, D.smul_rep, ← D.rep_smul τ, D.smul_rep])
  exact h.trans (rho_mul_apply ((inflation π hπ).obj N).obj τ _ m)

omit [IsTopologicalGroup H] in
/-- The comparison map is locally injective. -/
theorem constHom_isLocallyInjective [IsDedekindDomain R] (hc : Function.Injective c)
    (D : OrbitData (c := c) (π := π) (p := p) (N := N)) :
    Presheaf.IsLocallyInjective V.smallEtaleTopology (constHom (hπ := hπ) D) := by
  constructor
  intro W x y hxy
  choose W' g hw hne _ using fun w : W.unop.left => exists_good_cover c p hc W.unop w
  refine GrothendieckTopology.superset_covering _ (S := Sieve.ofArrows W' g) ?_ ?_
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨w⟩
    obtain ⟨t'⟩ := hne w
    let t := (point ℚ Qbar).fiber.map ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).map
      ((etalePostcompose p).map (g w))) t'
    have h1 : ((constHom (hπ := hπ) D).app W x :
        (galAction ℚ Qbar).equivariantMaps ((inflation π hπ).obj N).obj
          ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
            ((etalePostcompose p).obj W.unop))).1 t =
        ((constHom (hπ := hπ) D).app W y :
        (galAction ℚ Qbar).equivariantMaps ((inflation π hπ).obj N).obj
          ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
            ((etalePostcompose p).obj W.unop))).1 t := by
      rw [hxy]
    rw [constHom_apply, constHom_apply] at h1
    exact rho_injective_aux _ _ h1
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 ⟨w, hw w⟩

omit [IsTopologicalGroup H] in
/-- The comparison map is locally surjective. -/
theorem constHom_isLocallySurjective [IsDedekindDomain R] (hc : Function.Injective c)
    (D : OrbitData (c := c) (π := π) (p := p) (N := N)) :
    Presheaf.IsLocallySurjective V.smallEtaleTopology (constHom (hπ := hπ) D) := by
  constructor
  intro W s
  choose W' g hw hne htr using fun w : W.left => exists_good_cover c p hc W w
  refine GrothendieckTopology.superset_covering _ (S := Sieve.ofArrows W' g) ?_ ?_
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨w⟩
    obtain ⟨t₀⟩ := hne w
    let s' : (galAction ℚ Qbar).equivariantMaps ((inflation π hπ).obj N).obj
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
          ((etalePostcompose p).obj (W' w))) :=
      ((etaleOrdinaryRestriction p AddCommGrpCat.{0}).obj
        ((sModuleSheaf (Spec.map (CommRingCat.ofHom c)) Qbar π hπ).obj N)).obj.map (g w).op s
    refine ⟨(((inflation π hπ).obj N).obj.ρ (D.σv (fibTop c p (W' w) t₀))⁻¹).asHom.hom
      (s'.1 t₀), ?_⟩
    apply Subtype.ext
    funext t
    obtain ⟨τ, rfl⟩ := htr w t₀ t
    show (((inflation π hπ).obj N).obj.ρ (D.σv (fibTop c p (W' w)
        ((galAction ℚ Qbar).smul τ t₀)))).asHom.hom
        ((((inflation π hπ).obj N).obj.ρ (D.σv (fibTop c p (W' w) t₀))⁻¹).asHom.hom (s'.1 t₀)) =
      s'.1 ((galAction ℚ Qbar).smul τ t₀)
    rw [s'.2 τ t₀, fibTop_smul]
    refine (D.rho_smul (hπ := hπ) _ τ _).trans ?_
    rw [← rho_mul_apply ((inflation π hπ).obj N).obj (D.σv (fibTop c p (W' w) t₀)),
      mul_inv_cancel, rho_one_apply]
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 ⟨w, hw w⟩

omit [IsTopologicalGroup H] in
variable (c p N) in
/-- **`p^* F_N` is constant** when the stabilizers of the points of `Fib(V)` act trivially on `N`. -/
theorem exists_iso_constantSheaf [IsDedekindDomain R] (hc : Function.Injective c)
    (hV : ∀ v : (point ℚ Qbar).fiber.obj ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk p)), ∀ τ ∈ (galAction ℚ Qbar).fiberStab v, ∀ n : N.obj.V,
        (N.obj.ρ (π τ)).asHom.hom n = n) :
    Nonempty ((etaleInverseImage p).obj ((sModuleSheaf (Spec.map (CommRingCat.ofHom c)) Qbar π
      hπ).obj N) ≅ (constantSheaf V.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of N.obj.V)) := by
  obtain ⟨D⟩ := exists_orbitData hV
  have := constHom_isLocallyInjective (hπ := hπ) hc D
  have := constHom_isLocallySurjective (hπ := hπ) hc D
  have hW := GrothendieckTopology.W_of_isLocallyBijective V.smallEtaleTopology
    (constHom (hπ := hπ) D)
  have := (GrothendieckTopology.W_iff _ _).1 hW
  exact ⟨((etaleK16RestrictionIso p).app _).symm ≪≫
    (asIso ((sheafificationAdjunction _ _).counit.app _)).symm ≪≫
    (asIso ((presheafToSheaf _ _).map (constHom (hπ := hπ) D))).symm⟩

end Sheaf

section FiniteCover

variable {R : Type} [CommRing R] (η : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of R))
  (B : Type) [CommRing B] [Algebra R B] [Algebra.Etale R B]

/-- **One finite étale cover**, as `exists_cover_fix`, with finiteness of the cover recorded. -/
theorem exists_finite_cover_fix (hB : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hBf : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (W : (Spec (CommRingCat.of R)).Etale) :
    ∃ (W' : (Spec (CommRingCat.of R)).Etale) (g : W' ⟶ W), IsFinite g.left ∧ Surjective g.left ∧
      ∀ t : Fib ℚ Qbar ((etaleBaseChange η).obj W'), ∀ σ ∈ (galAction ℚ Qbar).fiberStab t,
        ∃ χ : B →+* Qbar, ∀ b, σ (χ b) = χ b := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hφ : Etale φ := HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  have hφs : Surjective φ := hB
  have hφf : IsFinite φ := hBf
  have hW : Etale W.hom := W.prop
  refine ⟨Scheme.Etale.mk (pullback.fst W.hom φ ≫ W.hom),
    MorphismProperty.Over.homMk (pullback.fst W.hom φ) rfl trivial, ?_, ?_, ?_⟩
  · exact (inferInstance : IsFinite (pullback.fst W.hom φ))
  · exact (inferInstance : Surjective (pullback.fst W.hom φ))
  · intro t σ hσ
    let u : Spec (CommRingCat.of Qbar) ⟶ Spec (CommRingCat.of B) :=
      t.left ≫ pullback.fst (pullback.fst W.hom φ ≫ W.hom) η ≫ pullback.snd W.hom φ
    refine ⟨(Spec.preimage u).hom, fun b => ?_⟩
    have h1 : (galOver σ).left ≫ t.left = t.left := congrArg Over.Hom.left hσ
    have h2 : Spec.map (Spec.preimage u ≫ CommRingCat.ofHom (σ : Qbar →+* Qbar)) =
        Spec.map (Spec.preimage u) := by
      rw [Spec.map_comp, Spec.map_preimage, ← galOver_left]
      simp only [u]
      rw [← Category.assoc, h1]
    exact congrArg (fun k => k.hom b) (Spec.map_injective h2)

end FiniteCover

section Arith

open NumberField

variable {a : ℤ} {S : Finset ℕ} {R' : Type} [CommRing R'] (e : R' ≃+* Localization.Away a)
  (η : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of R'))

include e in
/-- **One admissible field**, as `exists_cover_fix_field`, with a finite cover. -/
theorem exists_finite_cover_fix_field (ha : a ≠ 0) (hS : ∀ p ∈ S, (p : ℤ) ∣ a)
    (L : IntermediateField ℚ Qbar) (hL : IsUnramOutside S L)
    (W : (Spec (CommRingCat.of R')).Etale) :
    ∃ (W' : (Spec (CommRingCat.of R')).Etale) (g : W' ⟶ W), IsFinite g.left ∧
      Surjective g.left ∧ ∀ t : Fib ℚ Qbar ((etaleBaseChange η).obj W'),
        ∀ σ ∈ (galAction ℚ Qbar).fiberStab t, ∀ x ∈ L, σ x = x := by
  obtain ⟨hfd, hn, hu⟩ := hL
  have : NumberField L := ⟨⟩
  have hUI := unramOutsideInt_of_unramifiedOutside a S L hu hS
  let _ : Algebra R' (unramRing a L) :=
    ((algebraMap (Localization.Away a) (unramRing a L)).comp
      (e : R' →+* Localization.Away a)).toAlgebra
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap R' (unramRing a L))) =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) (unramRing a L))) ≫
        Spec.map (CommRingCat.ofHom (e : R' →+* Localization.Away a)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : IsIso (CommRingCat.ofHom (e : R' →+* Localization.Away a)) :=
    (RingEquiv.toCommRingCatIso e).isIso_hom
  have := etale_spec_unramRing hUI
  have := surjective_spec_unramRing a L ha
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := Localization.Away a)
    (A := unramRing a L) (RingHom.ext_int _ _)
  have : Module.Finite (Localization.Away a) (unramRing a L) :=
    Module.Finite.of_isLocalization ℤ (𝓞 L) (Submonoid.powers a)
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a)
      (unramRing a L)))) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have het : Etale (Spec.map (CommRingCat.ofHom (algebraMap R' (unramRing a L)))) := by
    rw [hcomp]
    infer_instance
  have hsurj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R' (unramRing a L)))) := by
    rw [hcomp]
    infer_instance
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R' (unramRing a L)))) := by
    rw [hcomp]
    infer_instance
  have : Algebra.Etale R' (unramRing a L) :=
    RingHom.etale_algebraMap.1 (HasRingHomProperty.Spec_iff.1 het)
  obtain ⟨W', g, hgf, hg, hfix⟩ := exists_finite_cover_fix η (unramRing a L) hsurj hfin W
  refine ⟨W', g, hgf, hg, fun t σ hσ x hx => ?_⟩
  obtain ⟨χ, hχ⟩ := hfix t σ hσ
  exact fix_of_fix_unramRing a L χ σ hχ x hx

include e in
/-- **Finitely many admissible fields**, with a finite surjective étale cover. -/
theorem exists_finite_cover_fix_list (ha : a ≠ 0) (hS : ∀ p ∈ S, (p : ℤ) ∣ a)
    (Ls : List {L : IntermediateField ℚ Qbar // IsUnramOutside S L})
    (W : (Spec (CommRingCat.of R')).Etale) :
    ∃ (W' : (Spec (CommRingCat.of R')).Etale) (g : W' ⟶ W), IsFinite g.left ∧
      Surjective g.left ∧ ∀ t : Fib ℚ Qbar ((etaleBaseChange η).obj W'),
        ∀ σ ∈ (galAction ℚ Qbar).fiberStab t, ∀ L ∈ Ls, ∀ x ∈ L.1, σ x = x := by
  induction Ls with
  | nil =>
    refine ⟨W, 𝟙 W, ?_, ?_, fun t σ hσ L hL => absurd hL List.not_mem_nil⟩
    · exact (inferInstance : IsFinite (𝟙 W.left))
    · exact (inferInstance : Surjective (𝟙 W.left))
  | cons L Ls ih =>
    obtain ⟨W1, g1, hf1, hg1, hfix1⟩ := ih
    obtain ⟨W2, g2, hf2, hg2, hfix2⟩ := exists_finite_cover_fix_field e η ha hS L.1 L.2 W1
    refine ⟨W2, g2 ≫ g1, ?_, ?_, fun t σ hσ L' hL' x hx => ?_⟩
    · exact (inferInstance : IsFinite (g2.left ≫ g1.left))
    · exact (inferInstance : Surjective (g2.left ≫ g1.left))
    · rcases List.mem_cons.1 hL' with rfl | hL'
      · exact hfix2 t σ hσ x hx
      · exact hfix1 _ σ (fiberStab_le_fiberStab_map η Qbar g2 t hσ) L' hL' x hx

end Arith

end ZInQ.Contrib.EtaleGaloisComparison
