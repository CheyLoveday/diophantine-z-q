module

public import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianGaloisPoint
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.Normal.Basic

/-! # Finite étale neighbourhoods of the closed geometric point of a henselian local scheme

Let `A` be a henselian local ring with residue field `κ` and let `Ω` be a separable closure
of `κ`. This file proves:

* `henselian_exists_lift_of_etale`: every `A`-algebra map from an étale `A`-algebra to `κ`
  lifts to an `A`-algebra map to `A` (Stacks 04GG (1)⇔(10)).
* `henselian_exists_factorization`: a coprime monic factorization of the reduction of a monic
  polynomial lifts to a monic factorization over `A` (Stacks 04GG (1)⇔(2)). The proof uses
  the étale algebra of Stacks 00UH in which the factorization lifts, and the lifting property
  above.
* `henselian_exists_finite_etale_nbhd`: every étale neighbourhood of the closed geometric
  point of `Spec A` is dominated by a finite étale local one, `Spec A[X]/(m)`, whose
  geometric points over the closed geometric point form a single `Gal(Ω/κ)`-orbit
  (Stacks 04GG, 04GK).

The neighbourhood is constructed from a standard étale chart `(A[X]/F)_h` (Stacks 00UE)
through the geometric point: the image `ȳ ∈ Ω` of the presentation element is a simple root
of `F mod 𝔪`, its minimal polynomial is a coprime factor of `F mod 𝔪`, and the Hensel lift
`m` of this factor gives `A' = A[X]/(m)`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial
open ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Ring

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

/-- An étale algebra over a henselian local ring: every `A`-algebra map to the residue field
lifts to an `A`-algebra map to `A` (Stacks 04GG (1)⇔(10)). -/
theorem henselian_exists_lift_of_etale (S : Type u) [CommRing S] [Algebra A S]
    [Algebra.Etale A S] (χ : S →ₐ[A] ResidueField A) :
    ∃ τ : S →ₐ[A] A, (IsScalarTower.toAlgHom A A (ResidueField A)).comp τ = χ := by
  let Q : Ideal S := RingHom.ker χ
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, hgQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  have hg : IsUnit (χ g) := by
    rw [isUnit_iff_ne_zero]
    exact hgQ
  let χr : Localization.Away g →+* ResidueField A := IsLocalization.Away.lift g hg
  have hχr : ∀ r : S, χr (algebraMap S (Localization.Away g) r) = χ r :=
    fun r => IsLocalization.Away.lift_eq g hg r
  let χ' : Localization.Away g →ₐ[A] ResidueField A :=
    { χr with
      commutes' := by
        intro a
        rw [IsScalarTower.algebraMap_apply A S (Localization.Away g)]
        change χr (algebraMap S (Localization.Away g) (algebraMap A S a)) = _
        rw [hχr, AlgHom.commutes] }
  obtain ⟨τ, hτ⟩ := henselian_exists_lift_of_isStandardEtale A (Localization.Away g) χ'
  refine ⟨τ.comp (IsScalarTower.toAlgHom A S (Localization.Away g)), ?_⟩
  ext s
  have h := congrArg (fun h => h (algebraMap S (Localization.Away g) s)) hτ
  change residue A (τ (algebraMap S (Localization.Away g) s)) = χ s
  rw [← hχr]
  exact h

/-- Hensel's lemma for factorizations: over a henselian local ring, a factorization of the
reduction of a monic polynomial into coprime monic factors lifts to a factorization into
monic factors (Stacks 04GG (1)⇔(2)). -/
theorem henselian_exists_factorization (p : A[X]) (hp : p.Monic) (f g : (ResidueField A)[X])
    (hf : f.Monic) (hg : g.Monic) (H : p.map (residue A) = f * g) (Hc : IsCoprime f g) :
    ∃ f' g' : A[X], f'.Monic ∧ g'.Monic ∧ p = f' * g' ∧
      f'.map (residue A) = f ∧ g'.map (residue A) = g := by
  let P : Ideal A := maximalIdeal A
  let e₁ : P.ResidueField →ₐ[A] ResidueField A :=
    Ideal.ResidueField.liftₐ P (IsScalarTower.toAlgHom A A (ResidueField A))
      (fun a ha => by
        rw [RingHom.mem_ker]
        change algebraMap A (ResidueField A) a = 0
        rw [ResidueField.algebraMap_eq, residue_eq_zero_iff]
        exact ha)
      (fun a ha => by
        have hu : IsUnit a := by
          by_contra h
          exact ha h
        exact hu.map (IsScalarTower.toAlgHom A A (ResidueField A)))
  have he₁ : ∀ a : A, e₁ (algebraMap A P.ResidueField a) = residue A a := fun a => by
    refine (Ideal.ResidueField.liftₐ_algebraMap _ _ _ _ a).trans ?_
    rw [IsScalarTower.toAlgHom_apply, ResidueField.algebraMap_eq]
  have hsurj : Function.Surjective e₁ := by
    intro y
    obtain ⟨a, rfl⟩ := residue_surjective y
    exact ⟨_, he₁ a⟩
  let eA : P.ResidueField ≃ₐ[A] ResidueField A :=
    AlgEquiv.ofBijective e₁ ⟨(e₁ : P.ResidueField →+* ResidueField A).injective, hsurj⟩
  have heA : ∀ a : A, eA.symm (residue A a) = algebraMap A P.ResidueField a := fun a => by
    rw [AlgEquiv.symm_apply_eq]
    exact (he₁ a).symm
  let f₀ := f.map (eA.symm : ResidueField A →+* P.ResidueField)
  let g₀ := g.map (eA.symm : ResidueField A →+* P.ResidueField)
  have H₀ : p.map (algebraMap A P.ResidueField) = f₀ * g₀ := by
    rw [← Polynomial.map_mul, ← H, Polynomial.map_map]
    congr 1
    ext a
    exact (heA a).symm
  obtain ⟨R', _, _, _, Q, _, _, f', g', hbij, hf', hg', hpfg, -, hff, hgg⟩ :=
    Algebra.exists_etale_bijective_residueFieldMap_and_map_eq_mul_and_isCoprime P p f₀ g₀ hp
      (hf.map _) (hg.map _) H₀ (show IsCoprime f₀ g₀ from
        Hc.map (Polynomial.mapRingHom (eA.symm : ResidueField A →+* P.ResidueField)))
  let θ : P.ResidueField ≃ₐ[A] Q.ResidueField := AlgEquiv.ofBijective _ hbij
  let χ : R' →ₐ[A] ResidueField A :=
    (eA.toAlgHom.comp θ.symm.toAlgHom).comp (IsScalarTower.toAlgHom A R' Q.ResidueField)
  obtain ⟨τ, hτ⟩ := henselian_exists_lift_of_etale A R' χ
  have hχ : (residue A).comp (τ : R' →+* A) =
      ((eA : P.ResidueField →+* ResidueField A).comp
        (θ.symm : Q.ResidueField →+* P.ResidueField)).comp (algebraMap R' Q.ResidueField) := by
    ext x
    exact congrArg (fun φ => φ x) hτ
  have key : ∀ q : (ResidueField A)[X],
      ((q.map (eA.symm : ResidueField A →+* P.ResidueField)).map
        (Ideal.ResidueField.mapₐ P Q (Algebra.ofId _ _) (Ideal.over_def Q P)).toRingHom).map
        ((eA : P.ResidueField →+* ResidueField A).comp
          (θ.symm : Q.ResidueField →+* P.ResidueField)) = q := by
    intro q
    rw [Polynomial.map_map, Polynomial.map_map]
    conv_rhs => rw [← Polynomial.map_id (p := q)]
    congr 1
    ext x
    change eA (θ.symm (θ (eA.symm x))) = x
    rw [θ.symm_apply_apply, eA.apply_symm_apply]
  have hred : ∀ q : R'[X], (q.map (τ : R' →+* A)).map (residue A) =
      (q.map (algebraMap R' Q.ResidueField)).map
        ((eA : P.ResidueField →+* ResidueField A).comp
          (θ.symm : Q.ResidueField →+* P.ResidueField)) := by
    intro q
    rw [Polynomial.map_map, Polynomial.map_map, hχ]
  refine ⟨f'.map (τ : R' →+* A), g'.map (τ : R' →+* A), hf'.map _, hg'.map _, ?_, ?_, ?_⟩
  · calc p = (p.map (algebraMap A R')).map (τ : R' →+* A) := by
          rw [Polynomial.map_map, τ.comp_algebraMap, Algebra.algebraMap_self, Polynomial.map_id]
      _ = _ := by rw [hpfg, Polynomial.map_mul]
  · rw [hred, ← hff, key]
  · rw [hred, ← hgg, key]

/-- In `A[X]/(m)` with `m` monic and `m mod 𝔪` irreducible, the ideal `𝔪A[X]/(m)` is the
unique maximal ideal: every element outside it is a unit. -/
theorem adjoinRoot_isUnit_of_notMem {m : A[X]} (hm : m.Monic)
    (hirr : Irreducible (m.map (residue A))) {a : AdjoinRoot m}
    (ha : a ∉ (maximalIdeal A).map (algebraMap A (AdjoinRoot m))) : IsUnit a := by
  have : Module.Finite A (AdjoinRoot m) := hm.finite_adjoinRoot
  have hfield : IsField ((ResidueField A)[X] ⧸ Ideal.span {m.map (residue A)}) := by
    rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact PrincipalIdealRing.isMaximal_of_irreducible hirr
  have hImax : ((maximalIdeal A).map (algebraMap A (AdjoinRoot m))).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _
      (MulEquiv.isField hfield
        (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (maximalIdeal A) m).toMulEquiv)
  by_contra hu
  obtain ⟨M, hM, haM⟩ := Ideal.exists_le_maximal (Ideal.span {a})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hIM : (maximalIdeal A).map (algebraMap A (AdjoinRoot m)) ≤ M := by
    have : (M.comap (algebraMap A (AdjoinRoot m))).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
        (fun x => Algebra.IsIntegral.isIntegral x) M
    rw [Ideal.map_le_iff_le_comap, IsLocalRing.eq_maximalIdeal this]
  have hEq := hImax.eq_of_le hM.ne_top hIM
  exact ha (hEq ▸ haM (Ideal.mem_span_singleton_self a))

end Ring

section Scheme

variable (A : Type u) [CommRing A] [HenselianLocalRing A]
  (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable (ResidueField A) Ω]

/-- Every étale neighbourhood of the closed geometric point of a henselian local scheme is
dominated by a finite étale neighbourhood whose geometric points over the closed geometric
point form a single `Gal(Ω/κ)`-orbit (Stacks 04GG, 04GK). -/
theorem henselian_exists_finite_etale_nbhd {U : Scheme.{u}} (f : U ⟶ Spec (.of A)) [Etale f]
    (u : Spec (.of Ω) ⟶ U) (hu : u ≫ f = henselianGeomPoint A Ω) :
    ∃ (V : Scheme.{u}) (p : V ⟶ Spec (.of A)) (_ : Etale p) (_ : IsFinite p)
      (g : V ⟶ U) (v : Spec (.of Ω) ⟶ V),
      g ≫ f = p ∧ v ≫ g = u ∧ v ≫ p = henselianGeomPoint A Ω ∧
      ∀ v' : Spec (.of Ω) ⟶ V, v' ≫ p = henselianGeomPoint A Ω →
        ∃ σ : Ω ≃ₐ[ResidueField A] Ω, Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ v = v' := by
  classical
  let _ : Algebra A Ω := ((algebraMap (ResidueField A) Ω).comp (residue A)).toAlgebra
  have : IsScalarTower A (ResidueField A) Ω :=
    .of_algebraMap_eq' (by rw [ResidueField.algebraMap_eq]; rfl)
  -- an affine chart through the image of `u`
  obtain ⟨R, j, _, y', hy'⟩ : ∃ (R : CommRingCat) (j : Spec R ⟶ U)
      (_ : IsOpenImmersion j) (y' : Spec (.of Ω) ⟶ Spec R), y' ≫ j = u := by
    obtain ⟨R, j, _, hj, _⟩ := U.exists_affine_mem_range_and_range_subset
      (x := u.base default) (U := ⊤) (by simp)
    refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j u ?_⟩
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  let φ := Spec.preimage (j ≫ f)
  have hφ : Spec.map φ = j ≫ f := Spec.map_preimage _
  let ψ := Spec.preimage y'
  have hψ : Spec.map ψ = y' := Spec.map_preimage _
  have hcomp : φ ≫ ψ = CommRingCat.ofHom (residue A) ≫
      CommRingCat.ofHom (algebraMap (ResidueField A) Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hφ, reassoc_of% hy', hu, Spec.map_comp]
    rfl
  have hφet : φ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hφ]
    infer_instance
  algebraize [φ.hom]
  have hk : ∀ a : A, ψ (algebraMap A R a) = algebraMap A Ω a := fun a =>
    congrArg (fun g => g.hom a) hcomp
  -- standard étale localisation at the point (Stacks 00UE)
  let Q : Ideal R := RingHom.ker ψ.hom
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hsQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  have hs : IsUnit (ψ.hom s) := by
    rw [isUnit_iff_ne_zero]
    exact hsQ
  let χr : Localization.Away s →+* Ω := IsLocalization.Away.lift s hs
  have hχr : ∀ r : R, χr (algebraMap R (Localization.Away s) r) = ψ.hom r :=
    fun r => IsLocalization.Away.lift_eq s hs r
  let χ : Localization.Away s →ₐ[A] Ω :=
    { χr with
      commutes' := by
        intro a
        rw [IsScalarTower.algebraMap_apply A R (Localization.Away s)]
        change χr (algebraMap R (Localization.Away s) (algebraMap A R a)) = _
        rw [hχr]
        exact hk a }
  let P : StandardEtalePresentation A (Localization.Away s) := Nonempty.some inferInstance
  have hχ : P.P.HasMap (χ P.x) := P.hasMap.map χ
  set y := χ P.x with hy
  -- the minimal polynomial of `y` is a coprime factor of `F mod 𝔪`
  have hyint : IsIntegral (ResidueField A) y := Algebra.IsIntegral.isIntegral y
  have haeval : ∀ q : A[X], aeval y (q.map (residue A)) = aeval y q := fun q => by
    rw [← ResidueField.algebraMap_eq, aeval_map_algebraMap]
  have hFy : aeval y (P.P.f.map (residue A)) = 0 := by
    rw [haeval]
    exact hχ.1
  obtain ⟨qbar, hq⟩ := minpoly.dvd (ResidueField A) y hFy
  have hpm : (minpoly (ResidueField A) y).Monic := minpoly.monic hyint
  have hqm : qbar.Monic := hpm.of_mul_monic_left (hq ▸ P.P.monic_f.map _)
  have hirr : Irreducible (minpoly (ResidueField A) y) := minpoly.irreducible hyint
  have hsep : (minpoly (ResidueField A) y).Separable :=
    Algebra.IsSeparable.isSeparable (ResidueField A) y
  have hcop : IsCoprime (minpoly (ResidueField A) y) qbar := by
    rw [hirr.coprime_iff_not_dvd]
    rintro ⟨c, rfl⟩
    apply hχ.isUnit_derivative_f.ne_zero
    rw [← haeval, ← Polynomial.derivative_map, hq]
    simp [derivative_mul, minpoly.aeval]
  obtain ⟨m, q, hmm, -, hFmq, hmbar, -⟩ :=
    henselian_exists_factorization A P.P.f P.P.monic_f _ qbar hpm hqm hq hcop
  -- the finite étale local algebra `A' = A[X]/(m)`
  have hmy : aeval y m = 0 := by
    rw [← haeval, hmbar]
    exact minpoly.aeval _ _
  let π : AdjoinRoot m →ₐ[A] Ω := AdjoinRoot.liftAlgHom m (Algebra.ofId A Ω) y hmy
  have hπroot : π (AdjoinRoot.root m) = y := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hπaeval : ∀ q : A[X], π (aeval (AdjoinRoot.root m) q) = aeval y q := fun q => by
    rw [← Polynomial.aeval_algHom_apply, hπroot]
  have hIker : (maximalIdeal A).map (algebraMap A (AdjoinRoot m)) ≤ RingHom.ker π := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes]
    change algebraMap (ResidueField A) Ω (residue A a) = 0
    rw [(residue_eq_zero_iff a).mpr ha, map_zero]
  have hirr' : Irreducible (m.map (residue A)) := by
    rw [hmbar]
    exact hirr
  have hunit : ∀ a : AdjoinRoot m, π a ≠ 0 → IsUnit a := fun a ha =>
    adjoinRoot_isUnit_of_notMem A hmm hirr' (fun h => ha (hIker h))
  have hder : IsUnit (AdjoinRoot.mk m (derivative m)) := by
    apply hunit
    rw [← AdjoinRoot.aeval_eq, hπaeval, ← haeval, ← Polynomial.derivative_map, hmbar]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  obtain ⟨b, hb⟩ := hder.exists_right_inv
  obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective b
  obtain ⟨c, hc⟩ : m ∣ derivative m * p₁ - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, hb, map_one, sub_self]
  let P' : StandardEtalePair A :=
    ⟨m, hmm, 1, p₁, -c, 0, by rw [pow_zero]; linear_combination hc⟩
  let e : AdjoinRoot m ≃ₐ[A] P'.Ring :=
    AlgEquiv.ofAlgHom (AdjoinRoot.liftAlgHom m (Algebra.ofId A P'.Ring) P'.X P'.hasMap_X.1)
      (P'.lift (AdjoinRoot.root m)
        ⟨by
          change aeval (AdjoinRoot.root m) m = 0
          rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
         by
          change IsUnit (aeval (AdjoinRoot.root m) (1 : A[X]))
          simp⟩)
      (by
        apply StandardEtalePair.hom_ext
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        exact (congrArg (AdjoinRoot.liftAlgHom m (Algebra.ofId A P'.Ring) P'.X P'.hasMap_X.1)
          (StandardEtalePair.lift_X _ _ _)).trans (AdjoinRoot.liftAlgHom_root _ _ _ _))
      (by
        ext
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        exact (congrArg (P'.lift (AdjoinRoot.root m) _)
          (AdjoinRoot.liftAlgHom_root _ _ _ _)).trans (StandardEtalePair.lift_X _ _ _))
  have : Algebra.Etale A (AdjoinRoot m) := Algebra.Etale.of_equiv e.symm
  have : Module.Finite A (AdjoinRoot m) := hmm.finite_adjoinRoot
  -- the map from the chart to `A'`
  have hA : P.P.HasMap (AdjoinRoot.root m) := by
    refine ⟨?_, hunit _ ?_⟩
    · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero, hFmq]
      exact dvd_mul_right m q
    · rw [hπaeval]
      exact hχ.2.ne_zero
  let lam : Localization.Away s →ₐ[A] AdjoinRoot m :=
    (P.P.lift (AdjoinRoot.root m) hA).comp P.equivRing.toAlgHom
  have hπlam : π.comp lam = χ := by
    apply P.hom_ext
    simp [lam, StandardEtalePresentation.equivRing_x, StandardEtalePair.lift_X, hπroot, hy]
  let ρ : R ⟶ CommRingCat.of (Localization.Away s) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away s))
  refine ⟨Spec (.of (AdjoinRoot m)), Spec.map (CommRingCat.ofHom (algebraMap A (AdjoinRoot m))),
    ?_, ?_, Spec.map (CommRingCat.ofHom (lam : Localization.Away s →+* AdjoinRoot m)) ≫
      Spec.map ρ ≫ j, Spec.map (CommRingCat.ofHom (π : AdjoinRoot m →+* Ω)), ?_, ?_, ?_, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
      RingHom.etale_algebraMap]
    infer_instance
  · rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  · rw [Category.assoc, Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    change lam (algebraMap R (Localization.Away s) (algebraMap A R a)) =
      algebraMap A (AdjoinRoot m) a
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  · rw [← hy', ← hψ, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext r
    change π (lam (algebraMap R (Localization.Away s) r)) = ψ.hom r
    rw [← hχr]
    exact congrArg (fun h => h (algebraMap R (Localization.Away s) r)) hπlam
  · rw [henselianGeomPoint, geomPt, henselianClosedPoint, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    change π (algebraMap A (AdjoinRoot m) a) = algebraMap (ResidueField A) Ω (residue A a)
    rw [AlgHom.commutes]
    rfl
  · intro v' hv'
    let φ' := Spec.preimage v'
    have hφ' : Spec.map φ' = v' := Spec.map_preimage _
    have hw : CommRingCat.ofHom (algebraMap A (AdjoinRoot m)) ≫ φ' =
        CommRingCat.ofHom (residue A) ≫ CommRingCat.ofHom (algebraMap (ResidueField A) Ω) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, hφ', hv']
      rfl
    have hw' : φ'.hom.comp (algebraMap A (AdjoinRoot m)) =
        (algebraMap (ResidueField A) Ω).comp (residue A) :=
      congrArg CommRingCat.Hom.hom hw
    have hr : aeval (φ'.hom (AdjoinRoot.root m)) (minpoly (ResidueField A) y) = 0 := by
      rw [← hmbar, aeval_def, eval₂_map, ← hw', ← Polynomial.hom_eval₂, ← aeval_def,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
    have hmin := minpoly.eq_of_irreducible_of_monic hirr hr hpm
    have : IsSepClosure (ResidueField A) Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ResidueField A) (E := Ω)).mp
      (show minpoly (ResidueField A) (φ'.hom (AdjoinRoot.root m)) =
        minpoly (ResidueField A) y from hmin.symm)
    refine ⟨σ, ?_⟩
    rw [← hφ', ← Spec.map_comp]
    congr 1
    ext : 1
    apply AdjoinRoot.ringHom_ext
    · ext a
      change σ (π (algebraMap A (AdjoinRoot m) a)) = φ'.hom (algebraMap A (AdjoinRoot m) a)
      rw [AlgHom.commutes]
      change σ (algebraMap (ResidueField A) Ω (residue A a)) = _
      rw [AlgEquiv.commutes]
      exact (congrArg (fun h => h a) hw').symm
    · change σ (π (AdjoinRoot.root m)) = φ'.hom (AdjoinRoot.root m)
      rw [hπroot]
      exact hσ

end Scheme

end ZInQ.Manuscript.RC.KatoSupport
