import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjInertia

/-!
# a2-chain, piece 2: Frobenius lifts along the place transport

Manuscript `diophantine_zq.tex`: the conjugate datum at a chain address takes the unramified
condition at `v` to the unramified condition at `c(v)` (tex 2794–2813, 3808–3810); the unramified
condition is the Frobenius complex, so the transport must match the arithmetic Frobenius lifts.

* `card_residue_eq` (PROVED): a continuous isomorphism of nonarchimedean local fields preserves the
  residue cardinality `q`.
* `frob_apply_gen`, `isArithFrobeniusLift_of_gen` (PROVED): `σ` is an arithmetic Frobenius lift iff
  `σ x = x^q` on the generators `x^{q^f} = x` (`f ≠ 0`) of the maximal unramified extension.
* **`trGloc_isArithFrobeniusLift`** (PROVED): `trGloc` maps Frobenius lifts to Frobenius lifts.

Kind: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex (Gloc)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2

namespace A2Chain

section Generic

variable {A B : Type} [Field A] [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Field B] [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]

/-- The action of an absolute Galois group element on the algebraic closure. Kind: definition. -/
abbrev galAct (σ : Field.absoluteGaloisGroup A) : AlgebraicClosure A ≃ₐ[A] AlgebraicClosure A := σ

/-- **A continuous isomorphism of local fields preserves the residue cardinality.** PROVED. -/
theorem card_residue_eq (e : A ≃+* B) (he : Continuous e) :
    Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation A).integer) =
      Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation B).integer) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have _ : ValuativeExtension A B := ValuativeExtension.of_continuous_algebraMap he
  have hv : ∀ a : A, ValuativeRel.valuation B (e a) ≤ 1 ↔ ValuativeRel.valuation A a ≤ 1 :=
    fun a => by
      rw [show e a = algebraMap A B a from rfl, ← ValuativeExtension.mapValueGroupWithZero_valuation,
        ← map_one (ValuativeExtension.mapValueGroupWithZero A B)]
      exact ValuativeExtension.mapValueGroupWithZero_strictMono.le_iff_le
  have hmap : (ValuativeRel.valuation A).integer.map e.toRingHom =
      (ValuativeRel.valuation B).integer := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Valuation.mem_integer_iff _ _).2 ((hv x).2 ((Valuation.mem_integer_iff _ _).1 hx))
    · intro hy
      refine ⟨e.symm y, (Valuation.mem_integer_iff _ _).2 ((hv _).1 ?_), e.apply_symm_apply y⟩
      rw [e.apply_symm_apply]
      exact (Valuation.mem_integer_iff _ _).1 hy
  exact Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
    ((e.subringMap (s := (ValuativeRel.valuation A).integer)).trans
      (RingEquiv.subringCongr hmap))).toEquiv

/-- A Frobenius lift acts by `x ↦ x^q` on the generators `x^{q^f} = x` of `A^ur`. PROVED. -/
theorem frob_apply_gen {σ : Field.absoluteGaloisGroup A} (hσ : TauCeti.IsArithFrobeniusLift A σ)
    {x : AlgebraicClosure A} {f : ℕ} (hf : f ≠ 0)
    (hx : x ^ Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation A).integer) ^ f = x) :
    galAct σ x = x ^ Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation A).integer) := by
  set q := Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation A).integer)
  set R := IsLocalRing.ResidueField (ValuativeRel.valuation A).integer
  have _ : IsDomain R := Field.isDomain
  have _ : IsDomain (AlgebraicClosure A) := Field.isDomain
  have hp : Nat.Prime (ringChar R) := CharP.char_is_prime R (ringChar R)
  have hpq : ringChar R ∣ q := ringChar.dvd (by
    have : Fintype R := Fintype.ofFinite R
    show ((Nat.card R : ℕ) : R) = 0
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero R)
  have hq0 : q ≠ 0 := Nat.card_pos.ne'
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, zero_pow hq0]
  have hq1 : 1 ≤ q ^ f := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hq0)
  have hm : x ^ (q ^ f - 1) = 1 := by
    have h1 : x ^ (q ^ f - 1) * x = x := by rw [← pow_succ, Nat.sub_add_cancel hq1, hx]
    exact (mul_eq_right₀ hx0).1 h1
  have hcop : (q ^ f - 1).Coprime (ringChar R) := by
    refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hp.one_lt.ne' ?_)
    have h2 : ringChar R ∣ q ^ f := dvd_pow hpq hf
    have h3 := Nat.dvd_sub h2 h
    rwa [Nat.sub_sub_self hq1, Nat.dvd_one] at h3
  exact hσ.apply_of_pow_eq_one hcop hm

/-- **Characterization of Frobenius lifts on the generators of `A^ur`.** PROVED. -/
theorem isArithFrobeniusLift_of_gen {σ : Field.absoluteGaloisGroup A}
    (h : ∀ (x : AlgebraicClosure A) (f : ℕ), f ≠ 0 →
      x ^ Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation A).integer) ^ f = x →
        galAct σ x = x ^ Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation A).integer)) :
    TauCeti.IsArithFrobeniusLift A σ := by
  obtain ⟨σ₀, h₀⟩ := TauCeti.exists_isArithFrobeniusLift A
  rw [h₀.isArithFrobeniusLift_iff_inv_mul_mem, TauCeti.mem_inertiaSubgroup_iff]
  intro x hx
  have hle : Algebra.adjoin A {x : AlgebraicClosure A | ∃ f : ℕ, f ≠ 0 ∧
      x ^ Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation A).integer) ^ f = x} ≤
      AlgHom.equalizer (galAct σ).toAlgHom (galAct σ₀).toAlgHom :=
    Algebra.adjoin_le fun y ⟨f, hf, hy⟩ => (h y f hf hy).trans (frob_apply_gen h₀ hf hy).symm
  have hxa : x ∈ Algebra.adjoin A {x : AlgebraicClosure A | ∃ f : ℕ, f ≠ 0 ∧
      x ^ Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation A).integer) ^ f = x} := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun y _ => Algebra.IsAlgebraic.isAlgebraic y), IntermediateField.mem_toSubalgebra,
      ← TauCeti.maximalUnramifiedExtension_eq_adjoin]
    exact hx
  have hσx : galAct σ x = galAct σ₀ x := hle hxa
  show galAct (σ₀⁻¹ * σ) x = x
  rw [show galAct (σ₀⁻¹ * σ) x = (galAct σ₀).symm (galAct σ x) from rfl, hσx,
    AlgEquiv.symm_apply_apply]

end Generic

end A2Chain

open A2Chain

section Place

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  {v : HeightOneSpectrum (𝓞 K₁)} {w : HeightOneSpectrum (𝓞 K₂)} (hw : trPlace σ v = w)

/-- **`trGloc` maps arithmetic Frobenius lifts to arithmetic Frobenius lifts.** PROVED. -/
theorem trGloc_isArithFrobeniusLift (g : Gloc K₁ v)
    (hg : TauCeti.IsArithFrobeniusLift (v.adicCompletion K₁) g) :
    TauCeti.IsArithFrobeniusLift (w.adicCompletion K₂) (trGloc σ hw g) := by
  have hq := card_residue_eq (trCompl σ hw) (continuous_trCompl σ hw)
  refine isArithFrobeniusLift_of_gen fun y f hf hy => ?_
  have hx : ((trLocCl σ hw).symm y) ^
      Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation (v.adicCompletion K₁)).integer) ^ f =
        (trLocCl σ hw).symm y := by
    rw [hq, ← map_pow, hy]
  have h1 := frob_apply_gen hg hf hx
  have h2 := trGloc_apply σ hw g y
  show galAct (trGloc σ hw g) y = _
  refine h2.trans ?_
  erw [h1]
  rw [map_pow, RingEquiv.apply_symm_apply, hq]

open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (eUr resUr frobElt) in
/-- **The `Ẑ`-coordinate of the unramified quotient is transported**:
`e_w(res_w(trGloc g)) = e_v(res_v g)` (both continuous, trivial on inertia, and equal on a Frobenius
lift; the zpowers of a lift and inertia are dense). PROVED. -/
theorem eUr_resUr_trGloc (g : Gloc K₁ v) :
    eUr K₂ w (resUr K₂ w (trGloc σ hw g)) = eUr K₁ v (resUr K₁ v g) := by
  let F₁ : Gloc K₁ v →* _ := (eUr K₂ w).toMulEquiv.toMonoidHom.comp
    ((resUr K₂ w).toMonoidHom.comp (trGloc σ hw).toMulEquiv.toMonoidHom)
  let F₂ : Gloc K₁ v →* _ := (eUr K₁ v).toMulEquiv.toMonoidHom.comp (resUr K₁ v).toMonoidHom
  have hc₁ : Continuous F₁ :=
    (eUr K₂ w).continuous.comp ((resUr K₂ w).continuous.comp (trGloc σ hw).continuous)
  have hc₂ : Continuous F₂ := (eUr K₁ v).continuous.comp (resUr K₁ v).continuous
  obtain ⟨φ, hφ⟩ := TauCeti.exists_isArithFrobeniusLift (v.adicCompletion K₁)
  have hφH : φ ∈ MonoidHom.eqLocus F₁ F₂ := by
    show eUr K₂ w (resUr K₂ w (trGloc σ hw φ)) = eUr K₁ v (resUr K₁ v φ)
    rw [ZInQ.Manuscript.RC.Local.resUr_of_isArithFrobeniusLift
        (trGloc_isArithFrobeniusLift σ hw φ hφ),
      ZInQ.Manuscript.RC.Local.resUr_of_isArithFrobeniusLift hφ]
    simp only [frobElt, ContinuousMulEquiv.apply_symm_apply]
  have hIH : TauCeti.inertiaSubgroup (v.adicCompletion K₁) ≤ MonoidHom.eqLocus F₁ F₂ := by
    intro h hh
    have h1 := ZInQ.Manuscript.RC.Local.mem_inertia_iff_resUr.1 hh
    have h2 := ZInQ.Manuscript.RC.Local.mem_inertia_iff_resUr.1
      ((trGloc_mem_inertia_iff σ hw h).2 hh)
    show eUr K₂ w (resUr K₂ w (trGloc σ hw h)) = eUr K₁ v (resUr K₁ v h)
    rw [h1, h2, map_one, map_one]
  have hle : (Subgroup.zpowers φ ⊔ TauCeti.inertiaSubgroup (v.adicCompletion K₁)) ≤
      MonoidHom.eqLocus F₁ F₂ :=
    sup_le ((Subgroup.zpowers_le).2 hφH) hIH
  have hcl : IsClosed (MonoidHom.eqLocus F₁ F₂ : Set (Gloc K₁ v)) := isClosed_eq hc₁ hc₂
  have htop := Subgroup.topologicalClosure_minimal _ hle hcl
  rw [hφ.topologicalClosure_zpowers_sup_inertiaSubgroup] at htop
  exact htop (Subgroup.mem_top g)

end Place

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
