import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Theorem 5.3, Lane RC11-even: the length calculation of App E ¶8 that proves (K2), and (E.4a)

Source: Elliot's manuscript `diophantine_zq.tex`, ¶8 "Paying for the full global complex"
and the length calculation that follows it (tex lines 7256–7330). Fix a height-one prime
`𝔭` of `A = Λ[1/2]` and put `R = A_𝔭`. Every module below is already localized at `𝔭`.

* `Mj` is the degree-one module of the primitive `j_*` system. The freeness argument after
  (K15) gives `Mj ≃ R` (`e`), and `y = y_{2^∞}` is its class.
* `Mfull = H¹(C_{S,x})_𝔭` and `H2full = H²(C_{S,x})_𝔭` belong to the full global complex.
* `H2j = 𝐇²(Tχ)_𝔭`, and `loc : H2j → H2loc = 𝐇²_loc(Tχ)_𝔭` is the localization map, so
  `𝐇²_0 = ker loc` (K15).
* For each odd `q ∈ S`, `Hc2 q` is the degree-two cohomology of the (K16) cone.

The theorem `appE_K2` is the inequality (K2):
`ℓ_R H²(C_{S,x})_𝔭 ≤ ℓ_R (H¹(C_{S,x}) / A·F_E(Z_F)_x)_𝔭`.
Its hypotheses are, one each: the identification of degree-one modules by the (K16) cone,
the degree-two long exact sequence of the cone triangle, the cone's degree-two length
`v_𝔭(D_q)`, (K15), the factor `F_2` paying for `𝐇²_loc`, the values of `D_q` by prime type
and the factor `F_bad`, and (E.1). The index additivity used at tex 7301–7302 is proved here.
-/

namespace ZInQ.Manuscript.RC.Even

open Module

variable {R : Type*} [CommRing R]

section Index

/-- For `a ≠ 0` in a domain, `ℓ(R/(c a)) = ℓ(R/(c)) + ℓ(R/(a))`: the sequence
`0 → R/(c) →(·a) R/(c a) → R/(a) → 0` is exact. -/
theorem length_quotient_span_mul [IsDomain R] (c a : R) (ha : a ≠ 0) :
    length R (R ⧸ Ideal.span {c * a}) =
      length R (R ⧸ Ideal.span {c}) + length R (R ⧸ Ideal.span {a}) := by
  have hle : Ideal.span {c} ≤ Submodule.comap (LinearMap.mulRight R a) (Ideal.span {c * a}) := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, Ideal.mem_span_singleton]
    exact mul_dvd_mul_right (Ideal.mem_span_singleton.mp hx) a
  have hle' : Ideal.span {c * a} ≤ Ideal.span {a} :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left a c)
  let f : (R ⧸ Ideal.span {c}) →ₗ[R] (R ⧸ Ideal.span {c * a}) :=
    Submodule.mapQ _ _ (LinearMap.mulRight R a) hle
  let g : (R ⧸ Ideal.span {c * a}) →ₗ[R] (R ⧸ Ideal.span {a}) := Submodule.factor hle'
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton]
    have h1 : f (Submodule.Quotient.mk r) = Submodule.Quotient.mk (r * a) := rfl
    rw [Submodule.mkQ_apply, h1, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hx
    exact (mul_dvd_mul_iff_right ha).mp hx
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  have hfg : Function.Exact f g := by
    intro x
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ x
    have hgr : g (Submodule.Quotient.mk r) = Submodule.Quotient.mk r := rfl
    rw [Submodule.mkQ_apply, hgr, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨Submodule.Quotient.mk s, ?_⟩
      change Submodule.Quotient.mk (s * a) = Submodule.Quotient.mk (a * s)
      rw [mul_comm s a]
    · rintro ⟨w, hw⟩
      obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective _ w
      change Submodule.Quotient.mk (s * a) = Submodule.Quotient.mk r at hw
      rw [Submodule.Quotient.eq, Ideal.mem_span_singleton] at hw
      obtain ⟨u, hu⟩ := hw
      exact ⟨s - c * u, by linear_combination -hu⟩
  exact Module.length_eq_add_of_exact f g hf hg hfg

/-- A unit has colength zero. -/
theorem length_quotient_span_unit {u : R} (hu : IsUnit u) :
    length R (R ⧸ Ideal.span {u}) = 0 := by
  rw [Ideal.span_singleton_eq_top.mpr hu]
  exact Module.length_eq_zero

/-- Colength of a finite product of nonzero elements in a domain. -/
theorem length_quotient_span_prod [IsDomain R] {ι : Type*} (s : Finset ι) (E : ι → R)
    (hE : ∀ q ∈ s, E q ≠ 0) :
    length R (R ⧸ Ideal.span {∏ q ∈ s, E q}) = ∑ q ∈ s, length R (R ⧸ Ideal.span {E q}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact length_quotient_span_unit isUnit_one
  | insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, mul_comm,
      length_quotient_span_mul _ _ (hE q (Finset.mem_insert_self q s)),
      ih (fun r hr => hE r (Finset.mem_insert_of_mem hr)), add_comm]

/-- The quotient of a module isomorphic to `R` by the span of `y` is `R/(e y)`. -/
def quotientSpanEquiv {M : Type*} [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) (y : M) :
    (M ⧸ Submodule.span R {y}) ≃ₗ[R] (R ⧸ Ideal.span {e y}) :=
  Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_span, Set.image_singleton]
    rfl)

/-- **Index additivity** (tex 7301–7302): in a module isomorphic to `R` over a domain,
multiplying a nonzero class by a scalar adds the scalar's colength to its index. -/
theorem length_quotient_span_smul [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (c : R) (y : M) (hy : y ≠ 0) :
    length R (M ⧸ Submodule.span R {c • y}) =
      length R (R ⧸ Ideal.span {c}) + length R (M ⧸ Submodule.span R {y}) := by
  have hey : e y ≠ 0 := by
    intro h
    exact hy (e.injective (h.trans e.map_zero.symm))
  rw [(quotientSpanEquiv e (c • y)).length_eq, (quotientSpanEquiv e y).length_eq,
    LinearEquiv.map_smul, smul_eq_mul, length_quotient_span_mul c (e y) hey]

/-- A bijective linear map identifies the quotients by corresponding spans. -/
theorem length_quotient_span_map {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (hf : Function.Bijective f) (w : M) :
    length R (N ⧸ Submodule.span R {f w}) = length R (M ⧸ Submodule.span R {w}) := by
  let e := LinearEquiv.ofBijective f hf
  refine ((Submodule.Quotient.equiv _ _ e ?_).length_eq).symm
  rw [Submodule.map_span, Set.image_singleton]
  rfl

end Index

section Determinant

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Over a principal ideal domain, the cokernel of an injective endomorphism of a finite free
module has the colength of its determinant. (The proof follows Mathlib's
`Submodule.natAbs_det_equiv`, with length in place of cardinality.) -/
theorem length_cokernel_eq_length_quotient_det {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (φ : M →ₗ[R] M) (hφ : Function.Injective φ) :
    length R (M ⧸ LinearMap.range φ) = length R (R ⧸ Ideal.span {LinearMap.det φ}) := by
  classical
  let N := LinearMap.range φ
  let eN : M ≃ₗ[R] N := LinearEquiv.ofInjective φ hφ
  have h : Module.finrank R N = Module.finrank R M := eN.symm.finrank_eq
  let b := Module.Free.chooseBasis R M
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let ab := Submodule.smithNormalFormBotBasis b h
  have ab_eq := Submodule.smithNormalFormBotBasis_def b h
  let e' : M ≃ₗ[R] N := b'.equiv ab (Equiv.refl _)
  let f : M →ₗ[R] M := N.subtype ∘ₗ (e' : M →ₗ[R] N)
  have hφf : φ = N.subtype ∘ₗ (eN : M →ₗ[R] N) := by
    ext x
    rfl
  have hassoc : Associated (LinearMap.det φ) (LinearMap.det f) := by
    rw [hφf]
    exact LinearMap.associated_det_comp_equiv _ _ _
  have ha : ∀ i, f (b' i) = a i • b' i := by
    intro i
    change ((b'.equiv ab (Equiv.refl _) (b' i) : N) : M) = a i • b' i
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact ab_eq i
  have hdet : LinearMap.det f = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, ha, map_smul, Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc, hdet,
    length_quotient_span_prod _ a (fun i _ => Submodule.smithNormalFormCoeffs_ne_zero b h i),
    (Submodule.quotientEquivPiSpan N b h).length_eq, Module.length_pi_of_fintype]

end Determinant

section Cone

/-- The degree-one identification from the cone (tex 7316–7317): in the long exact
sequence `H⁰(cone) → Mj → Mfull → H¹(cone)`, vanishing cone cohomology in degrees zero and
one makes `Mj → Mfull` bijective. -/
theorem bijective_of_cone_vanishing {H0c Mj Mfull H1c : Type*} [AddCommGroup H0c] [Module R H0c]
    [AddCommGroup Mj] [Module R Mj] [AddCommGroup Mfull] [Module R Mfull] [AddCommGroup H1c]
    [Module R H1c] (d₀ : H0c →ₗ[R] Mj) (f₁ : Mj →ₗ[R] Mfull) (π₁ : Mfull →ₗ[R] H1c)
    (h₀ : Function.Exact d₀ f₁) (h₁ : Function.Exact f₁ π₁) [Subsingleton H0c]
    [Subsingleton H1c] : Function.Bijective f₁ := by
  refine ⟨?_, fun w => (h₁ w).mp (Subsingleton.elim _ _)⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨u, rfl⟩ := (h₀ x).mp hx
  rw [Subsingleton.elim u 0, map_zero]
  exact Submodule.zero_mem _

end Cone

section K2

/-- The type of an odd prime of `S` in the length calculation (tex 7322–7324, 7291–7297). -/
inductive OddPrimeType
  /-- a good prime ramified in the constituent: `D_q = 1` -/
  | activeGood
  /-- a good prime unramified in the constituent (a prime of `F/d`): `D_q = E_q(χ)` -/
  | inactiveGood
  /-- an old bad prime: paid by `F_bad` -/
  | oldBad
  deriving DecidableEq

/-- **(K2) from the length calculation of App E ¶8** (tex 7306–7330). -/
theorem appE_K2 [IsDomain R]
    {Mj Mfull H2j H2full H2loc : Type*}
    [AddCommGroup Mj] [Module R Mj] [AddCommGroup Mfull] [Module R Mfull]
    [AddCommGroup H2j] [Module R H2j] [AddCommGroup H2full] [Module R H2full]
    [AddCommGroup H2loc] [Module R H2loc]
    {ι : Type*} [Fintype ι] {Hc2 : ι → Type*} [∀ q, AddCommGroup (Hc2 q)] [∀ q, Module R (Hc2 q)]
    -- the freeness argument: the degree-one `j_*` module is free of rank one
    (e : Mj ≃ₗ[R] R) (y : Mj) (hy : y ≠ 0)
    -- (K16), degree one: the cone identifies `Mj` with the full degree-one module
    (f₁ : Mj →ₗ[R] Mfull) (hf₁ : Function.Bijective f₁)
    -- (K16), degree two: the long exact sequence of the cone triangle
    (f₂ : H2j →ₗ[R] H2full) (c₂ : H2full →ₗ[R] (∀ q, Hc2 q)) (hex : Function.Exact f₂ c₂)
    -- (K16): the cone at `q` contributes degree-two length `v_𝔭(D_q)`
    (D : ι → R) (hK16 : ∀ q, length R (Hc2 q) = length R (R ⧸ Ideal.span {D q}))
    -- (K15): `𝐇²_0 = ker(𝐇² → 𝐇²_loc)` has length at most `ℓ(A_𝔭/J_𝔭)`, `J_𝔭 = (e y)`
    (loc : H2j →ₗ[R] H2loc)
    (hK15 : length R (LinearMap.ker loc) ≤ length R (R ⧸ Ideal.span {e y}))
    -- `F_2` pays for `𝐇²_loc`
    (F₂ : R) (hF₂ : length R H2loc ≤ length R (R ⧸ Ideal.span {F₂}))
    -- the determinants by prime type, and `F_bad`
    (type : ι → OddPrimeType) (E : ι → R)
    (hactive : ∀ q, type q = .activeGood → IsUnit (D q))
    (hinactive : ∀ q, type q = .inactiveGood → D q = E q)
    (hE0 : ∀ q, type q = .inactiveGood → E q ≠ 0)
    (Fbad : R) (hFbad0 : Fbad ≠ 0)
    (hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
      length R (R ⧸ Ideal.span {D q}) ≤ length R (R ⧸ Ideal.span {Fbad}))
    -- (E.1): `F_E(Z_F)_x = F_E Q_χ y` with `F_E = F_2 F_bad`, `Q_χ = ∏_{q | F/d} E_q(χ)`
    (z : Mfull)
    (hE1 : z = f₁ ((F₂ * Fbad *
      ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y)) :
    length R H2full ≤ length R (Mfull ⧸ Submodule.span R {z}) := by
  classical
  set inact := Finset.univ.filter (fun q => type q = .inactiveGood) with hinact
  set bad := Finset.univ.filter (fun q => type q = .oldBad) with hbad
  set act := Finset.univ.filter (fun q => type q = .activeGood) with hact
  set Q := ∏ q ∈ inact, E q with hQ
  -- step 1: the degree-two long exact sequence
  have h2full : length R H2full ≤ length R H2j + ∑ q, length R (Hc2 q) := by
    rw [Module.length_eq_add_of_exact (LinearMap.ker c₂).subtype (LinearMap.ker c₂).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)]
    refine add_le_add ?_ ?_
    · have hk : LinearMap.ker c₂ = LinearMap.range f₂ := (LinearMap.exact_iff.mp hex)
      rw [hk]
      exact Module.length_le_of_surjective f₂.rangeRestrict f₂.surjective_rangeRestrict
    · rw [← Module.length_pi_of_fintype R Hc2]
      exact Module.length_le_of_injective
        ((LinearMap.ker c₂).liftQ c₂ le_rfl) (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  -- step 2: `𝐇²/𝐇²_0` injects into `𝐇²_loc`
  have h2j : length R H2j ≤ length R (LinearMap.ker loc) + length R H2loc := by
    rw [Module.length_eq_add_of_exact (LinearMap.ker loc).subtype (LinearMap.ker loc).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)]
    refine add_le_add le_rfl ?_
    exact Module.length_le_of_injective
      ((LinearMap.ker loc).liftQ loc le_rfl) (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  -- step 3: the cone lengths by prime type
  have hsplit : ∑ q, length R (Hc2 q) = ∑ q ∈ act, length R (R ⧸ Ideal.span {D q}) +
      ∑ q ∈ inact, length R (R ⧸ Ideal.span {D q}) + ∑ q ∈ bad, length R (R ⧸ Ideal.span {D q}) := by
    simp_rw [hK16]
    have hpart : (Finset.univ : Finset ι) = act ∪ inact ∪ bad := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, act, inact, bad,
        true_iff]
      cases type q <;> simp
    rw [hpart, Finset.sum_union, Finset.sum_union]
    · rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, act, inact] at h1 h2
      rw [h1] at h2
      exact OddPrimeType.noConfusion h2
    · rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, act, inact,
        bad] at h1 h2
      rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> exact OddPrimeType.noConfusion h2
  have hactive0 : ∑ q ∈ act, length R (R ⧸ Ideal.span {D q}) = 0 := by
    refine Finset.sum_eq_zero (fun q hq => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, act] at hq
    exact length_quotient_span_unit (hactive q hq)
  have hinact : ∑ q ∈ inact, length R (R ⧸ Ideal.span {D q}) = length R (R ⧸ Ideal.span {Q}) := by
    rw [hQ, length_quotient_span_prod inact E (fun q hq => hE0 q (by
      simpa [inact] using hq))]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [hinactive q (by simpa [inact] using hq)]
  have hcone : ∑ q, length R (Hc2 q) ≤
      length R (R ⧸ Ideal.span {Q}) + length R (R ⧸ Ideal.span {Fbad}) := by
    rw [hsplit, hactive0, zero_add, hinact]
    exact add_le_add le_rfl hFbad
  -- step 4: the index of `F_E(Z_F)_x`
  have hQ0 : Q ≠ 0 := by
    rw [hQ, Finset.prod_ne_zero_iff]
    intro q hq
    exact hE0 q (by simpa [inact] using hq)
  have hindex : length R (Mfull ⧸ Submodule.span R {z}) =
      length R (R ⧸ Ideal.span {F₂}) + length R (R ⧸ Ideal.span {Fbad}) +
        length R (R ⧸ Ideal.span {Q}) + length R (R ⧸ Ideal.span {e y}) := by
    rw [hE1, length_quotient_span_map f₁ hf₁, length_quotient_span_smul e _ y hy,
      length_quotient_span_mul _ _ hQ0, length_quotient_span_mul _ _ hFbad0,
      (quotientSpanEquiv e y).length_eq]
  -- combine
  rw [hindex]
  calc length R H2full ≤ length R H2j + ∑ q, length R (Hc2 q) := h2full
    _ ≤ (length R (LinearMap.ker loc) + length R H2loc) +
        (length R (R ⧸ Ideal.span {Q}) + length R (R ⧸ Ideal.span {Fbad})) :=
      add_le_add h2j hcone
    _ ≤ (length R (R ⧸ Ideal.span {e y}) + length R (R ⧸ Ideal.span {F₂})) +
        (length R (R ⧸ Ideal.span {Q}) + length R (R ⧸ Ideal.span {Fbad})) :=
      add_le_add (add_le_add hK15 hF₂) le_rfl
    _ = length R (R ⧸ Ideal.span {F₂}) + length R (R ⧸ Ideal.span {Fbad}) +
        length R (R ⧸ Ideal.span {Q}) + length R (R ⧸ Ideal.span {e y}) := by
      ring

/-- **(K2) from the length calculation of App E ¶8, with the (K16) cone in the manuscript's
form** (tex 7256–7268, 7306–7330). At each odd `q ∈ S` the cone from `j_*` to full cochains
is `[W_q → W_q]` in degrees `(1, 2)`, with map `φ q` (the localization of
`1 - σ_q⁻¹ Fr_{W_q}` on `W_q ⊗ A`) injective after localization, and `D_q = det (φ q)`.
Its degree-zero cohomology is zero, its degree-one cohomology is `ker (φ q) = 0`, and its
degree-two cohomology is `coker (φ q)`, of length `v_𝔭(D_q)`. -/
theorem appE_K2_of_cone [IsDomain R] [IsPrincipalIdealRing R]
    {Mj Mfull H2j H2full H2loc : Type*}
    [AddCommGroup Mj] [Module R Mj] [AddCommGroup Mfull] [Module R Mfull]
    [AddCommGroup H2j] [Module R H2j] [AddCommGroup H2full] [Module R H2full]
    [AddCommGroup H2loc] [Module R H2loc]
    {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ q, AddCommGroup (W q)] [∀ q, Module R (W q)]
    [∀ q, Module.Free R (W q)] [∀ q, Module.Finite R (W q)]
    -- (K16): the cone `[W_q → W_q]`, injective after localization
    (φ : ∀ q, W q →ₗ[R] W q) (hφ : ∀ q, Function.Injective (φ q))
    -- the freeness argument
    (e : Mj ≃ₗ[R] R) (y : Mj) (hy : y ≠ 0)
    -- long exact sequence of `j_* → full → ⊕_q cone_q`, degree one: exactness at `Mj`
    -- (the cone has no degree-zero term) and at `Mfull`
    (f₁ : Mj →ₗ[R] Mfull) (hf₁ : Function.Injective f₁)
    (π₁ : Mfull →ₗ[R] (∀ q, LinearMap.ker (φ q))) (h₁ : Function.Exact f₁ π₁)
    -- long exact sequence, degree two
    (f₂ : H2j →ₗ[R] H2full) (c₂ : H2full →ₗ[R] (∀ q, W q ⧸ LinearMap.range (φ q)))
    (hex : Function.Exact f₂ c₂)
    -- (K15)
    (loc : H2j →ₗ[R] H2loc)
    (hK15 : length R (LinearMap.ker loc) ≤ length R (R ⧸ Ideal.span {e y}))
    -- `F_2` pays for `𝐇²_loc`
    (F₂ : R) (hF₂ : length R H2loc ≤ length R (R ⧸ Ideal.span {F₂}))
    -- the determinants by prime type, and `F_bad`
    (type : ι → OddPrimeType) (E : ι → R)
    (hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (φ q)))
    (hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (φ q) = E q)
    (hE0 : ∀ q, type q = .inactiveGood → E q ≠ 0)
    (Fbad : R) (hFbad0 : Fbad ≠ 0)
    (hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
      length R (R ⧸ Ideal.span {LinearMap.det (φ q)}) ≤ length R (R ⧸ Ideal.span {Fbad}))
    -- (E.1)
    (z : Mfull)
    (hE1 : z = f₁ ((F₂ * Fbad *
      ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y)) :
    length R H2full ≤ length R (Mfull ⧸ Submodule.span R {z}) := by
  have hsub : ∀ v : (∀ q, LinearMap.ker (φ q)), v = 0 := fun v => funext fun q =>
    Subtype.ext (hφ q (((LinearMap.mem_ker).mp (v q).2).trans (map_zero _).symm))
  have hbij : Function.Bijective f₁ := ⟨hf₁, fun w => (h₁ w).mp (hsub _)⟩
  exact appE_K2 e y hy f₁ hbij f₂ c₂ hex (fun q => LinearMap.det (φ q))
    (fun q => length_cokernel_eq_length_quotient_det (φ q) (hφ q)) loc hK15 F₂ hF₂ type E
    hactive hinactive hE0 Fbad hFbad0 hFbad z hE1

end K2

section E4a

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- Over a DVR, the colength of a nonzero element is its valuation. (The proof is that of the
repository's `length_quotient_dvr` in `RC/Even/Membership.lean`.) -/
theorem length_quotient_eq_addVal {α : R} (hα : α ≠ 0) :
    length R (R ⧸ Ideal.span {α}) = IsDiscreteValuationRing.addVal R α := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hα hϖ
  rw [IsDiscreteValuationRing.addVal_def' u hϖ n, Ideal.span_singleton_mul_left_unit u.isUnit,
    ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

theorem addVal_ne_top' {α : R} (hα : α ≠ 0) : IsDiscreteValuationRing.addVal R α ≠ ⊤ :=
  fun h => hα (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)

/-- The torsion cokernel of the free model: `ℓ_R H² = Σ_i v(a_i)` over the Smith coefficients of
the degree-two differential (tex 7578–7581). -/
theorem length_coker_eq_sum_addVal {F1 F2 : Type*} [AddCommGroup F1] [Module R F1]
    [AddCommGroup F2] [Module R F2] (d : F1 →ₗ[R] F2) {κ : Type*} [Fintype κ]
    (bF : Basis κ R F2) (hd : Module.finrank R (LinearMap.range d) = Module.finrank R F2) :
    length R (F2 ⧸ LinearMap.range d) =
      ∑ i, IsDiscreteValuationRing.addVal R (Submodule.smithNormalFormCoeffs bF hd i) := by
  rw [(Submodule.quotientEquivPiSpan _ bF hd).length_eq, Module.length_pi_of_fintype]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact length_quotient_eq_addVal (Submodule.smithNormalFormCoeffs_ne_zero bF hd i)

/-- **(E.4a) from the length calculation of ¶8** (tex 7545–7589). Over the DVR `R = A_𝔭`, let
`[F¹ →d F²]` be a finite free model of `C^+_x ⊗ R` in degrees `(1, 2)`, so that
`H²(C^+_x ⊗ R) = H²(C_{S,x} ⊗ R) = coker d` is torsion, and let `a i` be the nonzero Smith
entries of `d`. Write `z = α e` in the free rank-one degree-one module, with
`α = F_2 F_bad Q_χ (e y)` by (E.1). If `v_𝔭(u_x) = v(α) − Σ_i v(a_i)`, which is the inverse
determinant lattice statement of tex 7578–7583, then
`v_𝔭(u_x) = ℓ_R(H¹/Rz) − ℓ_R H² ≥ 0`, with (K2) supplied by `appE_K2_of_cone`. -/
theorem appE_E4a_of_cone
    {Mj Mfull H2j H2full H2loc : Type*}
    [AddCommGroup Mj] [Module R Mj] [AddCommGroup Mfull] [Module R Mfull]
    [AddCommGroup H2j] [Module R H2j] [AddCommGroup H2full] [Module R H2full]
    [AddCommGroup H2loc] [Module R H2loc]
    {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ q, AddCommGroup (W q)] [∀ q, Module R (W q)]
    [∀ q, Module.Free R (W q)] [∀ q, Module.Finite R (W q)]
    (φ : ∀ q, W q →ₗ[R] W q) (hφ : ∀ q, Function.Injective (φ q))
    (e : Mj ≃ₗ[R] R) (y : Mj) (hy : y ≠ 0)
    (f₁ : Mj →ₗ[R] Mfull) (hf₁ : Function.Injective f₁)
    (π₁ : Mfull →ₗ[R] (∀ q, LinearMap.ker (φ q))) (h₁ : Function.Exact f₁ π₁)
    (f₂ : H2j →ₗ[R] H2full) (c₂ : H2full →ₗ[R] (∀ q, W q ⧸ LinearMap.range (φ q)))
    (hex : Function.Exact f₂ c₂)
    (loc : H2j →ₗ[R] H2loc)
    (hK15 : length R (LinearMap.ker loc) ≤ length R (R ⧸ Ideal.span {e y}))
    (F₂ : R) (hF₂0 : F₂ ≠ 0) (hF₂ : length R H2loc ≤ length R (R ⧸ Ideal.span {F₂}))
    (type : ι → OddPrimeType) (E : ι → R)
    (hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (φ q)))
    (hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (φ q) = E q)
    (hE0 : ∀ q, type q = .inactiveGood → E q ≠ 0)
    (Fbad : R) (hFbad0 : Fbad ≠ 0)
    (hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
      length R (R ⧸ Ideal.span {LinearMap.det (φ q)}) ≤ length R (R ⧸ Ideal.span {Fbad}))
    (z : Mfull)
    (hE1 : z = f₁ ((F₂ * Fbad *
      ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y))
    -- the free model of `C^+_x ⊗ R`
    {F1 F2 : Type*} [AddCommGroup F1] [Module R F1] [AddCommGroup F2] [Module R F2]
    (d : F1 →ₗ[R] F2) {κ : Type*} [Fintype κ] (bF : Basis κ R F2)
    (hd : Module.finrank R (LinearMap.range d) = Module.finrank R F2)
    (eH2 : H2full ≃ₗ[R] (F2 ⧸ LinearMap.range d))
    -- the determinant identity of (E.4)
    (vu : ℤ)
    (hu : vu = ((IsDiscreteValuationRing.addVal R ((F₂ * Fbad *
        ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) * e y)).toNat : ℤ) -
      ∑ i, ((IsDiscreteValuationRing.addVal R (Submodule.smithNormalFormCoeffs bF hd i)).toNat : ℤ)) :
    vu = ((length R (Mfull ⧸ Submodule.span R {z})).toNat : ℤ) - ((length R H2full).toNat : ℤ) ∧
      0 ≤ vu := by
  classical
  set c := F₂ * Fbad * ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q with hc
  have hK2 := appE_K2_of_cone φ hφ e y hy f₁ hf₁ π₁ h₁ f₂ c₂ hex loc hK15 F₂ hF₂ type E
    hactive hinactive hE0 Fbad hFbad0 hFbad z hE1
  have hsub : ∀ v : (∀ q, LinearMap.ker (φ q)), v = 0 := fun v => funext fun q =>
    Subtype.ext (hφ q (((LinearMap.mem_ker).mp (v q).2).trans (map_zero _).symm))
  have hbij : Function.Bijective f₁ := ⟨hf₁, fun w => (h₁ w).mp (hsub _)⟩
  have hey : e y ≠ 0 := fun h => hy (e.injective (h.trans e.map_zero.symm))
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (mul_ne_zero hF₂0 hFbad0) ?_
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    exact hE0 q (by simpa using hq)
  have hα0 : c * e y ≠ 0 := mul_ne_zero hc0 hey
  -- the index of `z` is `v(α)`
  have hquot : length R (Mfull ⧸ Submodule.span R {z}) =
      IsDiscreteValuationRing.addVal R (c * e y) := by
    rw [hE1, length_quotient_span_map f₁ hbij, (quotientSpanEquiv e (c • y)).length_eq,
      LinearEquiv.map_smul, smul_eq_mul, length_quotient_eq_addVal hα0]
  -- the degree-two length is the sum of the Smith valuations
  have hsmith : length R H2full =
      ∑ i, IsDiscreteValuationRing.addVal R (Submodule.smithNormalFormCoeffs bF hd i) := by
    rw [eH2.length_eq, length_coker_eq_sum_addVal d bF hd]
  -- pass to natural numbers
  set A := (IsDiscreteValuationRing.addVal R (c * e y)).toNat with hA
  set S := ∑ i, (IsDiscreteValuationRing.addVal R (Submodule.smithNormalFormCoeffs bF hd i)).toNat
    with hS
  have hAcoe : IsDiscreteValuationRing.addVal R (c * e y) = (A : ℕ∞) :=
    (ENat.natCast_toNat (addVal_ne_top' hα0)).symm
  have hScoe : ∑ i, IsDiscreteValuationRing.addVal R (Submodule.smithNormalFormCoeffs bF hd i) =
      (S : ℕ∞) := by
    rw [hS, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (ENat.natCast_toNat (addVal_ne_top' (Submodule.smithNormalFormCoeffs_ne_zero bF hd i))).symm
  have hle : S ≤ A := by
    have := hK2
    rw [hsmith, hquot, hAcoe, hScoe] at this
    exact_mod_cast this
  have hq' : (length R (Mfull ⧸ Submodule.span R {z})).toNat = A := by
    rw [hquot, hAcoe, ENat.toNat_natCast]
  have hs' : (length R H2full).toNat = S := by
    rw [hsmith, hScoe, ENat.toNat_natCast]
  have hu' : vu = (A : ℤ) - (S : ℤ) := by
    rw [hu, hA, hS, Nat.cast_sum]
  rw [hq', hs']
  exact ⟨hu', by rw [hu']; exact sub_nonneg.mpr (by exact_mod_cast hle)⟩

end E4a

end ZInQ.Manuscript.RC.Even
