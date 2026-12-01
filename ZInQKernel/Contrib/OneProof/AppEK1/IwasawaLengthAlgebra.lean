import Mathlib

/-!
# Lengths at a prime, valuations and indices: the algebra of (K2)

For a commutative ring `R` and a prime `𝔭`, write `ℓ_𝔭(M) = ℓ_{R_𝔭}(M_𝔭)` (`lenAt`),
`v_𝔭(a) = ℓ_{R_𝔭}(R_𝔭/a)` (`ordAt`) and `ind_𝔭(y) = ℓ_𝔭(M/Ry)` (`indAt`). This file proves the
length bookkeeping used in the proof of (K2) (manuscript tex 7314–7343):

* `ℓ_𝔭(M) ≤ ℓ_𝔭(⋂_{v ∈ T} ker f_v) + Σ_{v ∈ T} ℓ_𝔭(N_v)` (`lenAt_le_iInf_ker_add`), from exactness
  of localization;
* at a prime of positive height of a domain, `R_𝔭` has infinite length
  (`length_localization_eq_top`) and `v_𝔭(ab) = v_𝔭(a) + v_𝔭(b)` (`ordAt_mul`);
* if `M_𝔭 ≅ R_𝔭` is the localization of a global `h : M → R` (`LocFreeDual`), then
  `ind_𝔭(y) = v_𝔭(h y)` and `ind_𝔭(a y) = v_𝔭(a) + ind_𝔭(y)` (`indAt_eq_ordAt`, `indAt_smul`);
* `ℓ(R_𝔭/J_𝔭) ≤ v_𝔭(x)` for `x ∈ J` (`length_quot_map_le_ordAt`);
* the rational comparison `M_𝔭 ≅ (ℚ ⊗_ℤ M)_𝔭` when no nonzero integer lies in `𝔭`
  (`bijective_ratLoc`), and the transport of indices along such maps (`indAt_eq_of_bijective`);
* the assembled inequality `k2_core`.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open scoped TensorProduct

section Lengths

variable {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime]


/-- `ℓ_{R_𝔭}(M_𝔭)`, the length of the localization at `𝔭`. -/
abbrev lenAt (M : Type) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl M)

/-- `v_𝔭(a) = ℓ_{R_𝔭}(R_𝔭/a)`. -/
abbrev ordAt (a : R) : ℕ∞ :=
  Module.length (Localization.AtPrime p)
    (Localization.AtPrime p ⧸ Ideal.span {algebraMap R (Localization.AtPrime p) a})

/-- `ind_𝔭(y) = ℓ_{R_𝔭}((M / R y)_𝔭)`. -/
abbrev indAt {M : Type} [AddCommGroup M] [Module R M] (y : M) : ℕ∞ :=
  lenAt p (M ⧸ Submodule.span R {y})

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Any localization of `M` at `𝔭` computes `ℓ_{R_𝔭}(M_𝔭)`. -/
theorem lenAt_eq_of_isLocalizedModule {N : Type} [AddCommGroup N] [Module R N] [Module (Localization.AtPrime p) N]
    [IsScalarTower R (Localization.AtPrime p) N] (f : M →ₗ[R] N) [IsLocalizedModule p.primeCompl f] :
    lenAt p M = Module.length (Localization.AtPrime p) N :=
  ((IsLocalizedModule.iso p.primeCompl f).extendScalarsOfIsLocalization p.primeCompl (Localization.AtPrime p)).length_eq

/-- `(M / M')_𝔭 = M_𝔭 / M'_𝔭`. -/
theorem lenAt_quot (M' : Submodule R M) :
    lenAt p (M ⧸ M') = Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl M ⧸
      M'.localized' (Localization.AtPrime p) p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)) :=
  lenAt_eq_of_isLocalizedModule p (M'.toLocalizedQuotient' (Localization.AtPrime p) p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M))

/-- A map whose localization is injective. -/
theorem lenAt_le_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    lenAt p M ≤ lenAt p N :=
  Module.length_le_of_injective _ (LocalizedModule.map_injective p.primeCompl f hf)

theorem lenAt_le_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    lenAt p N ≤ lenAt p M :=
  Module.length_le_of_surjective _ (LocalizedModule.map_surjective p.primeCompl f hf)

/-- A map whose localization is bijective preserves `ℓ_𝔭`. -/
theorem lenAt_eq_of_bijective (f : M →ₗ[R] N)
    (hf : Function.Bijective (LocalizedModule.map p.primeCompl f)) : lenAt p M = lenAt p N :=
  (LinearEquiv.ofBijective _ hf).length_eq

/-- **Additivity along a kernel**: `ℓ_𝔭(M) ≤ ℓ_𝔭(ker f) + ℓ_𝔭(N)`. -/
theorem lenAt_le_ker_add (f : M →ₗ[R] N) :
    lenAt p M ≤ lenAt p (LinearMap.ker f) + lenAt p N := by
  set g := LocalizedModule.map p.primeCompl f
  set ι := LocalizedModule.map p.primeCompl (LinearMap.ker f).subtype
  have hι : Function.Injective ι :=
    LocalizedModule.map_injective p.primeCompl _ (Submodule.injective_subtype _)
  have hex : Function.Exact ι g := by
    have := LocalizedModule.map_exact p.primeCompl (LinearMap.ker f).subtype f
      (LinearMap.exact_subtype_ker_map f)
    exact this
  have hlen := Module.length_eq_add_of_exact ι (LinearMap.rangeRestrict g) hι
    (LinearMap.surjective_rangeRestrict g) (by
      intro x
      rw [← hex x]
      constructor
      · intro h
        have := congrArg Subtype.val h
        simpa using this
      · intro h
        exact Subtype.ext (by simpa using h))
  unfold lenAt
  rw [hlen]
  gcongr
  exact Module.length_le_of_injective _ (Submodule.injective_subtype _)


/-- `ℓ_𝔭(M) = ℓ_𝔭(⊤)`. -/
theorem lenAt_top : lenAt p (⊤ : Submodule R M) = lenAt p M :=
  le_antisymm (lenAt_le_of_injective p _ (Submodule.injective_subtype _))
    (lenAt_le_of_injective p (Submodule.topEquiv (R := R) (M := M)).symm.toLinearMap
      (Submodule.topEquiv (R := R) (M := M)).symm.injective)

/-- **Finitely many localizations**: `ℓ_𝔭(M) ≤ ℓ_𝔭(⋂_{v ∈ T} ker f_v) + Σ_{v ∈ T} ℓ_𝔭(N_v)`. -/
theorem lenAt_le_iInf_ker_add {ι : Type} [DecidableEq ι] (N : ι → Type) [∀ v, AddCommGroup (N v)]
    [∀ v, Module R (N v)] (f : ∀ v, M →ₗ[R] N v) (T : Finset ι) :
    lenAt p M ≤ lenAt p (⨅ v ∈ T, LinearMap.ker (f v) : Submodule R M) +
      ∑ v ∈ T, lenAt p (N v) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    rw [show (⨅ v ∈ (∅ : Finset ι), LinearMap.ker (f v)) = (⊤ : Submodule R M) by simp]
    exact (lenAt_top p (M := M)).ge
  | insert a T haT ih =>
    rw [Finset.sum_insert haT, Finset.iInf_insert]
    set K : Submodule R M := ⨅ v ∈ T, LinearMap.ker (f v)
    have h1 := lenAt_le_ker_add p ((f a).domRestrict K)
    have h2 : lenAt p (LinearMap.ker ((f a).domRestrict K)) ≤
        lenAt p (LinearMap.ker (f a) ⊓ K : Submodule R M) := by
      refine lenAt_le_of_injective p
        ((K.subtype ∘ₗ (LinearMap.ker ((f a).domRestrict K)).subtype).codRestrict _ fun c => ?_)
        fun x y hxy => ?_
      · refine ⟨?_, (c : K).2⟩
        have := c.2
        rw [LinearMap.mem_ker] at this
        exact LinearMap.mem_ker.mpr this
      · have := congrArg Subtype.val hxy
        exact Subtype.ext (Subtype.ext this)
    calc lenAt p M ≤ lenAt p K + ∑ v ∈ T, lenAt p (N v) := ih
      _ ≤ (lenAt p (LinearMap.ker (f a) ⊓ K : Submodule R M) + lenAt p (N a)) +
          ∑ v ∈ T, lenAt p (N v) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring

/-- A map whose localization is bijective, and generators related by units, give the same index. -/
theorem indAt_eq_of_bijective (f : M →ₗ[R] N)
    (hf : Function.Bijective (LocalizedModule.map p.primeCompl f)) (z : M) (w : N)
    (s s' : p.primeCompl) (hw : (s : R) • w = (s' : R) • f z) : indAt p z = indAt p w := by
  unfold indAt
  rw [lenAt_quot, lenAt_quot, Submodule.localized'_span, Submodule.localized'_span,
    Set.image_singleton, Set.image_singleton]
  let e := LinearEquiv.ofBijective _ hf
  refine (Submodule.Quotient.equiv _ _ e ?_).length_eq
  rw [Submodule.map_span, Set.image_singleton]
  change Submodule.span (Localization.AtPrime p) {LocalizedModule.map p.primeCompl f (LocalizedModule.mk z 1)} =
    Submodule.span (Localization.AtPrime p) {LocalizedModule.mk w 1}
  rw [LocalizedModule.map_mk]
  have e1 : (Localization.mk (s' : R) s : Localization.AtPrime p) • LocalizedModule.mk (f z) (1 : p.primeCompl) =
      LocalizedModule.mk w 1 := by
    rw [LocalizedModule.mk_smul_mk, mul_one, ← hw]
    exact LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def]⟩
  have e2 : (Localization.mk (s : R) s' : Localization.AtPrime p) • LocalizedModule.mk w (1 : p.primeCompl) =
      LocalizedModule.mk (f z) 1 := by
    rw [LocalizedModule.mk_smul_mk, mul_one, hw]
    exact LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def]⟩
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, ← e2]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, ← e1]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The rational comparison: `M_𝔭 ≅ (ℚ ⊗_ℤ M)_𝔭` when every nonzero integer lies outside `𝔭`. -/
theorem bijective_ratLoc (hp : ∀ n : ℕ, n ≠ 0 → (n : R) ∉ p) [Module R (ℚ ⊗[ℤ] M)]
    (ι : M →ₗ[R] ℚ ⊗[ℤ] M) (hι : ∀ m, ι m = (1 : ℚ) ⊗ₜ[ℤ] m) :
    Function.Bijective (LocalizedModule.map p.primeCompl ι) := by
  have hmem : ∀ c : ℤ, c ≠ 0 → ((c.natAbs ^ 2 : ℕ) : R) ∈ p.primeCompl := fun c hc =>
    hp _ (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hc))
  have hsq : ∀ c : ℤ, ((c.natAbs ^ 2 : ℕ) : ℤ) = c * c := fun c => by
    rw [Nat.cast_pow, Int.natAbs_sq, sq]
  have hnat : ∀ (c : ℤ) {X : Type} [AddCommGroup X] [Module R X] (x : X),
      ((c.natAbs ^ 2 : ℕ) : R) • x = c • c • x := fun c X _ _ x => by
    rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul, hsq, mul_smul]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using LocalizedModule.induction_on with
    | h m s =>
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : p.primeCompl),
        LocalizedModule.mk_eq] at hx
      obtain ⟨u, hu⟩ := hx
      have hu' : ι ((u : R) • m) = 0 := by
        rw [map_smul]
        simpa [Submonoid.smul_def] using hu
      have h0 : TensorProduct.mk ℤ ℚ M 1 ((u : R) • m) = TensorProduct.mk ℤ ℚ M 1 0 := by
        rw [TensorProduct.mk_apply, TensorProduct.mk_apply, TensorProduct.tmul_zero, ← hι, hu']
      obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ) h0
      have hc0 : (c : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero c
      rw [smul_zero] at hc
      change (c : ℤ) • ((u : R) • m) = 0 at hc
      rw [← LocalizedModule.zero_mk (1 : p.primeCompl), LocalizedModule.mk_eq]
      refine ⟨⟨_, hmem _ hc0⟩ * u, ?_⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def, mul_smul]
      change ((c.1.natAbs ^ 2 : ℕ) : R) • (u : R) • m = 0
      rw [hnat, hc, smul_zero]
  · intro y
    induction y using LocalizedModule.induction_on with
    | h t s =>
      obtain ⟨⟨m, c⟩, hc⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) t
      have hc0 : (c : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero c
      refine ⟨LocalizedModule.mk ((c : ℤ) • m) (⟨_, hmem _ hc0⟩ * s), ?_⟩
      rw [LocalizedModule.map_mk, hι, ← LocalizedModule.mk_cancel_common_left ⟨_, hmem _ hc0⟩ s t]
      congr 1
      rw [Submonoid.smul_def]
      change _ = ((c.1.natAbs ^ 2 : ℕ) : R) • t
      rw [hnat]
      have : (c : ℤ) • t = (1 : ℚ) ⊗ₜ[ℤ] m := hc
      rw [this, TensorProduct.tmul_smul]

/-- At a prime of positive height, `R_𝔭` has infinite length over itself. -/
theorem length_localization_eq_top (hp : p.height ≠ 0) : Module.length (Localization.AtPrime p) (Localization.AtPrime p) = ⊤ := by
  by_contra hfin
  have hart : IsArtinianRing (Localization.AtPrime p) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hfin)).2
  obtain ⟨q, hq, hqp⟩ : ∃ q : Ideal R, q.IsPrime ∧ q < p := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    apply hp
    have : p.height ≤ (0 : ℕ) := Ideal.height_le_iff.mpr fun q hq hlt => absurd hlt (hno q hq)
    simpa using this
  have hdisj : Disjoint (p.primeCompl : Set R) q := by
    rw [Set.disjoint_left]
    intro x hx hxq
    exact hx (hqp.le hxq)
  have : (q.map (algebraMap R (Localization.AtPrime p))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) q hq hdisj
  have hmax := IsArtinianRing.isMaximal_of_isPrime (q.map (algebraMap R (Localization.AtPrime p)))
  have h1 : q.map (algebraMap R (Localization.AtPrime p)) = p.map (algebraMap R (Localization.AtPrime p)) := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
    exact IsLocalRing.eq_maximalIdeal hmax
  have h2 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) hq hdisj
  have hdisj' : Disjoint (p.primeCompl : Set R) p := by
    rw [Set.disjoint_left]
    intro x hx hxp
    exact hx hxp
  have h3 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) ‹p.IsPrime› hdisj'
  rw [h1, h3] at h2
  exact hqp.ne h2.symm

variable [IsDomain R]

/-- **`v_𝔭(ab) = v_𝔭(a) + v_𝔭(b)`** at a prime of positive height of a domain. -/
theorem ordAt_mul (hp : p.height ≠ 0) (a b : R) : ordAt p (a * b) = ordAt p a + ordAt p b := by
  have : IsDomain (Localization.AtPrime p) := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  have htop : Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸ Ideal.span {(0 : Localization.AtPrime p)}) = ⊤ := by
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    rw [(Submodule.quotEquivOfEqBot (⊥ : Submodule (Localization.AtPrime p) (Localization.AtPrime p)) rfl).length_eq]
    exact length_localization_eq_top p hp
  unfold ordAt
  rw [map_mul]
  set A := algebraMap R (Localization.AtPrime p) a
  set B := algebraMap R (Localization.AtPrime p) b
  by_cases hB : B = 0
  · rw [hB, mul_zero, htop, add_top]
  · let f : (Localization.AtPrime p ⧸ Ideal.span {A}) →ₗ[Localization.AtPrime p] (Localization.AtPrime p ⧸ Ideal.span {A * B}) :=
      Submodule.mapQ _ _ (LinearMap.mulRight (Localization.AtPrime p) B) (by
        intro x hx
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [LinearMap.mulRight_apply]; ring⟩)
    let g : (Localization.AtPrime p ⧸ Ideal.span {A * B}) →ₗ[Localization.AtPrime p] (Localization.AtPrime p ⧸ Ideal.span {B}) :=
      Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left B A))
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        change Submodule.Quotient.mk (x * B) = 0 at hx
        rw [Submodule.Quotient.mk_eq_zero] at hx ⊢
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
        refine Ideal.mem_span_singleton'.mpr ⟨c, mul_right_cancel₀ hB ?_⟩
        rw [← hc]; ring
    have hg : Function.Surjective g := Submodule.factor_surjective _
    have hex : Function.Exact f g := by
      intro y
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        constructor
        · intro hy
          change Submodule.Quotient.mk y = 0 at hy
          rw [Submodule.Quotient.mk_eq_zero] at hy
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
          exact ⟨Submodule.Quotient.mk c, rfl⟩
        · rintro ⟨x, hx⟩
          rw [← hx]
          induction x using Submodule.Quotient.induction_on with
          | H x =>
            change Submodule.Quotient.mk (x * B) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩
    rw [Module.length_eq_add_of_exact f g hf hg hex]

variable {p}

/-- **Local freeness of rank one with a global dual vector**: `M_𝔭 ≅ R_𝔭`, the isomorphism being
the localization of a global `R`-linear map `h : M → R`. -/
def LocFreeDual (M : Type) [AddCommGroup M] [Module R M] (h : M →ₗ[R] R) : Prop :=
  ∃ e : LocalizedModule p.primeCompl M ≃ₗ[Localization.AtPrime p] (Localization.AtPrime p),
    ∀ m, e (LocalizedModule.mk m 1) = algebraMap R (Localization.AtPrime p) (h m)

omit [IsDomain R] in
/-- Under `LocFreeDual`, `ind_𝔭(y) = v_𝔭(h(y))`. -/
theorem indAt_eq_ordAt {h : M →ₗ[R] R} (hfree : LocFreeDual (p := p) M h) (y : M) :
    indAt p y = ordAt p (h y) := by
  obtain ⟨e, he⟩ := hfree
  unfold indAt
  rw [lenAt_quot, Submodule.localized'_span, Set.image_singleton]
  refine (Submodule.Quotient.equiv _ _ e ?_).length_eq
  rw [Submodule.map_span, Set.image_singleton, LocalizedModule.mkLinearMap_apply]
  change Submodule.span (Localization.AtPrime p) {e (LocalizedModule.mk y 1)} = _
  rw [he]

/-- **Index of a multiple**: `ind_𝔭(a y) = v_𝔭(a) + ind_𝔭(y)`. -/
theorem indAt_smul (hp : p.height ≠ 0) {h : M →ₗ[R] R} (hfree : LocFreeDual (p := p) M h)
    (a : R) (y : M) : indAt p (a • y) = ordAt p a + indAt p y := by
  rw [indAt_eq_ordAt hfree, indAt_eq_ordAt hfree, map_smul, smul_eq_mul, ordAt_mul p hp]

omit [IsDomain R] in
/-- `ℓ(R_𝔭 / J_𝔭) ≤ v_𝔭(x)` for `x ∈ J`. -/
theorem length_quot_map_le_ordAt (J : Ideal R) {x : R} (hx : x ∈ J) :
    Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))) ≤ ordAt p x :=
  Module.length_le_of_surjective
    (Submodule.factor (Ideal.span_singleton_le_iff_mem _ |>.mpr (Ideal.mem_map_of_mem _ hx)))
    (Submodule.factor_surjective _)

/-- **The length calculation of (K2)**, in abstract form. Given

* a "fine" bound `ℓ_𝔭(⋂_{v ∈ T} ker loc_v) ≤ ℓ(R_𝔭/J_𝔭)` with `h(y) ∈ J` for every `h : H¹ → R`
  (the shape of Kato's Theorem 13.4(2));
* local freeness of rank one of `H¹_𝔭` with a global dual vector `h`;
* a bound `Σ_{v ∈ T} ℓ_𝔭(H²_{loc,v}) ≤ v_𝔭(F) + v_𝔭(Q)` for the local terms;
* the rational modules `ℚ ⊗ H^q` and a class `w` with `2^c w = 1 ⊗ (F Q y)`,

the rational `H²` satisfies `ℓ_𝔭(ℚ ⊗ H²) ≤ ℓ_𝔭((ℚ ⊗ H¹)/R w)`. -/
theorem k2_core (hp : p.height ≠ 0) (hpn : ∀ n : ℕ, n ≠ 0 → (n : R) ∉ p)
    {H1 H2 : Type} [AddCommGroup H1] [Module R H1] [AddCommGroup H2] [Module R H2]
    {ι : Type} [DecidableEq ι] (Hloc : ι → Type) [∀ v, AddCommGroup (Hloc v)]
    [∀ v, Module R (Hloc v)] (loc : ∀ v, H2 →ₗ[R] Hloc v) (T : Finset ι)
    (y : H1) (J : Ideal R) (hJ : ∀ g : H1 →ₗ[R] R, g y ∈ J)
    (hKato : lenAt p (⨅ v ∈ T, LinearMap.ker (loc v) : Submodule R H2) ≤
      Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))))
    {h : H1 →ₗ[R] R} (hfree : LocFreeDual (p := p) H1 h) (F Q : R)
    (hloc : ∑ v ∈ T, lenAt p (Hloc v) ≤ ordAt p F + ordAt p Q)
    [Module R (ℚ ⊗[ℤ] H1)] [Module R (ℚ ⊗[ℤ] H2)]
    (ι₁ : H1 →ₗ[R] ℚ ⊗[ℤ] H1) (hι₁ : ∀ m, ι₁ m = (1 : ℚ) ⊗ₜ[ℤ] m)
    (ι₂ : H2 →ₗ[R] ℚ ⊗[ℤ] H2) (hι₂ : ∀ m, ι₂ m = (1 : ℚ) ⊗ₜ[ℤ] m)
    (c : ℕ) (w : ℚ ⊗[ℤ] H1) (hw : ((2 ^ c : ℕ) : R) • w = ι₁ ((F * Q) • y)) :
    lenAt p (ℚ ⊗[ℤ] H2) ≤ indAt p w := by
  have h2c : ((2 ^ c : ℕ) : R) ∈ p.primeCompl := hpn _ (pow_ne_zero _ two_ne_zero)
  rw [← lenAt_eq_of_bijective p ι₂ (bijective_ratLoc p hpn ι₂ hι₂),
    ← indAt_eq_of_bijective p ι₁ (bijective_ratLoc p hpn ι₁ hι₁) ((F * Q) • y) w ⟨_, h2c⟩ 1
      (by rw [hw, OneMemClass.coe_one, one_smul]),
    indAt_smul hp hfree, ordAt_mul p hp, indAt_eq_ordAt hfree]
  calc lenAt p H2 ≤ lenAt p (⨅ v ∈ T, LinearMap.ker (loc v) : Submodule R H2) +
        ∑ v ∈ T, lenAt p (Hloc v) := lenAt_le_iInf_ker_add p Hloc loc T
    _ ≤ ordAt p (h y) + (ordAt p F + ordAt p Q) :=
        add_le_add (hKato.trans (length_quot_map_le_ordAt J (hJ h))) hloc
    _ = ordAt p F + ordAt p Q + ordAt p (h y) := by ring

end Lengths

end ZInQ.Manuscript.AppEK1
