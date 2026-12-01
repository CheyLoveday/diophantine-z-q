import ZInQKernel.Contrib.Chebotarev.Exists
import ZInQKernel.Contrib.Chebotarev.FrobeniusDenseOfExists
import ZInQKernel.Contrib.OneProof.RC.CoefModules.ConjStable

/-!
# A new inert prime by Chebotarev, with Frobenius the complex conjugation

Manuscript `diophantine_zq.tex`: every new derivative prime has `ρ_T(Fr_ℓ) ≡ ρ_T(τ)` modulo a
power of two (tex 2868–2870), derivative primes are good inert primes outside the current
supports (tex 2722), the retained congruences give `ℓ = −1` (tex 5028–5031), and finite
Chebotarev realizes the choice by a new inert prime (tex 5108–5110).

For an imaginary quadratic field `K` (`[K : ℚ] = 2`, totally complex), a finite set `T` of rational
primes, a precision `n` and a nonzero `f₀ ∈ ℚ[X]` (the field of a finite coefficient module is
contained in the splitting field of some such `f₀`):

* `card_eq_sq_of_frob` (PROVED): a finite field of characteristic `p` in which `y^{p²} = y` for all
  `y`, but not `y^p = y`, has `p²` elements;
* `eq_one_or_two_mem` (PROVED): in a domain, a `2`-power root of unity `η` with `1 − η` in an ideal
  `Q` is `1`, or `2 ∈ Q`;
* `ChebPlaceData K T n f₀` (data): a finite Galois `M ⊂ K̄` over `ℚ` containing `K`, `ζ_{2^{n+1}}`
  and the roots of `f₀`, the restriction `σ` of complex conjugation to `M`, a prime `ℓ ∉ T`,
  `ℓ ≠ 2`, with `2^{n+1} ∣ ℓ + 1`, a prime `Q` of `𝓞_M` above `ℓ`, unramified over `ℤ`, at which
  `σ` is an arithmetic Frobenius, and the place `v = Q ∩ 𝓞_K`, which lies above `ℓ` and has
  `|𝓞_K/v| = ℓ²`;
* **`exists_chebPlace`** (PROVED, from the tree's finite Chebotarev `chebotarevExists`): such data
  exist.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField Polynomial IsDedekindDomain

/-! ### Two lemmas of algebra -/

/-- **A finite field with `y^{p²} = y` for all `y` but not `y^p = y` for all `y` has `p²`
elements.** Kind: PROVED. -/
theorem card_eq_sq_of_frob {F : Type} [Field F] [Fintype F] {p : ℕ} (hp : p.Prime) [CharP F p]
    (h2 : ∀ y : F, y ^ (p ^ 2) = y) (h1 : ∃ y : F, y ^ p ≠ y) : Fintype.card F = p ^ 2 := by
  classical
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  have hn1 : (n : ℕ) ≠ 1 := by
    intro h
    obtain ⟨y, hy⟩ := h1
    apply hy
    have := FiniteField.pow_card y
    rwa [hn, h, pow_one] at this
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hgp : g ^ (p ^ 2 - 1) = 1 := by
    have e : ((g : F)) ^ (p ^ 2) = g := h2 g
    have e' : g ^ (p ^ 2) = g := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact e)
    have : g ^ (p ^ 2 - 1) * g = 1 * g := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, one_mul, e']
    exact mul_right_cancel this
  have hdvd := orderOf_dvd_of_pow_eq_one hgp
  rw [hord] at hdvd
  have hle : Fintype.card F - 1 ≤ p ^ 2 - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hp.one_lt)) hdvd
  have hcard1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hle' : p ^ (n : ℕ) ≤ p ^ 2 := by omega
  have hn2 : (n : ℕ) ≤ 2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle'
  have hnpos : 0 < (n : ℕ) := n.pos
  have : (n : ℕ) = 2 := by omega
  rw [hn, this]

/-- **A `2`-power root of unity `η` with `1 − η ∈ Q` is `1`, or `2 ∈ Q`** (in a domain).
Kind: PROVED. -/
theorem eq_one_or_two_mem {R : Type} [CommRing R] [IsDomain R] (Q : Ideal R) :
    ∀ (k : ℕ) (η : R), η ^ (2 ^ k) = 1 → 1 - η ∈ Q → η = 1 ∨ (2 : R) ∈ Q
  | 0, η, h, _ => Or.inl (by simpa using h)
  | k + 1, η, h, hQ => by
    have h' : (η ^ 2) ^ (2 ^ k) = 1 := by rw [← pow_mul, ← pow_succ']; exact h
    have hQ' : 1 - η ^ 2 ∈ Q := by
      have e : 1 - η ^ 2 = (1 - η) * (1 + η) := by ring
      rw [e]
      exact Q.mul_mem_right _ hQ
    rcases eq_one_or_two_mem Q k (η ^ 2) h' hQ' with h1 | h2
    · have e : (η - 1) * (η + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp e with h3 | h3
      · exact Or.inl (by linear_combination h3)
      · right
        have e2 : (2 : R) = 1 - η := by linear_combination h3
        rw [e2]
        exact hQ
    · exact Or.inr h2

/-! ### The Chebotarev place -/

variable (K : Type) [Field K] [NumberField K]

/-- **A new inert place by Chebotarev with Frobenius the complex conjugation** (tex 2722,
2868–2870, 5028–5031, 5108–5110): the field `M`, the conjugation `σ`, the prime `ℓ`, the prime `Q`
of `𝓞_M` at which `σ` is an arithmetic Frobenius, and the place `v = Q ∩ 𝓞_K`. Kind: definition
(data). -/
structure ChebPlaceData (T : Finset ℕ) (n : ℕ) (f₀ : ℚ[X]) where
  /-- The finite Galois field `M ⊂ K̄`. -/
  M : IntermediateField ℚ (AlgebraicClosure K)
  /-- `M` is finite over `ℚ`. -/
  fin : FiniteDimensional ℚ M
  /-- `M` is normal over `ℚ`. -/
  nrm : Normal ℚ M
  /-- `M` contains the roots of `f₀`. -/
  hroot : f₀.rootSet (AlgebraicClosure K) ⊆ M
  /-- The embedding `K → M`. -/
  jK : K →+* M
  /-- It is the structure map of `K̄`. -/
  hjK : ∀ x : K, (jK x : AlgebraicClosure K) = algebraMap K (AlgebraicClosure K) x
  /-- The restriction of complex conjugation. -/
  σ : M ≃ₐ[ℚ] M
  /-- It is an involution. -/
  hσ2 : ∀ y, σ (σ y) = y
  /-- It is nontrivial on `K`. -/
  hσK : ∃ y : K, σ (jK y) ≠ jK y
  /-- The new rational prime. -/
  ℓ : ℕ
  hℓ : ℓ.Prime
  hℓT : ℓ ∉ T
  hℓ2 : ℓ ≠ 2
  /-- `ℓ ≡ −1 (mod 2^{n+1})`. -/
  hdvd : 2 ^ (n + 1) ∣ ℓ + 1
  /-- A prime of `𝓞_M` above `ℓ`. -/
  Q : Ideal (𝓞 M)
  hQ : Q.IsPrime
  hQℓ : Q.under ℤ = Ideal.span {(ℓ : ℤ)}
  /-- `Q` is unramified over `ℤ`. -/
  hunr : Algebra.IsUnramifiedAt ℤ Q
  /-- `σ` is an arithmetic Frobenius at `Q`. -/
  hfrob : IsArithFrobAt ℤ σ Q
  /-- The place of `K` below `Q`. -/
  v : HeightOneSpectrum (𝓞 K)
  hv : v.asIdeal = Q.comap (RingOfIntegers.mapRingHom jK)
  hvℓ : v.asIdeal.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(ℓ : ℤ)}
  /-- `v` is inert: `|𝓞_K/v| = ℓ²`. -/
  hcard : Nat.card (𝓞 K ⧸ v.asIdeal) = ℓ ^ 2

/-- `K` lies in every intermediate field containing a primitive element of `K`. Kind: PROVED. -/
theorem algebraMap_mem_of_primitive {α : K} (hα : IntermediateField.adjoin ℚ {α} = ⊤)
    (M : IntermediateField ℚ (AlgebraicClosure K))
    (hαM : algebraMap K (AlgebraicClosure K) α ∈ M) (x : K) :
    algebraMap K (AlgebraicClosure K) x ∈ M := by
  let f : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have hx : x ∈ IntermediateField.adjoin ℚ {α} := hα ▸ IntermediateField.mem_top
  have hmap : f x ∈ (IntermediateField.adjoin ℚ {α}).map f := (IntermediateField.mem_map _).mpr
    ⟨x, hx, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hmap
  exact IntermediateField.adjoin_simple_le_iff.mpr hαM hmap

/-- **An integral element moved by a nontrivial automorphism.** Kind: PROVED. -/
theorem exists_integral_moved (κ : K ≃+* K) (hκ : κ ≠ RingEquiv.refl K) :
    ∃ x : 𝓞 K, κ (x : K) ≠ (x : K) := by
  by_contra h
  push Not at h
  apply hκ
  ext z
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
  simp only [RingEquiv.refl_apply, map_div₀]
  rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, h a, h b]

/-- **The norm of `δ` in an imaginary quadratic field with conjugation `κ` is `δ κ(δ)`.**
Kind: PROVED. -/
theorem norm_eq_mul_conj (h2K : Module.finrank ℚ K = 2) (κ : K ≃+* K) (hκ : κ ≠ RingEquiv.refl K)
    (δ : K) : algebraMap ℚ K (Algebra.norm ℚ δ) = δ * κ δ := by
  classical
  have : Algebra.IsQuadraticExtension ℚ K := ⟨h2K⟩
  let κA : K ≃ₐ[ℚ] K := AlgEquiv.ofRingEquiv (f := κ) fun q => by
    rw [eq_ratCast]; exact map_ratCast κ q
  have hne : (1 : K ≃ₐ[ℚ] K) ≠ κA := by
    intro h
    apply hκ
    ext z
    have := congrArg (fun g : K ≃ₐ[ℚ] K => g z) h
    exact this.symm
  have huniv : (Finset.univ : Finset (K ≃ₐ[ℚ] K)) = {1, κA} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair hne, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, h2K]
  rw [Algebra.norm_eq_prod_automorphisms, huniv, Finset.prod_pair hne]
  rfl

/-- **The Chebotarev place exists** (tex 2722, 2868–2870, 5028–5031, 5108–5110): for an imaginary
quadratic `K`, Chebotarev's theorem in the splitting field of `f₀ (X^{2^{n+1}} − 1) μ_α`, applied
to the class of complex conjugation, gives a prime `ℓ ∉ T` with Frobenius the complex
conjugation; then `ℓ ≡ −1 (mod 2^{n+1})` and `ℓ` is inert in `K`. Kind: PROVED (from the tree's
finite Chebotarev `chebotarevExists`). -/
theorem exists_chebPlace (h2K : Module.finrank ℚ K = 2) [IsTotallyComplex K] (T : Finset ℕ)
    (n : ℕ) (f₀ : ℚ[X]) (hf₀ : f₀ ≠ 0) : Nonempty (ChebPlaceData K T n f₀) := by
  classical
  -- complex conjugation on `K̄` and its restriction `κ` to `K`
  obtain ⟨ι, τ, hι, hinv⟩ := ZInQ.Manuscript.RC.CoefModules.exists_complexConj_algClosure K
  obtain ⟨κ, hκ, hκne⟩ :=
    ZInQ.Manuscript.RC.CoefModules.exists_complexConj_restrict_ne_refl_of_imagQuad K h2K ι τ hι
  have hκκ : ∀ x : K, κ (κ x) = x := fun x => by
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [← hκ, ← hκ, hinv]
  let τQ : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K :=
    AlgEquiv.ofRingEquiv (f := τ) fun q => by rw [eq_ratCast]; exact map_ratCast τ q
  -- the field `M`
  have hint : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    ZInQ.Manuscript.RC.CoefModules.isAlgebraic_rat_algClosure K
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  set α' := algebraMap K (AlgebraicClosure K) α with hα'
  set N : ℕ := 2 ^ (n + 1) with hN
  have hNpos : 0 < N := by positivity
  set P : ℚ[X] := f₀ * ((X ^ N - C 1) * minpoly ℚ α') with hP
  have hα'int : IsIntegral ℚ α' := (hint.isAlgebraic α').isIntegral
  have hP0 : P ≠ 0 := mul_ne_zero hf₀ (mul_ne_zero (X_pow_sub_C_ne_zero hNpos 1)
    (minpoly.ne_zero hα'int))
  set M : IntermediateField ℚ (AlgebraicClosure K) :=
    IntermediateField.adjoin ℚ (P.rootSet (AlgebraicClosure K)) with hM
  have hsplit : IsSplittingField ℚ M P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfinM : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M P
  have hnrmM : Normal ℚ M := Normal.of_isSplittingField P
  have : NumberField M := ⟨⟩
  have : IsGalois ℚ M := ⟨⟩
  have hmemM : ∀ y : AlgebraicClosure K, aeval y P = 0 → y ∈ M := fun y hy =>
    IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).mpr ⟨hP0, hy⟩)
  -- `ζ`, `α'`, the roots of `f₀` lie in `M`
  have hNK : NeZero ((N : ℕ) : AlgebraicClosure K) := ⟨by exact_mod_cast hNpos.ne'⟩
  obtain ⟨ζ, hζroot⟩ := IsAlgClosed.exists_root (cyclotomic N (AlgebraicClosure K))
    (degree_cyclotomic_pos N _ hNpos).ne'
  have hζ : IsPrimitiveRoot ζ N := isRoot_cyclotomic_iff.mp hζroot
  have hζN : ζ ^ N = 1 := hζ.pow_eq_one
  have hζM : ζ ∈ M := hmemM ζ (by simp [hP, hζN])
  have hα'M : α' ∈ M := hmemM α' (by simp [hP, minpoly.aeval])
  have hrootM : f₀.rootSet (AlgebraicClosure K) ⊆ M := fun y hy => by
    obtain ⟨-, hy0⟩ := (mem_rootSet).mp hy
    exact hmemM y (by simp [hP, hy0])
  have hKM : ∀ x : K, algebraMap K (AlgebraicClosure K) x ∈ M :=
    algebraMap_mem_of_primitive K hα M hα'M
  let jK : K →+* M :=
    { toFun := fun x => ⟨algebraMap K (AlgebraicClosure K) x, hKM x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hjK : ∀ x : K, (jK x : AlgebraicClosure K) = algebraMap K (AlgebraicClosure K) x :=
    fun _ => rfl
  -- `σ`, the restriction of complex conjugation to `M`
  let σ : M ≃ₐ[ℚ] M := τQ.restrictNormal M
  have hσ : ∀ y : M, ((σ y : M) : AlgebraicClosure K) = τ y := fun y =>
    AlgEquiv.restrictNormal_commutes τQ M y
  have hσ2 : ∀ y, σ (σ y) = y := fun y => Subtype.ext (by rw [hσ, hσ, hinv])
  have hσjK : ∀ x : K, σ (jK x) = jK (κ x) := fun x => Subtype.ext (by rw [hσ, hjK, hjK, hκ])
  obtain ⟨x₀, hx₀⟩ := exists_integral_moved K κ hκne
  have hσK : ∃ y : K, σ (jK y) ≠ jK y := ⟨x₀, fun h => hx₀ (by
    rw [hσjK] at h
    exact jK.injective h)⟩
  -- the avoidance set
  set κO := RingOfIntegers.mapRingEquiv κ with hκO
  set δ : 𝓞 K := κO x₀ - x₀ with hδ
  have hδ0 : δ ≠ 0 := by
    intro h
    apply hx₀
    have := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa [hδ, hκO, RingOfIntegers.mapRingEquiv_apply, sub_eq_zero] using this
  set d : ℤ := Algebra.norm ℤ δ with hd
  have hd0 : d ≠ 0 := Algebra.norm_ne_zero_iff.mpr hδ0
  have hdδ : ((d : ℤ) : 𝓞 K) = δ * κO δ := by
    have e1 := norm_eq_mul_conj K h2K κ hκne (δ : K)
    rw [← Algebra.coe_norm_int] at e1
    have e2 : (((d : ℤ) : 𝓞 K) : K) = (δ : K) * (κO δ : K) := by
      rw [RingOfIntegers.mapRingEquiv_apply]
      simpa [hd] using e1
    apply RingOfIntegers.coe_injective
    push_cast at e2 ⊢
    exact e2
  set T' : Finset ℕ := T ∪ {2} ∪ d.natAbs.primeFactors with hT'
  -- Chebotarev
  obtain ⟨ℓ, hℓ, hℓT', Q, hQ, hQℓ, hunr, hfrob⟩ := ZInQ.Contrib.chebotarevExists M T' σ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓT : ℓ ∉ T := fun h => hℓT' (by simp [hT', h])
  have hℓ2 : ℓ ≠ 2 := fun h => hℓT' (by simp [hT', h])
  have hℓd : ¬ ℓ ∣ d.natAbs := fun h => hℓT' (by
    simp only [hT', Finset.mem_union, Nat.mem_primeFactors]
    exact Or.inr ⟨hℓ, h, Int.natAbs_ne_zero.mpr hd0⟩)
  have hcardℓ : Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
    rw [hQℓ]
    exact ZInQ.Contrib.ChebFD.C10.card_quot ℓ
  have hfr : ∀ y : 𝓞 M, σ • y - y ^ ℓ ∈ Q := fun y => by
    have := hfrob y
    rwa [hcardℓ] at this
  have hℓQ : ∀ m : ℤ, (m : 𝓞 M) ∈ Q ↔ (ℓ : ℤ) ∣ m := fun m => by
    have : m ∈ Q.under ℤ ↔ m ∈ Ideal.span {(ℓ : ℤ)} := by rw [hQℓ]
    rw [Ideal.mem_span_singleton] at this
    rw [← this, Ideal.under_def, Ideal.mem_comap, eq_intCast]
  -- `ℓ ≡ −1 (mod 2^{n+1})`
  have hζint : IsIntegral ℤ (⟨ζ, hζM⟩ : M) := by
    refine IsIntegral.of_pow hNpos ?_
    have e : (⟨ζ, hζM⟩ : M) ^ N = 1 := Subtype.ext (by simpa using hζN)
    rw [e]
    exact isIntegral_one
  let ζO : 𝓞 M := ⟨⟨ζ, hζM⟩, hζint⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hNpos.ne'
  have hσζ : σ • ζO * ζO = 1 := by
    apply RingOfIntegers.coe_injective
    apply Subtype.ext
    show ((σ ⟨ζ, hζM⟩ : M) : AlgebraicClosure K) * ζ = 1
    rw [hσ]
    change τ ζ * ζ = 1
    rw [ZInQ.Manuscript.RC.CoefModules.complexConj_inv_of_pow_eq_one K ι τ hι hNpos ζ hζN,
      inv_mul_cancel₀ hζ0]
  have h1 : 1 - ζO ^ (ℓ + 1) ∈ Q := by
    have e : 1 - ζO ^ (ℓ + 1) = ζO * (σ • ζO - ζO ^ ℓ) := by
      rw [mul_sub, mul_comm ζO (σ • ζO), hσζ, pow_succ, mul_comm]
    rw [e]
    exact Q.mul_mem_left _ (hfr ζO)
  have hηN : (ζO ^ (ℓ + 1)) ^ (2 ^ (n + 1)) = 1 := by
    apply RingOfIntegers.coe_injective
    apply Subtype.ext
    change (ζ ^ (ℓ + 1)) ^ N = 1
    rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
  have hη : ζO ^ (ℓ + 1) = 1 := by
    rcases eq_one_or_two_mem Q (n + 1) _ hηN h1 with h | h
    · exact h
    · exfalso
      have h2 : ((2 : ℤ) : 𝓞 M) ∈ Q := by exact_mod_cast h
      have := (hℓQ 2).mp h2
      have h' : ℓ ∣ 2 := by exact_mod_cast this
      exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h')
  have hdvd : 2 ^ (n + 1) ∣ ℓ + 1 := by
    apply hζ.dvd_of_pow_eq_one
    have := congrArg (fun z : 𝓞 M => ((z : M) : AlgebraicClosure K)) hη
    rw [show ζ = ((ζO : M) : AlgebraicClosure K) from rfl]
    simpa using this
  -- the place `v`
  let jO : 𝓞 K →+* 𝓞 M := RingOfIntegers.mapRingHom jK
  have hjOint : jO.comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ (𝓞 M) := RingHom.ext_int _ _
  have hjOσ : ∀ y : 𝓞 K, jO (κO y) = σ • jO y := fun y => by
    apply RingOfIntegers.coe_injective
    change jK (κ y) = σ (jK y)
    rw [hσjK]
  have hℓmem : ((ℓ : ℤ) : 𝓞 M) ∈ Q := (hℓQ ℓ).mpr dvd_rfl
  let v : HeightOneSpectrum (𝓞 K) :=
    { asIdeal := Q.comap jO
      isPrime := Ideal.comap_isPrime jO Q
      ne_bot := by
        intro h
        have hm : ((ℓ : ℤ) : 𝓞 K) ∈ Q.comap jO := by
          rw [Ideal.mem_comap, map_intCast]
          exact hℓmem
        rw [h, Ideal.mem_bot] at hm
        exact hℓ.ne_zero (by exact_mod_cast hm) }
  have hvℓ : v.asIdeal.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(ℓ : ℤ)} := by
    change (Q.comap jO).comap (algebraMap ℤ (𝓞 K)) = _
    rw [Ideal.comap_comap, hjOint, ← Ideal.under_def, hQℓ]
  have hvfrob : ∀ y : 𝓞 K, κO y - y ^ ℓ ∈ v.asIdeal := fun y => by
    change κO y - y ^ ℓ ∈ Q.comap jO
    rw [Ideal.mem_comap, map_sub, map_pow, hjOσ]
    exact hfr (jO y)
  have hvint : ∀ m : ℤ, (m : 𝓞 K) ∈ v.asIdeal ↔ (ℓ : ℤ) ∣ m := fun m => by
    change (m : 𝓞 K) ∈ Q.comap jO ↔ _
    rw [Ideal.mem_comap, map_intCast]
    exact hℓQ m
  -- `|𝓞_K/v| = ℓ²`
  have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hfin : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hchar : CharP (𝓞 K ⧸ v.asIdeal) ℓ := (CharP.charP_iff_prime_eq_zero hℓ).mpr (by
    have : (((ℓ : ℤ) : 𝓞 K) : 𝓞 K ⧸ v.asIdeal) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((hvint ℓ).mpr dvd_rfl)
    exact_mod_cast this)
  have hmk : ∀ y : 𝓞 K, (Ideal.Quotient.mk v.asIdeal y) ^ ℓ =
      Ideal.Quotient.mk v.asIdeal (κO y) := fun y => by
    rw [← map_pow, Ideal.Quotient.eq]
    have := hvfrob y
    rw [← neg_mem_iff, neg_sub] at this
    exact this
  have hκOκO : ∀ y : 𝓞 K, κO (κO y) = y := fun y =>
    RingOfIntegers.coe_injective (by simp [hκO, RingOfIntegers.mapRingEquiv_apply, hκκ])
  have hsq : ∀ y : 𝓞 K ⧸ v.asIdeal, y ^ (ℓ ^ 2) = y := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [sq, pow_mul, hmk, hmk, hκOκO]
  have hnot : ∃ y : 𝓞 K ⧸ v.asIdeal, y ^ ℓ ≠ y := by
    refine ⟨Ideal.Quotient.mk v.asIdeal x₀, fun h => ?_⟩
    rw [hmk, Ideal.Quotient.eq] at h
    have hδv : δ * κO δ ∈ v.asIdeal := v.asIdeal.mul_mem_right _ h
    rw [← hdδ, hvint] at hδv
    exact hℓd (Int.natAbs_dvd_natAbs.mpr (by simpa using hδv))
  have hcard : Nat.card (𝓞 K ⧸ v.asIdeal) = ℓ ^ 2 := by
    rw [Nat.card_eq_fintype_card]
    exact card_eq_sq_of_frob hℓ hsq hnot
  exact ⟨ChebPlaceData.mk M hfinM hnrmM hrootM jK hjK σ hσ2 hσK ℓ hℓ hℓT hℓ2 hdvd Q hQ hQℓ
    hunr hfrob v rfl hvℓ hcard⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E9
