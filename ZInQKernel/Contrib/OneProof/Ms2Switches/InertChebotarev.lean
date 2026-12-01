import ZInQKernel.Contrib.Chebotarev.Exists

/-!
# New inert primes with prescribed Frobenius (Lemma 9.4 / Proposition 9.6, finite Chebotarev step)

Manuscript `diophantine_zq.tex`, Lemma 9.4 ("Chebotarev is applied at finite stages ... The element
just found, multiplied by conjugation, is a single actual automorphism of that compositum ... Choose
the new prime and a place above it to realize that representative") and Proposition 9.6 ("Finite
Chebotarev ... realize this choice by a new inert prime, avoiding every previously used prime").

Setting: `M` a number field, Galois over `ℚ` (the finite compositum of the manuscript), and
`K : IntermediateField ℚ M` a quadratic subfield.  For `σ ∈ Gal(M/ℚ)` moving `K`:

1. *Inertness from a Frobenius that moves `K`* (`card_residue_eq_sq`, `inertiaDeg_eq_two`,
   `sq_fixes`, `sq_isArithFrobAt`, `exists_sq_isArithFrobAt_over`).  If `Q` is a prime of `𝓞 M`
   over `p`, unramified over `ℤ`, at which `σ` is an arithmetic Frobenius, then `P = Q ∩ 𝓞 K` has
   residue field of cardinality `p ^ 2` (inertia degree `2`): `p` is inert in `K`.  Moreover `σ²`
   fixes `K` pointwise and `σ² x ≡ x ^ (p ^ 2) (mod Q)` for all `x ∈ 𝓞 M`; that is, `σ²`, viewed in
   `Gal(M/K)`, is the arithmetic Frobenius at `Q` over the base `𝓞 K` (the input `L_j = E_{σ_j²}`
   of (5.4)).

   Proof.  The residue field `𝓞 K / P` is a finite field of characteristic `p`, a quotient of
   `𝓞 K / p 𝓞 K`, which has `|N_{K/ℚ}(p)| = p ^ 2` elements; so its cardinality is `p` or `p ^ 2`.
   If it were `p`, the Frobenius `g ∈ Gal(M/K)` at `Q` over `𝓞 K` (it exists since `𝓞 K` is the
   invariant ring of `Gal(M/K)` acting on `𝓞 M`) would satisfy `g x ≡ x ^ p (mod Q)`, so `g` would
   also be an arithmetic Frobenius at `Q` over `ℤ`.  Over an unramified prime the Frobenius is
   unique, so `σ = g` on `𝓞 M`, hence on `M`, and `σ` would fix `K`: contradiction.  The statement
   on `σ²` is the elementary congruence `σ(σ x) ≡ (σ x) ^ p ≡ x ^ (p ^ 2)`, together with
   `#Gal(K/ℚ) = 2`.  (Neukirch, *Algebraic Number Theory*, I §9, Prop. 9.6 and the discussion of
   the Frobenius before it; UNREAD locator.)

2. *Existence of a new inert prime with prescribed Frobenius* (`exists_inert_prime`,
   `exists_inert_prime_mul`).  From `ZInQ.Contrib.chebotarevExists` (the existence form of
   Chebotarev's density theorem, proved in `ZInQKernel/Contrib/Chebotarev/Exists.lean`), for every
   finite `S` there is a prime `p ∉ S` and a place `Q` with all properties of 1.  The special case
   `σ = τ * h`, `τ` moving `K` and `h` fixing `K`, is the manuscript's "element just found,
   multiplied by conjugation".

3. *Stagewise choice with avoidance* (`exists_stagewise`, `exists_stagewise_avoid`,
   `exists_stagewise_fresh`).  For data `(M i, K i, σ i, S i)` indexed by stages `i : ℕ` (each stage
   carries its own Galois number field `M i` and its own quadratic subfield `K i ≤ M i`), a choice
   of primes `ℓ i` and places `Q i` with the properties of 2 at every stage; in the last version
   `ℓ i` also avoids every previously chosen prime `ℓ j`, `j < i` (so `ℓ` is injective).

All primes come from `chebotarevExists`; no new hypotheses are introduced.
-/

open NumberField

namespace ZInQ.Contrib.OneProof.Ms2Switches

section Basic

variable {M : Type} [Field M] [NumberField M]

/-- `#(ℤ / p ℤ) = p`. -/
theorem card_int_quot (p : ℕ) [Fact p.Prime] : Nat.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p := by
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

/-- Two elements of `Gal(M/ℚ)` acting identically on `𝓞 M` are equal. -/
theorem algEquiv_eq_of_smul_eq (σ τ : M ≃ₐ[ℚ] M) (h : ∀ x : 𝓞 M, σ • x = τ • x) : σ = τ := by
  apply (galRestrict ℤ ℚ M (𝓞 M)).injective
  ext x
  change algebraMap (𝓞 M) M _ = algebraMap (𝓞 M) M _
  rw [algebraMap_galRestrict_apply, algebraMap_galRestrict_apply]
  exact congrArg (fun y : 𝓞 M => (y : M)) (h x)

/-- In a quadratic field, a residue field of a prime containing `p ≠ 0` has at most `p ^ 2`
elements: it is a quotient of `𝓞 K / p 𝓞 K`, of cardinality `|N(p)| = p ^ 2`. -/
theorem card_residue_le {K : IntermediateField ℚ M} (hK : Module.finrank ℚ K = 2) (p : ℕ)
    (hp0 : p ≠ 0) (P : Ideal (𝓞 K)) (hp : algebraMap ℤ (𝓞 K) p ∈ P) :
    Nat.card (𝓞 K ⧸ P) ≤ p ^ 2 := by
  set I : Ideal (𝓞 K) := Ideal.span {algebraMap ℤ (𝓞 K) p}
  have hI : I ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hp
  have hIne : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, map_natCast]
    exact_mod_cast hp0
  have : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hIne
  have hcard : Nat.card (𝓞 K ⧸ I) = p ^ 2 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
      Algebra.norm_algebraMap, RingOfIntegers.rank]
    change ((p : ℤ) ^ Module.finrank ℚ K).natAbs = p ^ 2
    rw [hK, Int.natAbs_pow, Int.natAbs_natCast]
  rw [← hcard]
  exact Nat.card_le_card_of_surjective _ (Ideal.Quotient.factor_surjective hI)

/-- In a quadratic subfield `K` of `M`, the square of any `σ ∈ Gal(M/ℚ)` fixes `K` pointwise
(`K/ℚ` is Galois with group of order `2`). -/
theorem sq_fixes {K : IntermediateField ℚ M} (hK : Module.finrank ℚ K = 2) (σ : M ≃ₐ[ℚ] M) :
    ∀ x ∈ K, (σ ^ 2) x = x := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have : Normal ℚ K := Algebra.IsQuadraticExtension.normal ℚ K
  have : IsGalois ℚ K := { }
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 2 := by rw [IsGalois.card_aut_eq_finrank, hK]
  intro x hx
  have h1 : AlgEquiv.restrictNormalHom K (σ ^ 2) = 1 := by
    rw [map_pow, ← hcard, pow_card_eq_one']
  have h2 := AlgEquiv.restrictNormalHom_apply K (σ ^ 2) ⟨x, hx⟩
  rw [h1] at h2
  exact h2.symm

/-- The Frobenius congruence iterates: if `σ x ≡ x ^ p (mod Q)` for all `x`, then
`σ² x ≡ x ^ (p ^ 2) (mod Q)`. -/
theorem sq_congr_of_congr (σ : M ≃ₐ[ℚ] M) (Q : Ideal (𝓞 M)) (p : ℕ)
    (h : ∀ x : 𝓞 M, σ • x - x ^ p ∈ Q) : ∀ x : 𝓞 M, (σ ^ 2) • x - x ^ (p ^ 2) ∈ Q := by
  intro x
  have h' : ∀ y : 𝓞 M, Ideal.Quotient.mk Q (σ • y) = Ideal.Quotient.mk Q (y ^ p) :=
    fun y => Ideal.Quotient.eq.2 (h y)
  rw [← Ideal.Quotient.eq, pow_two, mul_smul, h', map_pow, h', ← map_pow, ← pow_mul, pow_two]

end Basic

section Inert

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] {K : IntermediateField ℚ M}

/-- **Part 1 (inertness).**  If `σ ∈ Gal(M/ℚ)` moves the quadratic subfield `K` and is an
arithmetic Frobenius at a prime `Q` of `𝓞 M` over `p`, unramified over `ℤ`, then the prime
`Q ∩ 𝓞 K` of `𝓞 K` has residue field with `p ^ 2` elements: `p` is inert in `K`. -/
theorem card_residue_eq_sq (hK : Module.finrank ℚ K = 2) (σ : M ≃ₐ[ℚ] M)
    (hσ : ∃ x ∈ K, σ x ≠ x) {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 M)) [Q.IsPrime]
    (hQ : Q.under ℤ = Ideal.span {(p : ℤ)}) [Algebra.IsUnramifiedAt ℤ Q]
    (hfrob : IsArithFrobAt ℤ σ Q) :
    Nat.card (𝓞 K ⧸ Q.comap (algebraMap (𝓞 K) (𝓞 M))) = p ^ 2 := by
  have := Fact.mk hp
  set P := Q.comap (algebraMap (𝓞 K) (𝓞 M)) with hPdef
  have hPQ : Q.under (𝓞 K) = P := rfl
  have hPZ : P.under ℤ = Ideal.span {(p : ℤ)} := by rw [← hPQ, Ideal.under_under, hQ]
  have hpP : algebraMap ℤ (𝓞 K) p ∈ P := by
    have : (p : ℤ) ∈ P.under ℤ := hPZ ▸ Ideal.mem_span_singleton_self _
    exact this
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, map_natCast] at hpP
    exact hp.ne_zero (by exact_mod_cast hpP)
  have hpQ : algebraMap ℤ (𝓞 M) p ∈ Q := by
    have : (p : ℤ) ∈ Q.under ℤ := hQ ▸ Ideal.mem_span_singleton_self _
    exact this
  have hQ0 : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, map_natCast] at hpQ
    exact hp.ne_zero (by exact_mod_cast hpQ)
  have : Finite (𝓞 K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  let := Ideal.Quotient.field P
  have hchar : CharP (𝓞 K ⧸ P) p := by
    apply ringChar.of_eq
    have h0 : ((p : ℕ) : 𝓞 K ⧸ P) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
      rw [map_natCast] at hpP
      exact hpP
    rcases hp.eq_one_or_self_of_dvd _ (ringChar.dvd h0) with h1 | h1
    · exact absurd h1 CharP.ringChar_ne_one
    · exact h1
  cases nonempty_fintype (𝓞 K ⧸ P)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 K ⧸ P) p
  have hle : p ^ (n : ℕ) ≤ p ^ 2 := by
    have := card_residue_le hK p hp.ne_zero P hpP
    rwa [Nat.card_eq_fintype_card, hn] at this
  have hne : (n : ℕ) ≠ 1 := by
    intro h1
    have hcardP : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = p := by
      rw [hPQ, Nat.card_eq_fintype_card, hn, h1, pow_one]
    have : Finite (𝓞 M ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQ0
    obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (M ≃ₐ[K] M) Q
    have hg' : IsArithFrobAt ℤ (g.restrictScalars ℚ) Q := by
      intro x
      rw [hQ, card_int_quot]
      have := hg x
      rw [hcardP] at this
      exact this
    have hφ := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hfrob hg'
      (Q.primeCompl_le_nonZeroDivisors)
    have heq := algEquiv_eq_of_smul_eq σ (g.restrictScalars ℚ) (fun x =>
      congrArg (fun φ : 𝓞 M →ₐ[ℤ] 𝓞 M => φ x) hφ)
    obtain ⟨x, hxK, hx⟩ := hσ
    apply hx
    rw [heq]
    exact g.commutes ⟨x, hxK⟩
  have h2 : (n : ℕ) ≤ 2 := (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
  have h2' : (n : ℕ) = 2 := by have := n.pos; omega
  rw [Nat.card_eq_fintype_card, hn, h2']

/-- **Part 1 (inertness), inertia-degree form.**  Under the hypotheses of `card_residue_eq_sq`,
the prime `Q ∩ 𝓞 K` has inertia degree `2` over `ℤ`. -/
theorem inertiaDeg_eq_two (hK : Module.finrank ℚ K = 2) (σ : M ≃ₐ[ℚ] M)
    (hσ : ∃ x ∈ K, σ x ≠ x) {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 M)) [Q.IsPrime]
    (hQ : Q.under ℤ = Ideal.span {(p : ℤ)}) [Algebra.IsUnramifiedAt ℤ Q]
    (hfrob : IsArithFrobAt ℤ σ Q) :
    (Q.comap (algebraMap (𝓞 K) (𝓞 M))).inertiaDeg ℤ = 2 := by
  set P := Q.comap (algebraMap (𝓞 K) (𝓞 M)) with hPdef
  have hPZ : P.under ℤ = Ideal.span {(p : ℤ)} := by
    rw [show P = Q.under (𝓞 K) from rfl, Ideal.under_under, hQ]
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hPZ.symm⟩
  have h := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, card_residue_eq_sq hK σ hσ hp Q hQ hfrob,
    Int.natAbs_natCast] at h
  exact Nat.pow_right_injective hp.two_le h

omit [IsGalois ℚ M] in
/-- **Part 1 (`σ²` is the Frobenius over `𝓞 K`), congruence form.**  If `σ` is an arithmetic
Frobenius at `Q` over `p`, then `σ² x ≡ x ^ (p ^ 2) (mod Q)` for every `x ∈ 𝓞 M`. -/
theorem sq_isArithFrobAt (σ : M ≃ₐ[ℚ] M) {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 M))
    (hQ : Q.under ℤ = Ideal.span {(p : ℤ)}) (hfrob : IsArithFrobAt ℤ σ Q) :
    ∀ x : 𝓞 M, (σ ^ 2) • x - x ^ (p ^ 2) ∈ Q := by
  have := Fact.mk hp
  apply sq_congr_of_congr σ Q p
  intro x
  have := hfrob x
  rw [hQ, card_int_quot] at this
  exact this

/-- **Part 1 (`σ²` is the Frobenius over `𝓞 K`), `IsArithFrobAt` form.**  Under the hypotheses of
`card_residue_eq_sq`, `σ²` lifts to `g ∈ Gal(M/K)`, and `g` is an arithmetic Frobenius at `Q` for
the base `𝓞 K`. -/
theorem exists_sq_isArithFrobAt_over (hK : Module.finrank ℚ K = 2) (σ : M ≃ₐ[ℚ] M)
    (hσ : ∃ x ∈ K, σ x ≠ x) {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 M)) [Q.IsPrime]
    (hQ : Q.under ℤ = Ideal.span {(p : ℤ)}) [Algebra.IsUnramifiedAt ℤ Q]
    (hfrob : IsArithFrobAt ℤ σ Q) :
    ∃ g : M ≃ₐ[K] M, g.restrictScalars ℚ = σ ^ 2 ∧ IsArithFrobAt (𝓞 K) g Q := by
  let g : M ≃ₐ[K] M :=
    { (σ ^ 2) with
      commutes' := fun k => sq_fixes hK σ k k.2 }
  refine ⟨g, AlgEquiv.ext fun _ => rfl, ?_⟩
  intro x
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = p ^ 2 := card_residue_eq_sq hK σ hσ hp Q hQ hfrob
  rw [hcard]
  exact sq_isArithFrobAt σ hp Q hQ hfrob x

/-- The bundle of properties of a place `Q` of `𝓞 M` over the rational prime `p` produced at one
stage: `p` is prime, `Q` lies over `p`, is unramified over `ℤ`, `σ` is an arithmetic Frobenius at
`Q`, `p` is inert in the quadratic field `K` (residue field of `Q ∩ 𝓞 K` of cardinality `p ^ 2`,
inertia degree `2`), `σ²` fixes `K` pointwise, `σ²` is congruent to the `p ^ 2`-power map modulo `Q`,
and `σ²`, as an element of `Gal(M/K)`, is an arithmetic Frobenius at `Q` over `𝓞 K`. -/
structure IsInertFrobPlace (K : IntermediateField ℚ M) (σ : M ≃ₐ[ℚ] M) (p : ℕ)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] : Prop where
  prime : p.Prime
  under_eq : Q.under ℤ = Ideal.span {(p : ℤ)}
  unramified : Algebra.IsUnramifiedAt ℤ Q
  frob : IsArithFrobAt ℤ σ Q
  card_residue : Nat.card (𝓞 K ⧸ Q.comap (algebraMap (𝓞 K) (𝓞 M))) = p ^ 2
  inertiaDeg : (Q.comap (algebraMap (𝓞 K) (𝓞 M))).inertiaDeg ℤ = 2
  sq_fixes : ∀ x ∈ K, (σ ^ 2) x = x
  sq_frob : ∀ x : 𝓞 M, (σ ^ 2) • x - x ^ (p ^ 2) ∈ Q
  sq_frob_over : ∃ g : M ≃ₐ[K] M, g.restrictScalars ℚ = σ ^ 2 ∧ IsArithFrobAt (𝓞 K) g Q

/-- **Part 1, bundled.** -/
theorem isInertFrobPlace_of_isArithFrobAt (hK : Module.finrank ℚ K = 2) (σ : M ≃ₐ[ℚ] M)
    (hσ : ∃ x ∈ K, σ x ≠ x) {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 M)) [Q.IsPrime]
    (hQ : Q.under ℤ = Ideal.span {(p : ℤ)}) (hunr : Algebra.IsUnramifiedAt ℤ Q)
    (hfrob : IsArithFrobAt ℤ σ Q) : IsInertFrobPlace K σ p Q :=
  { prime := hp
    under_eq := hQ
    unramified := hunr
    frob := hfrob
    card_residue := card_residue_eq_sq hK σ hσ hp Q hQ hfrob
    inertiaDeg := inertiaDeg_eq_two hK σ hσ hp Q hQ hfrob
    sq_fixes := sq_fixes hK σ
    sq_frob := sq_isArithFrobAt σ hp Q hQ hfrob
    sq_frob_over := exists_sq_isArithFrobAt_over hK σ hσ hp Q hQ hfrob }

/-- **Part 2 (a new inert prime with prescribed Frobenius).**  For a quadratic subfield `K` of the
Galois number field `M`, a finite set `S` and `σ ∈ Gal(M/ℚ)` moving `K`, Chebotarev
(`chebotarevExists`) gives a prime `p ∉ S` and a place `Q` of `𝓞 M` over `p` with all properties of
`IsInertFrobPlace`: unramified, `σ` the Frobenius at `Q`, `p` inert in `K`, and `σ²` the Frobenius
at `Q` over `𝓞 K`. -/
theorem exists_inert_prime (hK : Module.finrank ℚ K = 2) (S : Finset ℕ) (σ : M ≃ₐ[ℚ] M)
    (hσ : ∃ x ∈ K, σ x ≠ x) :
    ∃ p : ℕ, p ∉ S ∧ ∃ Q : Ideal (𝓞 M), ∃ _ : Q.IsPrime, IsInertFrobPlace K σ p Q := by
  obtain ⟨p, hp, hpS, Q, hQp, hQ, hunr, hfrob⟩ := ZInQ.Contrib.chebotarevExists M S σ
  exact ⟨p, hpS, Q, hQp, isInertFrobPlace_of_isArithFrobAt hK σ hσ hp Q hQ hunr hfrob⟩

omit [IsGalois ℚ M] in
/-- If `τ` moves `K` and `h` fixes `K` pointwise, then `τ * h` moves `K`. -/
theorem mul_moves (τ h : M ≃ₐ[ℚ] M) (hτ : ∃ x ∈ K, τ x ≠ x) (hh : ∀ x ∈ K, h x = x) :
    ∃ x ∈ K, (τ * h) x ≠ x := by
  obtain ⟨x, hxK, hx⟩ := hτ
  refine ⟨x, hxK, ?_⟩
  rw [AlgEquiv.mul_apply, hh x hxK]
  exact hx

/-- **Part 2, "the element just found, multiplied by conjugation".**  For `τ` moving `K` (a lift of
complex conjugation on `K`) and `h` fixing `K` pointwise (the element found in `Gal(M/K)`), the
product `τ * h` is realized as the Frobenius at a place over a new prime `p ∉ S`, inert in `K`. -/
theorem exists_inert_prime_mul (hK : Module.finrank ℚ K = 2) (S : Finset ℕ)
    (τ h : M ≃ₐ[ℚ] M) (hτ : ∃ x ∈ K, τ x ≠ x) (hh : ∀ x ∈ K, h x = x) :
    ∃ p : ℕ, p ∉ S ∧ ∃ Q : Ideal (𝓞 M), ∃ _ : Q.IsPrime, IsInertFrobPlace K (τ * h) p Q :=
  exists_inert_prime hK S (τ * h) (mul_moves τ h hτ hh)

end Inert

section Stagewise

/-! ### Part 3: stagewise choice

Each stage `i : ℕ` carries its own Galois number field `M i` (the compositum at that stage), its own
quadratic subfield `K i ≤ M i`, an element `σ i ∈ Gal(M i/ℚ)` moving `K i`, and a finite avoidance set
`S i`. -/

variable (M : ℕ → Type) [∀ i, Field (M i)] [∀ i, NumberField (M i)] [∀ i, IsGalois ℚ (M i)]
  (K : ∀ i, IntermediateField ℚ (M i)) (hK : ∀ i, Module.finrank ℚ (K i) = 2)
  (σ : ∀ i, M i ≃ₐ[ℚ] M i) (hσ : ∀ i, ∃ x ∈ K i, σ i x ≠ x)

include hK hσ

/-- **Part 3 (stagewise choice).**  A prime `ℓ i ∉ S i` and a place `Q i` of `𝓞 (M i)` with the
properties of `IsInertFrobPlace` at every stage. -/
theorem exists_stagewise (S : ℕ → Finset ℕ) :
    ∃ ℓ : ℕ → ℕ, ∃ Q : ∀ i, Ideal (𝓞 (M i)), ∃ _ : ∀ i, (Q i).IsPrime,
      ∀ i, ℓ i ∉ S i ∧ IsInertFrobPlace (K i) (σ i) (ℓ i) (Q i) := by
  choose ℓ hℓS Q hQ hplace using fun i => exists_inert_prime (hK i) (S i) (σ i) (hσ i)
  exact ⟨ℓ, Q, hQ, fun i => ⟨hℓS i, hplace i⟩⟩

/-- **Part 3 (stagewise choice, enlarged avoidance sets).**  At stage `i` the prime also avoids a
given finite set `T i` (for instance the primes used before). -/
theorem exists_stagewise_avoid (S T : ℕ → Finset ℕ) :
    ∃ ℓ : ℕ → ℕ, ∃ Q : ∀ i, Ideal (𝓞 (M i)), ∃ _ : ∀ i, (Q i).IsPrime,
      ∀ i, ℓ i ∉ S i ∧ ℓ i ∉ T i ∧ IsInertFrobPlace (K i) (σ i) (ℓ i) (Q i) := by
  obtain ⟨ℓ, Q, hQ, h⟩ := exists_stagewise M K hK σ hσ (fun i => S i ∪ T i)
  refine ⟨ℓ, Q, hQ, fun i => ⟨fun hS => (h i).1 (Finset.mem_union_left _ hS),
    fun hT => (h i).1 (Finset.mem_union_right _ hT), (h i).2⟩⟩

/-- **Part 3 (stagewise choice avoiding every previously used prime).**  The primes are chosen
recursively: at stage `i` Chebotarev is applied with the avoidance set `S i` enlarged by the primes
`ℓ 0, …, ℓ (i - 1)` chosen before.  Hence `ℓ i ∉ S i`, `ℓ i ≠ ℓ j` for `j < i` (so `ℓ` is
injective), and every stage has the properties of `IsInertFrobPlace`. -/
theorem exists_stagewise_fresh (S : ℕ → Finset ℕ) :
    ∃ ℓ : ℕ → ℕ, ∃ Q : ∀ i, Ideal (𝓞 (M i)), ∃ _ : ∀ i, (Q i).IsPrime,
      (∀ i, ℓ i ∉ S i ∧ IsInertFrobPlace (K i) (σ i) (ℓ i) (Q i)) ∧
      (∀ i j, j < i → ℓ i ≠ ℓ j) ∧ Function.Injective ℓ := by
  choose pick hpickS Q hQ hplace using
    fun (i : ℕ) (T : Finset ℕ) => exists_inert_prime (hK i) (S i ∪ T) (σ i) (hσ i)
  -- `used n` = the primes chosen at the stages `0, …, n - 1`.
  let used : ℕ → Finset ℕ := fun n =>
    Nat.rec ∅ (fun k U => insert (pick k U) U) n
  have used_succ : ∀ n, used (n + 1) = insert (pick n (used n)) (used n) := fun _ => rfl
  let ℓ : ℕ → ℕ := fun i => pick i (used i)
  have mem_used : ∀ i j, j < i → ℓ j ∈ used i := by
    intro i
    induction i with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      rw [used_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact Finset.mem_insert_of_mem (ih j hj)
      · subst hj; exact Finset.mem_insert_self _ _
  have hfresh : ∀ i j, j < i → ℓ i ≠ ℓ j := by
    intro i j hji he
    apply hpickS i (used i)
    have hmem : ℓ i ∈ used i := he ▸ mem_used i j hji
    exact Finset.mem_union_right _ hmem
  refine ⟨ℓ, fun i => Q i (used i), fun i => hQ i (used i), fun i => ⟨fun h => hpickS i (used i)
    (Finset.mem_union_left _ h), hplace i (used i)⟩, hfresh, ?_⟩
  intro a b hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab.symm (hfresh b a h)
  · exact h
  · exact absurd hab (hfresh a b h)

end Stagewise

end ZInQ.Contrib.OneProof.Ms2Switches
