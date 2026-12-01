import ZInQKernel.Contrib.OneProof.Ms7E23.Adapter

/-!
# Satisfiability checks for the new leaves at `ℚ₃`

* `place3`: the place of `ℚ` at `3`; its completion is `ℚ₃`.
* `residue_card_place3`: the residue cardinality is `q = 3`, and `two_not_mem_place3` /
  `ringChar_ne_two_Q3`: the residue characteristic is not `2`. Hence the hypotheses of
  `JannsenWingbergThm2` hold at `ℚ₃` (non-vacuity), and `jw_at_Q3` / `tame_at_Q3` spell out what the
  two leaves assert there, with the relation `σ τ σ⁻¹ = τ ^ 3`.
* `iwasawa_triple_at_Q3`: the adapter at `ℚ₃` yields an exact Iwasawa triple there.
* `tameGrp_rel`, `tameGrp_Q3`: the finite split groups `ℤ/m ⋊ ℤ/n` (`ℤ/n` acting by `q`) used
  in the proof of the `lift` field satisfy the tame relation; at `ℚ₃` (`q = 3`) e.g.
  `ℤ/8 ⋊ ℤ/2` is such a quotient (`3 ^ 2 ≡ 1 mod 8`).
* `IsTameQuotient.fst_not_mem`, `IsTameQuotient.snd_not_mem`: the condition `G ⧸ V ≅ 𝒢` used in
  both leaves is not satisfied trivially (e.g. by `V = ⊤`): the images of both generators are
  nontrivial when `q ≥ 3` (as at `ℚ₃`), seen in the finite quotients `ℤ/2` of `𝒢`.
-/

namespace ZInQ.Contrib.OneProof.Ms7E23

open TauCeti ValuativeRel NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Local

/-- The place of `ℚ` at `3`. -/
noncomputable def place3 : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(3 : ℤ)})
  isPrime := by
    have : (Ideal.span {(3 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three
    infer_instance
  ne_bot := by
    intro h
    have h3 : (3 : 𝓞 ℚ) ∈
        Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(3 : ℤ)}) := by
      rw [Ideal.mem_comap]
      show Rat.ringOfIntegersEquiv (3 : 𝓞 ℚ) ∈ _
      rw [map_ofNat]
      exact Ideal.mem_span_singleton_self (3 : ℤ)
    rw [h, Ideal.mem_bot] at h3
    have := congrArg Rat.ringOfIntegersEquiv h3
    simp at this

theorem two_not_mem_place3 : (2 : 𝓞 ℚ) ∉ place3.asIdeal := by
  intro h
  change (2 : 𝓞 ℚ) ∈ Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(3 : ℤ)})
    at h
  rw [Ideal.mem_comap, map_ofNat, Ideal.mem_span_singleton] at h
  norm_num at h

theorem ringChar_ne_two_Q3 : ringChar 𝓀[place3.adicCompletion ℚ] ≠ 2 :=
  ringChar_residueField_ne_two two_not_mem_place3

/-- The residue field of `ℚ₃` has `3` elements. -/
theorem residue_card_place3 : Nat.card 𝓀[place3.adicCompletion ℚ] = 3 := by
  rw [natCard_residueField_adicCompletion]
  let f : 𝓞 ℚ →+* ZMod 3 :=
    (Int.castRingHom (ZMod 3)).comp (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
  have hf : Function.Surjective f :=
    (ZMod.intCast_surjective).comp Rat.ringOfIntegersEquiv.surjective
  have hker : place3.asIdeal = RingHom.ker f := by
    change Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(3 : ℤ)}) = _
    rw [← RingHom.comap_ker, ZMod.ker_intCastRingHom]
    rfl
  rw [hker, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf).toEquiv, Nat.card_zmod]

/-- Non-vacuity: the hypotheses of `JannsenWingbergThm2` hold at `ℚ₃`, and the leaf there asserts
`G_{ℚ₃} ≅ P ⋊ 𝒢` with `𝒢 = ⟨σ, τ | σ τ σ⁻¹ = τ ^ 3⟩` and `P` pro-`3`. -/
theorem jw_at_Q3 (hJW : JannsenWingbergThm2) :
    ∃ (X : ProfiniteGrp.{0}) (P : Subgroup X) (σ τ : X),
      P.Normal ∧ IsClosed (P : Set X) ∧ IsProP (ringChar 𝓀[place3.adicCompletion ℚ]) P ∧
      σ * τ * σ⁻¹ = τ ^ 3 ∧
      P ⊓ (Subgroup.closure {σ, τ}).topologicalClosure = ⊥ ∧
      P ⊔ (Subgroup.closure {σ, τ}).topologicalClosure = ⊤ ∧
      IsTameQuotient P 3 σ τ ∧
      Nonempty (X ≃ₜ* Field.absoluteGaloisGroup (place3.adicCompletion ℚ)) := by
  have h := hJW (place3.adicCompletion ℚ) ringChar_ne_two_Q3
  rw [residue_card_place3] at h
  exact h

/-- The NSW (7.5.1)–(7.5.2) leaf at `ℚ₃`: the Frobenius acts on `I ⧸ V` by `x ↦ x ^ 3`, and
(proved) `G_{ℚ₃} ⧸ V ≅ ⟨σ, τ | σ τ σ⁻¹ = τ ^ 3⟩` via `f₀, i₀`. -/
theorem tame_at_Q3 (hT : TameStructureNSW752) :
    ∃ (V : Subgroup (Field.absoluteGaloisGroup (place3.adicCompletion ℚ)))
      (f₀ i₀ : Field.absoluteGaloisGroup (place3.adicCompletion ℚ)),
      V.Normal ∧ V ≤ inertiaSubgroup (place3.adicCompletion ℚ) ∧
      IsArithFrobeniusLift (place3.adicCompletion ℚ) f₀ ∧
      i₀ ∈ inertiaSubgroup (place3.adicCompletion ℚ) ∧ f₀ * i₀ * f₀⁻¹ * (i₀ ^ 3)⁻¹ ∈ V ∧
      IsTameQuotient V 3 f₀ i₀ := by
  obtain ⟨V, f₀, i₀, hVn, -, -, hVI, hf₀, hi₀, -, hTV⟩ :=
    tameQuotientNSW_of_752 hT (place3.adicCompletion ℚ)
  rw [residue_card_place3] at hTV
  exact ⟨V, f₀, i₀, hVn, hVI, hf₀, hi₀, hTV.rel, hTV⟩

/-- The adapter at `ℚ₃`: an exact Iwasawa triple with `φ σ φ⁻¹ = σ ^ 3`. -/
theorem iwasawa_triple_at_Q3 (hJW : JannsenWingbergThm2) (hT : TameStructureNSW752) :
    ∃ (φ σ : Field.absoluteGaloisGroup (place3.adicCompletion ℚ))
      (P : Subgroup (Field.absoluteGaloisGroup (place3.adicCompletion ℚ))),
      IsIwasawaTriple ℚ place3 φ σ P ∧ φ * σ * φ⁻¹ = σ ^ 3 := by
  obtain ⟨φ, σ, P, hI⟩ := iwasawa_of_JW hJW hT ℚ place3 two_not_mem_place3
  refine ⟨φ, σ, P, hI, ?_⟩
  have h := hI.rel
  rw [residue_card_place3] at h
  exact h

/-- The generators `σ ↦ (0, 1)`, `τ ↦ (1, 0)` of the finite split group satisfy the tame
relation. -/
theorem tameGrp_rel (m n q : ℕ) [NeZero n] (h : (q : ZMod m) ^ n = 1) :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : TameGrp m n q h) *
        SemidirectProduct.inl (Multiplicative.ofAdd 1) *
        (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
      (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod m)) : TameGrp m n q h) ^ q := by
  rw [← map_inv, ← SemidirectProduct.inl_aut, ← map_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  rw [tameAct_toAdd, toAdd_ofAdd, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, mul_one]
  have h1 : ((1 : ℕ) : ZMod n) = (1 : ZMod n) := Nat.cast_one
  rw [← h1, ZMod.val_natCast, ← pow_eq_pow_mod_of_pow_eq_one h, pow_one]

/-- At `ℚ₃` (`q = 3`): `3 ^ 2 ≡ 1 mod 8`, so `ℤ/8 ⋊ ℤ/2` (with `ℤ/2` acting by `3`) is a finite
model of the tame relation `σ τ σ⁻¹ = τ ^ 3`, of the kind the `lift` proof maps through. -/
theorem tameGrp_Q3 : ∃ h : ((3 : ℕ) : ZMod 8) ^ 2 = 1,
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : TameGrp 8 2 3 h) *
        SemidirectProduct.inl (Multiplicative.ofAdd 1) *
        (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
      (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 8)) : TameGrp 8 2 3 h) ^ 3 :=
  ⟨by decide, tameGrp_rel 8 2 3 _⟩

section NonTrivial

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In `G ⧸ V ≅ 𝒢`, the first generator is nontrivial (finite quotient `ℤ/2`, `σ ↦ 1`, `τ ↦ 0`). -/
theorem IsTameQuotient.fst_not_mem {V : Subgroup G} {q : ℕ} {a b : G}
    (hT : IsTameQuotient V q a b) : a ∉ V := by
  intro ha
  obtain ⟨ρ, -, hVρ, hρa, -⟩ := hT.lift (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) 1
    (by simp)
  have h := (MonoidHom.mem_ker).1 (hVρ ha)
  rw [hρa] at h
  exact absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- In `G ⧸ V ≅ 𝒢` with `q` odd, the second generator is nontrivial (finite quotient `ℤ/2`,
`σ ↦ 0`, `τ ↦ 1`, where `τ = τ ^ q` holds since `q` is odd). -/
theorem IsTameQuotient.snd_not_mem {V : Subgroup G} {q : ℕ} (hq : Odd q) {a b : G}
    (hT : IsTameQuotient V q a b) : b ∉ V := by
  intro hb
  obtain ⟨ρ, -, hVρ, -, hρb⟩ := hT.lift (Multiplicative (ZMod 2)) 1 (Multiplicative.ofAdd 1)
    (by
      obtain ⟨k, rfl⟩ := hq
      apply Multiplicative.toAdd.injective
      simp only [one_mul, inv_one, mul_one, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      push_cast
      rw [(by decide : (2 : ZMod 2) = 0), zero_mul, zero_add])
  have h := (MonoidHom.mem_ker).1 (hVρ hb)
  rw [hρb] at h
  exact absurd (congrArg Multiplicative.toAdd h) (by decide)

end NonTrivial

end ZInQ.Contrib.OneProof.Ms7E23
