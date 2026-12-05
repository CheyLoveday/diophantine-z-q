import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Pres
import ZInQKernel.Contrib.RC53Assist.StrictSymmFull.LocalContractions
import ZInQKernel.Contrib.TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# S2-OP: the old places of the support and the valuation of `h_x` there (M1, M4)

Manuscript `diophantine_zq.tex`, tex 2729–2741, 3455–3463 (the support
`S₀(s) = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)`), tex 3729–3735 (active places: `v(h_x) = 1`, so the
quadratic character is ramified there).

Frame-independent: stated for a number field `K`, an admissible family `F`, an address `x`, a
family moving character `Ψ` and any support of the text's shape.

* `intValuation_eq_of_mul`: `v(p) = 1` when `(p) = v w` with `v ≠ w`;
* **M1** `toAdd_normalizedValuation_h`: at a place `v` over `q ∈ Q` with `λ_q(x) = 1` and
  `(q) = v w`, `v ≠ w`, the normalized valuation of `h_x` is `1` (the hypothesis `hv` of
  `exists_actual_primitive_inertia`);
* `orient_ne_orientBar`, `orient_mul_orientBar_genuine`: the two orientations above `q ∈ Q` are
  distinct, and over genuine data their product is `(q)`;
* **M4** `oldPlace_cases`: a place of the support off `2N` is an orientation or a conjugate
  orientation of some `q ∈ Q` with `λ_q(x) = 1`, or lies over the moving prime.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring

variable {K : Type} [Field K] [NumberField K]

section Valuation

/-- **`v(p) = 1` at a split prime**: if `(p) = v w` with `v ≠ w`, then `v(p) = exp (-1)`. -/
theorem intValuation_eq_of_mul {v w : HeightOneSpectrum (𝓞 K)} {p : 𝓞 K}
    (hvw : v.asIdeal * w.asIdeal = Ideal.span {p}) (hne : v ≠ w) :
    v.intValuation p = WithZero.exp (-1 : ℤ) := by
  classical
  have hp : p ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hvw
    rcases mul_eq_zero.mp hvw with h | h
    · exact v.ne_bot h
    · exact w.ne_bot h
  have hmk : Associates.mk v.asIdeal ≠ Associates.mk w.asIdeal := by
    intro h
    apply hne
    exact HeightOneSpectrum.ext (associated_iff_eq.mp (Associates.mk_eq_mk_iff_associated.mp h))
  rw [HeightOneSpectrum.intValuation_def]
  simp only [hp, ↓reduceIte]
  rw [← hvw, ← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero.mpr v.ne_bot)
      (Associates.mk_ne_zero.mpr w.ne_bot) v.associates_irreducible,
    Associates.count_self v.associates_irreducible,
    Associates.count_eq_zero_of_ne v.associates_irreducible w.associates_irreducible hmk]
  simp

omit [NumberField K] in
/-- A place containing a prime `q` does not contain another prime `q'`. -/
theorem natCast_not_mem_of_ne {v : HeightOneSpectrum (𝓞 K)} {q q' : ℕ} (hq : q.Prime)
    (hq' : q'.Prime) (hne : q ≠ q') (hqv : ((q : ℤ) : 𝓞 K) ∈ v.asIdeal) :
    ((q' : ℤ) : 𝓞 K) ∉ v.asIdeal := by
  intro hq'v
  have hc : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hq').mpr hne)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 K))
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (by simpa using hqv))
    (Ideal.mul_mem_left _ _ (by simpa using hq'v))

/-- `v(q^*) = v(q)`. -/
theorem intValuation_qstar (v : HeightOneSpectrum (𝓞 K)) (q : ℕ) :
    v.intValuation ((qstar q : ℤ) : 𝓞 K) = v.intValuation ((q : ℤ) : 𝓞 K) := by
  unfold qstar
  push_cast
  rw [map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]

/-- **`v(h_x) = 1`** at a place `v` over `q ∈ Q` with `λ_q(x) = 1`, `(q) = v w`, `v ≠ w`. -/
theorem intValuation_h {S : Finset ℕ} {k : ℤ} {F : Family} (hF : F.Admissible S k)
    (x : Addr F.b) {q : ℕ} (hq : q ∈ F.Q) (hlam : F.lam q x = 1)
    {v w : HeightOneSpectrum (𝓞 K)}
    (hvw : v.asIdeal * w.asIdeal = Ideal.span {((q : ℤ) : 𝓞 K)}) (hne : v ≠ w) :
    v.intValuation ((F.h x : ℤ) : 𝓞 K) = WithZero.exp (-1 : ℤ) := by
  have hqv : ((q : ℤ) : 𝓞 K) ∈ v.asIdeal := by
    have h1 : ((q : ℤ) : 𝓞 K) ∈ Ideal.span {((q : ℤ) : 𝓞 K)} := Ideal.mem_span_singleton_self _
    rw [← hvw] at h1
    exact (Ideal.mul_le_left : v.asIdeal * w.asIdeal ≤ v.asIdeal) h1
  unfold Family.h
  rw [Int.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ hq]
  have hrest : ∏ q' ∈ F.Q.erase q, v.intValuation (((qstar q' ^ (F.lam q' x).val : ℤ)) : 𝓞 K)
      = 1 := by
    refine Finset.prod_eq_one fun q' hq' => ?_
    obtain ⟨hne', hq'Q⟩ := Finset.mem_erase.mp hq'
    rw [Int.cast_pow, map_pow, intValuation_qstar,
      HeightOneSpectrum.intValuation_eq_one_iff.mpr
        (natCast_not_mem_of_ne (hF q hq).1 (hF q' hq'Q).1 (Ne.symm hne') hqv), one_pow]
  rw [hrest, mul_one, hlam, Int.cast_pow, map_pow, intValuation_qstar,
    intValuation_eq_of_mul hvw hne]
  simp

/-- **M1.** At a place `v` over `q ∈ Q` with `λ_q(x) = 1`, `(q) = v w` and `v ≠ w`, the
normalized valuation of `h_x` in `K_v` is `1`. This is the hypothesis `hv` of
`LocalContractions.exists_actual_primitive_inertia`. -/
theorem toAdd_normalizedValuation_h {S : Finset ℕ} {k : ℤ} {F : Family} (hF : F.Admissible S k)
    (x : Addr F.b) {q : ℕ} (hq : q ∈ F.Q) (hlam : F.lam q x = 1)
    {v w : HeightOneSpectrum (𝓞 K)}
    (hvw : v.asIdeal * w.asIdeal = Ideal.span {((q : ℤ) : 𝓞 K)}) (hne : v ≠ w)
    (hh0 : algebraMap K (v.adicCompletion K) ((F.h x : ℤ) : K) ≠ 0) :
    (TauCeti.normalizedValuation (v.adicCompletion K)
      (Units.mk0 (algebraMap K (v.adicCompletion K) ((F.h x : ℤ) : K)) hh0)).toAdd = 1 := by
  have h0 : ((F.h x : ℤ) : K) ≠ 0 := fun h => hh0 (by rw [h, map_zero])
  have hu : Units.mk0 (algebraMap K (v.adicCompletion K) ((F.h x : ℤ) : K)) hh0 =
      Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
        (Units.mk0 _ h0) := Units.ext rfl
  have key := HeightOneSpectrum.coe_normalizedValuation_unitsMap_algebraMap (K := K) v
    (Units.mk0 _ h0)
  rw [← hu, Units.val_mk0] at key
  have hval : HeightOneSpectrum.valuation K v ((F.h x : ℤ) : K) = WithZero.exp (-1 : ℤ) := by
    rw [show ((F.h x : ℤ) : K) = algebraMap (𝓞 K) K ((F.h x : ℤ) : 𝓞 K) from
      (map_intCast _ _).symm, HeightOneSpectrum.valuation_of_algebraMap]
    exact intValuation_h hF x hq hlam hvw hne
  rw [hval, ← WithZero.exp_neg, neg_neg] at key
  have key' := WithZero.coe_injective key
  rw [key']
  rfl

end Valuation

section Places

/-- A prime ideal containing `p` with `(p) = a b` is `a` or `b`. -/
theorem eq_or_eq_of_mul {v a b : HeightOneSpectrum (𝓞 K)} {p : 𝓞 K}
    (hab : a.asIdeal * b.asIdeal = Ideal.span {p}) (hp : p ∈ v.asIdeal) : v = a ∨ v = b := by
  have hle : a.asIdeal * b.asIdeal ≤ v.asIdeal := by
    rw [hab, Ideal.span_singleton_le_iff_mem]
    exact hp
  rcases v.isPrime.mul_le.mp hle with h | h
  · exact Or.inl (HeightOneSpectrum.ext ((a.isMaximal.eq_of_le v.isPrime.ne_top h).symm))
  · exact Or.inr (HeightOneSpectrum.ext ((b.isMaximal.eq_of_le v.isPrime.ne_top h).symm))

omit [NumberField K] in
/-- A place dividing `h_x` lies over some `q ∈ Q` with `λ_q(x) = 1`. -/
theorem exists_lam_of_mem_placesOf {F : Family} (x : Addr F.b) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ placesOf K (F.h x)) :
    ∃ q ∈ F.Q, F.lam q x = 1 ∧ ((q : ℤ) : 𝓞 K) ∈ v.asIdeal := by
  have hv' : ((F.h x : ℤ) : 𝓞 K) ∈ v.asIdeal := hv
  unfold Family.h at hv'
  rw [Int.cast_prod] at hv'
  have := v.isPrime
  obtain ⟨q, hq, hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp hv'
  rw [Int.cast_pow] at hmem
  have hval : (F.lam q x).val ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hmem
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)
  have hlam : F.lam q x = 1 := by
    have key : ∀ a : ZMod 2, a.val ≠ 0 → a = 1 := by decide
    exact key _ hval
  refine ⟨q, hq, hlam, ?_⟩
  have hs : ((qstar q : ℤ) : 𝓞 K) ∈ v.asIdeal := v.isPrime.mem_of_pow_mem _ hmem
  unfold qstar at hs
  push_cast at hs
  have h2 := Ideal.mul_mem_left v.asIdeal ((-1 : 𝓞 K) ^ ((q - 1) / 2)) hs
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h2
  exact_mod_cast h2

variable {ℓ : ℕ} {Q : Finset ℕ}

/-- **The two orientations above `q ∈ Q` are distinct**: the moving exponent at the stage `1`
takes the values `1` and `-1 ≠ 1` on Frobenius lifts there. -/
theorem orient_ne_orientBar (Ψ : FamilyMovingCharacter K ℓ Q) {q : ℕ} (hq : q ∈ Q) :
    Ψ.orient q ≠ Ψ.orientBar q := by
  intro h
  have hbar := Ψ.orientBar_neg 1 q hq
  rw [← h] at hbar
  obtain ⟨φ, hφ⟩ := TauCeti.exists_isArithFrobeniusLift ((Ψ.orient q).adicCompletion K)
  have e := (Ψ.orient_one 1 q hq φ hφ).symm.trans (hbar φ hφ)
  have e' : (1 : ZMod (2 ^ (2 * 1))) = -1 := congrArg Multiplicative.toAdd e
  exact absurd e' (by decide)

/-- **Over genuine data the orientations multiply to `(q)`.** -/
theorem orient_mul_orientBar_genuine (G : GenuineFamilyMovingCharacter K ℓ Q) {q : ℕ}
    (hq : q ∈ Q) :
    (G.toFamily.orient q).asIdeal * (G.toFamily.orientBar q).asIdeal =
      Ideal.span {((q : ℤ) : 𝓞 K)} := by
  have h := G.C.𝔭_mul (G.o q)
  rw [G.p_o q hq] at h
  exact h

/-- **M4, the old places.** For a support of the text's shape
`T = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)` with exact moving support `Sr(s) = {v ∣ r_s}`, a place of `T`
off `2N` is an orientation or a conjugate orientation of some `q ∈ Q` with `λ_q(x) = 1`, or lies
over the moving prime `r_s`. -/
theorem oldPlace_cases {F : Family}
    (x : Addr F.b) (Ψ : FamilyMovingCharacter K ℓ F.Q)
    (hsplit : ∀ q ∈ F.Q, (Ψ.orient q).asIdeal * (Ψ.orientBar q).asIdeal =
      Ideal.span {((q : ℤ) : 𝓞 K)})
    {s : ℕ} (hex : Ψ.Sr s = placesOf K (Ψ.r s : ℤ))
    {T : Set (HeightOneSpectrum (𝓞 K))}
    (hT : T = placesTwoN K ℓ ∪ placesOf K (F.h x) ∪ Ψ.Sr s)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ T) (h2N : v ∉ placesTwoN K ℓ) :
    (∃ q ∈ F.Q, F.lam q x = 1 ∧ (v = Ψ.orient q ∨ v = Ψ.orientBar q)) ∨
      v ∈ placesOf K (Ψ.r s : ℤ) := by
  rw [hT] at hv
  rcases hv with (h | h) | h
  · exact absurd h h2N
  · obtain ⟨q, hq, hlam, hqv⟩ := exists_lam_of_mem_placesOf x h
    exact Or.inl ⟨q, hq, hlam, eq_or_eq_of_mul (hsplit q hq) hqv⟩
  · rw [hex] at h
    exact Or.inr h

end Places

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP
