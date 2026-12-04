import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.RelaxedPres

/-!
# (c) `Loc2NHypR` from the local squareclasses of the `h_x` at `2N`

The universal character `ε` is trivial on a decomposition group above `2N` as soon as every
`h_x` is a square in the completion there (tex 3433–3437: every `h_x` has the local squareclass of
`h₀ = 1` at `2N`), per address, not per prime:

* `eq_one_of_sgnChar`: the sign characters separate `SignGroup b` (PROVED);
* `univQuad_eq_one_of_fix`: `ε(σ) = 1` if `σ` fixes a square root of every `h_x` (PROVED, from
  main's `sgnChar_univQuad_eq_quadChar`);
* `galS_locMap_fix_of_isSquare`: a decomposition element `locMap v σ` fixes every square root in
  `K_S` of an element that is a square in `K_v` (PROVED, from main's `coe_galS_locMap` and
  `decompEmb_decompMap`);
* **`loc2NHypR_of_isSquare`**: `Loc2NHypR` for the universal family character, from the local
  squares of every `h_x` at the places above `2N` (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Determinant (SignGroup sgnChar)
open ZInQ.Contrib.OneProof.MsFamilySelmer (univQuad famChar quadSign quadChar_apply
  sgnChar_univQuad_eq_quadChar)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

/-- **The sign characters separate the sign group.** PROVED. -/
theorem eq_one_of_sgnChar {b : ℕ} (g : SignGroup b) (h : ∀ x : Addr b, sgnChar x g = 1) :
    g = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  have hi := h (Pi.single i 1)
  simp only [sgnChar, MonoidHom.coe_mk, OneHom.coe_mk] at hi
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun hi' => absurd (Finset.mem_univ i) hi')] at hi
  simp only [Pi.single_eq_same, one_mul] at hi
  by_contra hne
  have hne' : Multiplicative.toAdd g i ≠ 0 := by simpa using hne
  simp only [hne', ↓reduceIte] at hi
  exact absurd hi (by decide)

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- **`ε(σ) = 1` if `σ` fixes a square root of every `h_x`.** PROVED. -/
theorem univQuad_eq_one_of_fix (F : Family) (sq : F.Q → KS K S)
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap K (KS K S) ((qstar (q : ℕ) : ℤ) : K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (σ : GKS K S)
    (hfix : ∀ x : Addr F.b, ∃ (sh : KS K S)
      (_ : sh ^ 2 = algebraMap K (KS K S) ((F.h x : ℤ) : K)) (_ : sh ≠ 0),
      galS K S σ sh = sh) :
    univQuad F sq hsq hsq0 σ = 1 := by
  refine eq_one_of_sgnChar _ fun x => ?_
  obtain ⟨sh, hsh, hsh0, hfx⟩ := hfix x
  rw [sgnChar_univQuad_eq_quadChar F sq hsq hsq0 x sh hsh hsh0, quadChar_apply]
  simp [quadSign, hfx]

/-- **A decomposition element fixes the square roots of local squares.** PROVED. -/
theorem galS_locMap_fix_of_isSquare (v : HeightOneSpectrum (𝓞 K)) (y : KS K S) {h : K}
    (hy : y ^ 2 = algebraMap K (KS K S) h)
    (hsq : IsSquare (algebraMap K (v.adicCompletion K) h)) (σ : Gloc K v) :
    galS K S (locMap K S v σ) y = y := by
  obtain ⟨c, hc⟩ := hsq
  apply Subtype.ext
  rw [ZInQ.Manuscript.AppEK1.coe_galS_locMap]
  set e := ZInQ.Manuscript.RC.KummerMaps.decompEmb K v
  apply e.toRingHom.injective
  change e _ = e _
  rw [ZInQ.Manuscript.RC.KummerMaps.decompEmb_decompMap]
  have hY : (e (y : AlgebraicClosure K)) ^ 2 =
      algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) c ^ 2 := by
    rw [← map_pow, ← map_pow]
    have h1 : ((y : AlgebraicClosure K)) ^ 2 = algebraMap K (AlgebraicClosure K) h := by
      have := congrArg Subtype.val hy
      simpa using this
    rw [h1, AlgHom.commutes, pow_two, ← hc]
    rw [IsScalarTower.algebraMap_apply K (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hY with h | h
  · rw [h]
    exact AlgEquiv.commutes σ c
  · rw [h, map_neg]
    exact congrArg Neg.neg (AlgEquiv.commutes σ c)

omit [NumberField K] in
/-- The canonical square root `∏_q √q*^{λ_q(x)}` of `h_x`. PROVED. -/
theorem sqrt_h_of (F : Family) (sq : F.Q → KS K S)
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap K (KS K S) ((qstar (q : ℕ) : ℤ) : K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (x : Addr F.b) :
    (∏ q : F.Q, sq q ^ (F.lam q x).val) ^ 2 = algebraMap K (KS K S) ((F.h x : ℤ) : K) ∧
      (∏ q : F.Q, sq q ^ (F.lam q x).val) ≠ 0 := by
  refine ⟨?_, Finset.prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ (hsq0 q)⟩
  rw [← Finset.prod_pow]
  simp_rw [← pow_mul, mul_comm _ 2, pow_mul, hsq]
  rw [Family.h, Int.cast_prod, map_prod, ← Finset.prod_coe_sort F.Q]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Int.cast_pow, map_pow]

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q}

/-- **`Loc2NHypR` from the local squareclasses of every `h_x` above `2N`** (tex 3433–3437).
PROVED. -/
theorem loc2NHypR_of_isSquare (U : RelaxedUnivPres C D F Ψ) (s : ℕ) (sq : F.Q → KS C.K (U.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0)
    (h2N : ∀ v ∈ U.Pk, ∀ x : Addr F.b,
      IsSquare (algebraMap C.K (v.adicCompletion C.K) ((F.h x : ℤ) : C.K))) :
    U.Loc2NHypR s (U.famCharR s sq hsq hsq0) := by
  intro v hv g
  have hU : univQuad F sq hsq hsq0 (locMap C.K (U.S₀ s) v.1 g) = 1 :=
    univQuad_eq_one_of_fix F sq hsq hsq0 _ fun x =>
      ⟨_, (sqrt_h_of F sq hsq hsq0 x).1, (sqrt_h_of F sq hsq hsq0 x).2,
        galS_locMap_fix_of_isSquare v.1 _ (sqrt_h_of F sq hsq hsq0 x).1 (h2N v.1 hv x) g⟩
  have hE : U.famCharR s sq hsq hsq0 (locMap C.K (U.S₀ s) v.1 g) =
      Units.map (algebraMap (HeegnerAlgebra.Acoef s)
        (MonoidAlgebra (HeegnerAlgebra.Acoef s) (SignGroup F.b))).toMonoidHom
        (((U.ψf s s).comp (U.ξ s)) (locMap C.K (U.S₀ s) v.1 g)) := by
    simp only [RelaxedUnivPres.famCharR, famChar, charMul, MonoidHom.coe_mk, OneHom.coe_mk,
      MonoidHom.coe_comp, Function.comp_apply, hU, map_one, one_mul]
  rw [hE]
  congr 1
  change ((U.ψf s s).comp (U.ξ s)) _ =
    charMul ((intUnitsTo _).comp (quadChar (1 : KS C.K (U.S₀ s)) (one_sq_KS _) one_ne_zero))
      ((U.ψf s s).comp (U.ξ s)) _
  simp only [charMul, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp, Function.comp_apply,
    quadChar_one_KS, map_one, one_mul]

/-! ### Local squares from the squareclass conditions (Hensel in `𝒪_v`) -/

/-- Coprime integers cannot both lie in a proper ideal (as in `GuardUnused.false_of_int_mem`).
PROVED. -/
theorem false_of_int_mem' {R : Type*} [CommRing R] {I : Ideal R} (hI : I ≠ ⊤) {q : ℕ}
    (hq : q.Prime) {z : ℤ} (hz : ¬ (q : ℤ) ∣ z) (hqI : (q : R) ∈ I) (hzI : (z : R) ∈ I) : False := by
  have hcop : IsCoprime (q : ℤ) z :=
    (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hq)).mpr hz
  obtain ⟨u, w, huw⟩ := hcop
  apply hI
  rw [Ideal.eq_top_iff_one]
  have : ((u * q + w * z : ℤ) : R) = 1 := by rw [huw, Int.cast_one]
  rw [← this]
  push_cast
  exact I.add_mem (I.mul_mem_left _ (by exact_mod_cast hqI)) (I.mul_mem_left _ hzI)

/-- An integer in `v` lies in the maximal ideal of `𝒪_v`. PROVED. -/
theorem int_mem_maximalIdeal (v : HeightOneSpectrum (𝓞 K)) {z : ℤ}
    (hz : ((z : ℤ) : 𝓞 K) ∈ v.asIdeal) :
    ((z : ℤ) : v.adicCompletionIntegers K) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have h := (HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff (K := K) v
    ((z : ℤ) : 𝓞 K)).not
  rw [map_intCast] at h
  exact h.mpr (not_not.mpr hz)

/-- An integer outside `v` is a unit of `𝒪_v`. PROVED. -/
theorem int_isUnit (v : HeightOneSpectrum (𝓞 K)) {z : ℤ}
    (hz : ((z : ℤ) : 𝓞 K) ∉ v.asIdeal) : IsUnit ((z : ℤ) : v.adicCompletionIntegers K) := by
  have h := (HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff (K := K) v
    ((z : ℤ) : 𝓞 K)).mpr hz
  rwa [map_intCast] at h

/-- **A square in `𝒪_v` from the squareclass condition `SquareAt p d` at `v ∣ p`** (Hensel in the
henselian `𝒪_v`; at `p = 2` through `X² + X − 2m`, `d = 8m + 1`). PROVED. -/
theorem exists_sq_of_squareAt (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hpv : ((p : ℤ) : 𝓞 K) ∈ v.asIdeal) {d : ℤ} (hd : GenusOdd.SquareAt p d) :
    ∃ a : v.adicCompletionIntegers K, a ^ 2 = (d : v.adicCompletionIntegers K) := by
  have hvt : v.asIdeal ≠ ⊤ := v.isPrime.ne_top
  obtain ⟨hpd, h2, hodd⟩ := hd
  by_cases hp2 : p = 2
  · subst hp2
    have h8 := h2 rfl
    set m := d / 8 with hm
    have hdm : d = 8 * m + 1 := by omega
    set f : Polynomial (v.adicCompletionIntegers K) :=
      Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (((2 * m : ℤ)) : v.adicCompletionIntegers K)
      with hfdef
    have hf : f.Monic := by rw [hfdef]; monicity!
    have h1 : Polynomial.eval 0 f ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
      have hz : (((-(2 * m)) : ℤ) : 𝓞 K) ∈ v.asIdeal := by
        have h2v : ((2 : ℤ) : 𝓞 K) ∈ v.asIdeal := by exact_mod_cast hpv
        have := v.asIdeal.mul_mem_right ((-m : ℤ) : 𝓞 K) h2v
        convert this using 1
        push_cast
        ring
      have := int_mem_maximalIdeal v hz
      simp only [hfdef, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      push_cast at this ⊢
      simpa using this
    have h2' : IsUnit (Polynomial.eval 0 (Polynomial.derivative f)) := by
      simp [hfdef]
    obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian f hf 0 h1 h2'
    refine ⟨2 * a + 1, ?_⟩
    have ha' : a ^ 2 + a - ((2 * m : ℤ) : v.adicCompletionIntegers K) = 0 := by
      simpa [hfdef] using ha
    rw [hdm]
    push_cast at ha' ⊢
    linear_combination 4 * ha'
  · obtain ⟨c, hc⟩ := hodd hp2
    have : NeZero p := ⟨hp.ne_zero⟩
    set c0 : ℤ := (c.val : ℤ) with hc0def
    have hc0 : ((c0 : ℤ) : ZMod p) = c := by simp [hc0def]
    have hdvd : (p : ℤ) ∣ c0 ^ 2 - d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hc0, hc]
      ring
    obtain ⟨t, ht⟩ := hdvd
    set f : Polynomial (v.adicCompletionIntegers K) :=
      Polynomial.X ^ 2 - Polynomial.C ((d : ℤ) : v.adicCompletionIntegers K) with hfdef
    have hf : f.Monic := by rw [hfdef]; monicity!
    have hmem : (((c0 ^ 2 - d : ℤ)) : 𝓞 K) ∈ v.asIdeal := by
      rw [ht]; push_cast; exact v.asIdeal.mul_mem_right _ (by exact_mod_cast hpv)
    have h1 : Polynomial.eval ((c0 : ℤ) : v.adicCompletionIntegers K) f ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
      have := int_mem_maximalIdeal v hmem
      simp only [hfdef, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      push_cast at this
      exact this
    have hnot : (((2 * c0 : ℤ)) : 𝓞 K) ∉ v.asIdeal := by
      intro h
      push_cast at h
      rcases v.isPrime.mem_or_mem h with h' | h'
      · refine false_of_int_mem' hvt hp (z := 2) ?_ (by exact_mod_cast hpv) (by exact_mod_cast h')
        intro hd2
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hd2)
        exact hp2 this
      · have hsq : ((c0 : ℤ) : 𝓞 K) ^ 2 ∈ v.asIdeal := Ideal.pow_mem_of_mem _ h' 2 two_pos
        have hdv : ((d : ℤ) : 𝓞 K) ∈ v.asIdeal := by
          have := v.asIdeal.sub_mem hsq hmem
          push_cast at this
          simpa using this
        exact false_of_int_mem' hvt hp hpd (by exact_mod_cast hpv) hdv
    have h2' : IsUnit (Polynomial.eval ((c0 : ℤ) : v.adicCompletionIntegers K)
        (Polynomial.derivative f)) := by
      have := int_isUnit v hnot
      simp only [hfdef, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      push_cast at this ⊢
      simpa using this
    obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian f hf _ h1 h2'
    exact ⟨a, by simpa [hfdef, sub_eq_zero] using ha⟩

/-- A square in `𝒪_v` is a square in `K_v`. PROVED. -/
theorem isSquare_of_exists_sq (v : HeightOneSpectrum (𝓞 K)) {d : ℤ}
    (h : ∃ a : v.adicCompletionIntegers K, a ^ 2 = (d : v.adicCompletionIntegers K)) :
    IsSquare (algebraMap K (v.adicCompletion K) ((d : ℤ) : K)) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(a : v.adicCompletion K), ?_⟩
  have := congrArg (fun y : v.adicCompletionIntegers K => (y : v.adicCompletion K)) ha
  simp only [map_intCast] at this ⊢
  rw [← pow_two]
  push_cast at this
  exact this.symm

omit [NumberField K] in
/-- **A prime place containing a nonzero natural number contains one of its prime factors.**
PROVED. -/
theorem exists_prime_mem (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) (hn : n ≠ 0)
    (hv : ((n : ℕ) : 𝓞 K) ∈ v.asIdeal) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      exact absurd (by simpa using hv) (Ideal.ne_top_iff_one _ |>.mp v.isPrime.ne_top)
    · have hp := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hv' : ((n.minFac : ℕ) : 𝓞 K) * ((m : ℕ) : 𝓞 K) ∈ v.asIdeal := by
        rw [← Nat.cast_mul, ← hm]; exact hv
      rcases v.isPrime.mem_or_mem hv' with h | h
      · exact ⟨n.minFac, hp, Nat.minFac_dvd n, h⟩
      · have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn hm
        have hlt : m < n := by
          rw [hm]
          exact lt_mul_left (Nat.pos_of_ne_zero hm0) hp.one_lt
        obtain ⟨p, hpp, hpd, hpv⟩ := ih m hlt hm0 h
        exact ⟨p, hpp, hpd.trans (Dvd.intro_left _ hm.symm), hpv⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
