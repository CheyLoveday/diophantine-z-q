import ZInQKernel.Contrib.OneProof.AppEK1.IwasawaDivisibility
import ZInQKernel.Contrib.OneProof.AppEK1.LambdaIwasawa

/-!
# Characters of the real cyclotomic tower, and the twisted Dirichlet characters `χ_x ρ`

Inputs for the reciprocity leaf (R1) of the retained Kato classes.

* `IsGammaChar n ρ`: `ρ` is an even Dirichlet character modulo `2^{n+2}` of exact order `2ⁿ`,
  i.e. a character of `Γ_{n+2} = (ℤ/2^{n+2})ˣ/{±1}` of exact order `2ⁿ`. Every `n` has one
  (`exists_gammaChar`, from the cyclic group `Γ_{n+2}` of order `2ⁿ`), and the property is stable
  under inversion (`isGammaChar_inv`).
* `famDirChar`: the quadratic character `χ_x = χ_{h(x)}` of a binary family as a complex
  Dirichlet character modulo `4|h(x)|`. It is **defined from the Galois character** `famChar`
  through the cyclotomic character, so it matches the character of the Iwasawa modules by
  construction: `famDirChar_cycS` (on `G_{ℚ,S}`) and `famDirChar_cycS_absolute` (on `G_ℚ`, against
  `famCharQ`). The identification of Dirichlet and Galois characters is the arithmetic one:
  `cycS σ` is the `a` with `σ(ζ) = ζ^a`, so the value of `famDirChar` at a prime `ℓ ∉ S` is the
  value of `χ_x` at the arithmetic Frobenius at `ℓ`, Kato's normalization (`σ_ℓ`, 13.1).
* `famTwistChar fam hN x n ρ = χ_x ρ` modulo `|h(x)| 2^{n+2}`, and `famPrimes fam = prime(2NF)`.
* `charOnPrimeToS_famTwist_injective`: along a choice of `Γ`-characters `ρₙ` of exact order `2ⁿ`,
  `n ↦ χ_x ρₙ` is injective on Kato's union of character groups (`charOnPrimeToS`), so
  Kato's Thm. 13.5(2) (Rohrlich) leaves only finitely many `n` with `L_S(E, χ_x ρₙ, 1) = 0`
  (`finite_setOf_LSValueVanishes`).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.PoleS12

/-! ### Characters of `Γ` of exact order `2ⁿ` -/

/-- **A character of the real cyclotomic tower of exact order `2ⁿ`**: an even Dirichlet
character modulo `2^{n+2}` of exact order `2ⁿ` (a character of `Γ_{n+2} = (ℤ/2^{n+2})ˣ/{±1}`). -/
def IsGammaChar (n : ℕ) (ρ : DirichletCharacter ℂ (2 ^ (n + 2))) : Prop :=
  ρ.Even ∧ orderOf ρ = 2 ^ n

theorem isGammaChar_inv {n : ℕ} {ρ : DirichletCharacter ℂ (2 ^ (n + 2))} :
    IsGammaChar n ρ⁻¹ ↔ IsGammaChar n ρ := by
  unfold IsGammaChar DirichletCharacter.Even
  rw [orderOf_inv, MulChar.inv_apply_eq_inv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [Ring.inverse_eq_inv'] at h1
    exact inv_eq_one.mp h1
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, Ring.inverse_one], h2⟩

/-- A character `Γ_{n+2} → ℂˣ` of exact order `2ⁿ`. -/
theorem exists_gammaLevel_hom (n : ℕ) :
    ∃ ψ : GammaLevel (n + 2) →* ℂˣ, orderOf ψ = 2 ^ n := by
  have hprim := Complex.isPrimitiveRoot_exp (2 ^ n) (pow_ne_zero n two_ne_zero)
  set ζ : ℂˣ := (hprim.isUnit (pow_ne_zero n two_ne_zero)).unit
  have hζ : orderOf ζ = 2 ^ n := by
    rw [← orderOf_units]
    exact hprim.eq_orderOf.symm
  have hg : ∀ g : GammaLevel (n + 2), g ∈ Subgroup.zpowers (gammaGen (n + 2)) := fun g => by
    rw [zpowers_gammaGen]; exact Subgroup.mem_top g
  have hdvd : orderOf ζ ∣ orderOf (gammaGen (n + 2)) := by rw [hζ, orderOf_gammaGen_two]
  refine ⟨monoidHomOfForallMemZpowers hg hdvd, Nat.dvd_antisymm ?_ ?_⟩
  · refine orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun g => ?_)
    rw [MonoidHom.pow_apply, ← map_pow, ← card_gammaLevel_two n, pow_card_eq_one', map_one,
      MonoidHom.one_apply]
  · have h := orderOf_map_dvd
      (MonoidHom.eval (gammaGen (n + 2)) : (GammaLevel (n + 2) →* ℂˣ) →* ℂˣ)
      (monoidHomOfForallMemZpowers hg hdvd)
    rwa [show (MonoidHom.eval (gammaGen (n + 2))) (monoidHomOfForallMemZpowers hg hdvd) = ζ from
      monoidHomOfForallMemZpowers_apply_gen hg hdvd, hζ] at h

/-- **`Γ`-characters of every order exist**. -/
theorem exists_gammaChar (n : ℕ) : ∃ ρ : DirichletCharacter ℂ (2 ^ (n + 2)), IsGammaChar n ρ := by
  obtain ⟨ψ, hψ⟩ := exists_gammaLevel_hom n
  refine ⟨MulChar.ofUnitHom (ψ.comp (gammaProj (n + 2))), ?_, ?_⟩
  · change MulChar.ofUnitHom _ (-1) = 1
    rw [← Units.val_one, ← Units.val_neg, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      gammaProj_neg_one, map_one, Units.val_one]
  · rw [← hψ]
    refine orderOf_eq_orderOf_iff.mpr fun k => ?_
    constructor
    · intro h
      refine MonoidHom.ext fun g => ?_
      obtain ⟨u, rfl⟩ := gammaProj_surjective (n + 2) g
      have := congrArg (fun χ : DirichletCharacter ℂ (2 ^ (n + 2)) => χ (u : ZMod (2 ^ (n + 2)))) h
      simp only [MulChar.pow_apply_coe, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
        MulChar.one_apply_coe] at this
      rw [MonoidHom.pow_apply, MonoidHom.one_apply]
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, this, Units.val_one])
    · intro h
      refine MulChar.ext fun u => ?_
      rw [MulChar.pow_apply_coe, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
        MulChar.one_apply_coe, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, h,
        MonoidHom.one_apply, Units.val_one]

/-- A fixed choice of a `Γ`-character of exact order `2ⁿ`. -/
def gammaChar (n : ℕ) : DirichletCharacter ℂ (2 ^ (n + 2)) := (exists_gammaChar n).choose

theorem isGammaChar_gammaChar (n : ℕ) : IsGammaChar n (gammaChar n) :=
  (exists_gammaChar n).choose_spec

/-! ### The family character `χ_x` as a Dirichlet character -/

section Family

variable {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2)

/-- The primes of `S = prime(2NF)`, as a finite set of natural numbers. -/
def famPrimes : Finset ℕ := (2 * N * supportProduct fam).primeFactors

theorem prime_of_mem_famPrimes {p : ℕ} (hp : p ∈ famPrimes fam) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

include hN in
theorem primeFactors_primLevel_subset (n : ℕ) :
    (primLevel fam x n).primeFactors ⊆ famPrimes fam := fun p hp =>
  Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    primLevel_primes fam x n p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
    mul_ne_zero (mul_ne_zero two_ne_zero hN) (supportProduct_ne_zero fam)⟩

/-- **The quadratic character `χ_x = χ_{h(x)}` as a complex Dirichlet character modulo `4|h(x)|`**,
defined from the Galois character `famChar` of the Iwasawa modules (through `primChar`). -/
def famDirChar : DirichletCharacter ℂ (primLevel fam x 2) :=
  MulChar.ofUnitHom ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp (primChar fam hN x le_rfl))

/-- **Glue: `famDirChar` is the Galois character of the Iwasawa modules**, read through the
cyclotomic character `cycS` of `G_{ℚ,S}`. -/
theorem famDirChar_cycS (σ : GKS ℚ (familyPlaces fam)) :
    famDirChar fam hN x
        ((cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x 2)) σ : (ZMod _)ˣ) :
          ZMod (primLevel fam x 2)) =
      ((famChar fam hN x σ : ℤ) : ℂ) := by
  rw [famDirChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, primChar_cycS]
  rfl

/-- **Glue on `G_ℚ`**: `famDirChar` agrees with `famCharQ` (the character used in hypothesis (v)
of the Iwasawa print). -/
theorem famDirChar_cycS_absolute (σ : GalQ) :
    famDirChar fam hN x
        ((cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x 2))
          (resAbsCont ℚ (familyPlaces fam) σ) : (ZMod _)ˣ) : ZMod (primLevel fam x 2)) =
      ((famCharQ fam hN x σ : ℤ) : ℂ) :=
  famDirChar_cycS fam hN x _

theorem famDirChar_sq_unit (u : (ZMod (primLevel fam x 2))ˣ) :
    famDirChar fam hN x (u : ZMod (primLevel fam x 2)) ^ 2 = 1 := by
  rw [famDirChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  rcases Int.units_eq_one_or (primChar fam hN x le_rfl u) with h | h <;> simp [h]

theorem primLevel_two_dvd (n : ℕ) : primLevel fam x 2 ∣ primLevel fam x (n + 2) :=
  Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 (Nat.le_add_left 2 n))

theorem twoPow_dvd_primLevel (n : ℕ) : 2 ^ (n + 2) ∣ primLevel fam x (n + 2) :=
  dvd_mul_left _ _

/-- **The twisted character `χ_x ρ`** modulo `|h(x)| 2^{n+2}`, for a character `ρ` modulo
`2^{n+2}`. -/
def famTwistChar (n : ℕ) (ρ : DirichletCharacter ℂ (2 ^ (n + 2))) :
    DirichletCharacter ℂ (primLevel fam x (n + 2)) :=
  DirichletCharacter.changeLevel (primLevel_two_dvd fam x n) (famDirChar fam hN x) *
    DirichletCharacter.changeLevel (twoPow_dvd_primLevel fam x n) ρ

/-! ### Distinct orders give distinct characters on Kato's union -/

/-- A natural number coprime to `prime(2NF)` and congruent to a given unit modulo `2^K`. -/
theorem exists_nat_coprime_famPrimes (K : ℕ) (u : (ZMod (2 ^ (K + 1)))ˣ) :
    ∃ a : ℕ, ((a : ZMod (2 ^ (K + 1))) = u) ∧ a.Coprime (primeProd (famPrimes fam)) := by
  classical
  set Q := primeProd ((famPrimes fam).erase 2)
  have hQ : Nat.Coprime (2 ^ (K + 1)) Q := by
    refine Nat.Coprime.pow_left (K + 1) (Nat.Coprime.prod_right fun p hp => ?_)
    have hp2 := Finset.ne_of_mem_erase hp
    exact (Nat.coprime_primes Nat.prime_two
      (prime_of_mem_famPrimes fam (Finset.mem_of_mem_erase hp))).mpr hp2.symm
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hQ (u : ZMod (2 ^ (K + 1))).val 1
  refine ⟨a, ?_, Nat.Coprime.prod_right fun p hp => ?_⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ha1, ZMod.natCast_zmod_val]
  · by_cases hp2 : p = 2
    · subst hp2
      have hg := Nat.ModEq.gcd_eq ha1
      rw [ZMod.val_coe_unit_coprime u] at hg
      exact Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (Nat.succ_ne_zero K)) hg
    · have hpQ : p ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hp2, hp⟩)
      have hg := Nat.ModEq.gcd_eq (Nat.ModEq.of_dvd hpQ ha2)
      rwa [Nat.gcd_one_left] at hg

theorem coprime_of_coprime_primeProd {a M : ℕ} (hM : M ≠ 0) (hsub : M.primeFactors ⊆ famPrimes fam)
    (ha : a.Coprime (primeProd (famPrimes fam))) : a.Coprime M := by
  refine Nat.coprime_of_dvd fun k hk hka hkM => ?_
  have hkS : k ∈ famPrimes fam := hsub (Nat.mem_primeFactors.mpr ⟨hk, hkM, hM⟩)
  have hkP : k ∣ primeProd (famPrimes fam) := Finset.dvd_prod_of_mem (fun p => p) hkS
  have h1 := Nat.dvd_gcd hka hkP
  rw [Nat.Coprime.gcd_eq_one ha] at h1
  exact hk.one_lt.ne' (Nat.dvd_one.mp h1)

theorem primLevel_ne_zero' (n : ℕ) : primLevel fam x n ≠ 0 :=
  mul_ne_zero (NeZero.ne _) (pow_ne_zero _ two_ne_zero)

theorem famDirChar_natCast_ne_zero {a : ℕ} (ha : a.Coprime (primeProd (famPrimes fam))) :
    famDirChar fam hN x a ≠ 0 := by
  have hL := coprime_of_coprime_primeProd fam (primLevel_ne_zero' fam x 2)
    (primeFactors_primLevel_subset fam hN x 2) ha
  intro h0
  have h := famDirChar_sq_unit fam hN x (ZMod.unitOfCoprime a hL)
  rw [ZMod.coe_unitOfCoprime, h0] at h
  norm_num at h

theorem famTwistChar_apply_nat {n : ℕ} (ρ : DirichletCharacter ℂ (2 ^ (n + 2))) {a : ℕ}
    (ha : a.Coprime (primeProd (famPrimes fam))) :
    famTwistChar fam hN x n ρ a = famDirChar fam hN x a * ρ a := by
  have hL := coprime_of_coprime_primeProd fam (primLevel_ne_zero' fam x (n + 2))
    (primeFactors_primLevel_subset fam hN x (n + 2)) ha
  have hw := ZMod.coe_unitOfCoprime a hL
  rw [famTwistChar, MulChar.mul_apply, ← hw, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, hw,
    ZMod.cast_natCast (primLevel_two_dvd fam x n), ZMod.cast_natCast (twoPow_dvd_primLevel fam x n)]

/-- **Distinct orders give distinct characters `χ_x ρₙ` on Kato's union**: for any choice of
`Γ`-characters `ρₙ` of exact order `2ⁿ`, `n ↦ charOnPrimeToS S (χ_x ρₙ)` is injective. -/
theorem charOnPrimeToS_famTwist_injective (ρ : ∀ n, DirichletCharacter ℂ (2 ^ (n + 2)))
    (hρ : ∀ n, IsGammaChar n (ρ n)) :
    Function.Injective fun n => charOnPrimeToS (famPrimes fam) (famTwistChar fam hN x n (ρ n)) := by
  intro n n' h
  have h1 : 2 ^ (n + 2) ∣ 2 ^ (n + n' + 1 + 1) := pow_dvd_pow 2 (by omega)
  have h2 : 2 ^ (n' + 2) ∣ 2 ^ (n + n' + 1 + 1) := pow_dvd_pow 2 (by omega)
  have heq :
      DirichletCharacter.changeLevel h1 (ρ n) = DirichletCharacter.changeLevel h2 (ρ n') := by
    refine MulChar.ext fun u => ?_
    obtain ⟨a, hau, hac⟩ := exists_nat_coprime_famPrimes fam (n + n' + 1) u
    have hval := congrFun h a
    simp only [charOnPrimeToS] at hval
    rw [ite_eq_left_of_eq_true _ _ (eq_true hac),
      ite_eq_left_of_eq_true _ _ (eq_true hac), famTwistChar_apply_nat fam hN x _ hac,
      famTwistChar_apply_nat fam hN x _ hac] at hval
    have hρa := mul_left_cancel₀ (famDirChar_natCast_ne_zero fam hN x hac) hval
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd,
      DirichletCharacter.changeLevel_eq_cast_of_dvd, ← hau, ZMod.cast_natCast h1,
      ZMod.cast_natCast h2]
    exact hρa
  have ho := congrArg orderOf heq
  rw [orderOf_injective _ (DirichletCharacter.changeLevel_injective h1) (ρ n),
    orderOf_injective _ (DirichletCharacter.changeLevel_injective h2) (ρ n'), (hρ n).2,
    (hρ n').2] at ho
  exact Nat.pow_right_injective le_rfl ho

/-- **Kato's Thm. 13.5(2) along the cyclotomic tower**: for any choice of `Γ`-characters `ρₙ` of
exact order `2ⁿ`, only finitely many `n` have `L_S(E, χ_x ρₙ, 1) = 0` (`S = prime(2NF)`). -/
theorem finite_setOf_LSValueVanishes (h135 : KatoThm13_5_2) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (hmod : IsModular E) (ρ : ∀ n, DirichletCharacter ℂ (2 ^ (n + 2)))
    (hρ : ∀ n, IsGammaChar n (ρ n)) :
    {n : ℕ | LSValueVanishes E (famPrimes fam) (famTwistChar fam hN x n (ρ n))}.Finite := by
  have hV := h135 E inferInstance hmod (famPrimes fam) (fun p hp => prime_of_mem_famPrimes fam hp)
  refine (hV.preimage (charOnPrimeToS_famTwist_injective fam hN x ρ hρ).injOn).subset
    fun n hn => ?_
  exact ⟨primLevel fam x (n + 2), primLevel_ne_zero' fam x _,
    primeFactors_primLevel_subset fam hN x _, _, rfl, hn⟩

end Family

end ZInQ.Manuscript.AppEK1
