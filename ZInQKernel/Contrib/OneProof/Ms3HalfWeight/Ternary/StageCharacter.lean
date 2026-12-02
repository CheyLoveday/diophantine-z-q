import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageActual

/-!
# The scalar character of the stage weights as a Dirichlet character

For the Schwartz phase data `A = schwartzPhase C m hne` (places: the primes of `2 m N ell`), the
scalar `α(n) = ∏_{q ∈ places} α_q(n)` of an integer `n` prime to the places depends only on
`n` modulo `K = 4 m N ell` (`scalar_congr`): each local character factors through `ℤ/q` or, at
`q = 2` dividing `N`, through `ℤ/4`. Hence (`stageUnitChar`, `stageChar`)

  `α` is a character of `(ℤ/K)ˣ`, and for a ring map `φ : O → ℂ`, `φ ∘ α` is a Dirichlet
  character modulo `K` with `stageChar φ n = φ(α(n))` for `n` prime to `K` (`stageChar_natCast`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.ThetaJoin

variable {O : Type} [CommRing O] {ell N : ℕ} (C : LevelRoots O N) (m : ℕ)
  (hne : 2 * m * N * ell ≠ 0)

/-- The modulus `4 m N ell`. -/
def stageModulus (m N ell : ℕ) : ℕ := 4 * (m * N * ell)

omit [CommRing O] in
include hne in
theorem stageModulus_ne_zero : stageModulus m N ell ≠ 0 := by
  unfold stageModulus
  simp only [ne_eq, mul_eq_zero, not_or] at hne ⊢
  tauto

theorem dvd_stageModulus_of_mem {q : Prime} (hq : q ∈ exceptionalPlaces m N ell hne) :
    q.val ∣ stageModulus m N ell := by
  have h := (mem_exceptionalPlaces m N ell hne q).1 hq
  unfold stageModulus
  exact h.trans ⟨2, by ring⟩

theorem away_of_coprime_modulus (n : ℕ) (hn : Nat.Coprime n (stageModulus m N ell)) :
    (schwartzPhase C m hne).Away n := by
  intro q hq hqn
  have h1 := dvd_stageModulus_of_mem m hne hq
  have h2 : q.val ∣ Nat.gcd n (stageModulus m N ell) := Nat.dvd_gcd hqn h1
  rw [Nat.Coprime.gcd_eq_one hn] at h2
  exact q.prop.one_lt.ne' (Nat.dvd_one.1 h2)

omit [CommRing O] in
theorem natUnit_map_toZMod (q : Prime) {n n' : ℕ} (hn : ¬ q.val ∣ n) (hn' : ¬ q.val ∣ n')
    (h : n ≡ n' [MOD q.val]) :
    Units.map (PadicInt.toZMod : ℤ_[q.val] →+* ZMod q.val).toMonoidHom
      (PhaseData.natUnit q n hn) =
    Units.map (PadicInt.toZMod : ℤ_[q.val] →+* ZMod q.val).toMonoidHom
      (PhaseData.natUnit q n' hn') := by
  ext
  simp only [Units.coe_map, PhaseData.natUnit_val]
  change PadicInt.toZMod (n : ℤ_[q.val]) = PadicInt.toZMod (n' : ℤ_[q.val])
  rw [map_natCast, map_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

theorem natUnit_map_toZModPow (q : Prime) (k : ℕ) {n n' : ℕ} (hn : ¬ q.val ∣ n)
    (hn' : ¬ q.val ∣ n') (h : n ≡ n' [MOD q.val ^ k]) :
    Units.map (PadicInt.toZModPow k : ℤ_[q.val] →+* ZMod (q.val ^ k)).toMonoidHom
      (PhaseData.natUnit q n hn) =
    Units.map (PadicInt.toZModPow k : ℤ_[q.val] →+* ZMod (q.val ^ k)).toMonoidHom
      (PhaseData.natUnit q n' hn') := by
  ext
  simp only [Units.coe_map, PhaseData.natUnit_val]
  change PadicInt.toZModPow k (n : ℤ_[q.val]) = PadicInt.toZModPow k (n' : ℤ_[q.val])
  rw [map_natCast, map_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

/-- Each local character at a place depends only on `n` modulo `4 m N ell`. -/
theorem localAlpha_congr {q : Prime} (hq : q ∈ exceptionalPlaces m N ell hne) {n n' : ℕ}
    (hn : ¬ q.val ∣ n) (hn' : ¬ q.val ∣ n') (h : n ≡ n' [MOD stageModulus m N ell]) :
    localAlpha (ell := ell) C m q (PhaseData.natUnit q n hn) =
      localAlpha (ell := ell) C m q (PhaseData.natUnit q n' hn') := by
  have hqK := dvd_stageModulus_of_mem m hne hq
  have hq1 : n ≡ n' [MOD q.val] := Nat.ModEq.of_dvd hqK h
  unfold localAlpha
  by_cases h1 : q.val = ell
  · simp only [show (q.val = ell) = True from eq_true h1, ↓reduceIte]
    exact congrArg ((Units.map (Int.castRingHom O).toMonoidHom).comp
      (quadraticChar (ZMod q.val)).toUnitHom) (natUnit_map_toZMod q hn hn' hq1)
  simp only [show (q.val = ell) = False from eq_false h1, ↓reduceIte]
  by_cases h2 : q.val ∣ N
  · simp only [show (q.val ∣ N) = True from eq_true h2, ↓reduceDIte]
    have hk : q.val ^ (if q.val = 2 then 2 else 1) ∣ stageModulus m N ell := by
      by_cases h3 : q.val = 2
      · simp only [show (q.val = 2) = True from eq_true h3, ↓reduceIte]
        rw [h3]; unfold stageModulus; exact ⟨m * N * ell, by ring⟩
      · simp only [show (q.val = 2) = False from eq_false h3, ↓reduceIte, pow_one]
        unfold stageModulus; exact h2.trans ⟨4 * m * ell, by ring⟩
    exact congrArg (C.alpha q h2) (natUnit_map_toZModPow q _ hn hn' (Nat.ModEq.of_dvd hk h))
  simp only [show (q.val ∣ N) = False from eq_false h2, ↓reduceDIte]
  by_cases h3 : q.val = 2
  · simp only [show (q.val = 2) = True from eq_true h3, ↓reduceIte]; rfl
  simp only [show (q.val = 2) = False from eq_false h3, ↓reduceIte]
  by_cases h4 : q.val ∣ m
  · simp only [show (q.val ∣ m) = True from eq_true h4, ↓reduceIte]
    exact congrArg ((Units.map (Int.castRingHom O).toMonoidHom).comp
      (quadraticChar (ZMod q.val)).toUnitHom) (natUnit_map_toZMod q hn hn' hq1)
  simp only [show (q.val ∣ m) = False from eq_false h4, ↓reduceIte]; rfl

/-- **The scalar depends only on `n` modulo `4 m N ell`.** -/
theorem scalar_congr {n n' : ℕ} (hn : (schwartzPhase C m hne).Away n)
    (hn' : (schwartzPhase C m hne).Away n') (h : n ≡ n' [MOD stageModulus m N ell]) :
    (schwartzPhase C m hne).scalar n hn = (schwartzPhase C m hne).scalar n' hn' := by
  unfold PhaseData.scalar
  refine Finset.prod_congr rfl (fun q _ => ?_)
  exact localAlpha_congr C m hne q.prop _ _ h

theorem scalar_one : (schwartzPhase C m hne).scalar 1 (fun q _ h => q.prop.one_lt.ne'
    (Nat.dvd_one.1 h)) = 1 := by
  unfold PhaseData.scalar
  refine Finset.prod_eq_one (fun q _ => ?_)
  have : PhaseData.natUnit q.val 1 (fun h => q.val.prop.one_lt.ne'
      (Nat.dvd_one.1 h)) = 1 := by
    ext; simp [PhaseData.natUnit_val]
  rw [this, map_one]

/-- **The scalar character on `(ℤ/(4 m N ell))ˣ`.** -/
def stageUnitChar : (ZMod (stageModulus m N ell))ˣ →* Oˣ where
  toFun u := (schwartzPhase C m hne).scalar (u : ZMod (stageModulus m N ell)).val
    (away_of_coprime_modulus C m hne _ (by
      have := stageModulus_ne_zero m hne
      have _ : NeZero (stageModulus m N ell) := ⟨this⟩
      exact ZMod.val_coe_unit_coprime u))
  map_one' := by
    have hK := stageModulus_ne_zero m hne
    have _ : NeZero (stageModulus m N ell) := ⟨hK⟩
    have hK1 : 1 < stageModulus m N ell := by
      unfold stageModulus at hK ⊢; omega
    have _ : Fact (1 < stageModulus m N ell) := ⟨hK1⟩
    simp only [Units.val_one, ZMod.val_one]
    exact scalar_one C m hne
  map_mul' u v := by
    have hK := stageModulus_ne_zero m hne
    have _ : NeZero (stageModulus m N ell) := ⟨hK⟩
    rw [← PhaseData.scalar_mul]
    apply scalar_congr
    simp only [Units.val_mul, ZMod.val_mul]
    exact Nat.mod_modEq _ _

theorem stageUnitChar_natCast (n : ℕ) (hn : Nat.Coprime n (stageModulus m N ell)) :
    (stageUnitChar C m hne (ZMod.unitOfCoprime n hn) : Oˣ) =
      (schwartzPhase C m hne).scalar n (away_of_coprime_modulus C m hne n hn) := by
  have hK := stageModulus_ne_zero m hne
  have _ : NeZero (stageModulus m N ell) := ⟨hK⟩
  unfold stageUnitChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  apply scalar_congr
  simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  exact Nat.mod_modEq _ _

/-- **The scalar character as a Dirichlet character modulo `4 m N ell`.** -/
def stageChar (φ : O →+* ℂ) : DirichletCharacter ℂ (stageModulus m N ell) :=
  MulChar.ofUnitHom ((Units.map φ.toMonoidHom).comp (stageUnitChar C m hne))

theorem stageChar_natCast (φ : O →+* ℂ) (n : ℕ) (hn : Nat.Coprime n (stageModulus m N ell)) :
    stageChar C m hne φ (n : ZMod (stageModulus m N ell)) =
      φ ((schwartzPhase C m hne).scalar n (away_of_coprime_modulus C m hne n hn) : O) := by
  have h := MulChar.ofUnitHom_coe ((Units.map φ.toMonoidHom).comp (stageUnitChar C m hne))
    (ZMod.unitOfCoprime n hn)
  rw [ZMod.coe_unitOfCoprime] at h
  unfold stageChar
  rw [h]
  simp [stageUnitChar_natCast]

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
