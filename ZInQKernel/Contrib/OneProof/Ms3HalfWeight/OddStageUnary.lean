import ZInQKernel.Contrib.OneProof.Ms7E7.FinalS
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageCharacter
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.JacobiChar

/-!
# The unary field of the odd stage form, for the actual stages

Manuscript tex 9618–9622: "Choose `i ∈ {0,1}` with `η χ₋₄^i` odd", and the unary series
`Θ₁ = Σ_{k ≥ 1, (k, S) = 1} η(k) χ₋₄(k)^i k q^{k²}`.

At an actual stage the phase is built from the Schwartz phase data `A = schwartzPhase C m hne`
(places: the primes of `2 m N ell`): `η(n) = α(n) (-m/n)` for `n` prime to the places and `0`
otherwise, with `α(n) = ∏_{q ∈ places} α_q(n)`; the parity is `i = 0` if `α(-1) = 1` and `i = 1`
otherwise. With `K = 4 m N ell` and a ring map `φ` of the coefficients to `ℂ`,

  `ψ₁ = (φ ∘ α) · (m/·) · χ₋₄^{1+i}`, a Dirichlet character modulo `K`,

is odd, its level primes are places, `[k prime to the places] η(k) χ₋₄(k)^i k = ψ₁(k) k`, and
`ψ₁(r) = η(r) (-1/r)^i` at every prime `r` outside the places, since `(-m/n) = χ₋₄(n) (m/n)`.

* `unaryChar` (definition), `unaryChar_natCast`, `unaryChar_odd`;
* `oddStageForm_unary_of_phase` (PROVED): the field `OddStageForm.unary` when the stage phase,
  parity and support are those of `schwartzPhase C m hne` and the type-data good primes are
  outside that support;
* `faithfulStage_m`, `faithfulStage_ell`, `faithfulStage_eta`, `faithfulStage_parity`,
  `faithfulStage_support`, `faithfulStage_f`, `faithfulStage_chiN` (PROVED, `rfl`): the local data
  of the stages of a faithful theta side, at `C = levelRoots hN (H θ) signs`;
* `faithfulStage_good` (PROVED): good primes of the type data are good for the stage;
* **`oddStageForm_unary_faithful`** (PROVED): the field `OddStageForm.unary` at the stages of a
  faithful theta side.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open ZInQ.Manuscript.RC Ternary
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.ThetaJoin

section Character

variable {O : Type} [CommRing O] {ell N : ℕ} (C : LevelRoots O N) (m : ℕ)
  (hne : 2 * m * N * ell ≠ 0)

theorem natCast_pred_eq_neg_one {K d : ℕ} (hK : K ≠ 0) (hd : d ∣ K) :
    ((K - 1 : ℕ) : ZMod d) = -1 := by
  obtain ⟨t, rfl⟩ := hd
  have h : d * t - 1 + 1 = d * t := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hK)
  have h1 : ((d * t - 1 + 1 : ℕ) : ZMod d) = 0 := by
    rw [h, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [Nat.cast_add_one] at h1
  exact eq_neg_of_add_eq_zero_left h1

include hne in
theorem units_map_pred (q : Prime) (k : ℕ) (hk : q.val ^ k ∣ stageModulus m N ell)
    (hn : ¬ q.val ∣ stageModulus m N ell - 1) :
    Units.map (PadicInt.toZModPow k : ℤ_[q.val] →+* ZMod (q.val ^ k)).toMonoidHom
      (PhaseData.natUnit q _ hn) =
    Units.map (PadicInt.toZModPow k : ℤ_[q.val] →+* ZMod (q.val ^ k)).toMonoidHom (-1) := by
  ext
  simp only [Units.coe_map, PhaseData.natUnit_val, Units.val_neg, Units.val_one]
  change PadicInt.toZModPow k ((stageModulus m N ell - 1 : ℕ) : ℤ_[q.val]) =
    PadicInt.toZModPow k (-1)
  rw [map_natCast, map_neg, map_one]
  exact natCast_pred_eq_neg_one (stageModulus_ne_zero m hne) hk

include hne in
theorem units_map_pred' (q : Prime) (hq : q.val ∣ stageModulus m N ell)
    (hn : ¬ q.val ∣ stageModulus m N ell - 1) :
    Units.map (PadicInt.toZMod : ℤ_[q.val] →+* ZMod q.val).toMonoidHom
      (PhaseData.natUnit q _ hn) =
    Units.map (PadicInt.toZMod : ℤ_[q.val] →+* ZMod q.val).toMonoidHom (-1) := by
  ext
  simp only [Units.coe_map, PhaseData.natUnit_val, Units.val_neg, Units.val_one]
  change PadicInt.toZMod ((stageModulus m N ell - 1 : ℕ) : ℤ_[q.val]) = PadicInt.toZMod (-1)
  rw [map_natCast, map_neg, map_one]
  exact natCast_pred_eq_neg_one (stageModulus_ne_zero m hne) hq

/-- Each local character takes the same value at `K - 1` and at `-1`. -/
theorem localAlpha_pred {q : Prime} (hq : q ∈ exceptionalPlaces m N ell hne)
    (hn : ¬ q.val ∣ stageModulus m N ell - 1) :
    localAlpha (ell := ell) C m q (PhaseData.natUnit q _ hn) =
      localAlpha (ell := ell) C m q (-1) := by
  have hqK := dvd_stageModulus_of_mem m hne hq
  have h1 := units_map_pred' m hne q hqK hn
  unfold localAlpha
  by_cases h1' : q.val = ell
  · simp only [show (q.val = ell) = True from eq_true h1', ↓reduceIte]
    exact congrArg ((Units.map (Int.castRingHom O).toMonoidHom).comp
      (quadraticChar (ZMod q.val)).toUnitHom) h1
  simp only [show (q.val = ell) = False from eq_false h1', ↓reduceIte]
  by_cases h2 : q.val ∣ N
  · simp only [show (q.val ∣ N) = True from eq_true h2, ↓reduceDIte]
    have hk : q.val ^ (if q.val = 2 then 2 else 1) ∣ stageModulus m N ell := by
      by_cases h3 : q.val = 2
      · simp only [show (q.val = 2) = True from eq_true h3, ↓reduceIte]
        rw [h3]; unfold stageModulus; exact ⟨m * N * ell, by ring⟩
      · simp only [show (q.val = 2) = False from eq_false h3, ↓reduceIte, pow_one]
        unfold stageModulus; exact h2.trans ⟨4 * m * ell, by ring⟩
    exact congrArg (C.alpha q h2) (units_map_pred m hne q _ hk hn)
  simp only [show (q.val ∣ N) = False from eq_false h2, ↓reduceDIte]
  by_cases h3 : q.val = 2
  · simp only [show (q.val = 2) = True from eq_true h3, ↓reduceIte]; rfl
  simp only [show (q.val = 2) = False from eq_false h3, ↓reduceIte]
  by_cases h4 : q.val ∣ m
  · simp only [show (q.val ∣ m) = True from eq_true h4, ↓reduceIte]
    exact congrArg ((Units.map (Int.castRingHom O).toMonoidHom).comp
      (quadraticChar (ZMod q.val)).toUnitHom) h1
  simp only [show (q.val ∣ m) = False from eq_false h4, ↓reduceIte]; rfl

theorem scalar_pred (hn : (schwartzPhase C m hne).Away (stageModulus m N ell - 1)) :
    (schwartzPhase C m hne).scalar _ hn = (schwartzPhase C m hne).scalarSign := by
  unfold PhaseData.scalar PhaseData.scalarSign
  conv_rhs => rw [← Finset.prod_attach]
  exact Finset.prod_congr rfl (fun q _ => localAlpha_pred C m hne q.prop _)

include hne in
theorem coprime_pred_stageModulus :
    Nat.Coprime (stageModulus m N ell - 1) (stageModulus m N ell) := by
  have hK := stageModulus_ne_zero m hne
  have h : stageModulus m N ell = stageModulus m N ell - 1 + 1 := by omega
  rw [Nat.Coprime, Nat.gcd_comm, h, Nat.add_sub_cancel]
  simp

theorem stageChar_neg_one (φ : O →+* ℂ) :
    stageChar C m hne φ (-1) = φ ((schwartzPhase C m hne).scalarSign : O) := by
  have h := stageChar_natCast C m hne φ _ (coprime_pred_stageModulus m hne)
  rw [natCast_pred_eq_neg_one (stageModulus_ne_zero m hne) dvd_rfl] at h
  rw [h, scalar_pred]

theorem scalarSign_mul_self :
    (schwartzPhase C m hne).scalarSign * (schwartzPhase C m hne).scalarSign = 1 := by
  unfold PhaseData.scalarSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun q _ => ?_)
  rw [← map_mul, neg_mul_neg, one_mul, map_one]

include hne in
theorem m_ne_zero_of : m ≠ 0 := by
  intro h; apply hne; rw [h]; ring

theorem four_mul_dvd_stageModulus : 4 * m ∣ stageModulus m N ell :=
  ⟨N * ell, by unfold stageModulus; ring⟩

theorem four_dvd_stageModulus : 4 ∣ stageModulus m N ell := ⟨m * N * ell, rfl⟩

/-- The character `χ₋₄` with complex values. -/
def chiFourC : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- **The unary character** `ψ₁ = (φ ∘ α) · (m/·) · χ₋₄^{1+i}` modulo `4 m N ell`. -/
def unaryChar (φ : O →+* ℂ) (i : Fin 2) : DirichletCharacter ℂ (stageModulus m N ell) :=
  haveI : NeZero m := ⟨m_ne_zero_of m hne⟩
  stageChar C m hne φ *
    DirichletCharacter.changeLevel (four_mul_dvd_stageModulus m) (jacobiChar m) *
    DirichletCharacter.changeLevel (four_dvd_stageModulus m) chiFourC ^ (1 + (i : ℕ))

theorem unaryChar_natCast (φ : O →+* ℂ) (i : Fin 2) (n : ℕ)
    (hn : n.Coprime (stageModulus m N ell)) :
    unaryChar C m hne φ i (n : ZMod (stageModulus m N ell)) =
      φ ((schwartzPhase C m hne).scalar n (away_of_coprime_modulus C m hne n hn) : O) *
        ((jacobiSym m n : ℤ) : ℂ) * ((ZMod.χ₄ n : ℤ) : ℂ) ^ (1 + (i : ℕ)) := by
  have : NeZero m := ⟨m_ne_zero_of m hne⟩
  unfold unaryChar
  rw [MulChar.mul_apply, MulChar.mul_apply, MulChar.pow_apply' _ (by omega),
    stageChar_natCast C m hne φ n hn,
    Ms3HalfWeight.changeLevel_apply_natCast_of_coprime _ _ n hn,
    Ms3HalfWeight.changeLevel_apply_natCast_of_coprime _ _ n hn,
    jacobiChar_natCast m n (hn.coprime_dvd_right (four_mul_dvd_stageModulus m))]
  simp [chiFourC, MulChar.ringHomComp_apply]

theorem unaryChar_odd [IsDomain O] (φ : O →+* ℂ) :
    (unaryChar C m hne φ (schwartzPhase C m hne).unaryParity).Odd := by
  have : NeZero m := ⟨m_ne_zero_of m hne⟩
  change unaryChar C m hne φ _ (-1) = -1
  have hχ : chiFourC (-1) = -1 := by
    simp [chiFourC, MulChar.ringHomComp_apply, show ZMod.χ₄ (-1 : ZMod 4) = -1 from
      Eq.symm (Int.neg_eq_of_add_eq_zero rfl)]
  unfold unaryChar
  rw [MulChar.mul_apply, MulChar.mul_apply, MulChar.pow_apply' _ (by omega),
    stageChar_neg_one, Ms3HalfWeight.changeLevel_apply_neg_one,
    Ms3HalfWeight.changeLevel_apply_neg_one, jacobiChar_neg_one, hχ, mul_one]
  unfold PhaseData.unaryParity
  by_cases hs : ((schwartzPhase C m hne).scalarSign : O) = 1
  · simp [hs]
  · have hsq := congrArg Units.val (scalarSign_mul_self C m hne)
    rw [Units.val_mul, Units.val_one] at hsq
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exact absurd h hs
    · rw [ite_eq_right hs, h]
      simp

end Character

section Generic

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
  (T : ZInQ.Contrib.CloudB3RC53.CoefficientDictionary.TypeData L ε)
  {F : IntermediateField ℚ ℂ} [NumberField F] {V : EvenPlace.Place F}
  {N₀ M₀ : ℕ} {hN₀ : 0 < N₀} {m₀ : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N₀ M₀ hN₀ m₀)

/-- The complex embedding of the coefficients at the place `V`. -/
def placeToC (V : EvenPlace.Place F) : LocalWeights.coefficientRing F V.v →+* ℂ :=
  (Ms2Constituents.Global.QbarC.val.toRingHom).comp (Ms2Constituents.OddPkg.qS V)

variable {ell N m : ℕ} (C : LevelRoots (LocalWeights.coefficientRing F V.v) N)
  (hne : 2 * m * N * ell ≠ 0)

theorem mem_support_of_dvd {p : ℕ} (hp : p.Prime) (hpK : p ∣ stageModulus m N ell) :
    p ∈ (schwartzPhase C m hne).support := by
  have h2 : p ∣ 2 * m * N * ell := by
    have e : stageModulus m N ell = 2 * (2 * m * N * ell) := by unfold stageModulus; ring
    rw [e] at hpK
    rcases (Nat.Prime.dvd_mul hp).1 hpK with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h]
      exact ⟨m * N * ell, by ring⟩
    · exact h
  exact Finset.mem_map.2 ⟨⟨p, hp⟩, (mem_exceptionalPlaces m N ell hne ⟨p, hp⟩).2 h2, rfl⟩

theorem dvd_of_mem_support {p : ℕ} (hp : p ∈ (schwartzPhase C m hne).support) :
    p ∣ stageModulus m N ell := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
  exact dvd_stageModulus_of_mem m hne hq

theorem coprime_of_not_mem {k : ℕ} (hk0 : k ≠ 0)
    (hk : ∀ p ∈ k.primeFactors, p ∉ (schwartzPhase C m hne).support) :
    k.Coprime (stageModulus m N ell) :=
  Nat.coprime_of_dvd fun p hp hpk hpK =>
    hk p (Nat.mem_primeFactors.2 ⟨hp, hpk, hk0⟩) (mem_support_of_dvd C hne hp hpK)

theorem eta_of_away {n : ℕ} (hn : (schwartzPhase C m hne).Away n) :
    (schwartzPhase C m hne).eta m n =
      ((schwartzPhase C m hne).scalar n hn : LocalWeights.coefficientRing F V.v) *
        ((jacobiSym (-(m : ℤ)) n : ℤ) : LocalWeights.coefficientRing F V.v) := by
  unfold PhaseData.eta PhaseData.phase
  rw [ite_eq_left hn, dite_eq_left hn]

theorem coprime_of_good {r : ℕ} (hr : r.Prime) (hs : r ∉ (schwartzPhase C m hne).support) :
    r.Coprime (stageModulus m N ell) :=
  (Nat.Prime.coprime_iff_not_dvd hr).2 fun h => hs (mem_support_of_dvd C hne hr h)

/-- **The field `OddStageForm.unary` at a stage with the Schwartz phase data** (PROVED): the stage
phase, parity and support are those of `schwartzPhase C m hne`, and the good primes of the type
data are outside the support. -/
theorem oddStageForm_unary_of_phase
    (hη : st.weights.η = (schwartzPhase C m hne).eta m)
    (hpar : st.weights.parity = (schwartzPhase C m hne).unaryParity)
    (hsupp : st.weights.support = (schwartzPhase C m hne).support)
    (hgood : ∀ r, T.Good r → r ∉ st.weights.support) :
    ∃ (M : ℕ) (_ : NeZero M) (ψ₁ : DirichletCharacter ℂ M), ψ₁.Odd ∧
      (∀ q, q.Prime → q ∣ M → ¬ T.Good q) ∧
      (∀ k, k ≠ 0 → Ms2Constituents.OddPkg.unaryC st 1 (k ^ 2) = ψ₁ (k : ZMod M) * k) ∧
      ∀ r, T.Good r → ψ₁ (r : ZMod M) =
        (Ms2Constituents.OddPkg.ηQ st r : ℂ) *
          ((jacobiSym (-1) r : ℤ) : ℂ) ^ (stParity st : ℕ) := by
  have hpar' : stParity st = (schwartzPhase C m hne).unaryParity := hpar
  have hφ : ∀ x, ((Ms2Constituents.OddPkg.qS V x : Ms2Constituents.Global.QbarC) : ℂ) =
      placeToC V x := fun _ => rfl
  refine ⟨stageModulus m N ell, ⟨stageModulus_ne_zero m hne⟩,
    unaryChar C m hne (placeToC V) (schwartzPhase C m hne).unaryParity,
    unaryChar_odd C m hne _, ?_, ?_, ?_⟩
  · intro q hq hqM hg
    exact hgood q hg (hsupp ▸ mem_support_of_dvd C hne hq hqM)
  · intro k hk
    unfold Ms2Constituents.OddPkg.unaryC ThetaCoeff.Lift.unary
    rw [hφ]
    by_cases hks : ∀ p ∈ k.primeFactors, p ∉ (schwartzPhase C m hne).support
    · have hc := coprime_of_not_mem C hne hk hks
      have hA := away_of_coprime_modulus C m hne k hc
      have hodd := odd_of_coprime_four_mul (hc.coprime_dvd_right (four_mul_dvd_stageModulus m))
      have hex : ∃ c : ℕ, c ≠ 0 ∧
          (∀ p ∈ c.primeFactors, (MsOddModel.actualS (RingHom.id _) st).Good p) ∧
          k ^ 2 = 1 * c ^ 2 :=
        ⟨k, hk, fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hsupp ▸ hks p hp⟩, by ring⟩
      rw [dite_eq_left hex]
      obtain ⟨-, -, e⟩ := hex.choose_spec
      have hck : hex.choose = k :=
        Nat.pow_left_injective two_ne_zero (show hex.choose ^ 2 = k ^ 2 by simpa using e.symm)
      rw [hck, unaryChar_natCast C m hne _ _ k hc]
      change placeToC V (st.weights.η k * _) = _
      rw [hη, eta_of_away C hne hA, map_mul, map_mul, map_intCast, map_intCast,
        ThetaCoeff.unaryWeight, jacobiSym.neg _ hodd, jacobiSym.at_neg_one hodd]
      change _ * _ * (((_ : ℤ) ^ ((stParity st : Fin 2) : ℕ) * _ : ℤ) : ℂ) = _
      rw [hpar']
      push_cast
      ring
    · push Not at hks
      obtain ⟨p, hp, hps⟩ := hks
      rw [dite_eq_right]
      · rw [MulChar.map_nonunit, zero_mul, map_zero]
        rw [ZMod.isUnit_iff_coprime]
        exact Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
          (Nat.dvd_of_mem_primeFactors hp) (dvd_of_mem_support C hne hps)
      · rintro ⟨c, -, hcg, e⟩
        have hck : c = k :=
          Nat.pow_left_injective two_ne_zero (show c ^ 2 = k ^ 2 by simpa using e.symm)
        subst hck
        exact (hcg p hp).2 (hsupp ▸ hps)
  · intro r hr
    have hs : r ∉ (schwartzPhase C m hne).support := hsupp ▸ hgood r hr
    have hc := coprime_of_good C hne hr.1 hs
    have hA := away_of_coprime_modulus C m hne r hc
    have hodd := odd_of_coprime_four_mul (hc.coprime_dvd_right (four_mul_dvd_stageModulus m))
    rw [unaryChar_natCast C m hne _ _ r hc]
    change _ = placeToC V (st.weights.η r) * _
    rw [hη, eta_of_away C hne hA, map_mul, map_intCast, jacobiSym.neg _ hodd,
      jacobiSym.at_neg_one hodd, hpar']
    push_cast
    ring

end Generic

section Faithful

variable {ℓ : ℕ} {W : Wiring.WData ℓ} {I : Wiring.GenusOddInstance W} {L : ℕ}
  {s : StageKummer.Setup I L}
  [NeZero (ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))]
  [NeZero (StageKummer.level ℓ)] [((Wiring.EcurveZ ℓ).baseChange ℚ).IsElliptic]
  (Φ : ThetaBound.ThetaSideFaithful I s) (θ : ℕ)

theorem faithful_hne : 2 * Φ.m * StageKummer.level ℓ * (s.q.stage θ).p ≠ 0 := by
  have hm : Φ.m ≠ 0 := by have := (Φ.H θ).odd; omega
  have hl : (s.q.stage θ).p ≠ 0 := (Φ.stage θ).prime.out.ne_zero
  have hN := Φ.hN
  positivity

theorem faithfulStage_m : (Φ.stage θ).weights.m = Φ.m := rfl

theorem faithfulStage_ell : (Φ.stage θ).ell = (s.q.stage θ).p := rfl

theorem faithfulStage_eta [Fact (s.q.stage θ).p.Prime] :
    (Φ.stage θ).weights.η =
      (schwartzPhase (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) Φ.m
        (faithful_hne Φ θ)).eta Φ.m := rfl

theorem faithfulStage_parity [Fact (s.q.stage θ).p.Prime] :
    (Φ.stage θ).weights.parity =
      (schwartzPhase (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) Φ.m
        (faithful_hne Φ θ)).unaryParity := rfl

theorem faithfulStage_support [Fact (s.q.stage θ).p.Prime] :
    (Φ.stage θ).weights.support =
      (schwartzPhase (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) Φ.m
        (faithful_hne Φ θ)).support := rfl

theorem faithfulStage_f [Fact (s.q.stage θ).p.Prime] :
    (Φ.stage θ).weights.f =
      schwartz (Φ.stage θ).mod_four (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) Φ.m Φ.hN
        (faithful_hne Φ θ) := rfl

theorem faithfulStage_chiN [Fact (s.q.stage θ).p.Prime] :
    (Φ.stage θ).weights.χN =
      normAtClass (Φ.stage θ).mod_four Φ.hN
        (levelNormCharacter (Φ.stage θ).mod_four Φ.hN
          (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) (faithful_hne Φ θ)) := rfl

/-- Good primes of the type data are good for the stage (`w4o_hgood_of`). -/
theorem faithfulStage_good {W' : Wiring.WData ℓ} (D : AddressGenuine.LabelData W')
    (hdvd : ∀ q, q.Prime → q ∣ 2 * Φ.m * StageKummer.level ℓ → q ∣ D.m₁)
    (hℓ₀ : D.ℓ₀ θ = (s.q.stage θ).p) (r : ℕ) (hr : (D.T₁ θ).Good r) :
    r.Prime ∧ r ∉ (Φ.stage θ).weights.support :=
  Ms2Final.w4o_hgood_of Φ D θ hdvd hℓ₀ r hr

/-- **The field `OddStageForm.unary` at the stages of a faithful theta side** (PROVED), at the
type data `D.T₁ θ` of label data satisfying the hypotheses of `w4o_hgood_of`. -/
theorem oddStageForm_unary_faithful {W' : Wiring.WData ℓ} (D : AddressGenuine.LabelData W')
    (hdvd : ∀ q, q.Prime → q ∣ 2 * Φ.m * StageKummer.level ℓ → q ∣ D.m₁)
    (hℓ₀ : D.ℓ₀ θ = (s.q.stage θ).p) :
    ∃ (M : ℕ) (_ : NeZero M) (ψ₁ : DirichletCharacter ℂ M), ψ₁.Odd ∧
      (∀ q, q.Prime → q ∣ M → ¬ (D.T₁ θ).Good q) ∧
      (∀ k, k ≠ 0 → Ms2Constituents.OddPkg.unaryC (V := Ms7E7.faithfulPlace Φ) (Φ.stage θ) 1
        (k ^ 2) = ψ₁ (k : ZMod M) * k) ∧
      ∀ r, (D.T₁ θ).Good r → ψ₁ (r : ZMod M) =
        (Ms2Constituents.OddPkg.ηQ (V := Ms7E7.faithfulPlace Φ) (Φ.stage θ) r : ℂ) *
          ((jacobiSym (-1) r : ℤ) : ℂ) ^
            (stParity (V := Ms7E7.faithfulPlace Φ) (Φ.stage θ) : ℕ) := by
  have : Fact (s.q.stage θ).p.Prime := (Φ.stage θ).prime
  exact oddStageForm_unary_of_phase (V := Ms7E7.faithfulPlace Φ) (D.T₁ θ) (Φ.stage θ)
    (ThetaClose.levelRoots Φ.hN (Φ.H θ) Φ.F.signs) (faithful_hne Φ θ)
    (faithfulStage_eta Φ θ) (faithfulStage_parity Φ θ) (faithfulStage_support Φ θ)
    (fun r hr => (faithfulStage_good Φ θ D hdvd hℓ₀ r hr).2)

end Faithful

end ZInQ.Contrib.OneProof.Ms3HalfWeight
