import ZInQKernel.Contrib.OneProof.EvenAuxFaithful.Scoped

/-!
# Prepared-only narrowing

The text prepares sources "for every total type" (tex 10131–10132) but uses
only the total type that actually occurs, that of a prepared companion
(tex 10139). `symbolPrepared` keeps the actual source of the family at a
prepared reference type and is zero at every other type. Its realizations
are needed only at prepared types (`PreparedScopedFamily`,
`PreparedScopedRealizations`).

The even upper estimate is proved on the record carrying the certificate of
the same narrowed table, through two lemmas for any table each of whose
entries is zero or one actual source with its App F comparisons
(`SourceSlot`): the unit bound (3.3a) (`units33a_of_slots`) and the
type-preserving cubes (`sourceCubeInputs_of_slots`). These are the proofs of
`units33a_of_sourceFamily` and `sourceCubeInputs_of_sourceFamily`, with the
table abstracted.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenAuxFaithful

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary
open IsDedekindDomain NumberField

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} {W : WData ℓ} {C : Even.CentralNormalization (Ecurve ℓ)}

/-! ## Tables made of actual sources -/

/-- The entry of `A` at `τ` is zero, or the symbol of one actual source of
type `τ` with fixed-set factorization at every budget and the coefficient
rules. -/
def SourceSlot (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2)
    (τ : SqClass (conductor W.S)) : Prop :=
  A τ = 0 ∨ ∃ Q : EvenSource W C τ, A τ = Q.symbol hS ∧
    (∀ B, FixedUFactorization (evenTypes W.S hS.1) Q.reading B) ∧
    CoefficientRules (evenSign W.S) (Q.symbol hS)

/-- Cubes at one partitionable parameter, for any table (the proof of
`sourceCubesAt_of_reading`, with the table abstracted). -/
theorem sourceCubesAt_of_reading' (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2)
    (hN : 0 < N₀ ℓ) (hlevel : ∀ p : ℕ, p.Prime → p ∣ N₀ ℓ → p ∈ W.S)
    {d : ℤ} (hd : SourcePartitionable (withPartitionCertificate W hS A) (evenTypes W.S hS.1) A d)
    (a : ℕ → ℚ_[2]) (δ : ℤ) (F : ℕ → Prop)
    (hread : A (primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total =
      symb (evenTypes W.S hS.1) (coeffReading a δ F))
    (hfactor : ∀ B, FixedUFactorization (evenTypes W.S hS.1) (coeffReading a δ F) B)
    (hrules : CoefficientRules (evenSign W.S)
      (symb (evenTypes W.S hS.1) (coeffReading a δ F))) (b : ℕ) :
    ∃ fam : Even.BinaryFamily (N₀ ℓ), b ≤ fam.b ∧ fam.h 0 = d ∧
      (∀ x, ∀ p ∈ d.natAbs.primeFactors, (p : ℤ) ∣ fam.h x) ∧
      (∀ x, (primeConfig (fam.h x).natAbs.primeFactors (evenTypes W.S hS.1).typ).total =
        (primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total) ∧
      ∀ x, x ≠ 0 → SourceUnit (withPartitionCertificate W hS A) (evenTypes W.S hS.1) A
        (fam.h x) := by
  obtain ⟨⟨hneg, hsf, havoid⟩, hpart⟩ := hd
  have hc : d.natAbs.Coprime (conductor W.S) :=
    (coprime_conductor hS.1 hS.2.1 _).2
      (fun p hp hpd => havoid p hp (Int.natCast_dvd.mpr hpd))
  have hgood : ∀ p ∈ d.natAbs.primeFactors, (evenTypes W.S hS.1).Good p ∧
      Nat.Coprime p (N₀ ℓ) := by
    intro p hp
    have hg := good_primeFactors hS.1 hc p hp
    exact ⟨hg, (Nat.Prime.coprime_iff_not_dvd hg.1).2 fun h =>
      havoid p (hlevel p hg.1 h) (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))⟩
  rw [hread] at hpart
  obtain ⟨fam, _, hb, hbase, _, hdiv, htotal, hunit⟩ :=
    realized_cubes_with_total (evenTypes W.S hS.1) a δ F hfactor hrules
      (fun q _ hq => evenTypes_typ_one hS q hq) W.S hS.1 hN d hneg hsf havoid hgood hpart
      (max b 1) (le_max_right _ _)
  refine ⟨fam, hb ▸ le_max_left _ _, hbase, hdiv, htotal, fun x hx => ?_⟩
  obtain ⟨hn, ha, hu⟩ := hunit x hx
  refine ⟨⟨hn, fam.sqfree x, ha⟩, ?_⟩
  rw [htotal x, hread]
  exact hu

/-- **Type-preserving cubes for a table of actual sources.** -/
theorem sourceCubeInputs_of_slots (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2)
    (hslot : ∀ τ, SourceSlot (C := C) hS A τ) (hN : 0 < N₀ ℓ)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ N₀ ℓ → p ∈ W.S) :
    SourceCubeInputs (withPartitionCertificate W hS A) (evenTypes W.S hS.1) A := by
  intro d hd _ b
  let τ := (primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total
  rcases hslot τ with h0 | ⟨Q, hQ, hf, hr⟩
  · exfalso
    obtain ⟨_, S, _, hu⟩ := hd.2
    change A τ ((primeConfig d.natAbs.primeFactors
      (evenTypes W.S hS.1).typ).contractBy S) = 1 at hu
    rw [h0, Pi.zero_apply] at hu
    exact zero_ne_one hu
  · exact sourceCubesAt_of_reading' hS A hN hlevel hd
      (fun D => (Q.r D : ℚ_[2])) Q.δ (evenFilter W.S τ) hQ hf hr b

/-- **The unit bound (3.3a) for a table of actual sources**, at its
value-one units, from the coefficient-square identity of each source at its
own depth. -/
theorem units33a_of_slots (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2)
    (hslot : ∀ τ, SourceSlot (C := C) hS A τ) (hCW : C.Lstar = W.Lstar) :
    ∃ C₀ : ℤ, Units33a (withPartitionCertificate W hS A)
      (SourceUnit (withPartitionCertificate W hS A) (evenTypes W.S hS.1) A) C₀ := by
  classical
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  let U : SqClass (conductor W.S) → ℤ → Prop := fun τ d =>
    SourceUnit (withPartitionCertificate W hS A) (evenTypes W.S hS.1) A d ∧
    (primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total = τ
  have hbounds : ∀ τ, ∃ B, Units33a (withPartitionCertificate W hS A) (U τ) B := by
    intro τ
    rcases hslot τ with h0 | ⟨Q, hQ, hf, _⟩
    · refine ⟨0, fun d ⟨hd, ht⟩ => ?_⟩
      have hv := hd.2
      rw [ht, h0, Pi.zero_apply] at hv
      exact (zero_ne_one hv).elim
    · refine ⟨2 * Q.δ + padicValRat 2 (W.Lstar (-(Q.D₀ : ℤ))), ?_⟩
      intro d ⟨hd, ht⟩
      have hsf := Int.squarefree_natAbs.mpr hd.1.2.1
      have hc := (coprime_conductor hS.1 hS.2.1 _).2
        (fun p hp hpd => hd.1.2.2 p hp (Int.natCast_dvd.mpr hpd))
      have hv := hd.2
      rw [ht, hQ, Q.symbol_primeFactors hS hf hsf hc] at hv
      unfold coeffSymbol at hv
      split_ifs at hv with hu
      · obtain ⟨hF, hne, hval⟩ := hu
        change (Q.r d.natAbs : ℚ_[2]) ≠ 0 at hne
        have hr : Q.r d.natAbs ≠ 0 := by exact_mod_cast hne
        have hvr : padicValRat 2 (Q.r d.natAbs) = Q.δ + (d.natAbs.primeFactors.card : ℤ) := by
          change Padic.valuation (Q.r d.natAbs : ℚ_[2]) = _ at hval
          rwa [Padic.valuation_ratCast] at hval
        have hneg := hd.1.1
        have he : -(d.natAbs : ℤ) = d := by
          rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega : 0 ≤ -d), neg_neg]
        have hsquare := (Q.coeff d.natAbs hF).2
        rw [hCW, he] at hsquare
        have hLd : W.Lstar d ≠ 0 := by
          intro h0
          exact (pow_ne_zero 2 hr) (by rw [hsquare, h0, zero_div])
        have hcal := congrArg (padicValRat 2) hsquare
        rw [padicValRat.pow, padicValRat.div hLd Q.nonzero] at hcal
        have hcal' : 2 * padicValRat 2 (Q.r d.natAbs) =
            padicValRat 2 (W.Lstar d) - padicValRat 2 (W.Lstar (-(Q.D₀ : ℤ))) := by
          exact_mod_cast hcal
        have hω : (d.natAbs.primeFactors.card : ℤ) = (omega d : ℤ) :=
          ZInQ.Contrib.CloudB3RC53.EvenUpper.even_omega_eq d
        exact ⟨hneg.ne, hLd, by dsimp only [withPartitionCertificate]; linarith⟩
      · exact (zero_ne_one hv).elim
  choose B hB using hbounds
  refine ⟨∑ τ, max (B τ) 0, fun d hd => ?_⟩
  exact units33a_of_finite_sources U B hB d
    ⟨(primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total, hd, rfl⟩

/-- **The fixed-level source consequences for a table of actual sources**,
on the record carrying the certificate of that table. -/
theorem sourceConsequences_of_slots (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2)
    (hslot : ∀ τ, SourceSlot (C := C) hS A τ) (hCW : C.Lstar = W.Lstar)
    (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    SourceConsequenceInputs (withPartitionCertificate W hS A) (evenTypes W.S hS.1) A := by
  obtain ⟨hl, hlevel⟩ := curveLevel_and_support hS hℓ hM hH
  have hN := level_pos_of_bcdt (bcdtThmA_of_modularNewform hM) hℓ
  exact ⟨hl, ⟨C, hCW⟩, partitionCertificate_iff hS A, (scalar32_iff_even C hCW).mpr hs,
    units33a_of_slots hS A hslot hCW, sourceCubeInputs_of_slots hS A hslot hN hlevel⟩

/-- The full source family is a table of actual sources once its rules hold. -/
theorem slots_symbolFamily (hS : SupportSpec W) (P : SourceFamily W C) (hRules : SourceRules hS P) :
    ∀ τ, SourceSlot (C := C) hS (symbolFamily P hS) τ := by
  classical
  intro τ
  by_cases h : HasReference W τ
  · exact Or.inr ⟨P τ h, by rw [symbolFamily, dite_eq_left h], (hRules τ h).1, (hRules τ h).2⟩
  · left
    rw [symbolFamily, dite_eq_right h]
    rfl

/-! ## The narrowed table -/

/-- **The narrowed table**: the actual source of the family at a prepared
reference type, zero at every other type (tex 10139). -/
def symbolPrepared (P : SourceFamily W C) (hS : SupportSpec W) (τ : SqClass (conductor W.S)) :
    Config (SqClass (conductor W.S)) → ZMod 2 := by
  classical
  exact if h : HasReference W τ ∧ PreparedType W (evenTypes W.S hS.1) τ then
    (P τ h.1).symbol hS else fun _ => 0

theorem symbolPrepared_of_prepared (P : SourceFamily W C) (hS : SupportSpec W)
    {τ : SqClass (conductor W.S)} (h : HasReference W τ)
    (hp : PreparedType W (evenTypes W.S hS.1) τ) :
    symbolPrepared P hS τ = (P τ h).symbol hS := by
  classical
  rw [symbolPrepared, dite_eq_left ⟨h, hp⟩]

/-- The narrowed table agrees with the full family at every prepared
reference type. -/
theorem symbolPrepared_eq_symbolFamily (P : SourceFamily W C) (hS : SupportSpec W)
    {τ : SqClass (conductor W.S)} (h : HasReference W τ)
    (hp : PreparedType W (evenTypes W.S hS.1) τ) :
    symbolPrepared P hS τ = symbolFamily P hS τ := by
  classical
  rw [symbolPrepared_of_prepared P hS h hp, symbolFamily, dite_eq_left h]

/-- **The narrowed table is zero off the prepared types.** -/
theorem symbolPrepared_zero (P : SourceFamily W C) (hS : SupportSpec W)
    {τ : SqClass (conductor W.S)} (hp : ¬ PreparedType W (evenTypes W.S hS.1) τ) :
    symbolPrepared P hS τ = 0 := by
  classical
  rw [symbolPrepared, dite_eq_right (fun h => hp h.2)]
  rfl

/-- Every value-one unit of the narrowed table has a prepared total type. -/
theorem sourceUnit_prepared (P : SourceFamily W C) (hS : SupportSpec W) {d : ℤ}
    (hd : SourceUnit (withPartitionCertificate W hS (symbolPrepared P hS)) (evenTypes W.S hS.1)
      (symbolPrepared P hS) d) :
    PreparedType W (evenTypes W.S hS.1)
      (primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total :=
  sourceUnit_type_prepared_of_zero_unprepared
    (fun _ hτ Γ => congrFun (symbolPrepared_zero P hS hτ) Γ) d hd

/-- Scoped data at the prepared reference sources only. -/
abbrev PreparedScopedFamily (P : SourceFamily W C) (hS : SupportSpec W) :=
  ∀ τ (h : HasReference W τ), PreparedType W (evenTypes W.S hS.1) τ → ScopedSource (P τ h)

/-- Scoped realizations at the prepared reference sources only. -/
def PreparedScopedRealizations (hS : SupportSpec W) {P : SourceFamily W C}
    (Z : PreparedScopedFamily P hS) : Prop :=
  letI : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  ∀ τ (h : HasReference W τ) (hp : PreparedType W (evenTypes W.S hS.1) τ) (B : ℕ),
    BudgetRealizationScoped (hS := hS) (Z τ h hp).C₀ (Z τ h hp).i B

variable (hS : SupportSpec W) (P : SourceFamily W C) (Z : PreparedScopedFamily P hS)

theorem prepared_rules_and_seed (hReal : PreparedScopedRealizations hS Z)
    (τ : SqClass (conductor W.S)) (h : HasReference W τ)
    (hp : PreparedType W (evenTypes W.S hS.1) τ) :
    CoefficientRules (evenSign W.S) ((P τ h).symbol hS) ∧
      ∃ Γ, IsUnitSeed (evenSign W.S) ((P τ h).symbol hS) Γ := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact rules_and_seed_of_joined_joint (Z τ h hp).C₀ (Z τ h hp).i (hReal τ h hp)

theorem prepared_fixedU (hReal : PreparedScopedRealizations hS Z)
    (τ : SqClass (conductor W.S)) (h : HasReference W τ)
    (hp : PreparedType W (evenTypes W.S hS.1) τ) (B : ℕ) :
    FixedUFactorization (evenTypes W.S hS.1) (P τ h).reading B := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact fixedU_of_joined_scoped (Z τ h hp).C₀ (Z τ h hp).i (hReal τ h hp B)

theorem symbolPrepared_rules (hReal : PreparedScopedRealizations hS Z) :
    ∀ τ, CoefficientRules (evenSign W.S) (symbolPrepared P hS τ) := by
  classical
  intro τ
  by_cases h : HasReference W τ ∧ PreparedType W (evenTypes W.S hS.1) τ
  · rw [symbolPrepared_of_prepared P hS h.1 h.2]
    exact (prepared_rules_and_seed hS P Z hReal τ h.1 h.2).1
  · rw [symbolPrepared, dite_eq_right h]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => zero_add 0, fun _ _ _ _ _ _ => rfl⟩

theorem symbolPrepared_off : ∀ τ, VanishesOffFilter (symbolPrepared P hS τ) τ := by
  classical
  intro τ
  by_cases h : HasReference W τ ∧ PreparedType W (evenTypes W.S hS.1) τ
  · rw [symbolPrepared_of_prepared P hS h.1 h.2]
    exact (P τ h.1).symbol_off hS
  · rw [symbolPrepared, dite_eq_right h]
    exact fun _ he => (zero_ne_one he).elim

theorem symbolPrepared_seed (hL : LstarTarget W.toRCData) (hReal : PreparedScopedRealizations hS Z)
    (τ : SqClass (conductor W.S)) (ht : PreparedType W (evenTypes W.S hS.1) τ) :
    ∃ Γ, IsUnitSeed (evenSign W.S) (symbolPrepared P hS τ) Γ := by
  have h := prepared_hasReference W hS hL ht
  rw [symbolPrepared_of_prepared P hS h ht]
  exact (prepared_rules_and_seed hS P Z hReal τ h ht).2

/-- **The auxiliary-factor clauses for the narrowed table**, realizations
used only at prepared types. -/
theorem auxFactorAt_prepared (hL : LstarTarget W.toRCData)
    (hReal : PreparedScopedRealizations hS Z) :
    AuxFactorAt (withPartitionCertificate W hS (symbolPrepared P hS)) (evenTypes W.S hS.1)
      (symbolPrepared P hS) :=
  ⟨fun _ hp => (conductor_support hS.1 hS.2.1 hp).1, symbolPrepared_rules hS P Z hReal,
    symbolPrepared_off hS P, symbolPrepared_seed hS P Z hL hReal,
    fun _ hd hsf hc hpart => ⟨hd, hsf, hc, hpart⟩⟩

theorem slots_symbolPrepared (hReal : PreparedScopedRealizations hS Z) :
    ∀ τ, SourceSlot (C := C) hS (symbolPrepared P hS) τ := by
  classical
  intro τ
  by_cases h : HasReference W τ ∧ PreparedType W (evenTypes W.S hS.1) τ
  · exact Or.inr ⟨P τ h.1, symbolPrepared_of_prepared P hS h.1 h.2,
      prepared_fixedU hS P Z hReal τ h.1 h.2, (prepared_rules_and_seed hS P Z hReal τ h.1 h.2).1⟩
  · left
    rw [symbolPrepared, dite_eq_right h]
    rfl

/-- **The fixed-level source consequences for the narrowed table.** -/
theorem sourceConsequences_prepared (hCW : C.Lstar = W.Lstar)
    (hReal : PreparedScopedRealizations hS Z) (hℓ : 0 < ℓ) (hM : ModularNewform)
    (hH : HasseConvergence) (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    SourceConsequenceInputs (withPartitionCertificate W hS (symbolPrepared P hS))
      (evenTypes W.S hS.1) (symbolPrepared P hS) :=
  sourceConsequences_of_slots hS _ (slots_symbolPrepared hS P Z hReal) hCW hℓ hM hH hs

/-- Scoped data at every reference source restricts to the prepared ones. -/
def ScopedSourceFamily.toPrepared {P : SourceFamily W C} (Z' : ScopedSourceFamily P) :
    PreparedScopedFamily P hS :=
  fun τ h _ => Z' τ h

theorem ScopedRealizations.toPrepared {P : SourceFamily W C} {Z' : ScopedSourceFamily P}
    (h : ScopedRealizations hS Z') : PreparedScopedRealizations hS (Z'.toPrepared hS) :=
  fun τ hr _ B => h τ hr B

end ZInQ.Manuscript.RC.EvenAuxFaithful
