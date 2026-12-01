import ZInQKernel.Contrib.OneProof.RC.EvenReading.DensityLeaf
import ZInQKernel.Contrib.OneProof.RC.Wiring.StageData
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves
import ZInQKernel.Contrib.OneProof.RC.AuxInputs.Types

/-!
# The address leaf: coordinated label data

`addressDensityLeaf_of_genuineEven` reduces the Branch-2 address leaf to label data `D`, an old
support `Sold`, a transported even source `G` on a support `S`, and five model/filter/seed inputs.
The even bridges (`evenGood_iff`, `singletonCoefficientsAt_of_shell`) need the even label modulus
to have exactly the prime support `S` of the source; `genuineEvenSource_for_labels` only gives an
inclusion. Here the support is fixed first and the label data are built from it.

* `CoordInputs W`: the stage support split as `W.prepared = preparedSeparated Sunit W.S`, the
  companion facts (`k ≠ 0` squarefree with its primes in `W.S`), a stage sequence `q` with
  `StagesFrom W q`, and the avoidance of `T = Sunit ∪ primes(k)` by every stage prime.
* `CoordInputs.labelData`: `m₁ = modOf Sunit`, `m = m₂ = modOf T` (`modOf S = 8 ∏_{p ∈ S, p ≠ 2}
  p`), `ℓ₀ θ` the `θ`-th stage prime, and
  the intrinsic odd filter `positivePrepared Sunit d ∧ stageTest q θ d` (PROVED to agree with the
  stage support away from `W.S`).
* `CoordInputs.m₂_primeFactors`: `D.m₂.primeFactors = T` (PROVED).
* `levelPrimes_mem`: every prime of a level of `E^{(k)}` lies in `T`, given `LevelSupport` (the
  model of `E_{kℓ}` is good away from `6kℓ`, `goodAt_curve`).
* `genuineEvenSource_exact`: the transported source of `genuineEvenSource_of_prints`, built on
  the prescribed support itself when that support contains two and every level prime; hence
  `exists_exactSource`: a genuine source on exactly `T`.
* `CoordInputs.ofStagedWith`, `CoordInputs.ofStaged`: the inputs from `StageSupport`,
  `CompanionLeaf` and an odd staged instance whose prime exclusion contains `W.S`.

The stage primes must avoid `T`: `ℓ₀ θ` is prime to `m`, and the primes of `T` divide `m`. The
level primes are inside `T` (`levelPrimes_mem`), so no prime beyond `T` is needed, but nothing in
`StagesFrom` or in the odd staged instance makes the stage primes avoid `W.S`; the inputs ask for
it (`avoid`, or `W.S ⊆ B` for the instance's exclusion `B`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AddressLeaf

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open AppE ZInQ.Manuscript.RC.Even PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenReading

/-! ## The modulus of a support -/

/-- `8 ∏_{p ∈ S, p ≠ 2} p`, the even-alphabet modulus `conductor S` (each odd prime once; the
same prime support as `8 ∏_{p ∈ S} p` when `2 ∈ S`). -/
def modOf (S : Finset ℕ) : ℕ := AuxInputs.conductor S

theorem modOf_eq (S : Finset ℕ) : modOf S = 8 * ∏ p ∈ S.erase 2, p := rfl

section ModOf

variable {S : Finset ℕ}

theorem modOf_pos (hS : ∀ p ∈ S, p.Prime) : 0 < modOf S := AuxInputs.conductor_pos hS

theorem eight_dvd_modOf (S : Finset ℕ) : 8 ∣ modOf S := AuxInputs.eight_dvd_conductor S

theorem four_dvd_modOf (S : Finset ℕ) : 4 ∣ modOf S :=
  (show (4 : ℕ) ∣ 8 by norm_num).trans (eight_dvd_modOf S)

theorem dvd_modOf_of_mem {p : ℕ} (hp : p ∈ S) : p ∣ modOf S := by
  by_cases h2 : p = 2
  · subst h2
    exact (show (2 : ℕ) ∣ 8 by norm_num).trans (eight_dvd_modOf S)
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h2, hp⟩)).trans (dvd_mul_left _ 8)

theorem modOf_dvd_modOf {S' : Finset ℕ} (h : S ⊆ S') : modOf S ∣ modOf S' :=
  mul_dvd_mul_left 8 (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset_erase 2 h))

theorem mem_of_prime_dvd_modOf (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ modOf S) : p ∈ S :=
  (AuxInputs.conductor_support hS h2 hp).mp hd

/-- **The prime support of `modOf S` is `S`** when `S` consists of primes and contains two
(PROVED). -/
theorem primeFactors_modOf (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) :
    (modOf S).primeFactors = S := by
  ext p
  constructor
  · intro hp
    exact mem_of_prime_dvd_modOf hS h2 (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  · intro hp
    exact Nat.mem_primeFactors.mpr ⟨hS p hp, dvd_modOf_of_mem hp, (modOf_pos hS).ne'⟩

/-- A number prime to every prime of `S` (with `2 ∈ S`) is prime to `modOf S` (PROVED). -/
theorem coprime_modOf (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) {n : ℕ}
    (hn : ∀ p ∈ S, ¬ p ∣ n) : Nat.Coprime n (modOf S) := by
  rw [modOf_eq]
  refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun p hp =>
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hS p (Finset.mem_of_mem_erase hp))).mpr
      (hn p (Finset.mem_of_mem_erase hp))))
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
  exact Nat.Coprime.pow_right 3
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (hn 2 h2)))

/-- A prime outside `S` (with `2 ∈ S`) is prime to `modOf S` (PROVED). -/
theorem prime_coprime_modOf (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) {q : ℕ} (hq : q.Prime)
    (hqS : q ∉ S) : Nat.Coprime q (modOf S) :=
  (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => hqS (mem_of_prime_dvd_modOf hS h2 hq hd)

end ModOf

/-! ## Primes of `6ℓ` and `6kℓ` -/

theorem mem_S0_of_dvd_six {ℓ p : ℕ} (hp : p.Prime) (hd : p ∣ 6) : p ∈ S0 ℓ := by
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  rw [h6] at hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]
    simp [S0]
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h]
    simp [S0]

theorem mem_S0_of_dvd_ell {ℓ p : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime) (hd : p ∣ ℓ) : p ∈ S0 ℓ := by
  simp only [S0, Finset.mem_insert]
  exact Or.inr (Or.inr (Nat.mem_primeFactors.mpr ⟨hp, hd, hℓ.ne'⟩))

/-- A prime of `6kℓ` lies in `S₀(ℓ) ∪ primes(k)` (PROVED). -/
theorem mem_of_dvd_six_mul {ℓ p : ℕ} {k : ℤ} (hℓ : 0 < ℓ) (hk : k ≠ 0) (hp : p.Prime)
    (hd : p ∣ 6 * (k.natAbs * ℓ)) : p ∈ S0 ℓ ∨ p ∈ k.natAbs.primeFactors := by
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact Or.inl (mem_S0_of_dvd_six hp h)
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp, h, Int.natAbs_ne_zero.mpr hk⟩)
  · exact Or.inl (mem_S0_of_dvd_ell hℓ hp h)

/-! ## The inputs of the coordinated label data -/

/-- **The inputs of the coordinated label data.** `Sunit` is the intrinsic unit support of the
prepared filter (the old odd support), `q` the stage sequence of the data, and `T = Sunit ∪
primes(k)` the support of the even labels. The last field asks that every stage prime avoid `T`. -/
structure CoordInputs {ℓ : ℕ} (W : WData ℓ) where
  /-- the intrinsic unit support of the prepared filter -/
  Sunit : Finset ℕ
  /-- the arithmetic condition of the stages -/
  At : ℕ → ℕ → Prop
  /-- the precision offset of the stages -/
  cw : ℕ
  /-- the prime exclusion of the stages -/
  B : Finset ℕ
  /-- the stage sequence -/
  q : StageSequence At cw B
  pos : 0 < ℓ
  kne : W.kfin ≠ 0
  ksf : Squarefree W.kfin
  support_prime : ∀ p ∈ W.S, p.Prime
  unit_sub : Sunit ⊆ W.S
  base : S0 ℓ ⊆ Sunit
  disj : Disjoint Sunit W.kfin.natAbs.primeFactors
  prepared_eq : W.prepared = preparedSeparated Sunit W.S
  stages : StagesFrom W q
  /-- every stage prime avoids `Sunit ∪ primes(k)` -/
  avoid : ∀ θ, (q.stage θ).p ∉ Sunit ∪ W.kfin.natAbs.primeFactors

namespace CoordInputs

variable {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W)

/-- The support of the even labels: `T = Sunit ∪ primes(k)` (it contains `S₀(ℓ)`). -/
def T : Finset ℕ := I.Sunit ∪ W.kfin.natAbs.primeFactors

theorem Sunit_prime : ∀ p ∈ I.Sunit, p.Prime := fun p hp => I.support_prime p (I.unit_sub hp)

theorem T_prime : ∀ p ∈ I.T, p.Prime := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact I.Sunit_prime p hp
  · exact Nat.prime_of_mem_primeFactors hp

theorem S0_sub_T : S0 ℓ ⊆ I.T := I.base.trans Finset.subset_union_left

theorem Sunit_sub_T : I.Sunit ⊆ I.T := Finset.subset_union_left

theorem k_sub_T : W.kfin.natAbs.primeFactors ⊆ I.T := Finset.subset_union_right

theorem two_mem_Sunit : 2 ∈ I.Sunit := I.base (by simp [S0])

theorem two_mem_T : 2 ∈ I.T := I.Sunit_sub_T I.two_mem_Sunit

/-- `T = Sunit ∪ S₀(ℓ) ∪ primes(k)`. -/
theorem T_eq : I.T = I.Sunit ∪ S0 ℓ ∪ W.kfin.natAbs.primeFactors := by
  unfold T
  rw [Finset.union_eq_left.mpr I.base]

include I in
theorem two_not_mem_k : 2 ∉ W.kfin.natAbs.primeFactors :=
  fun h => Finset.disjoint_left.mp I.disj I.two_mem_Sunit h

theorem kfin_dvd : 4 * W.kfin.natAbs ∣ modOf I.T := by
  rw [modOf_eq]
  refine mul_dvd_mul (by norm_num) ?_
  have hsf : Squarefree W.kfin.natAbs := Int.squarefree_natAbs.mpr I.ksf
  rw [← Nat.prod_primeFactors_of_squarefree hsf]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => Finset.mem_erase.mpr ⟨?_, I.k_sub_T hp⟩
  rintro rfl
  exact two_not_mem_k I hp

/-- **The coordinated label data** (definition): `m₁ = modOf Sunit`, `m = m₂ = modOf T`, the moving
theta prime of stage `θ` is the `θ`-th stage prime, and the intrinsic odd filter is the positive
unit-squareclass filter at `Sunit` cut by the stage test. -/
def labelData : LabelData W where
  m := modOf I.T
  m₁ := modOf I.Sunit
  m₂ := modOf I.T
  m_pos := modOf_pos I.T_prime
  m₁_pos := modOf_pos I.Sunit_prime
  m₂_pos := modOf_pos I.T_prime
  dvd₁ := modOf_dvd_modOf I.Sunit_sub_T
  dvd₂ := dvd_rfl
  four₁ := four_dvd_modOf _
  four₂ := four_dvd_modOf _
  eight₁ := eight_dvd_modOf _
  eight₂ := eight_dvd_modOf _
  kdvd := I.kfin_dvd
  bad₁ := fun p hp hd => by
    have hd' : p ∣ 6 * ℓ := by simpa using hd
    refine dvd_modOf_of_mem (I.base ?_)
    rcases (Nat.Prime.dvd_mul hp).mp hd' with h | h
    · exact mem_S0_of_dvd_six hp h
    · exact mem_S0_of_dvd_ell I.pos hp h
  bad₂ := fun p hp hd => by
    have hd' : p ∣ 6 * (W.kfin.natAbs * ℓ) := by simpa [Int.natAbs_mul] using hd
    refine dvd_modOf_of_mem ?_
    rcases mem_of_dvd_six_mul I.pos I.kne hp hd' with h | h
    · exact I.S0_sub_T h
    · exact I.k_sub_T h
  ℓ₀ := fun θ => (I.q.stage θ).p
  ℓ₀_prime := fun θ => (I.q.stage θ).prime
  ℓ₀_cop := fun θ => prime_coprime_modOf I.T_prime I.two_mem_T (I.q.stage θ).prime (I.avoid θ)
  oddAdmissible := fun θ d => positivePrepared I.Sunit d ∧ stageTest I.q θ d
  oddAdmissible_iff := fun θ d hd => by
    rw [I.stages.admissible_eq]
    simp only [I.prepared_eq, preparedSeparated]
    exact ⟨fun h => ⟨⟨h.1, fun p hp => hd p hp (I.support_prime p hp)⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩

theorem labelData_m : I.labelData.m = modOf I.T := rfl

theorem labelData_m₁ : I.labelData.m₁ = modOf I.Sunit := rfl

theorem labelData_m₂ : I.labelData.m₂ = modOf I.T := rfl

/-- The moving theta prime ranges over the stage primes. -/
theorem labelData_ℓ₀ (θ : ℕ) : I.labelData.ℓ₀ θ = (I.q.stage θ).p := rfl

/-- The intrinsic odd filter. -/
theorem labelData_oddAdmissible :
    I.labelData.oddAdmissible = fun θ d => positivePrepared I.Sunit d ∧ stageTest I.q θ d := rfl

/-- **`D.m₂.primeFactors = T`** (PROVED), as `evenGood_iff` and
`singletonCoefficientsAt_of_shell` require. -/
theorem m₂_primeFactors : I.labelData.m₂.primeFactors = I.T :=
  primeFactors_modOf I.T_prime I.two_mem_T

/-- The primes of `m₁` lie in the old support `Sunit` (PROVED). -/
theorem m₁_primes : ∀ p : ℕ, p.Prime → p ∣ I.labelData.m₁ → p ∈ I.Sunit :=
  fun _ hp hd => mem_of_prime_dvd_modOf I.Sunit_prime I.two_mem_Sunit hp hd

/-- The companion avoids the old support (PROVED). -/
theorem Sunit_avoid : ∀ p ∈ I.Sunit, ¬ (p : ℤ) ∣ W.kfin := by
  intro p hp hd
  have hpk : p ∈ W.kfin.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨I.Sunit_prime p hp, Int.natCast_dvd.mp hd,
      Int.natAbs_ne_zero.mpr I.kne⟩
  exact Finset.disjoint_left.mp I.disj hp hpk

/-- **The Sold conditions** for `Sold = Sunit` and the support `T` (PROVED). -/
theorem sold_conditions :
    (∀ p : ℕ, p.Prime → p ∣ I.labelData.m₁ → p ∈ I.Sunit) ∧
      (∀ p ∈ I.Sunit, ¬ (p : ℤ) ∣ W.kfin) ∧ I.Sunit ⊆ I.T ∧
      W.kfin.natAbs.primeFactors ⊆ I.T ∧ I.labelData.m₂.primeFactors = I.T :=
  ⟨I.m₁_primes, I.Sunit_avoid, I.Sunit_sub_T, I.k_sub_T, I.m₂_primeFactors⟩

/-- The support of the even labels lies in the fixed support of the data. -/
theorem T_sub_S (hkS : W.kfin.natAbs.primeFactors ⊆ W.S) : I.T ⊆ W.S :=
  Finset.union_subset I.unit_sub hkS

end CoordInputs

/-! ## The level primes of `E^{(k)}` -/

/-- **Every prime of a level of `E^{(k)}` lies in `T`** (PROVED from `LevelSupport`): a level
prime is a prime of bad reduction of `E^{(k)} = E_{kℓ}`, hence divides `6kℓ`. -/
theorem levelPrimes_mem (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {k : ℤ} (hk : k ≠ 0) {T : Finset ℕ} (hT0 : S0 ℓ ⊆ T) (hkT : k.natAbs.primeFactors ⊆ T) :
    ∀ (N : ℕ) (w : ℤ), PrintsAnalytic.RootNumberAt (qtwist (Ecurve ℓ) (k : ℚ)) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ T := by
  intro N w hN p hp hpN
  have hE : (qtwist (Ecurve ℓ) (k : ℚ)).IsElliptic :=
    Nonvanishing.qtwist_isElliptic (Nonvanishing.curve_nat_isElliptic hℓ) (by exact_mod_cast hk)
  have hbad := hLS _ hE N w hN p hp hpN
  by_contra hpT
  apply hbad
  have heq : qtwist (Ecurve ℓ) (k : ℚ) = curve (((k * ℓ : ℤ)) : ℚ) := by
    rw [show qtwist (Ecurve ℓ) (k : ℚ) = Etw ℓ k from rfl, Etw_eq]
    push_cast
    rfl
  rw [heq]
  refine Nonvanishing.goodAt_curve hp fun hd => hpT ?_
  have hd' : p ∣ 6 * (k.natAbs * ℓ) := by
    have := Int.natCast_dvd.mp hd
    simpa [Int.natAbs_mul] using this
  rcases mem_of_dvd_six_mul hℓ hk hp hd' with h | h
  · exact hT0 h
  · exact hkT h

/-! ## The transported source on the prescribed support -/

/-- **The transported source on exactly the prescribed support** (PROVED; the construction of
`genuineEvenSource_of_prints` with the support `S` itself in place of the enlargement of
`exists_evenSupport`, which is possible when `S` contains two and every level prime). -/
theorem genuineEvenSource_exact (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hH : HasseConvergence)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (C : CentralNormalization (Ecurve ℓ)) {k : ℤ}
    (hk : k < 0) (hLk : C.Lstar k ≠ 0) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt (qtwist (Ecurve ℓ) (k : ℚ)) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S) :
    Nonempty (GenuineEvenSource C hk S) := by
  classical
  let E' := qtwist (Ecurve ℓ) (k : ℚ)
  let C' := transportedNormalization C hk
  let : E'.IsElliptic :=
    Nonvanishing.qtwist_isElliptic (Nonvanishing.curve_nat_isElliptic hℓ) (by exact_mod_cast hk.ne)
  have hcont := GlueSweep.Even.twistContinuation_of_bcdt hB hH E'
  have hL₁ : C'.Lstar (1 * (↑(1 : ℕ) : ℤ)) ≠ 0 := by
    simpa [C', transportedNormalization] using hLk
  obtain ⟨P, hret, hz⟩ := evenPhaseData_of_prints hWN hW hR HalfIntegral.halfIntegralTwist
    hB hH C' (Or.inl rfl) S hS h2 hcond (D₀ := 1) (by decide) squarefree_one
    (fun p hp => (hS p hp).not_dvd_one) hL₁
  have hcoeff (n : ℕ) (hn : S0Filter S 1 n) := P.E11 hW inferInstance (Or.inl rfl) hL₁
    hcont n (P.filter_mem n hn)
  let r (n : ℕ) : ℚ := if hn : S0Filter S 1 n then (hcoeff n hn).choose else 0
  refine ⟨⟨hcond, P, hret, hz, r, fun n hn => ?_⟩⟩
  simpa [r, dite_eq_left hn, C', transportedNormalization] using (hcoeff n hn).choose_spec

/-- **A genuine transported source on exactly `T`** (PROVED from the prints, `LevelSupport`,
`LstarNormalized` and `CompanionLeaf`, in Branch 2). -/
theorem exists_exactSource (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hH : HasseConvergence)
    (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W)
    (hN : LstarNormalized W.toRCData) (hcomp : CompanionLeaf W) (hbranch : ¬ W.OddEmptyUnit) :
    ∃ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0),
      C.Lstar = W.Lstar ∧ Nonempty (GenuineEvenSource C hk I.T) := by
  obtain ⟨C, hC⟩ := hN
  obtain ⟨hk, _, _, _, _, _, _, _, hLk⟩ := hcomp hbranch
  exact ⟨C, hk, hC, genuineEvenSource_exact hWN hW hR hB hH I.pos C hk (by rwa [hC]) I.T
    I.T_prime I.two_mem_T (levelPrimes_mem hLS I.pos hk.ne I.S0_sub_T I.k_sub_T)⟩

/-! ## The inputs from the stage support, the companion and an odd staged instance -/

/-- The companion's primes lie in the fixed support (from `CompanionLeaf`, in Branch 2). -/
theorem kprimes_sub_S {ℓ : ℕ} {W : WData ℓ} (hcomp : CompanionLeaf W) (hU : ¬ W.OddEmptyUnit) :
    W.kfin.natAbs.primeFactors ⊆ W.S := by
  obtain ⟨_, _, _, _, hS, _⟩ := hcomp hU
  intro p hp
  exact hS p (Nat.prime_of_mem_primeFactors hp)
    (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))

/-- **The inputs at a prescribed unit support and stage sequence** (definition): from the
companion (Branch 2), the support facts, a stage sequence `q` of the data whose prime exclusion
contains `W.S` (so the stage primes avoid `W.S`). -/
def CoordInputs.ofStagesWith {ℓ : ℕ} {W : WData ℓ} (hℓ : 0 < ℓ) (hcomp : CompanionLeaf W)
    (hU : ¬ W.OddEmptyUnit) (Sunit : Finset ℕ) (hSp : ∀ p ∈ W.S, p.Prime)
    (hunit : Sunit ⊆ W.S) (hbase : S0 ℓ ⊆ Sunit)
    (hdisj : Disjoint Sunit W.kfin.natAbs.primeFactors)
    (hprep : W.prepared = preparedSeparated Sunit W.S) {At : ℕ → ℕ → Prop} {cw : ℕ}
    {B : Finset ℕ} (q : StageSequence At cw B) (hq : StagesFrom W q) (hB : W.S ⊆ B) :
    CoordInputs W where
  Sunit := Sunit
  At := At
  cw := cw
  B := B
  q := q
  pos := hℓ
  kne := (hcomp hU).1.ne
  ksf := (hcomp hU).2.1
  support_prime := hSp
  unit_sub := hunit
  base := hbase
  disj := hdisj
  prepared_eq := hprep
  stages := hq
  avoid := fun θ hθ => q.excluded θ
    (hB (Finset.union_subset hunit (kprimes_sub_S hcomp hU) hθ))

/-- **The inputs at a prescribed unit support** (definition): the stage sequence of an odd
staged instance `J` with `W.S ⊆ J.B`. -/
def CoordInputs.ofStagedWith {ℓ : ℕ} {W : WData ℓ} (hℓ : 0 < ℓ) (hcomp : CompanionLeaf W)
    (hU : ¬ W.OddEmptyUnit) (Sunit : Finset ℕ) (hSp : ∀ p ∈ W.S, p.Prime)
    (hunit : Sunit ⊆ W.S) (hbase : S0 ℓ ⊆ Sunit)
    (hdisj : Disjoint Sunit W.kfin.natAbs.primeFactors)
    (hprep : W.prepared = preparedSeparated Sunit W.S) (J : OddStagedInstance W)
    (hB : W.S ⊆ J.B) : CoordInputs W :=
  CoordInputs.ofStagesWith hℓ hcomp hU Sunit hSp hunit hbase hdisj hprep J.q J.hstages hB

/-- **The inputs from `StageSupport`** (definition): the unit support is the one of
`StageSupport.prepared_eq` (chosen). -/
def CoordInputs.ofStaged {ℓ : ℕ} {W : WData ℓ} (hℓ : 0 < ℓ) (hS : StageSupport W)
    (hcomp : CompanionLeaf W) (hU : ¬ W.OddEmptyUnit) (J : OddStagedInstance W)
    (hB : W.S ⊆ J.B) : CoordInputs W :=
  CoordInputs.ofStagedWith hℓ hcomp hU hS.prepared_eq.choose hS.support_prime
    hS.prepared_eq.choose_spec.1 hS.prepared_eq.choose_spec.2.1
    hS.prepared_eq.choose_spec.2.2.2.1 hS.prepared_eq.choose_spec.2.2.2.2 J hB

/-- **Coordinated label data exist** (PROVED): given the stage support, `CompanionLeaf` (Branch 2),
an odd staged instance whose exclusion contains `W.S`, the prints, `LevelSupport` and
`LstarNormalized`, there are a unit support `Sunit` and, for `T = Sunit ∪ S₀(ℓ) ∪ primes(k)`,
label data `D` and a genuine transported source on the support `S = T` with
`m₂ = 8 ∏_{p ∈ S, p ≠ 2} p`, `m₁ = 8 ∏_{p ∈ Sunit, p ≠ 2} p`, `ℓ₀` the stage primes, the
intrinsic odd filter,
`D.m₂.primeFactors = S` and the Sold conditions for `Sold = Sunit`. -/
theorem exists_coordinated (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hH : HasseConvergence)
    (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} {W : WData ℓ} (hℓ : 0 < ℓ)
    (hS : StageSupport W) (hcomp : CompanionLeaf W) (hU : ¬ W.OddEmptyUnit)
    (J : OddStagedInstance W) (hJB : W.S ⊆ J.B) (hN : LstarNormalized W.toRCData) :
    ∃ (Sunit S : Finset ℕ) (D : LabelData W) (C : CentralNormalization (Ecurve ℓ))
      (hk : W.kfin < 0) (_ : GenuineEvenSource C hk S),
      S = Sunit ∪ S0 ℓ ∪ W.kfin.natAbs.primeFactors ∧ S ⊆ W.S ∧
      W.prepared = preparedSeparated Sunit W.S ∧
      D.m₂ = 8 * ∏ p ∈ S.erase 2, p ∧ D.m = D.m₂ ∧ D.m₁ = 8 * ∏ p ∈ Sunit.erase 2, p ∧
      (∀ θ, D.ℓ₀ θ = (J.q.stage θ).p) ∧
      D.oddAdmissible = (fun θ d => positivePrepared Sunit d ∧ stageTest J.q θ d) ∧
      D.m₂.primeFactors = S ∧
      (∀ p : ℕ, p.Prime → p ∣ D.m₁ → p ∈ Sunit) ∧ (∀ p ∈ Sunit, ¬ (p : ℤ) ∣ W.kfin) ∧
      Sunit ⊆ S ∧ W.kfin.natAbs.primeFactors ⊆ S ∧ C.Lstar = W.Lstar := by
  let I := CoordInputs.ofStaged hℓ hS hcomp hU J hJB
  obtain ⟨C, hk, hC, ⟨G⟩⟩ := exists_exactSource hWN hW hR hB hH hLS I hN hcomp hU
  exact ⟨I.Sunit, I.T, I.labelData, C, hk, G, I.T_eq, I.T_sub_S (kprimes_sub_S hcomp hU),
    I.prepared_eq, rfl, rfl, rfl, fun _ => rfl, rfl, I.m₂_primeFactors, I.m₁_primes,
    I.Sunit_avoid, I.Sunit_sub_T, I.k_sub_T, hC⟩

/-! ## Data of separated shape, for any choice of the companion -/

/-- **The inputs for data of separated shape** (definition): the data's support is `Sunit ∪
primes(k)` and its prepared filter is `preparedSeparated Sunit W.S`, for whatever companion `k`
the data carry (the companion choice is a parameter of the data). -/
def CoordInputs.ofShape {ℓ : ℕ} {W : WData ℓ} (hℓ : 0 < ℓ) (hcomp : CompanionLeaf W)
    (hU : ¬ W.OddEmptyUnit) (Sunit : Finset ℕ) (hSp : ∀ p ∈ W.S, p.Prime)
    (hbase : S0 ℓ ⊆ Sunit) (hdisj : Disjoint Sunit W.kfin.natAbs.primeFactors)
    (hshape : W.S = Sunit ∪ W.kfin.natAbs.primeFactors)
    (hprep : W.prepared = preparedSeparated Sunit W.S) {At : ℕ → ℕ → Prop} {cw : ℕ}
    {B : Finset ℕ} (q : StageSequence At cw B) (hq : StagesFrom W q) (hB : W.S ⊆ B) :
    CoordInputs W :=
  CoordInputs.ofStagesWith hℓ hcomp hU Sunit hSp (hshape ▸ Finset.subset_union_left) hbase hdisj
    hprep q hq hB

section Shape

variable {ℓ : ℕ} {W : WData ℓ} (hℓ : 0 < ℓ) (hcomp : CompanionLeaf W)
  (hU : ¬ W.OddEmptyUnit) (Sunit : Finset ℕ) (hSp : ∀ p ∈ W.S, p.Prime)
  (hbase : S0 ℓ ⊆ Sunit) (hdisj : Disjoint Sunit W.kfin.natAbs.primeFactors)
  (hshape : W.S = Sunit ∪ W.kfin.natAbs.primeFactors)
  (hprep : W.prepared = preparedSeparated Sunit W.S) {At : ℕ → ℕ → Prop} {cw : ℕ}
  {B : Finset ℕ} (q : StageSequence At cw B) (hq : StagesFrom W q) (hB : W.S ⊆ B)

/-- For data of separated shape the even label support is the data's support (PROVED). -/
theorem ofShape_T :
    (CoordInputs.ofShape hℓ hcomp hU Sunit hSp hbase hdisj hshape hprep q hq hB).T = W.S :=
  hshape.symm

/-- For data of separated shape `D.m₂.primeFactors = W.S` (PROVED). -/
theorem ofShape_m₂_primeFactors :
    (CoordInputs.ofShape hℓ hcomp hU Sunit hSp hbase hdisj hshape hprep q hq
      hB).labelData.m₂.primeFactors = W.S :=
  (CoordInputs.m₂_primeFactors _).trans hshape.symm

end Shape

end ZInQ.Manuscript.RC.AddressLeaf
