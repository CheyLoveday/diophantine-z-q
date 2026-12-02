import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.SystemForm
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.LevelGlue
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.RepChange
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.Case
import ZInQKernel.Contrib.OneProof.RC.ThetaJoin.Assembly

/-!
# The stage form

For the Schwartz stage weights with a norm-covariant character `χ` and coefficients `c_z` on the
classes, the series `∑_n (∑_z φ(c_z χ(z) c_z(m n))) qⁿ` is the q-expansion of a form of weight
`3/2` and level `4 N'` whose level primes divide `2 m N ell` and whose character is
`ψ(r) = ±(m/r) α(r)` at primes `r` prime to `2 m N ell` (`stage_form`).

The level is lowered by two systems of representatives: the class representatives, and
representatives that are local units at the first system's extra primes
(`exists_good_representative`). By `weightedCoefficient_eq` both systems give the same series,
and `HalfLaw.sup` glues the two laws on `Γ₀(gcd)`. When `α(-1) = -1` the series vanishes.
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin
open ZInQ.Manuscript.RC.AppE.IW

theorem hasQSeries_unique {f g : ℍ → ℂ} {b : ℕ → ℂ} (hf : HasQSeries f b) (hg : HasQSeries g b) :
    f = g := funext fun z => (hf z).2.unique (hg z).2

theorem mulChar_neg_one_sq {n : ℕ} (χ : DirichletCharacter ℂ n) : χ (-1) ^ 2 = 1 := by
  rw [← map_pow, neg_one_sq, map_one]

theorem changeLevel_neg_one {n n' : ℕ} (χ : DirichletCharacter ℂ n) (hd : n ∣ n') :
    DirichletCharacter.changeLevel hd χ (-1) = χ (-1) := by
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hd (-1)
  rw [Units.val_neg, Units.val_one] at h
  rw [h, ZMod.cast_neg hd, ZMod.cast_one hd]

/-- The odd character modulo `4`. -/
def chi4C : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem chi4C_neg_one : chi4C (-1) = -1 := by
  have : (-1 : ZMod 4) = ((3 : ℕ) : ZMod 4) := by decide
  unfold chi4C
  rw [MulChar.ringHomComp_apply, this, ZMod.χ₄_nat_three_mod_four (by norm_num)]
  simp

theorem chi4C_odd (r : ℕ) (hr : r % 2 = 1) : chi4C (r : ZMod 4) = 1 ∨ chi4C (r : ZMod 4) = -1 := by
  unfold chi4C
  rw [MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]
  simp only [hr, one_ne_zero, ↓reduceIte]
  split_ifs <;> simp

variable {O : Type} [CommRing O] [Nontrivial O] {ell N : ℕ} [Fact ell.Prime] (h : ell % 4 = 3)
  (hN : 0 < N) (C : LevelRoots O N) (m : ℕ) (hne : 2 * m * N * ell ≠ 0) (φ : O →+* ℂ)

/-- The character `(m/·) α` modulo `4 m N ell`. -/
def stagePsi [NeZero m] : DirichletCharacter ℂ (stageModulus m N ell) :=
  DirichletCharacter.changeLevel (⟨N * ell, by unfold stageModulus; ring⟩ : 4 * m ∣ _)
    (jacobiChar m) * stageChar C m hne φ

omit [Nontrivial O] [Fact ell.Prime] in
theorem stagePsi_int [NeZero m] (d : ℤ) (hd : 0 < d)
    (hcop : IsCoprime d (stageModulus m N ell : ℤ)) :
    stagePsi C m hne φ (d : ZMod (stageModulus m N ell)) =
      (jacobiSym m d.toNat : ℂ) * stageChar C m hne φ (d : ZMod (stageModulus m N ell)) := by
  have hK : NeZero (stageModulus m N ell) := ⟨stageModulus_ne_zero m hne⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  rw [Int.toNat_natCast]
  unfold stagePsi
  rw [MulChar.mul_apply, changeLevel_apply_int _ _ (k : ℤ) hcop]
  congr 1
  have hcop' : Nat.Coprime k (4 * m) := by
    rw [← Nat.isCoprime_iff_coprime]
    apply IsCoprime.of_isCoprime_of_dvd_right hcop
    exact Int.natCast_dvd_natCast.2 ⟨N * ell, by unfold stageModulus; ring⟩
  rw [Int.cast_natCast, jacobiChar_natCast m k hcop']

omit [Nontrivial O] [Fact ell.Prime] in
theorem stagePsi_neg_one [NeZero m] :
    stagePsi C m hne φ (-1) = stageChar C m hne φ (-1) := by
  unfold stagePsi
  rw [MulChar.mul_apply, changeLevel_neg_one, jacobiChar_neg_one, one_mul]

variable [Fintype (ClassSet (levelOrder ell h N hN))]

/-- **The stage form.** -/
theorem stage_form (χ : FiniteUnits (levelOrder ell h N hN) →* Oˣ)
    (hχ : NormCovariance (schwartzPhase C m hne) (localFactor h C m) χ)
    (cz : ClassSet (levelOrder ell h N hN) → O) :
    ∃ (N' : ℕ) (_ : NeZero N') (ψ : DirichletCharacter ℂ (4 * N')) (g : Wt32 N' ψ),
      HasQSeries g.toFun (systemCoeff h hN C m hne φ χ cz classRepresentative) ∧
      (∀ q, q.Prime → q ∣ 4 * N' → q ∣ 2 * m * N * ell) ∧
      ∀ r : ℕ, r.Coprime (2 * m * N * ell) →
        ψ (r : ZMod (4 * N')) = (jacobiSym m r : ℂ) *
            stageChar C m hne φ (r : ZMod (stageModulus m N ell)) ∨
          ψ (r : ZMod (4 * N')) = -((jacobiSym m r : ℂ) *
            stageChar C m hne φ (r : ZMod (stageModulus m N ell))) := by
  classical
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact absurd (by rw [h0]; ring) hne
    · exact h0
  have _ : NeZero m := ⟨hm.ne'⟩
  set K := stageModulus m N ell with hKdef
  have hK0 : 0 < K := Nat.pos_of_ne_zero (stageModulus_ne_zero m hne)
  set P := exceptionalPlaces m N ell hne with hPdef
  have hP : ∀ q : Prime, q ∈ P ↔ q.val ∣ 2 * m * N * ell := mem_exceptionalPlaces m N ell hne
  set ζ₁ : ClassSet (levelOrder ell h N hN) → FiniteUnits (levelOrder ell h N hN) :=
    classRepresentative with hζ₁
  -- the first system and its extra primes
  have hbad : ∀ ζ : ClassSet (levelOrder ell h N hN) → FiniteUnits (levelOrder ell h N hN),
      {q : Prime | ∃ z, (ζ z).val q ∉ localUnits (levelOrder ell h N hN) q}.Finite := by
    intro ζ
    have : {q : Prime | ∃ z, (ζ z).val q ∉ localUnits (levelOrder ell h N hN) q} =
        ⋃ z, {q : Prime | (ζ z).val q ∉ localUnits (levelOrder ell h N hN) q} := by
      ext q; simp
    rw [this]
    exact Set.finite_iUnion (fun z => (ζ z).prop)
  have hSgOf : ∀ ζ : ClassSet (levelOrder ell h N hN) → FiniteUnits (levelOrder ell h N hN),
      ∀ q, q ∉ P ∪ (hbad ζ).toFinset →
      ¬ q.val ∣ N ∧ ∀ z, (ζ z).val q ∈ localUnits (levelOrder ell h N hN) q := by
    intro ζ q hq
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hq
    refine ⟨fun hqN => hq.1 ((hP q).2 (dvd_trans hqN ⟨2 * m * ell, by ring⟩)), fun z => ?_⟩
    by_contra hz
    exact hq.2 ⟨z, hz⟩
  set Sg₁ := P ∪ (hbad ζ₁).toFinset with hSg₁
  -- the second system: local units at the extra primes of the first
  set S := Sg₁ \ P with hS
  have hSprop : ∀ q ∈ S, q.val ≠ ell ∧ ¬ q.val ∣ N := by
    intro q hq
    rw [Finset.mem_sdiff] at hq
    refine ⟨fun he => hq.2 ((hP q).2 ⟨2 * m * N, by rw [he]; ring⟩),
      fun hqN => hq.2 ((hP q).2 (dvd_trans hqN ⟨2 * m * ell, by ring⟩))⟩
  have hgood := fun z => exists_good_representative h hN (ζ₁ z) S hSprop
  choose ζ₂ u hζ₂u hrel hunit using hgood
  set Sg₂ := P ∪ (hbad ζ₂).toFinset with hSg₂
  have hdisj : ∀ q, q ∈ Sg₁ → q ∈ Sg₂ → q ∈ P := by
    intro q h1 h2
    by_contra hqP
    have hqS : q ∈ S := Finset.mem_sdiff.2 ⟨h1, hqP⟩
    rw [hSg₂, Finset.mem_union, Set.Finite.mem_toFinset] at h2
    rcases h2 with h2 | ⟨z, hz⟩
    · exact hqP h2
    · exact hz (hunit z q hqS)
  -- both systems give the same coefficients
  have hcoef : systemCoeff h hN C m hne φ χ cz ζ₂ = systemCoeff h hN C m hne φ χ cz ζ₁ := by
    funext n
    unfold systemCoeff
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← map_mul, ← map_mul, mul_assoc, mul_assoc]
    congr 2
    exact weightedCoefficient_eq (by norm_num) (neg_lt_zero.2 (by exact_mod_cast
      (Fact.out : ell.Prime).pos)) (schwartzPhase C m hne) (localFactor h C m) hχ.eps
      hχ.local_conj χ hχ.diagonal hχ.units (hrel z) _
  obtain ⟨N₁, g₁, hN₁, hKN₁, hpr₁, hq₁, hodd₁, hform₁⟩ :=
    system_form h hN C m hne φ χ cz ζ₁ Sg₁ (fun q hq => Finset.mem_union_left _ hq)
      (hSgOf ζ₁)
  obtain ⟨N₂, g₂, hN₂, hKN₂, hpr₂, hq₂, -, hform₂⟩ :=
    system_form h hN C m hne φ χ cz ζ₂ Sg₂ (fun q hq => Finset.mem_union_left _ hq)
      (hSgOf ζ₂)
  rw [hcoef] at hq₂
  have hg : g₂ = g₁ := hasQSeries_unique hq₂ hq₁
  -- the character
  set χ₀ := stagePsi C m hne φ with hχ₀
  by_cases hev : stageChar C m hne φ (-1) = 1
  · -- the even case: glue the two laws
    set G := Nat.gcd (4 * N₁) (4 * N₂) with hG
    have hKG : K ∣ G := Nat.dvd_gcd hKN₁ hKN₂
    set χG := DirichletCharacter.changeLevel hKG χ₀ with hχG
    have hψeven : ∀ {n' : ℕ} (hd : G ∣ n'), DirichletCharacter.changeLevel hd χG (-1) = 1 := by
      intro n' hd
      rw [changeLevel_neg_one, changeLevel_neg_one, stagePsi_neg_one, hev]
    have hψval : ∀ {n' : ℕ} [NeZero n'] (hd : G ∣ n') (d : ℤ), 0 < d →
        IsCoprime d (n' : ℤ) → DirichletCharacter.changeLevel hd χG (d : ZMod n') =
          (jacobiSym m d.toNat : ℂ) * stageChar C m hne φ (d : ZMod K) := by
      intro n' _ hd d hd0 hcop
      have _ : NeZero G := ⟨by
        intro h0; rw [h0] at hd; have := Nat.eq_zero_of_zero_dvd hd
        exact NeZero.ne n' this⟩
      have _ : NeZero K := ⟨hK0.ne'⟩
      have hcopG : IsCoprime d (G : ℤ) :=
        hcop.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.2 hd)
      have hcopK : IsCoprime d (K : ℤ) :=
        hcopG.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.2 hKG)
      rw [changeLevel_apply_int _ hd d hcop, changeLevel_apply_int _ hKG d hcopG,
        stagePsi_int C m hne φ d hd0 hcopK]
    have _ : NeZero N₁ := ⟨hN₁.ne'⟩
    have _ : NeZero N₂ := ⟨hN₂.ne'⟩
    have _ : NeZero (4 * N₁) := ⟨by omega⟩
    have _ : NeZero (4 * N₂) := ⟨by omega⟩
    obtain ⟨G₁, hG₁⟩ := hform₁ (DirichletCharacter.changeLevel (Nat.gcd_dvd_left _ _) χG)
      (hψeven _) (fun d hd hcop => hψval _ d hd hcop)
    obtain ⟨G₂, hG₂⟩ := hform₂ (DirichletCharacter.changeLevel (Nat.gcd_dvd_right _ _) χG)
      (hψeven _) (fun d hd hcop => hψval _ d hd hcop)
    have hL₁ := halfLaw_wt32 G₁
    have hL₂ := halfLaw_wt32 G₂
    rw [hG₁] at hL₁
    rw [hG₂, hg] at hL₂
    have hglue := HalfLaw.sup (e := 3) (A := 4 * N₁) (B := 4 * N₂) (by omega) hL₁ hL₂
    -- the final level
    set N' := Nat.gcd N₁ N₂ with hN'
    have hN'0 : 0 < N' := Nat.gcd_pos_of_pos_left _ hN₁
    have hGN : G = 4 * N' := Nat.gcd_mul_left 4 N₁ N₂
    have _ : NeZero N' := ⟨hN'0.ne'⟩
    have hKN' : K ∣ 4 * N' := hGN ▸ hKG
    set ψ := DirichletCharacter.changeLevel hKN' χ₀ with hψ
    have hψm1 : ψ (-1) = 1 := by rw [changeLevel_neg_one, stagePsi_neg_one, hev]
    refine ⟨N', inferInstance, ψ, ⟨g₁, by rw [← hG₁]; exact G₁.holo, ?_, ?_, hψm1⟩, ?_, ?_,
      ?_⟩
    · -- the law
      intro γ hγ hd z
      have hγG : γ ∈ CongruenceSubgroup.Gamma0 G := by rw [hGN]; exact hγ
      have hl := hglue.law γ hγG z
      have h4 : γ ∈ CongruenceSubgroup.Gamma0 4 := mem_Gamma0_of_dvd ⟨N', rfl⟩ hγ
      rw [thetaMultiplier_eq_jTheta h4 hd z] at hl
      rw [hl, hψ, changeLevel_apply_lower_right χ₀ hKN' hγ, hχG,
        changeLevel_apply_lower_right χ₀ hKG hγG]
    · -- the cusps
      intro γ
      obtain ⟨c, A, hcA⟩ := G₁.cusp γ
      exact ⟨c, A, fun z hz => by rw [← hG₁]; exact hcA z hz⟩
    · exact hq₁
    · -- the level primes
      intro q hq hqd
      have hq1 : q ∣ 4 * N₁ := dvd_trans hqd (by rw [← hGN]; exact Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ 4 * N₂ := dvd_trans hqd (by rw [← hGN]; exact Nat.gcd_dvd_right _ _)
      obtain ⟨q₁, hq₁S, hq₁v⟩ := hpr₁ q hq hq1
      obtain ⟨q₂, hq₂S, hq₂v⟩ := hpr₂ q hq hq2
      have heq : q₁ = q₂ := Subtype.ext (hq₁v.trans hq₂v.symm)
      rw [← heq] at hq₂S
      rw [← hq₁v]
      exact (hP q₁).1 (hdisj q₁ hq₁S hq₂S)
    · -- the character at good primes
      intro r hr
      left
      have hcop : IsCoprime (r : ℤ) ((4 * N' : ℕ) : ℤ) := by
        rw [Nat.isCoprime_iff_coprime]
        apply Nat.Coprime.symm
        apply Nat.coprime_of_dvd
        intro p hp hp1 hp2
        have : p ∣ 2 * m * N * ell := by
          have hq1 : p ∣ 4 * N₁ := dvd_trans hp1 (by rw [← hGN]; exact Nat.gcd_dvd_left _ _)
          have hq2 : p ∣ 4 * N₂ := dvd_trans hp1 (by rw [← hGN]; exact Nat.gcd_dvd_right _ _)
          obtain ⟨q₁, hq₁S, hq₁v⟩ := hpr₁ p hp hq1
          obtain ⟨q₂, hq₂S, hq₂v⟩ := hpr₂ p hp hq2
          have heq : q₁ = q₂ := Subtype.ext (hq₁v.trans hq₂v.symm)
          rw [← heq] at hq₂S
          rw [← hq₁v]
          exact (hP q₁).1 (hdisj q₁ hq₁S hq₂S)
        exact Nat.Prime.not_dvd_one hp (by
          rw [← Nat.Coprime.gcd_eq_one hr]; exact Nat.dvd_gcd hp2 this)
      have h1 : ψ ((r : ℤ) : ZMod (4 * N')) = χ₀ ((r : ℤ) : ZMod K) := by
        rw [hψ, changeLevel_apply_int _ hKN' _ hcop]
      have hcopK : IsCoprime (r : ℤ) (K : ℤ) :=
        hcop.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.2 hKN')
      by_cases hr0 : r = 0
      · subst hr0
        exfalso
        have h1 : 2 * m * N * ell = 1 := (Nat.coprime_zero_left _).1 hr
        have h2 : (2 : ℕ) ∣ 1 := h1 ▸ ⟨m * N * ell, by ring⟩
        omega
      have hr0' : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
      rw [Int.cast_natCast, Int.cast_natCast] at h1
      rw [h1]
      have := stagePsi_int C m hne φ (r : ℤ) hr0' hcopK
      rw [Int.cast_natCast, Int.toNat_natCast] at this
      exact this
  · -- the odd case: the series vanishes
    have hodd : stageChar C m hne φ (-1) = -1 := by
      have hsq := mulChar_neg_one_sq (stageChar C m hne φ)
      have : (stageChar C m hne φ (-1) - 1) * (stageChar C m hne φ (-1) + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd (by linear_combination h1) hev
      · linear_combination h1
    have hzero := hodd₁ hodd
    set N' := m * N * ell with hN'
    have hN'0 : 0 < N' := by
      have := stageModulus_ne_zero m hne
      unfold stageModulus at this; omega
    have _ : NeZero N' := ⟨hN'0.ne'⟩
    have hKN' : K = 4 * N' := rfl
    set ψ : DirichletCharacter ℂ (4 * N') :=
      DirichletCharacter.changeLevel (dvd_of_eq hKN') χ₀ *
        DirichletCharacter.changeLevel (⟨N', rfl⟩ : 4 ∣ 4 * N') chi4C with hψ
    have hψm1 : ψ (-1) = 1 := by
      rw [hψ, MulChar.mul_apply, changeLevel_neg_one, changeLevel_neg_one, stagePsi_neg_one,
        hodd, chi4C_neg_one]
      norm_num
    refine ⟨N', inferInstance, ψ, ⟨fun _ => 0, mdifferentiable_const, fun γ _ _ z => by simp,
      fun γ => ⟨0, 0, fun z _ => by simp⟩, hψm1⟩, ?_, ?_, ?_⟩
    · intro z
      have hb : ∀ n, systemCoeff h hN C m hne φ χ cz ζ₁ n * qH z ^ n = 0 := fun n => by
        rw [hzero n, zero_mul]
      refine ⟨?_, ?_⟩
      · simp only [hb, norm_zero]; exact summable_zero
      · simp only [hb]; exact hasSum_zero
    · intro q hq hqd
      rw [← hKN', hKdef] at hqd
      unfold stageModulus at hqd
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h4 | h4
      · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
          (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by norm_num; exact h4))
        exact ⟨m * N * ell, by rw [this]; ring⟩
      · exact dvd_trans h4 ⟨2, by ring⟩
    · intro r hr
      have hrodd : r % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h0
        · exfalso
          have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero h0
          have := Nat.dvd_gcd h2r (⟨m * N * ell, by ring⟩ : 2 ∣ 2 * m * N * ell)
          rw [Nat.Coprime.gcd_eq_one hr] at this
          omega
        · exact h0
      have hcop : IsCoprime (r : ℤ) ((4 * N' : ℕ) : ℤ) := by
        rw [Nat.isCoprime_iff_coprime, ← hKN', hKdef]
        unfold stageModulus
        apply Nat.Coprime.mul_right
        · exact Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 (Nat.odd_iff.2 hrodd))
            |> fun h => by simpa using h
        · exact Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hr
      have hcopK : IsCoprime (r : ℤ) (K : ℤ) := by rw [hKN']; exact hcop
      have hr0 : r ≠ 0 := by intro h0; rw [h0] at hrodd; norm_num at hrodd
      have hr0' : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
      have h1 := changeLevel_apply_int χ₀ (dvd_of_eq hKN') (r : ℤ) hcop
      have h2 := changeLevel_apply_int chi4C (⟨N', rfl⟩ : 4 ∣ 4 * N') (r : ℤ) hcop
      have h3 := stagePsi_int C m hne φ (r : ℤ) hr0' hcopK
      simp only [Int.cast_natCast, Int.toNat_natCast] at h1 h2 h3
      rw [hψ, MulChar.mul_apply, h1, h2, h3]
      rcases chi4C_odd r hrodd with h4 | h4
      · left; rw [h4, mul_one]
      · right; rw [h4, mul_neg_one]

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
