import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageWt32
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageCharacter
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.JacobiChar
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageCovariant

/-!
# The stage weights of a system of class representatives as lattice weights

Fix the Schwartz phase data `A = schwartzPhase C m hne`, the local factors `w = localFactor h C m`
and a ring map `φ : O → ℂ`. For a choice `ζ` of finite adelic units indexed by the classes and a
finite set `Σ` of primes containing the places, outside of which `q ∤ N` and every `ζ(z)_q` is a
local unit, there are `D ≥ 1` and `Mp` supported on `Σ`, with `L = 4 D² m ∣ Mp` and
`4 m N ell ∣ Mp`, such that the weights `W_z(y) = φ(W_{ζ(z)}(x_D(y)))` (`exists_system`)

* are periodic modulo `Mp`;
* scale by the stage character: `W_z(n y) = α(n) W_z(y)` for `n` prime to `Mp`;
* have the class coefficients as level sums: `∑_{Q(y) = L n} W_z(y) = φ(c_{ζ(z)}(m n))`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin

theorem xD_scale (ell : ℕ) {D k : ℕ} (hD : 0 < D) (hk : 0 < k) (y : ℤ × ℤ × ℤ) :
    xD ell (k * D) ((k : ℤ) • y) = xD ell D y := by
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  ext
  · rw [xD_re, xD_re]
  · rw [xD_imI, xD_imI]; simp only [Prod.smul_fst, smul_eq_mul]; push_cast; field_simp
  · rw [xD_imJ, xD_imJ]; simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; push_cast
    field_simp
  · rw [xD_imK, xD_imK]; simp only [Prod.smul_snd, smul_eq_mul]; push_cast; field_simp

theorem periodic_of_dvd {W : ℤ × ℤ × ℤ → ℂ} {M M' : ℕ} (h : M ∣ M')
    (hW : ∀ y y' : ℤ × ℤ × ℤ, W (y + (M : ℤ) • y') = W y) :
    ∀ y y' : ℤ × ℤ × ℤ, W (y + (M' : ℤ) • y') = W y := by
  obtain ⟨k, rfl⟩ := h
  intro y y'
  rw [show ((M * k : ℕ) : ℤ) • y' = (M : ℤ) • ((k : ℤ) • y') by
    rw [smul_smul]; push_cast; ring_nf, hW]

variable {O : Type} [CommRing O] [Nontrivial O] {ell N : ℕ} [Fact ell.Prime] (h : ell % 4 = 3)
  (hN : 0 < N) (C : LevelRoots O N) (m : ℕ) (hne : 2 * m * N * ell ≠ 0) (φ : O →+* ℂ)
  {X : Type} [Fintype X]

/-- **The lattice weights of a system of representatives.** -/
theorem exists_system (ζ : X → FiniteUnits (levelOrder ell h N hN)) (Sg : Finset Prime)
    (hpl : ∀ q ∈ exceptionalPlaces m N ell hne, q ∈ Sg)
    (hSg : ∀ q, q ∉ Sg → ¬ q.val ∣ N ∧ ∀ z, (ζ z).val q ∈ localUnits (levelOrder ell h N hN) q) :
    ∃ (D Mp : ℕ) (W : X → ℤ × ℤ × ℤ → ℂ), 0 < D ∧ 0 < Mp ∧ 4 * D ^ 2 * m ∣ Mp ∧
      stageModulus m N ell ∣ Mp ∧ (∀ p : ℕ, p.Prime → p ∣ Mp → ∃ q ∈ Sg, q.val = p) ∧
      (∀ z, ∀ y y' : ℤ × ℤ × ℤ, W z (y + (Mp : ℤ) • y') = W z y) ∧
      (∀ z, ∀ n : ℕ, Nat.Coprime n Mp → ∀ y, W z ((n : ℤ) • y) =
        stageChar C m hne φ (n : ZMod (stageModulus m N ell)) * W z y) ∧
      ∀ z, ∀ n : ℕ, ∑ᶠ (y : ℤ × ℤ × ℤ) (_ : y ∈ {y | qform ell y = (4 * D ^ 2 * m : ℕ) * n}),
        W z y = φ (coefficientAt (schwartzPhase C m hne) (localFactor h C m) (ζ z) (m * n)) := by
  classical
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact absurd (by rw [h0]; ring) hne
    · exact h0
  have hell : 0 < ell := (Fact.out : ell.Prime).pos
  -- denominators
  have hden : ∀ z, ∃ D : ℕ, 0 < D ∧ (∀ p : ℕ, p.Prime → p ∣ D → ∃ q ∈ Sg, q.val = p) ∧
      ∀ x : B (-1) (-(ell : ℚ)), x.re = 0 → x ∈ (fromAdelic (ζ z)).val.leftRing →
        ∃ y : ℤ × ℤ × ℤ, x = xc (eI ell D) (eJ ell D) (eK ell D) y :=
    fun z => exists_denominator h hN (ζ z) Sg (fun q hq => ⟨(hSg q hq).1, (hSg q hq).2 z⟩)
  choose Dz hDz hDzp hDzs using hden
  set D : ℕ := ∏ z, Dz z with hDdef
  have hD : 0 < D := Finset.prod_pos (fun z _ => hDz z)
  have hsupp : ∀ z, ∀ x : B (-1) (-(ell : ℚ)), x.re = 0 →
      x ∈ (fromAdelic (ζ z)).val.leftRing → ∃ y : ℤ × ℤ × ℤ, x = xD ell D y := by
    intro z x hx hg
    obtain ⟨y, rfl⟩ := hDzs z x hx hg
    obtain ⟨k, hk⟩ : Dz z ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ z)
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; exact absurd hk hD.ne'
      · exact h0
    refine ⟨(k : ℤ) • y, ?_⟩
    rw [hk, mul_comm, xD_scale ell (hDz z) hk0]
  -- periods
  have hper : ∀ z, ∃ M : ℕ, 0 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ∣ 2 * m * N * ell ∨ p ∣ D ∨
        ∃ q : Prime, q.val = p ∧ (ζ z).val q ∉ localUnits (levelOrder ell h N hN) q) ∧
      (∀ q : Prime, q.val ∣ 2 * m * N * ell → q.val ∣ M) ∧
      ∀ y y' : ℤ × ℤ × ℤ,
        weightAt (schwartzPhase C m hne) (localFactor h C m) (ζ z)
            (xc (eI ell D) (eJ ell D) (eK ell D) (y + (M : ℤ) • y')) =
          weightAt (schwartzPhase C m hne) (localFactor h C m) (ζ z)
            (xc (eI ell D) (eJ ell D) (eK ell D) y) :=
    fun z => actualWeight_periodic h hN C m hne (ζ z) D hD
  choose Mz hMz hMzp hMzpl hMzper using hper
  set L : ℕ := 4 * D ^ 2 * m with hLdef
  set K : ℕ := stageModulus m N ell with hKdef
  set Mp : ℕ := L * K * ∏ z, Mz z with hMpdef
  have hL : 0 < L := by positivity
  have hK : 0 < K := Nat.pos_of_ne_zero (stageModulus_ne_zero m hne)
  have hMp : 0 < Mp := Nat.mul_pos (Nat.mul_pos hL hK) (Finset.prod_pos (fun z _ => hMz z))
  have hMzMp : ∀ z, Mz z ∣ Mp := fun z =>
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ z)) _
  set W : X → ℤ × ℤ × ℤ → ℂ := fun z y =>
    φ (weightAt (schwartzPhase C m hne) (localFactor h C m) (ζ z) (xD ell D y)) with hWdef
  refine ⟨D, Mp, W, hD, hMp, ⟨K * ∏ z, Mz z, by rw [hMpdef]; ring⟩,
    ⟨L * ∏ z, Mz z, by rw [hMpdef]; ring⟩, ?_, ?_, ?_, ?_⟩
  · -- the primes of `Mp`
    intro p hp hpM
    have hplace : p ∣ 2 * m * N * ell → ∃ q ∈ Sg, q.val = p := fun hd =>
      ⟨⟨p, hp⟩, hpl _ ((mem_exceptionalPlaces m N ell hne _).2 hd), rfl⟩
    have h4 : p ∣ 4 → ∃ q ∈ Sg, q.val = p := by
      intro h4
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4))
      exact hplace ⟨m * N * ell, by rw [this]; ring⟩
    have hDp : p ∣ D → ∃ q ∈ Sg, q.val = p := by
      intro hd
      obtain ⟨z, hz⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
      exact hDzp z p hp hz.2
    rcases (Nat.Prime.dvd_mul hp).1 hpM with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
        · rcases (Nat.Prime.dvd_mul hp).1 h3 with h5 | h5
          · exact h4 h5
          · exact hDp (hp.dvd_of_dvd_pow h5)
        · exact hplace (dvd_trans h3 ⟨2 * N * ell, by ring⟩)
      · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
        · exact h4 h3
        · exact hplace (dvd_trans h3 ⟨2, by ring⟩)
    · obtain ⟨z, _, hz⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h1
      rcases hMzp z p hp hz with h2 | h2 | ⟨q, hq, hnu⟩
      · exact hplace h2
      · exact hDp h2
      · refine ⟨q, ?_, hq⟩
        by_contra hqS
        exact hnu ((hSg q hqS).2 z)
  · -- periodicity
    intro z
    exact periodic_of_dvd (hMzMp z) (fun y y' => by
      simp only [hWdef]
      rw [hMzper z y y'])
  · -- scaling
    intro z n hn y
    have _ : NeZero (Mz z) := ⟨(hMz z).ne'⟩
    have hnM : Nat.Coprime n (Mz z) := Nat.Coprime.coprime_dvd_right (hMzMp z) hn
    have hnK : Nat.Coprime n K :=
      Nat.Coprime.coprime_dvd_right ⟨L * ∏ z, Mz z, by rw [hMpdef]; ring⟩ hn
    have hsc := weightAt_scale_of_periodic (schwartzPhase C m hne) (localFactor h C m)
      (fun q _ v y => localFactor_scale h C m hN q v y) (ζ z) (eI ell D) (eJ ell D) (eK ell D)
      (Mz z) (fun q hq => hMzpl z q ((mem_exceptionalPlaces m N ell hne q).1 hq))
      (hMzper z) n hnM y
    simp only [hWdef]
    rw [hsc, map_mul, stageChar_natCast C m hne φ n hnK]
  · -- coefficients
    intro z n
    have hco := coefficientAt_eq (schwartzPhase C m hne) (localFactor h C m) (ζ z) hD
      (hsupp z) (m * n)
    rw [hco]
    have hset : {y : ℤ × ℤ × ℤ | (qform ell y : ℚ) = 4 * D ^ 2 * ((m : ℚ) * n)} =
        {y | qform ell y = (4 * D ^ 2 * m : ℕ) * n} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hy; exact_mod_cast (by rw [hy]; push_cast; ring : (qform ell y : ℚ) =
          ((4 * D ^ 2 * m : ℕ) : ℚ) * n)
      · intro hy; rw [hy]; push_cast; ring
    rw [hset]
    have hfin := finite_qform ell hell ((4 * D ^ 2 * m : ℕ) * n)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      map_sum]

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
