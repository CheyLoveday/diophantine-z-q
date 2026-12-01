import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StagePeriodic
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.SplitLocal
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.DivisionLocal

/-!
# Periodicity of the actual stage weights

For the level order `R = levelOrder ell N` in `B = (-1, -ell)_ℚ`, the local factors of the stage
Schwartz function (`localFactor`), and any finite adelic unit `z`, the weight
`x ↦ weightAt A localFactor z x` is periodic in the coordinates
`x(y) = (y₀ i + y₁ j + y₂ k)/(2D)` (`actualWeight_periodic`): `f(x(y + M y')) = f(x(y))` for some
`M ≥ 1` whose prime divisors are exceptional places, primes dividing `D`, or primes where `z_q` is
not a unit of the completed order.

* `localFactor_uniform`: every local factor is uniformly locally constant (split primes through the
  charts, the ramified prime through the local division algebra).
* `exists_pow_smul_mem`: every local quaternion has a `q`-power multiple in the completed order
  (coordinates on `1, i, (1+j)/2, (i+k)/2`).
* `toLocal_e_mem`: off `2D` the coordinate vectors are integral at the explicit order.
-/

noncomputable section

open Filter Topology

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin
open ZInQ.Manuscript.RC.LocalWeights

variable {O : Type} [CommRing O] {ell N : ℕ} [Fact ell.Prime] (h : ell % 4 = 3)
  (hN : 0 < N) (C : LevelRoots O N) (m : ℕ)

theorem completion_le_explicit (q : Prime) :
    (levelOrder ell h N hN).completion q.val ≤ (explicitOrderAt ell h).completion q.val := by
  rw [levelOrder_completion]; exact levelLocal_le ell h N q

/-- **Every local factor is uniformly locally constant.** -/
theorem localFactor_uniform [Nontrivial O] (q : Prime) :
    ∃ k : ℕ, ∀ X Y : Bp q.val (-1) (-(ell : ℚ)),
      Y ∈ (levelOrder ell h N hN).completion q.val → Y.re = 0 →
        localFactor h C m q (X + (q.val : ℤ_[q.val]) ^ k • Y) = localFactor h C m q X := by
  by_cases hq : q.val = ell
  · have he : q = ⟨ell, Fact.out⟩ := Subtype.ext hq
    subst he
    obtain ⟨k, hk⟩ := divisionFactor_uniform (O := O) h
    refine ⟨k, fun X Y hY hYre => ?_⟩
    have hY' : Y ∈ (explicitOrderAt ell h).completion ell :=
      completion_le_explicit h hN ⟨ell, Fact.out⟩ hY
    have := hk X Y hY' hYre
    simpa only [localFactor, Subtype.coe_mk, eq_self, dite_true] using this
  · obtain ⟨k, hk⟩ := splitFactor_uniform h C m hN q hq
    exact ⟨k, fun X Y hY hYre => by
      simp only [localFactor, dite_eq_right hq]
      exact hk X Y (completion_le_explicit h hN _ hY) hYre⟩

/-- Some `q`-power multiple of a `q`-adic number is integral. -/
theorem eventually_pow_mul_integral (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ∀ᶠ n : ℕ in atTop, ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n * x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const x
  exact (ht.norm.eventually (ge_mem_nhds (by norm_num : ‖(0 : ℚ_[p])‖ < 1))).mono
    (fun n hn => hn)

omit [Fact ell.Prime] in
/-- Every local quaternion has a power multiple in the completed explicit order. -/
theorem exists_pow_smul_mem_explicit (q : Prime) (X : Bp q.val (-1) (-(ell : ℚ))) :
    ∃ s : ℕ, (q.val : ℤ_[q.val]) ^ s • X ∈ (explicitOrderAt ell h).completion q.val := by
  set c := ExplicitSplit.localCoords q.val (-(ell : ℚ)) X with hc
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i : Fin 4, ‖(q.val : ℚ_[q.val]) ^ n * c i‖ ≤ 1 :=
    Filter.eventually_all.2 (fun i => eventually_pow_mul_integral q.val (c i))
  obtain ⟨s, hs⟩ := hev.exists
  refine ⟨s, (ExplicitSplit.completion_coeffs q.val ell h _).2
    ⟨fun i => ⟨(q.val : ℚ_[q.val]) ^ s * c i, hs i⟩, ?_⟩⟩
  apply (ExplicitSplit.localCoords q.val (-(ell : ℚ))).injective
  rw [LinearEquiv.apply_symm_apply, intSmul_eq_ratSmul, map_smul, ← hc]
  funext i
  simp

/-- Every local quaternion has a power multiple in the completed level order. -/
theorem exists_pow_smul_mem (q : Prime) (X : Bp q.val (-1) (-(ell : ℚ))) :
    ∃ s : ℕ, (q.val : ℤ_[q.val]) ^ s • X ∈ (levelOrder ell h N hN).completion q.val := by
  obtain ⟨s, hs⟩ := exists_pow_smul_mem_explicit h q X
  rw [levelOrder_completion]
  by_cases hq : q.val = ell
  · refine ⟨s, ?_⟩
    rw [levelLocal, dite_eq_right (fun h' => h' hq)]
    exact hs
  · refine ⟨N.factorization q.val + s, ?_⟩
    rw [levelLocal_mem_split ell h N q hq, pow_add, mul_smul, intSmul_eq_ratSmul, map_smul]
    obtain ⟨A, hA⟩ := chart_integral h q hq hs
    rw [hA, SetLike.mem_coe.symm, coe_standardOrder]
    refine ⟨((q.val : ℤ_[q.val]) ^ N.factorization q.val) • A, ?_, ?_⟩
    · change (q.val : ℤ_[q.val]) ^ N.factorization q.val ∣
        ((q.val : ℤ_[q.val]) ^ N.factorization q.val • A) 1 0
      simp
    · ext i j
      simp [matrixCast]


/-! ## The coordinates and the bad set -/

/-- The coordinate vectors `i/(2D)`, `j/(2D)`, `k/(2D)` of `(-1, -ell)_ℚ`. -/
def eI (ell D : ℕ) : B (-1) (-(ell : ℚ)) := ⟨0, 1 / (2 * D), 0, 0⟩

/-- See `eI`. -/
def eJ (ell D : ℕ) : B (-1) (-(ell : ℚ)) := ⟨0, 0, 1 / (2 * D), 0⟩

/-- See `eI`. -/
def eK (ell D : ℕ) : B (-1) (-(ell : ℚ)) := ⟨0, 0, 0, 1 / (2 * D)⟩

omit [Fact ell.Prime] in
/-- A local quaternion with integral coordinates lies in the completed explicit order. -/
theorem mem_explicit_of_coords (q : Prime) (X : Bp q.val (-1) (-(ell : ℚ)))
    (hX : ∀ i, ‖ExplicitSplit.localCoords q.val (-(ell : ℚ)) X i‖ ≤ 1) :
    X ∈ (explicitOrderAt ell h).completion q.val := by
  refine (ExplicitSplit.completion_coeffs q.val ell h X).2
    ⟨fun i => ⟨ExplicitSplit.localCoords q.val (-(ell : ℚ)) X i, hX i⟩, ?_⟩
  apply (ExplicitSplit.localCoords q.val (-(ell : ℚ))).injective
  rw [LinearEquiv.apply_symm_apply]

omit [Fact ell.Prime] in
theorem toLocal_e_mem (q : Prime) (D : ℕ) (hq : ¬ q.val ∣ 2 * D) :
    toLocal q.val (eI ell D) ∈ (explicitOrderAt ell h).completion q.val ∧
    toLocal q.val (eJ ell D) ∈ (explicitOrderAt ell h).completion q.val ∧
    toLocal q.val (eK ell D) ∈ (explicitOrderAt ell h).completion q.val := by
  have hq2 : ¬ q.val ∣ 2 := fun h' => hq (dvd_mul_of_dvd_left h' D)
  have hqD : ¬ q.val ∣ D := fun h' => hq (dvd_mul_of_dvd_right h' 2)
  have n2 : ‖((2 : ℕ) : ℚ_[q.val])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd q.prop).2 hq2)
  have nD : ‖(D : ℚ_[q.val])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd q.prop).2 hqD)
  push_cast at n2
  refine ⟨mem_explicit_of_coords h q _ (fun i => ?_), mem_explicit_of_coords h q _ (fun i => ?_),
    mem_explicit_of_coords h q _ (fun i => ?_)⟩ <;>
  fin_cases i <;>
  simp [ExplicitSplit.localCoords, toLocal, eI, eJ, eK, n2, nD]

omit [Fact ell.Prime] in
theorem toLocal_re_zero (q : Prime) (x : B (-1) (-(ell : ℚ))) (hx : x.re = 0) :
    (toLocal q.val x).re = 0 := by
  change ((x.re : ℚ) : ℚ_[q.val]) = 0
  rw [hx, Rat.cast_zero]


/-- **Periodicity of the actual stage weight** in the coordinates
`x(y) = (y₀ i + y₁ j + y₂ k)/(2D)`.
The period `M` is supported on the exceptional places, the primes of `D`, and the primes where the
adelic representative is not a local unit. -/
theorem actualWeight_periodic [Nontrivial O] (hne : 2 * m * N * ell ≠ 0)
    (z : FiniteUnits (levelOrder ell h N hN)) (D : ℕ) (hD : 0 < D) :
    ∃ M : ℕ, 0 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ∣ 2 * m * N * ell ∨ p ∣ D ∨
        ∃ q : Prime, q.val = p ∧ z.val q ∉ localUnits (levelOrder ell h N hN) q) ∧
      (∀ q : Prime, q.val ∣ 2 * m * N * ell → q.val ∣ M) ∧
      ∀ y y' : ℤ × ℤ × ℤ,
        weightAt (schwartzPhase C m hne) (localFactor h C m) z
            (xc (eI ell D) (eJ ell D) (eK ell D) (y + (M : ℤ) • y')) =
          weightAt (schwartzPhase C m hne) (localFactor h C m) z
            (xc (eI ell D) (eJ ell D) (eK ell D) y) := by
  classical
  have hfin : {q : Prime | z.val q ∉ localUnits (levelOrder ell h N hN) q}.Finite := z.prop
  let SD : Finset Prime := (finite_prime_dvd hD.ne').toFinset
  let Sz : Finset Prime := hfin.toFinset
  let Sg : Finset Prime := exceptionalPlaces m N ell hne ∪ SD ∪ Sz
  have hSD : ∀ q : Prime, q ∈ SD ↔ q.val ∣ D := fun q => by simp [SD]
  have hSz : ∀ q : Prime, q ∈ Sz ↔ z.val q ∉ localUnits (levelOrder ell h N hN) q :=
    fun q => by simp [Sz]
  have hgood : ∀ q, q ∉ Sg →
      atRep z q (eI ell D) ∈ (levelOrder ell h N hN).completion q.val ∧
      atRep z q (eJ ell D) ∈ (levelOrder ell h N hN).completion q.val ∧
      atRep z q (eK ell D) ∈ (levelOrder ell h N hN).completion q.val := by
    intro q hq
    simp only [Sg, Finset.mem_union, not_or] at hq
    obtain ⟨⟨hqE, hqD⟩, hqz⟩ := hq
    have hu : z.val q ∈ localUnits (levelOrder ell h N hN) q := by
      by_contra hc; exact hqz ((hSz q).2 hc)
    rw [mem_exceptionalPlaces] at hqE
    have hqN : ¬ q.val ∣ N := fun h' => hqE (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _)
    have hq2D : ¬ q.val ∣ 2 * D := by
      intro h'
      rcases (Nat.Prime.dvd_mul q.prop).1 h' with h2 | h2
      · exact hqE (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _) _)
      · exact hqD ((hSD q).2 h2)
    have hcomp := levelOrder_completion_away ell h N hN q hqN
    obtain ⟨h₀, h₁, h₂⟩ := toLocal_e_mem h q D hq2D
    rw [← hcomp] at h₀ h₁ h₂
    exact ⟨(localUnit_conj_mem q ⟨z.val q, hu⟩ _).2 h₀,
      (localUnit_conj_mem q ⟨z.val q, hu⟩ _).2 h₁, (localUnit_conj_mem q ⟨z.val q, hu⟩ _).2 h₂⟩
  have hs : ∀ q ∈ Sg, ∃ s : ℕ,
      ((q.val : ℤ_[q.val]) ^ s • atRep z q (eI ell D) ∈ (levelOrder ell h N hN).completion q.val ∧
      (q.val : ℤ_[q.val]) ^ s • atRep z q (eJ ell D) ∈ (levelOrder ell h N hN).completion q.val ∧
      (q.val : ℤ_[q.val]) ^ s • atRep z q (eK ell D) ∈
        (levelOrder ell h N hN).completion q.val) := by
    intro q _
    obtain ⟨s₀, h₀⟩ := exists_pow_smul_mem h hN q (atRep z q (eI ell D))
    obtain ⟨s₁, h₁⟩ := exists_pow_smul_mem h hN q (atRep z q (eJ ell D))
    obtain ⟨s₂, h₂⟩ := exists_pow_smul_mem h hN q (atRep z q (eK ell D))
    refine ⟨s₀ + s₁ + s₂, ?_, ?_, ?_⟩
    · rw [show s₀ + s₁ + s₂ = (s₁ + s₂) + s₀ by ring, pow_add, mul_smul]
      exact Subalgebra.smul_mem _ h₀ _
    · rw [show s₀ + s₁ + s₂ = (s₀ + s₂) + s₁ by ring, pow_add, mul_smul]
      exact Subalgebra.smul_mem _ h₁ _
    · rw [pow_add, mul_smul]
      exact Subalgebra.smul_mem _ h₂ _
  obtain ⟨M, hM, hpr, hdvd, hper⟩ := weightAt_periodic (schwartzPhase C m hne)
    (localFactor h C m) z (eI ell D) (eJ ell D) (eK ell D) ⟨rfl, rfl, rfl⟩
    (fun q x hx => toLocal_re_zero q x hx) Sg
    (fun q hq => Finset.mem_union_left _ (Finset.mem_union_left _ hq)) hgood hs
    (fun q _ => localFactor_uniform h hN C m q)
  refine ⟨M, hM, fun p hp hpM => ?_, fun q hq => hdvd q (Finset.mem_union_left _
    (Finset.mem_union_left _ ((mem_exceptionalPlaces m N ell hne q).2 hq))), hper⟩
  obtain ⟨q, hq, rfl⟩ := hpr p hp hpM
  simp only [Sg, Finset.mem_union] at hq
  rcases hq with (hq | hq) | hq
  · exact Or.inl ((mem_exceptionalPlaces m N ell hne q).1 hq)
  · exact Or.inr (Or.inl ((hSD q).1 hq))
  · exact Or.inr (Or.inr ⟨q, rfl, (hSz q).1 hq⟩)

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
