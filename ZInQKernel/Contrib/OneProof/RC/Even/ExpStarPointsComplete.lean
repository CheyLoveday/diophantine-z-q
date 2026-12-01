import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarKummerCompletion

/-! # Surjectivity onto the `2`-adic completion

`exists_twoAdic_limit`: for an abelian group `A` with a subgroup `U` of finite index and `U ≃+ ℤ₂`,
every compatible family `(cₙ)` (`c_{n+1} − cₙ ∈ 2ⁿA`) has a limit `a ∈ A` (`a − cₙ ∈ 2ⁿA`). Proof: with
`[A:U] = 2ʳq`, `q` odd, `U + 2ⁿA` is constant for `n ≥ r` (`mem_U_add_twoPow`); elements of `U ∩ 2ⁿA`
have `‖φ u‖ ≤ ‖[A:U]‖⁻¹ 2⁻ⁿ` (`norm_le_of_mem_twoPow`), so the `U`-components form a Cauchy sequence in
`ℤ₂`, whose limit gives `a`. Applied to `A = Hom_{G₂}(ℤ, E(ℚ̄₂))`: `toCompletion_surjective`,
`KΩ2_eq_range_of_finiteIndex`. (Surjectivity, not bijectivity: the kernel of `A → lim A/2ⁿA` is the
odd-order torsion.)
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

section Abstract

variable {A : Type*} [AddCommGroup A]

/-- `2ⁿ A`. -/
def twoPowSub (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (zsmulAddGroupHom (α := A) ((2 : ℤ) ^ n)).range

theorem mem_twoPowSub {n : ℕ} {a : A} : a ∈ twoPowSub A n ↔ ∃ b : A, (2 : ℤ) ^ n • b = a := Iff.rfl

theorem twoPowSub_antitone {m n : ℕ} (h : m ≤ n) : twoPowSub A n ≤ twoPowSub A m := by
  rintro _ ⟨b, rfl⟩
  refine ⟨(2 : ℤ) ^ (n - m) • b, ?_⟩
  show (2 : ℤ) ^ m • (2 : ℤ) ^ (n - m) • b = (2 : ℤ) ^ n • b
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

/-- Representatives of a compatible family are compatible: `c_k − c_n ∈ 2ⁿA` for `k ≥ n`. -/
theorem compatible_reps (c : ℕ → A) (hc : ∀ n, c (n + 1) - c n ∈ twoPowSub A n) :
    ∀ n k, n ≤ k → c k - c n ∈ twoPowSub A n := by
  intro n k hk
  induction k, hk using Nat.le_induction with
  | base => rw [sub_self]; exact (twoPowSub A n).zero_mem
  | succ k hnk ih =>
    have h := twoPowSub_antitone hnk (hc k)
    have : c (k + 1) - c n = (c (k + 1) - c k) + (c k - c n) := by abel
    rw [this]
    exact (twoPowSub A n).add_mem h ih

variable (U : AddSubgroup A) [U.FiniteIndex] (φ : U ≃+ ℤ_[2])

omit [U.FiniteIndex] in
/-- `U + 2ⁿA` is constant from `n = v₂[A:U]` on: `2ⁿ a ∈ U + 2ⁿ⁺¹A` for `n ≥ r`. -/
theorem mem_U_add_twoPow_succ {r q : ℕ} (hm : U.index = 2 ^ r * q) (hq : Odd q) {n : ℕ} (hn : r ≤ n)
    (a : A) : ∃ u ∈ U, ∃ b : A, (2 : ℤ) ^ n • a = u + (2 : ℤ) ^ (n + 1) • b := by
  obtain ⟨k, rfl⟩ := hq
  -- `(2k+1) - 2k = 1`
  refine ⟨((2 : ℤ) ^ (n - r) * (2 * k + 1 : ℕ)) • ((2 : ℤ) ^ r • a), ?_, -(k : ℤ) • a, ?_⟩
  · have hU : U.index • a ∈ U := U.nsmul_index_mem a
    rw [hm] at hU
    have : ((2 : ℤ) ^ (n - r) * (2 * k + 1 : ℕ)) • ((2 : ℤ) ^ r • a) =
        ((2 : ℤ) ^ (n - r)) • ((2 ^ r * (2 * k + 1) : ℕ) • a) := by
      rw [smul_smul, ← natCast_zsmul, smul_smul]
      congr 1
      push_cast
      ring
    rw [this]
    exact U.zsmul_mem hU _
  · rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    have h2 : (2 : ℤ) ^ n = 2 ^ (n - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hn]
    rw [pow_succ, h2]
    push_cast
    ring

/-- `U ∩ 2ⁿA` is small in `ℤ₂`: `‖φ u‖ ≤ ‖[A:U]‖⁻¹ · 2⁻ⁿ`. -/
theorem norm_le_of_mem_twoPow {n : ℕ} (u : U) (hu : (u : A) ∈ twoPowSub A n) :
    ‖φ u‖ ≤ ‖(U.index : ℤ_[2])‖⁻¹ * (1 / 2) ^ n := by
  obtain ⟨b, hb⟩ := hu
  have hb' : (U.index • b : A) ∈ U := U.nsmul_index_mem b
  have hmu : U.index • u = (2 : ℤ) ^ n • (⟨U.index • b, hb'⟩ : U) := by
    apply Subtype.ext
    show U.index • (u : A) = (2 : ℤ) ^ n • (U.index • b)
    rw [← hb]
    show U.index • ((2 : ℤ) ^ n • b) = (2 : ℤ) ^ n • (U.index • b)
    rw [smul_comm]
  have h1 : (U.index : ℤ_[2]) * φ u = (2 : ℤ_[2]) ^ n * φ ⟨U.index • b, hb'⟩ := by
    have := congrArg φ hmu
    rw [map_nsmul, map_zsmul] at this
    rw [← nsmul_eq_mul, this, zsmul_eq_mul]
    push_cast
    rfl
  have hm0 : (U.index : ℤ_[2]) ≠ 0 := by
    exact_mod_cast (AddSubgroup.FiniteIndex.index_ne_zero (H := U))
  have hn0 : 0 < ‖(U.index : ℤ_[2])‖ := norm_pos_iff.mpr hm0
  have h2 : ‖(U.index : ℤ_[2])‖ * ‖φ u‖ ≤ (1 / 2) ^ n := by
    rw [← norm_mul, h1, norm_mul, norm_pow]
    have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
      have := PadicInt.norm_p (p := 2)
      simpa using this
    rw [h2n]
    calc (1 / 2 : ℝ) ^ n * ‖φ ⟨U.index • b, hb'⟩‖ ≤ (1 / 2) ^ n * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
      _ = (1 / 2) ^ n := mul_one _
  rw [inv_mul_eq_div, le_div_iff₀ hn0, mul_comm]
  exact h2

omit [U.FiniteIndex] in
/-- From `n = r` on, every element of `2ʳA` lies in `U + 2ᴺA`. -/
theorem mem_U_add_twoPow {r q : ℕ} (hm : U.index = 2 ^ r * q) (hq : Odd q) :
    ∀ N, r ≤ N → ∀ x ∈ twoPowSub A r, ∃ u ∈ U, ∃ b : A, x = u + (2 : ℤ) ^ N • b := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rintro x ⟨b, rfl⟩
    exact ⟨0, U.zero_mem, b, by rw [zero_add]; rfl⟩
  | succ N hrN ih =>
    intro x hx
    obtain ⟨u, hu, b, rfl⟩ := ih x hx
    obtain ⟨u', hu', b', hb'⟩ := mem_U_add_twoPow_succ U hm hq hrN b
    exact ⟨u + u', U.add_mem hu hu', b', by rw [hb', add_assoc]⟩

include φ in
/-- **Surjectivity onto the `2`-adic completion**: if `U ≤ A` has finite index and `U ≅ ℤ₂`, every
compatible family `(cₙ)` (`c_{n+1} − cₙ ∈ 2ⁿA`) has a limit `a ∈ A` (`a − cₙ ∈ 2ⁿA` for all `n`). -/
theorem exists_twoAdic_limit (c : ℕ → A) (hc : ∀ n, c (n + 1) - c n ∈ twoPowSub A n) :
    ∃ a : A, ∀ n, a - c n ∈ twoPowSub A n := by
  obtain ⟨r, q, hq, hm⟩ := Nat.exists_eq_two_pow_mul_odd (AddSubgroup.FiniteIndex.index_ne_zero (H := U))
  have hdec : ∀ n, ∃ u ∈ U, ∃ b : A, c (n + r) - c r = u + (2 : ℤ) ^ (n + r) • b := fun n =>
    mem_U_add_twoPow U hm hq (n + r) (Nat.le_add_left r n) _
      (compatible_reps c hc r (n + r) (Nat.le_add_left r n))
  choose u hu b hb using hdec
  set C : ℝ := ‖(U.index : ℤ_[2])‖⁻¹ with hC
  let x : ℕ → ℤ_[2] := fun n => φ ⟨u n, hu n⟩
  have hstep : ∀ n, dist (x n) (x (n + 1)) ≤ C * (1 / 2) ^ n := by
    intro n
    have hmem : u (n + 1) - u n ∈ twoPowSub A (n + r) := by
      have e : u (n + 1) - u n = (c (n + 1 + r) - c (n + r)) - (2 : ℤ) ^ (n + 1 + r) • b (n + 1) +
          (2 : ℤ) ^ (n + r) • b n := by
        have h1 := hb (n + 1)
        have h2 := hb n
        have e1 : c (n + 1 + r) - c (n + r) = (c (n + 1 + r) - c r) - (c (n + r) - c r) := by abel
        rw [e1, h1, h2]
        abel
      rw [e]
      refine (twoPowSub A (n + r)).add_mem ((twoPowSub A (n + r)).sub_mem ?_ ?_) ⟨b n, rfl⟩
      · have := hc (n + r)
        rwa [show n + r + 1 = n + 1 + r by omega] at this
      · exact twoPowSub_antitone (by omega) ⟨b (n + 1), rfl⟩
    have hn := norm_le_of_mem_twoPow U φ (n := n + r) ⟨u (n + 1) - u n, U.sub_mem (hu _) (hu _)⟩ hmem
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    have : x (n + 1) - x n = φ ⟨u (n + 1) - u n, U.sub_mem (hu _) (hu _)⟩ := by
      rw [← map_sub]; rfl
    rw [this]
    refine hn.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n r)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) C (by norm_num) hstep)
  have hbound := dist_le_of_le_geometric_of_tendsto (1 / 2) C (by norm_num) hstep hz
  refine ⟨c r + φ.symm z, fun n => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) / (2 * C + 1) by
    positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  set k' := max n k
  have hk' : C * (1 / 2) ^ k' / (1 - 1 / 2) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    have hle : (1 / 2 : ℝ) ^ k' ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (le_max_right n k)
    have hC0 : 0 ≤ C := by positivity
    have h1 : C * (1 / 2) ^ k' / (1 - 1 / 2) = 2 * C * (1 / 2) ^ k' := by ring
    rw [h1]
    calc 2 * C * (1 / 2) ^ k' ≤ (2 * C + 1) * (1 / 2) ^ k := by
          have : 0 ≤ (1 / 2 : ℝ) ^ k' := by positivity
          nlinarith
      _ ≤ (2 * C + 1) * ((2 : ℝ) ^ (-(n : ℤ)) / (2 * C + 1)) :=
          mul_le_mul_of_nonneg_left hk.le (by positivity)
      _ = (2 : ℝ) ^ (-(n : ℤ)) := by field_simp
  have hzk : z - x k' ∈ Ideal.span {(2 : ℤ_[2]) ^ n} := by
    rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    have := hbound k'
    rw [dist_eq_norm, ← norm_neg, neg_sub] at this
    push_cast
    exact this.trans hk'
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hzk
  have hsym : (φ.symm z : A) - u k' = (2 : ℤ) ^ n • (φ.symm y : A) := by
    have h1 : φ.symm z = φ.symm (x k') + φ.symm ((2 : ℤ) ^ n • y) := by
      rw [← map_add, zsmul_eq_mul]
      push_cast
      rw [← hy]
      ring_nf
    have h2 : φ.symm (x k') = ⟨u k', hu k'⟩ := φ.symm_apply_apply _
    rw [h1, h2, map_zsmul]
    push_cast
    abel
  have e : c r + (φ.symm z : A) - c n = ((φ.symm z : A) - u k') - (2 : ℤ) ^ (k' + r) • b k' +
      (c (k' + r) - c n) := by
    have := hb k'
    rw [show c (k' + r) - c n = (c (k' + r) - c r) + (c r - c n) by abel, this]
    abel
  rw [e, hsym]
  refine (twoPowSub A n).add_mem ((twoPowSub A n).sub_mem ⟨_, rfl⟩
    (twoPowSub_antitone (by omega) ⟨b k', rfl⟩)) ?_
  exact compatible_reps c hc n (k' + r) (by omega)

end Abstract

section Points

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

variable (E : WeierstrassCurve ℚ)

theorem pow2Sub_eq_twoPowSub (n : ℕ) : pow2Sub E n = twoPowSub (ptsH0 E) n := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    apply DiscMod.hom_ext
    intro z
    show ((2 : ℤ) ^ n • g).hom.hom.hom z = ((2 ^ n : ℕ) : ℤ) • g.hom.hom.hom z
    push_cast
    rfl
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    apply DiscMod.hom_ext
    intro z
    show ((2 ^ n : ℕ) : ℤ) • g.hom.hom.hom z = ((2 : ℤ) ^ n • g).hom.hom.hom z
    push_cast
    rfl

/-- **`A → lim_n A/2ⁿA` is surjective** when `A = E(ℚ₂)` (as `Hom_{G₂}(ℤ, E(ℚ̄₂))`) has a subgroup of
finite index isomorphic to `ℤ₂`. -/
theorem toCompletion_surjective (U : AddSubgroup (ptsH0 E)) [U.FiniteIndex] (φ : U ≃+ ℤ_[2]) :
    Function.Surjective (toCompletion E) := by
  intro x
  let c : ℕ → ptsH0 E := fun n => Quotient.out ((x : ∀ n, compLevel E n) n)
  have hmk : ∀ n, (QuotientAddGroup.mk (c n) : compLevel E n) = (x : ∀ n, compLevel E n) n :=
    fun n => Quotient.out_eq _
  have hc : ∀ n, c (n + 1) - c n ∈ twoPowSub (ptsH0 E) n := by
    intro n
    have h := x.2 n
    rw [← hmk (n + 1), ← hmk n] at h
    have h' := QuotientAddGroup.eq.mp h.symm
    rw [← pow2Sub_eq_twoPowSub]
    have : c (n + 1) - c n = -c n + c (n + 1) := by abel
    rw [this]
    exact h'
  obtain ⟨a, ha⟩ := exists_twoAdic_limit U φ c hc
  refine ⟨a, Subtype.ext (funext fun n => ?_)⟩
  show (QuotientAddGroup.mk a : compLevel E n) = (x : ∀ n, compLevel E n) n
  rw [← hmk n, QuotientAddGroup.eq, pow2Sub_eq_twoPowSub]
  have : -a + c n = -(a - c n) := by abel
  rw [this]
  exact (twoPowSub (ptsH0 E) n).neg_mem (ha n)

variable [E.IsElliptic]
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

/-- **`KΩ2` is the image of the local points** `P ↦ (δₙ P)ₙ`, given a finite-index subgroup of
`E(ℚ₂)` isomorphic to `ℤ₂`. -/
theorem KΩ2_eq_range_of_finiteIndex (U : AddSubgroup (ptsH0 E)) [U.FiniteIndex] (φ : U ≃+ ℤ_[2]) :
    ∀ y, y ∈ KΩ2 E hfin ↔ y ∈ (kummerFamily E hfin).range :=
  KΩ2_eq_range_kummerFamily E hfin (toCompletion_surjective E U φ)

end Points

end ZInQ.Manuscript.RC.Even.ExpStar
