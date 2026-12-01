import ZInQKernel.Contrib.OneProof.K16BadPlaceLevel

/-!
# K16 bad places: the hypothesis `InvLift` from group theory alone

Let `N ≤ G` and let `T` be an abelian group with a `G`-action. Write `x ≡ y (2ᵏ)` for
`x - y ∈ pw T k = 2ᵏ T`, and say `x` is `N`-invariant modulo `2ᵏ` (`InvModPw N k x`) if
`g • x ≡ x (2ᵏ)` for every `g ∈ N`, i.e. the class of `x` in `T/2ᵏ` is `N`-invariant.

**Level hypothesis** (`hlev`): for every `k` there is a subgroup `H ≤ G` acting trivially on
`T/2ᵏ` such that `H ∩ N` has odd index in `N`. Under `HasTwoAdicFrobenius N F` it follows from
the existence of an *open* such `H` (`odd_index`), which holds as soon as each `T/2ᵏ` is a
finite discrete `G`-module (`exists_open_levelKernel`): take the intersection of the finitely
many open stabilisers.

* **`invModPw_step`** (averaging): an element invariant modulo `2ᵏ` is congruent modulo `2ᵏ` to an
  element invariant modulo `2ᵏ⁺¹`. Average over coset representatives of the odd-order quotient
  `N/(H ∩ N)` and multiply by an inverse of the index modulo `2ᵏ`.
* **`levelInv_lift_of_oddLevel`**: hence `(T/2ⁿ⁺¹)^N → (T/2ⁿ)^N` is surjective (no completeness
  needed).
* **`exists_invN_lift_of_oddLevels`**: if moreover `T` is `2`-adically Hausdorff and precomplete,
  every element invariant modulo `2ⁿ` is congruent modulo `2ⁿ` to an element of `T^N` (limit of
  the successive averaged lifts).
* **`invLift_of_oddLevels`**, **`invLift_of_hasTwoAdicFrobenius`**: the hypothesis `InvLift N red`
  of `badLevelH1Equiv`, for every level-`n` reduction `red`.
* **`badLevelH1Equiv_of_hasTwoAdicFrobenius`**: `badLevelH1Equiv` with `InvLift` discharged.

No `2`-torsion-freeness is needed for the lifting itself.
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicCohomology

section PwLemmas

variable {X : Type v} [AddCommGroup X]

theorem invLiftPw_mono {m k : ℕ} (h : m ≤ k) : pw X k ≤ pw X m := by
  rintro x ⟨y, rfl⟩
  refine ⟨2 ^ (k - m) • y, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

theorem invLiftPw_two_pow_mem (k : ℕ) (y : X) : 2 ^ k • y ∈ pw X k := ⟨y, rfl⟩

end PwLemmas

section Action

variable {G : Type u} [Group G] {T : Type v} [AddCommGroup T] [DistribMulAction G T]

theorem invLiftPw_smul_mem (g : G) {k : ℕ} {t : T} (ht : t ∈ pw T k) : g • t ∈ pw T k := by
  obtain ⟨y, rfl⟩ := ht
  exact ⟨g • y, smul_comm g (2 ^ k) y⟩

/-- `x` is `N`-invariant modulo `2ᵏ T`. -/
def InvModPw (N : Subgroup G) (k : ℕ) (x : T) : Prop :=
  ∀ g ∈ N, g • x - x ∈ pw T k

/-- **Averaging step.** If `H ∩ N` has odd index in `N` and `H` acts trivially modulo `2ᵏ⁺¹`,
an element `N`-invariant modulo `2ᵏ` is congruent modulo `2ᵏ` to one `N`-invariant modulo
`2ᵏ⁺¹`. -/
theorem invModPw_step {N H : Subgroup G} {k : ℕ} (hodd : Odd (H.subgroupOf N).index)
    (htriv : ∀ g ∈ H, ∀ t : T, g • t - t ∈ pw T (k + 1)) {y : T} (hy : InvModPw N k y) :
    ∃ y' : T, InvModPw N (k + 1) y' ∧ y' - y ∈ pw T k := by
  classical
  set H' := H.subgroupOf N with hH
  have hfi : H'.FiniteIndex := ⟨hodd.pos.ne'⟩
  have hfin : Finite (N ⧸ H') := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (N ⧸ H') := Fintype.ofFinite _
  let r : N ⧸ H' → T := fun c => ((c.out : N) : G) • y
  have hr' : ∀ (m : N) (c : N ⧸ H'), r (m • c) - (m : G) • r c ∈ pw T (k + 1) := by
    intro m c
    have hco : ((m • c).out : N) = m * c.out * ((m * c.out)⁻¹ * (m • c).out) := by group
    have hc' : ((m * c.out : N) : N ⧸ H') = m • c := by
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have hmem : (m * c.out)⁻¹ * (m • c).out ∈ H' := by
      rw [← QuotientGroup.eq, hc', QuotientGroup.out_eq']
    have h0 := htriv _ (Subgroup.mem_subgroupOf.mp hmem) y
    change (((m • c).out : N) : G) • y - (m : G) • (((c.out : N) : G) • y) ∈ pw T (k + 1)
    rw [hco, Subgroup.coe_mul, mul_smul, Subgroup.coe_mul, mul_smul, ← smul_sub, ← smul_sub]
    exact invLiftPw_smul_mem _ (invLiftPw_smul_mem _ h0)
  obtain ⟨S, hS⟩ : ∃ S : T, S = ∑ c, r c := ⟨_, rfl⟩
  have hSinv : InvModPw N (k + 1) S := by
    intro m hm
    have h1 : ∑ c, r ((⟨m, hm⟩ : N) • c) = ∑ c, r c :=
      Fintype.sum_equiv (MulAction.toPerm (⟨m, hm⟩ : N)) _ _ (fun _ => rfl)
    have h2 : m • S - S = ∑ c, (m • r c - r ((⟨m, hm⟩ : N) • c)) := by
      rw [Finset.sum_sub_distrib, h1, hS, Finset.smul_sum]
    rw [h2]
    refine (pw T (k + 1)).sum_mem fun c _ => ?_
    rw [← neg_sub]
    exact (pw T (k + 1)).neg_mem (hr' ⟨m, hm⟩ c)
  have hcard : (Finset.univ : Finset (N ⧸ H')).card = H'.index := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  have hSy : S - H'.index • y ∈ pw T k := by
    have e : S - H'.index • y = ∑ c, (r c - y) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, hS]
    rw [e]
    exact (pw T k).sum_mem fun c _ => hy _ (c.out).2
  have hcop : IsCoprime (H'.index : ℤ) ((2 : ℤ) ^ k) := by
    have h1 : Nat.Coprime H'.index (2 ^ k) :=
      Nat.Coprime.pow_right k (Nat.coprime_two_right.2 hodd)
    have h2 := Nat.isCoprime_iff_coprime.2 h1
    exact_mod_cast h2
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨a • S, ?_, ?_⟩
  · intro g hg
    rw [smul_comm g a S, ← smul_sub]
    exact (pw T (k + 1)).zsmul_mem (hSinv g hg) a
  · have e2 : ((2 : ℤ) ^ k) • y = 2 ^ k • y := by norm_cast
    have e1 : ((H'.index : ℤ)) • y = H'.index • y := natCast_zsmul _ _
    have e : y = a • (H'.index • y) + b • (2 ^ k • y) := by
      calc y = (a * H'.index + b * (2 : ℤ) ^ k) • y := by rw [hab, one_smul]
        _ = a • (H'.index • y) + b • (2 ^ k • y) := by
          rw [add_smul, mul_smul, mul_smul, e1, e2]
    have e3 : a • S - y = a • (S - H'.index • y) - b • (2 ^ k • y) := by
      conv_lhs => rw [e]
      rw [smul_sub]
      abel
    rw [e3]
    exact (pw T k).sub_mem ((pw T k).zsmul_mem hSy a)
      ((pw T k).zsmul_mem (invLiftPw_two_pow_mem k y) b)

/-- **Compatible-sequence argument.** Under the level hypothesis, if `T` is `2`-adically
Hausdorff and precomplete, an element `N`-invariant modulo `2ⁿ` is congruent modulo `2ⁿ` to an
element of `T^N`. -/
theorem exists_invN_lift_of_oddLevels {N : Subgroup G}
    (hlev : ∀ k : ℕ, ∃ H : Subgroup G, Odd (H.subgroupOf N).index ∧
      ∀ g ∈ H, ∀ t : T, g • t - t ∈ pw T k)
    (hhaus : ∀ t : T, (∀ k : ℕ, t ∈ pw T k) → t = 0)
    (hprec : ∀ s : ℕ → T, (∀ k : ℕ, s (k + 1) - s k ∈ pw T k) →
      ∃ L : T, ∀ k : ℕ, L - s k ∈ pw T k)
    {n : ℕ} {x : T} (hx : InvModPw N n x) : ∃ x' ∈ invN N T, x' - x ∈ pw T n := by
  have step : ∀ (k : ℕ) (y : T), InvModPw N k y →
      ∃ y' : T, InvModPw N (k + 1) y' ∧ y' - y ∈ pw T k := by
    intro k y hy
    obtain ⟨H, hH, htriv⟩ := hlev (k + 1)
    exact invModPw_step hH htriv hy
  choose φ hφ1 hφ2 using step
  let σ : (j : ℕ) → {y : T // InvModPw N (n + j) y} := fun j =>
    Nat.rec (motive := fun j => {y : T // InvModPw N (n + j) y}) ⟨x, hx⟩
      (fun j y => ⟨φ (n + j) y.1 y.2, hφ1 _ _ _⟩) j
  have hσ : ∀ j : ℕ, (σ (j + 1)).1 - (σ j).1 ∈ pw T (n + j) := fun j => hφ2 _ _ _
  have hσ0 : (σ 0).1 = x := rfl
  have hs : ∀ j : ℕ, (σ (j + 1)).1 - (σ j).1 ∈ pw T j :=
    fun j => invLiftPw_mono (Nat.le_add_left j n) (hσ j)
  obtain ⟨L, hL⟩ := hprec (fun j => (σ j).1) hs
  refine ⟨L, ?_, ?_⟩
  · intro g hg
    rw [← sub_eq_zero]
    apply hhaus
    intro j
    have e : g • L - L = (g • (L - (σ j).1) - (L - (σ j).1)) + (g • (σ j).1 - (σ j).1) := by
      rw [smul_sub]
      abel
    rw [e]
    refine (pw T j).add_mem ((pw T j).sub_mem (invLiftPw_smul_mem g (hL j)) (hL j)) ?_
    exact invLiftPw_mono (Nat.le_add_left j n) ((σ j).2 g hg)
  · have hdrift : ∀ j : ℕ, (σ j).1 - x ∈ pw T n := by
      intro j
      induction j with
      | zero =>
        rw [hσ0, sub_self]
        exact (pw T n).zero_mem
      | succ j ih =>
        have e : (σ (j + 1)).1 - x = ((σ (j + 1)).1 - (σ j).1) + ((σ j).1 - x) := by abel
        rw [e]
        exact (pw T n).add_mem (invLiftPw_mono (Nat.le_add_right n j) (hσ j)) ih
    have e : L - x = (L - (σ n).1) + ((σ n).1 - x) := by abel
    rw [e]
    exact (pw T n).add_mem (hL n) (hdrift n)

section Level

variable {N : Subgroup G} {Mn : Type w} [AddCommGroup Mn] [DistribMulAction G Mn]

theorem invModPw_of_red_mem_invN {n : ℕ} {red : T →+ Mn}
    (hr : IsLevelReduction (G := G) n red) {x : T} (hx : red x ∈ invN N Mn) :
    InvModPw N n x := by
  intro g hg
  obtain ⟨s, hs⟩ := (hr.ker _).mp
    (show red (g • x - x) = 0 by rw [map_sub, hr.equivariant, hx g hg, sub_self])
  exact ⟨s, hs⟩

theorem red_eq_of_sub_mem_pw {n : ℕ} {red : T →+ Mn}
    (hr : IsLevelReduction (G := G) n red) {a b : T} (h : a - b ∈ pw T n) : red a = red b := by
  obtain ⟨s, hs⟩ := h
  rw [← sub_eq_zero, ← map_sub, hr.ker]
  exact ⟨s, hs⟩

theorem red_mem_invN_of_invModPw {n : ℕ} {red : T →+ Mn}
    (hr : IsLevelReduction (G := G) n red) {x : T} (hx : InvModPw N n x) :
    red x ∈ invN N Mn := by
  intro g hg
  rw [← hr.equivariant]
  exact red_eq_of_sub_mem_pw hr (hx g hg)

/-- **Exactness of invariants at the finite levels.** For level reductions `red'` (level `n+1`)
and `red` (level `n`) and any `π` over `T`, `(Mₙ₊₁)^N → (Mₙ)^N` is surjective, given a subgroup
`H` acting trivially on `T/2ⁿ⁺¹` with `H ∩ N` of odd index in `N`. -/
theorem levelInv_lift_of_oddLevel {Mn' : Type w} [AddCommGroup Mn'] [DistribMulAction G Mn']
    {n : ℕ} {red' : T →+ Mn'} {red : T →+ Mn}
    (hr' : IsLevelReduction (G := G) (n + 1) red') (hr : IsLevelReduction (G := G) n red)
    {H : Subgroup G} (hodd : Odd (H.subgroupOf N).index)
    (htriv : ∀ g ∈ H, ∀ t : T, g • t - t ∈ pw T (n + 1))
    (π : Mn' →+ Mn) (hπr : ∀ t, π (red' t) = red t) {y : Mn} (hy : y ∈ invN N Mn) :
    ∃ z ∈ invN N Mn', π z = y := by
  obtain ⟨x, rfl⟩ := hr.surjective y
  obtain ⟨x', hx', hd⟩ := invModPw_step hodd htriv (invModPw_of_red_mem_invN hr hy)
  exact ⟨red' x', red_mem_invN_of_invModPw hr' hx', by rw [hπr]; exact red_eq_of_sub_mem_pw hr hd⟩

/-- **`InvLift` from the level hypothesis and `2`-adic completeness.** -/
theorem invLift_of_oddLevels
    (hlev : ∀ k : ℕ, ∃ H : Subgroup G, Odd (H.subgroupOf N).index ∧
      ∀ g ∈ H, ∀ t : T, g • t - t ∈ pw T k)
    (hhaus : ∀ t : T, (∀ k : ℕ, t ∈ pw T k) → t = 0)
    (hprec : ∀ s : ℕ → T, (∀ k : ℕ, s (k + 1) - s k ∈ pw T k) →
      ∃ L : T, ∀ k : ℕ, L - s k ∈ pw T k)
    {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red) : InvLift N red := by
  intro x hx
  obtain ⟨x', hx', hd⟩ :=
    exists_invN_lift_of_oddLevels hlev hhaus hprec (invModPw_of_red_mem_invN hr hx)
  exact ⟨x', hx', red_eq_of_sub_mem_pw hr hd⟩

end Level

section Topological

variable [TopologicalSpace G]

/-- Under `HasTwoAdicFrobenius`, open level kernels give the level hypothesis. -/
theorem oddLevels_of_hasTwoAdicFrobenius {N : Subgroup G} {F : G}
    (hq : HasTwoAdicFrobenius N F)
    (hopen : ∀ k : ℕ, ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∀ g ∈ U, ∀ t : T, g • t - t ∈ pw T k) :
    ∀ k : ℕ, ∃ H : Subgroup G, Odd (H.subgroupOf N).index ∧
      ∀ g ∈ H, ∀ t : T, g • t - t ∈ pw T k := fun k => by
  obtain ⟨U, hU, h⟩ := hopen k
  exact ⟨U, hq.odd_index U hU, h⟩

/-- A finite discrete level `T/2ᵏ` has an open kernel: the intersection of its finitely many
(open) stabilisers acts trivially on `T` modulo `2ᵏ`. -/
theorem exists_open_levelKernel {Mk : Type w} [AddCommGroup Mk] [DistribMulAction G Mk]
    [Finite Mk] {k : ℕ} {red : T →+ Mk} (hr : IsLevelReduction (G := G) k red)
    (hdisc : IsDiscreteAction G Mk) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g ∈ U, ∀ t : T, g • t - t ∈ pw T k := by
  refine ⟨⨅ m : Mk, MulAction.stabilizer G m, ?_, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun m => hdisc m
  · intro g hg t
    have hg' : g • red t = red t :=
      MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hg (red t))
    obtain ⟨s, hs⟩ := (hr.ker _).mp
      (show red (g • t - t) = 0 by rw [map_sub, hr.equivariant, hg', sub_self])
    exact ⟨s, hs⟩

/-- **`InvLift` at old bad places, from group theory alone.** Let `HasTwoAdicFrobenius N F`
hold, let `T` be `2`-adically Hausdorff and precomplete, and let `T/2ᵏ` be realised for every
`k` by a finite discrete `G`-module `M k` (a level-`k` reduction `red k`). Then every level-`n`
reduction `red : T → Mₙ` satisfies `InvLift N red`. -/
theorem invLift_of_hasTwoAdicFrobenius {N : Subgroup G} {F : G}
    (hq : HasTwoAdicFrobenius N F)
    (M : ℕ → Type w) [∀ k, AddCommGroup (M k)] [∀ k, DistribMulAction G (M k)]
    [∀ k, Finite (M k)] (redk : ∀ k : ℕ, T →+ M k)
    (hrk : ∀ k : ℕ, IsLevelReduction (G := G) k (redk k))
    (hdisck : ∀ k : ℕ, IsDiscreteAction G (M k))
    (hhaus : ∀ t : T, (∀ k : ℕ, t ∈ pw T k) → t = 0)
    (hprec : ∀ s : ℕ → T, (∀ k : ℕ, s (k + 1) - s k ∈ pw T k) →
      ∃ L : T, ∀ k : ℕ, L - s k ∈ pw T k)
    {Mn : Type w} [AddCommGroup Mn] [DistribMulAction G Mn]
    {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red) : InvLift N red :=
  invLift_of_oddLevels
    (oddLevels_of_hasTwoAdicFrobenius hq fun k => exists_open_levelKernel (hrk k) (hdisck k))
    hhaus hprec hr

/-- **B3 with `InvLift` discharged.** `H¹(G, Mₙ) ≃+ W ⧸ 2ⁿW`, with the invariant-lifting
hypothesis supplied by `invLift_of_hasTwoAdicFrobenius`. -/
def badLevelH1Equiv_of_hasTwoAdicFrobenius [IsTopologicalGroup G] {N : Subgroup G} {F : G}
    (hq : HasTwoAdicFrobenius N F)
    (M : ℕ → Type w) [∀ k, AddCommGroup (M k)] [∀ k, DistribMulAction G (M k)]
    [∀ k, Finite (M k)] (redk : ∀ k : ℕ, T →+ M k)
    (hrk : ∀ k : ℕ, IsLevelReduction (G := G) k (redk k))
    (hdisck : ∀ k : ℕ, IsDiscreteAction G (M k))
    (hhaus : ∀ t : T, (∀ k : ℕ, t ∈ pw T k) → t = 0)
    (hprec : ∀ s : ℕ → T, (∀ k : ℕ, s (k + 1) - s k ∈ pw T k) →
      ∃ L : T, ∀ k : ℕ, L - s k ∈ pw T k)
    (h2 : ∀ t : T, 2 • t = 0 → t = 0) (n : ℕ) :
    contH1 G (M n) ≃+ badCoker N F T ⧸ pw (badCoker N F T) n :=
  badLevelH1Equiv hq (hrk n) (hdisck n) h2
    (invLift_of_hasTwoAdicFrobenius hq M redk hrk hdisck hhaus hprec (hrk n))

end Topological

end Action

end ZInQ.Contrib.K16LocalCone
