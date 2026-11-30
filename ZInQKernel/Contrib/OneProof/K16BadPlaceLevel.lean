import ZInQKernel.Contrib.OneProof.K16BadPlaceH1Frob
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# K16 bad places, B3: the finite levels `H¹(I, T/2ⁿ)`

Let `T` be a `G`-module without `2`-torsion (for `T = T₂E` a free `ℤ₂`-module of rank `2`), and
let `Mₙ` be a level-`n` reduction of `T`: an equivariant surjection `red : T →+ Mₙ` whose kernel is
`2ⁿ T` (`IsLevelReduction`). Write `W = badCoker N F T = T^N ⧸ (F - 1) T^N` and
`2ⁿW = pw W n`.

**Exactness of the comparison.** `coker (F - 1 | A) ⊗ ℤ/2ⁿ` and `coker (F - 1 | A/2ⁿ)` agree
(right exactness; the `Tor` term of `A/2ⁿ` only enters `H⁰ = ker`). The only discrepancy is
`(T/2ⁿ)^N` versus `T^N/2ⁿ`; it vanishes under the explicit hypothesis `InvLift` (every
`N`-invariant of `Mₙ` lifts to an `N`-invariant of `T`), which holds when `N` acts on `T` through
a finite quotient of odd order (`invLift_of_oddFinite`, by averaging). For `T = T₂E` this
hypothesis is curve-specific input: it says that the image of `N` in `Aut(T)` is finite (a pro-odd
subgroup of `GL₂(ℤ₂)` injects into `GL₂(𝔽₂)`, but that argument is not formalised here).

* `pw X n`: the subgroup `2ⁿ X`.
* **`levelCokerEquiv`**: `W ⧸ 2ⁿW ≃+ badCoker N F Mₙ` (exact, every `n`), given `InvLift`.
* **`badLevelH1Equiv`**: `H¹(G, Mₙ) ≃+ W ⧸ 2ⁿW`, combining with `badH1Equiv`.
* Transitions: `pwTrans` (`W ⧸ 2ⁿ⁺¹W → W ⧸ 2ⁿW`), `levelCokerEquiv_trans` and
  `badLevelH1Equiv_trans` (compatibility with an equivariant `π : Mₙ₊₁ → Mₙ` over `T`).
* `invNSub`, `frobRangeSub`, `badCokerZ2Equiv : badCoker N F T ≃+ invNSub ⧸ frobRangeSub`: for a
  `ℤ₂`-linear action, `W` is a `ℤ₂`-module (finitely generated when `T` is), so that
  `K16BadPlaceStructure` applies to it.
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicCohomology

section PowSub

/-- The subgroup `2ⁿ X`. -/
def pw (X : Type v) [AddCommGroup X] (n : ℕ) : AddSubgroup X where
  carrier := {x | ∃ y : X, x = 2 ^ n • y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨y, rfl⟩ ⟨y', rfl⟩
    exact ⟨y + y', by rw [smul_add]⟩
  neg_mem' := by
    rintro a ⟨y, rfl⟩
    exact ⟨-y, by rw [smul_neg]⟩

theorem pw_succ_le (X : Type v) [AddCommGroup X] (n : ℕ) : pw X (n + 1) ≤ pw X n := by
  rintro x ⟨y, rfl⟩
  exact ⟨2 • y, by rw [pow_succ, mul_smul]⟩

/-- The transition `X ⧸ 2ⁿ⁺¹X → X ⧸ 2ⁿX`. -/
def pwTrans (X : Type v) [AddCommGroup X] (n : ℕ) : X ⧸ pw X (n + 1) →+ X ⧸ pw X n :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id X) (pw_succ_le X n)

theorem pwTrans_mk (X : Type v) [AddCommGroup X] (n : ℕ) (x : X) :
    pwTrans X n (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := rfl

theorem eq_zero_of_two_pow_nsmul {X : Type v} [AddCommGroup X]
    (h2 : ∀ x : X, 2 • x = 0 → x = 0) {j : ℕ} {x : X} (hx : 2 ^ j • x = 0) : x = 0 := by
  induction j generalizing x with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ, mul_smul] at hx
    exact h2 x (ih hx)

end PowSub

section Level

variable {G : Type u} [Group G] {N : Subgroup G} {F : G}
  {T : Type v} [AddCommGroup T] [DistribMulAction G T]
  {Mn : Type w} [AddCommGroup Mn] [DistribMulAction G Mn]

/-- `red : T → Mₙ` is a level-`n` reduction: equivariant, surjective, with kernel `2ⁿ T`. -/
structure IsLevelReduction (n : ℕ) (red : T →+ Mn) : Prop where
  equivariant : ∀ (g : G) (t : T), red (g • t) = g • red t
  surjective : Function.Surjective red
  ker : ∀ t : T, red t = 0 ↔ ∃ s : T, t = 2 ^ n • s

/-- **Explicit hypothesis**: `N`-invariants of `Mₙ` lift to `N`-invariants of `T`. -/
def InvLift (N : Subgroup G) (red : T →+ Mn) : Prop :=
  ∀ x : T, red x ∈ invN N Mn → ∃ x' ∈ invN N T, red x' = red x

theorem IsLevelReduction.two_pow_nsmul {n : ℕ} {red : T →+ Mn}
    (hr : IsLevelReduction (G := G) n red) (y : Mn) : 2 ^ n • y = 0 := by
  obtain ⟨t, rfl⟩ := hr.surjective y
  rw [← map_nsmul, hr.ker]
  exact ⟨t, rfl⟩

theorem IsLevelReduction.twoPrimary {n : ℕ} {red : T →+ Mn}
    (hr : IsLevelReduction (G := G) n red) : IsTwoPrimary Mn :=
  fun y => ⟨n, hr.two_pow_nsmul y⟩

/-- Saturation: `2ʲ s ∈ T^N` forces `s ∈ T^N` when `T` has no `2`-torsion. -/
theorem mem_invN_of_two_pow (h2 : ∀ t : T, 2 • t = 0 → t = 0) {j : ℕ} {s : T}
    (hs : 2 ^ j • s ∈ invN N T) : s ∈ invN N T := by
  intro g hg
  have h := hs g hg
  rw [smul_comm] at h
  rw [← sub_eq_zero]
  apply eq_zero_of_two_pow_nsmul h2 (j := j)
  rw [smul_sub, h, sub_self]

/-- **Averaging lifts invariants**: if a subgroup `N₀` with `N₀ ∩ N` of finite
odd index in `N` acts trivially on `T`, then `InvLift` holds for every level-`n` reduction. -/
theorem invLift_of_oddFinite {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red)
    (N₀ : Subgroup G) (hodd : Odd (N₀.subgroupOf N).index)
    (htriv : ∀ g ∈ N₀, ∀ t : T, g • t = t) : InvLift N red := by
  classical
  intro x hx
  set H := N₀.subgroupOf N with hH
  have hfi : H.FiniteIndex := ⟨hodd.pos.ne'⟩
  have hfin : Finite (N ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (N ⧸ H) := Fintype.ofFinite _
  let r : N ⧸ H → T := fun c => ((c.out : N) : G) • x
  have hr' : ∀ (m : N) (c : N ⧸ H), r (m • c) = (m : G) • r c := by
    intro m c
    have hco : ((m • c).out : N) = m * c.out * ((m * c.out)⁻¹ * (m • c).out) := by group
    have hc' : ((m * c.out : N) : N ⧸ H) = m • c := by
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have hmem : (m * c.out)⁻¹ * (m • c).out ∈ H := by
      rw [← QuotientGroup.eq, hc', QuotientGroup.out_eq']
    have h0 : ∀ t : T, (((m * c.out)⁻¹ * (m • c).out : N) : G) • t = t :=
      htriv _ (Subgroup.mem_subgroupOf.mp hmem)
    change (((m • c).out : N) : G) • x = (m : G) • (((c.out : N) : G) • x)
    rw [hco, Subgroup.coe_mul, mul_smul, h0, Subgroup.coe_mul, mul_smul]
  set S := ∑ c, r c with hS
  have hSinv : S ∈ invN N T := by
    intro m hm
    have h1 : ∑ c, r ((⟨m, hm⟩ : N) • c) = S :=
      Fintype.sum_equiv (MulAction.toPerm (⟨m, hm⟩ : N)) _ _ (fun _ => rfl)
    have h2 : m • S = ∑ c, r ((⟨m, hm⟩ : N) • c) := by
      rw [hS, Finset.smul_sum]
      exact Finset.sum_congr rfl fun c _ => (hr' ⟨m, hm⟩ c).symm
    exact h2.trans h1
  have hcard : (Finset.univ : Finset (N ⧸ H)).card = H.index := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  have hredS : red S = H.index • red x := by
    rw [hS, map_sum]
    have : ∀ c : N ⧸ H, red (r c) = red x := by
      intro c
      change red ((((c.out : N) : G)) • x) = red x
      rw [hr.equivariant, hx _ (c.out).2]
    rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_const, hcard]
  obtain ⟨a, ha⟩ := odd_smul_inv hodd (hr.two_pow_nsmul (red x))
  refine ⟨a • S, AddSubgroup.zsmul_mem _ hSinv a, ?_⟩
  rw [map_zsmul, hredS, ← natCast_zsmul, smul_smul, ha]

/-- The map `W ⧸ 2ⁿW → badCoker N F Mₙ` induced by `red`. -/
def levelCokerMap (N : Subgroup G) (F : G) {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red) :
    badCoker N F T ⧸ pw (badCoker N F T) n →+ badCoker N F Mn :=
  QuotientAddGroup.lift _ (badCokerMap red hr.equivariant) (by
    rintro z ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [AddMonoidHom.mem_ker, map_nsmul]
    change 2 ^ n • (QuotientAddGroup.mk (invNMap (N := N) red hr.equivariant x) :
      badCoker N F Mn) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨0, ?_⟩
    change (2 ^ n • red (x : T)) = F • (0 : Mn) - 0
    rw [hr.two_pow_nsmul, smul_zero, sub_zero])

theorem levelCokerMap_mk {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red)
    (x : invN N T) :
    levelCokerMap N F hr (QuotientAddGroup.mk (QuotientAddGroup.mk x)) =
      QuotientAddGroup.mk (invNMap (N := N) red hr.equivariant x) := rfl

theorem levelCokerMap_surjective {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red)
    (hlift : InvLift N red) : Function.Surjective (levelCokerMap N F hr) := by
  intro z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x, hx⟩ := hr.surjective (y : Mn)
  obtain ⟨x', hx', hred⟩ := hlift x (by rw [hx]; exact y.2)
  refine ⟨QuotientAddGroup.mk (QuotientAddGroup.mk ⟨x', hx'⟩), ?_⟩
  rw [levelCokerMap_mk]
  congr 1
  apply Subtype.ext
  change red x' = y
  rw [hred, hx]

theorem levelCokerMap_injective {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red)
    (hN : N.Normal) (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift : InvLift N red) :
    Function.Injective (levelCokerMap N F hr) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
  rw [levelCokerMap_mk, QuotientAddGroup.eq_zero_iff] at hz
  obtain ⟨y, hy⟩ := hz
  change red (x : T) = F • (y : Mn) - y at hy
  obtain ⟨b₀, hb₀⟩ := hr.surjective (y : Mn)
  obtain ⟨b, hb, hbred⟩ := hlift b₀ (by rw [hb₀]; exact y.2)
  have hk : red ((x : T) - (F • b - b)) = 0 := by
    rw [map_sub, map_sub, hr.equivariant, hbred, hb₀, hy, sub_self]
  obtain ⟨s, hs⟩ := (hr.ker _).mp hk
  have hFb : F • b - b ∈ invN N T := AddSubgroup.sub_mem _ (smul_mem_invN hN F hb) hb
  have hsN : s ∈ invN N T := by
    apply mem_invN_of_two_pow h2 (j := n)
    rw [← hs]
    exact AddSubgroup.sub_mem _ x.2 hFb
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨QuotientAddGroup.mk ⟨s, hsN⟩, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
  refine ⟨⟨-b, AddSubgroup.neg_mem _ hb⟩, ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul, smul_neg]
  rw [← hs]
  abel

/-- **B3, cokernel form.** `W ⧸ 2ⁿW ≃+ coker (F - 1 | Mₙ^N)`. -/
def levelCokerEquiv {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red)
    (hN : N.Normal) (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift : InvLift N red) :
    badCoker N F T ⧸ pw (badCoker N F T) n ≃+ badCoker N F Mn :=
  AddEquiv.ofBijective (levelCokerMap N F hr)
    ⟨levelCokerMap_injective hr hN h2 hlift, levelCokerMap_surjective hr hlift⟩

theorem levelCokerEquiv_mk {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red)
    (hN : N.Normal) (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift : InvLift N red) (x : invN N T) :
    levelCokerEquiv (F := F) hr hN h2 hlift (QuotientAddGroup.mk (QuotientAddGroup.mk x)) =
      QuotientAddGroup.mk (invNMap (N := N) red hr.equivariant x) := rfl

/-- **B3.** `H¹(G, Mₙ) ≃+ W ⧸ 2ⁿW` for every `n`. -/
def badLevelH1Equiv [TopologicalSpace G] [IsTopologicalGroup G] (hq : HasTwoAdicFrobenius N F) {n : ℕ} {red : T →+ Mn}
    (hr : IsLevelReduction (G := G) n red) (hdisc : IsDiscreteAction G Mn)
    (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift : InvLift N red) :
    contH1 G Mn ≃+ badCoker N F T ⧸ pw (badCoker N F T) n :=
  (badH1Equiv hq hdisc hr.twoPrimary).trans (levelCokerEquiv hr hq.normal h2 hlift).symm

section Trans

variable {Mn' : Type w} [AddCommGroup Mn'] [DistribMulAction G Mn']

/-- **Transitions, cokernel form.** For `π : Mₙ₊₁ → Mₙ` equivariant with `π ∘ red' = red`. -/
theorem levelCokerEquiv_trans {n : ℕ} {red' : T →+ Mn'} {red : T →+ Mn}
    (hr' : IsLevelReduction (G := G) (n + 1) red') (hr : IsLevelReduction (G := G) n red)
    (hN : N.Normal) (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift' : InvLift N red')
    (hlift : InvLift N red) (π : Mn' →+ Mn) (hπ : ∀ (g : G) (m : Mn'), π (g • m) = g • π m)
    (hπr : ∀ t, π (red' t) = red t) (z : badCoker N F T ⧸ pw (badCoker N F T) (n + 1)) :
    badCokerMap π hπ (levelCokerEquiv hr' hN h2 hlift' z) =
      levelCokerEquiv hr hN h2 hlift (pwTrans _ n z) := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
  rw [levelCokerEquiv_mk, pwTrans_mk, levelCokerEquiv_mk]
  change QuotientAddGroup.mk (invNMap (N := N) π hπ _) = _
  congr 1
  apply Subtype.ext
  exact hπr x

/-- **Transitions, `H¹` form.** -/
theorem badLevelH1Equiv_trans [TopologicalSpace G] [IsTopologicalGroup G] (hq : HasTwoAdicFrobenius N F) {n : ℕ}
    {red' : T →+ Mn'} {red : T →+ Mn}
    (hr' : IsLevelReduction (G := G) (n + 1) red') (hr : IsLevelReduction (G := G) n red)
    (hdisc' : IsDiscreteAction G Mn') (hdisc : IsDiscreteAction G Mn)
    (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift' : InvLift N red') (hlift : InvLift N red)
    (π : Mn' →+ Mn) (hπ : ∀ (g : G) (m : Mn'), π (g • m) = g • π m)
    (hπr : ∀ t, π (red' t) = red t) (x : contH1 G Mn') :
    badLevelH1Equiv hq hr hdisc h2 hlift (contH1MapAdd π hπ x) =
      pwTrans _ n (badLevelH1Equiv hq hr' hdisc' h2 hlift' x) := by
  apply (levelCokerEquiv hr hq.normal h2 hlift).injective
  rw [badLevelH1Equiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    ← levelCokerEquiv_trans hr' hr hq.normal h2 hlift' hlift π hπ hπr, badLevelH1Equiv,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    badH1Equiv_natural hq hdisc' hr'.twoPrimary hdisc hr.twoPrimary]

end Trans

end Level

section Z2

variable {G : Type u} [Group G] (N : Subgroup G) (F : G)
  (T : Type v) [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T]
  [SMulCommClass G ℤ_[2] T]

/-- `T^N` as a `ℤ₂`-submodule (for a `ℤ₂`-linear action). -/
def invNSub : Submodule ℤ_[2] T where
  carrier := (invN N T : Set T)
  zero_mem' := (invN N T).zero_mem
  add_mem' := (invN N T).add_mem
  smul_mem' a x hx n hn := by
    change n • (a • x) = a • x
    rw [smul_comm, hx n hn]

/-- `(F - 1) T^N` as a `ℤ₂`-submodule of `T^N`. -/
def frobRangeSub : Submodule ℤ_[2] (invNSub N T) where
  carrier := {x | ∃ y : invNSub N T, (x : T) = F • (y : T) - y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨y, hy⟩ ⟨y', hy'⟩
    refine ⟨y + y', ?_⟩
    simp only [Submodule.coe_add, hy, hy', smul_add]
    abel
  smul_mem' := by
    rintro c a ⟨y, hy⟩
    refine ⟨c • y, ?_⟩
    simp only [Submodule.coe_smul, hy, smul_sub, smul_comm F c]

/-- **`W` is a `ℤ₂`-module**: `badCoker N F T ≃+ invNSub ⧸ frobRangeSub`. -/
def badCokerZ2Equiv : badCoker N F T ≃+ (invNSub N T ⧸ frobRangeSub N F T) :=
  QuotientAddGroup.congr (frobRange N F T) (frobRangeSub N F T).toAddSubgroup
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
    (by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨y', hy'⟩ := hy
        exact ⟨⟨y'.1, y'.2⟩, hy'⟩
      · intro hx
        obtain ⟨y', hy'⟩ := hx
        exact ⟨⟨x.1, x.2⟩, ⟨⟨y'.1, y'.2⟩, hy'⟩, rfl⟩)

theorem badCokerZ2Equiv_mk (x : invN N T) :
    badCokerZ2Equiv N F T (QuotientAddGroup.mk x) =
      Submodule.Quotient.mk (p := frobRangeSub N F T) ⟨x.1, x.2⟩ := rfl

/-- `W` is finitely generated over `ℤ₂` when `T` is. -/
theorem badCokerZ2_finite [Module.Finite ℤ_[2] T] :
    Module.Finite ℤ_[2] (invNSub N T ⧸ frobRangeSub N F T) := inferInstance

end Z2

end ZInQ.Contrib.K16LocalCone
