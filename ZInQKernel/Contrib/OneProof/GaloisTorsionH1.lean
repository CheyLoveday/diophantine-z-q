import ZInQKernel.Contrib.OneProof.GaloisSelmerLevels

/-! # The torsion of `M = lim_n H¹(G, A_n)` and the length `g`

Let `T` be a tower `u n : A (n+1) ⟶ A n` of finite discrete `G`-modules of `2`-power order
(in the application `A n = E[2ⁿ]`, `u n` multiplication by `2`), together with inclusions
`i n : A n ⟶ A (n+1)` (`TowerIncl`). Write `ι n k : A n ⟶ A (k+n)` for the composite of the `i`'s
and `π n k : A (k+n) ⟶ A k` for the composite of the `u`'s. We assume
* `0 → A n →ι A (k+n) →π A k → 0` is short exact for all `n, k`;
* `i (n+1) ≫ u (n+1) = u n ≫ i n` (inclusions commute with the transitions);
* `u n ≫ i n = 2 • 𝟙` on `A (n+1)`; hence the composite `A m → A n → A m` of the `u`'s and the
  `i`'s is multiplication by `2^(m-n)` (`down_upOf`).

For fixed `k`, the short exact sequences above form an inverse system in `n` (transition maps
`u n`, `u (k+n)`, `𝟙`), and their connecting maps `δ_n : H⁰(G, A k) → H¹(G, A n)` are compatible
(`δ_natural`, from the naturality of the extension class). Passing to the limit:

1. **Bockstein** (`bockEquiv`): if `lim_n H⁰(G, A n) = 0`, then
   `H⁰(G, A k) ≃ M[2^k] = {x ∈ M | 2^k x = 0}`, `x ↦ (δ_n x)_n`. Indeed `ι_*` on the limit is
   multiplication by `2^k` (`extMap_ι`), the long exact sequences give exactness levelwise, and
   compatible lifts exist by König's lemma (the groups are finite).
   The vanishing `lim_n H⁰(G, A n) = 0` holds as soon as `|H⁰(G, A n)| ≤ B` for all `n`
   (`H0_vanish_of_bound`): `2^B` kills every `H⁰(G, A m)`, and `ι_* x_n = 2^B x_{B+n} = 0` with
   `ι_*` injective on `H⁰`.
2. **Torsion** (`torsion_finite_card`): under such a bound the sizes `|M[2^k]| = |H⁰(G, A k)|`
   are bounded and increasing, hence eventually constant, so `M_tors = M[2^N]` is finite of order
   `|H⁰(G, A n)|` for all large `n`.
3. **`X₅`** (`X5_card`): with Weil pairings `A n ≃ Hom(A n, μ)`, `Hom_G(A n, μ) ≃ (A n)^G`, so
   `|Hom_G(A n, μ)^∨| = |H⁰(G, A n)|`; the system `X₅ = lim_n Hom_G(A n, μ)^∨` has surjective
   transitions (`u n` is an epimorphism), hence `X₅ ≃ Hom_G(A N, μ)^∨` for large `N`, and
   `|X₅| = |M_tors|`, `flen X₅ = flen M_tors`.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-- In a `ℤ_[2]`-module, `2^m` acts as the natural number `2^m`. -/
lemma two_pow_smul_eq_nsmul {M : Type} [AddCommGroup M] [Module ℤ_[2] M] (x : M) (m : ℕ) :
    ((2 : ℤ_[2]) ^ m) • x = (2 ^ m : ℕ) • x := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat]

/-- `M[2^m] ⊆ M[2^n]` for `m ≤ n`. -/
lemma torsionBy_two_pow_mono {M : Type} [AddCommGroup M] [Module ℤ_[2] M] {m n : ℕ}
    (h : m ≤ n) :
    Submodule.torsionBy ℤ_[2] M (2 ^ m) ≤ Submodule.torsionBy ℤ_[2] M (2 ^ n) := by
  intro x hx
  rw [Submodule.mem_torsionBy_iff] at hx ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul, hx, smul_zero]

/-- A finite group killed by a power of `2`, of order at most `B`, is killed by `2^B`. -/
lemma nsmul_two_pow_eq_zero_of_card_le {E : Type} [AddCommGroup E] [Finite E] {m B : ℕ}
    (hm : ∀ x : E, (2 ^ m : ℕ) • x = 0) (hB : Nat.card E ≤ B) (x : E) : (2 ^ B : ℕ) • x = 0 := by
  obtain ⟨j, hj⟩ := exists_natCard_eq_two_pow m hm
  have hjB : j ≤ B := by
    rw [hj] at hB
    exact (Nat.lt_two_pow_self.trans_le hB).le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjB
  rw [pow_add, mul_comm, mul_nsmul, ← hj, card_nsmul_eq_zero']

/-- The length of a finite `ℤ_[2]`-module is `log₂` of its order. -/
lemma flen_eq_log (M : Type) [AddCommGroup M] [Module ℤ_[2] M] [Finite M] :
    flen M = Nat.log 2 (Nat.card M) := by
  have h := (flen_spec M).symm.trans (length_eq_log_card (B := M))
  exact_mod_cast h

/-- `Ext^q(X, −)` applied to `c • 𝟙` is multiplication by `c`. -/
lemma extMap_nsmul_id {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C] (X : C) (q : ℕ)
    (A : C) (c : ℕ) (x : Ext.{0} X A q) : extMap X q (c • 𝟙 A) x = c • x := by
  induction c with
  | zero => rw [zero_smul, zero_smul, extMap_zero]
  | succ c ih => rw [succ_nsmul, succ_nsmul, extMap_add, ih, extMap_id]

namespace GSTower

variable {D : GSData} (T : GSTower D)

/-- The composite of the transitions `A m ⟶ A n`, for `n ≤ m`. -/
def down (n : ℕ) {m : ℕ} (h : n ≤ m) : T.A m ⟶ T.A n :=
  Nat.leRec (motive := fun m _ => T.A m ⟶ T.A n) (𝟙 _) (fun k _ f => T.u k ≫ f) h

lemma down_self (n : ℕ) (h : n ≤ n) : T.down n h = 𝟙 _ :=
  Nat.leRec_self _ _

lemma down_succ {n m : ℕ} (h : n ≤ m) (h' : n ≤ m + 1) :
    T.down n h' = T.u m ≫ T.down n h :=
  Nat.leRec_succ _ _ h

/-- The composite `A n ⟶ A m` of a family of maps `i k : A k ⟶ A (k+1)`, for `n ≤ m`. -/
def upOf (i : ∀ n, T.A n ⟶ T.A (n + 1)) (n : ℕ) {m : ℕ} (h : n ≤ m) : T.A n ⟶ T.A m :=
  Nat.leRec (motive := fun m _ => T.A n ⟶ T.A m) (𝟙 _) (fun k _ f => f ≫ i k) h

lemma upOf_self (i : ∀ n, T.A n ⟶ T.A (n + 1)) (n : ℕ) (h : n ≤ n) : T.upOf i n h = 𝟙 _ :=
  Nat.leRec_self _ _

lemma upOf_succ (i : ∀ n, T.A n ⟶ T.A (n + 1)) {n m : ℕ} (h : n ≤ m) (h' : n ≤ m + 1) :
    T.upOf i n h' = T.upOf i n h ≫ i m :=
  Nat.leRec_succ _ _ h

/-- The `n`-th component of an element of `lim_n H^q(G, A n)`. -/
def ev (h1 : D.FiniteCohGS) (q : ℕ) (x : (T.sysH q h1).L) (n : ℕ) : D.H q (T.A n) :=
  (x : ∀ n, (T.sysH q h1).X n) n

lemma ev_compat (h1 : D.FiniteCohGS) (q : ℕ) (x : (T.sysH q h1).L) (m : ℕ) :
    extMap (trivialZDisc D.G) q (T.u m) (T.ev h1 q x (m + 1)) = T.ev h1 q x m :=
  invLim_compat x m

lemma ev_zero (h1 : D.FiniteCohGS) (q : ℕ) (n : ℕ) : T.ev h1 q 0 n = 0 := rfl

lemma ev_nsmul (h1 : D.FiniteCohGS) (q : ℕ) (c : ℕ) (x : (T.sysH q h1).L) (n : ℕ) :
    T.ev h1 q (c • x) n = c • T.ev h1 q x n := rfl

/-- A compatible family of elements of `n ↦ H^q(G, A n)` is recovered from its higher
components by the composite transitions. -/
lemma extMap_down (h1 : D.FiniteCohGS) (q : ℕ) (x : (T.sysH q h1).L) (n : ℕ) :
    ∀ m (h : n ≤ m), extMap (trivialZDisc D.G) q (T.down n h) (T.ev h1 q x m) =
      T.ev h1 q x n := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => rw [T.down_self, extMap_id]
  | succ m hm ih => rw [T.down_succ hm, extMap_comp, T.ev_compat, ih]

/-- `π n k : A (k+n) ⟶ A k` (written `pr`), the composite of `n` transitions. -/
abbrev pr (n k : ℕ) : T.A (k + n) ⟶ T.A k := T.down k (Nat.le_add_right k n)

/-- **Inclusion data for a tower** (see the module docstring): inclusions `i n : A n ⟶ A (n+1)`
commuting with the transitions, with `u n ≫ i n = 2 • 𝟙`, such that
`0 → A n →ι A (k+n) →π A k → 0` is short exact for all `n, k`, where `ι` is the composite of the
`i`'s and `π` the composite of the `u`'s. -/
structure TowerIncl where
  i : ∀ n, T.A n ⟶ T.A (n + 1)
  comm : ∀ n, i (n + 1) ≫ T.u (n + 1) = T.u n ≫ i n
  mul_two : ∀ n, T.u n ≫ i n = (2 : ℕ) • 𝟙 (T.A (n + 1))
  zero : ∀ n k, T.upOf i n (Nat.le_add_left n k) ≫ T.pr n k = 0
  shortExact : ∀ n k, (ShortComplex.mk _ _ (zero n k)).ShortExact

namespace TowerIncl

variable {T} (I : T.TowerIncl)

/-- `ι n k : A n ⟶ A (k+n)`. -/
abbrev ι (n k : ℕ) : T.A n ⟶ T.A (k + n) := T.upOf I.i n (Nat.le_add_left n k)


/-- The short exact sequence `0 → A n → A (k+n) → A k → 0`. -/
abbrev ses (n k : ℕ) : ShortComplex (DiscMod D.G) := ShortComplex.mk (I.ι n k) (T.pr n k) (I.zero n k)

/-- The inclusions commute with the transitions. -/
lemma upOf_comm (n : ℕ) : ∀ m (h : n ≤ m),
    T.upOf I.i (n + 1) (Nat.succ_le_succ h) ≫ T.u m = T.u n ≫ T.upOf I.i n h := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => rw [T.upOf_self, T.upOf_self, Category.id_comp, Category.comp_id]
  | succ m hm ih =>
    rw [T.upOf_succ I.i (n := n + 1) (m := m + 1) (Nat.succ_le_succ hm),
      T.upOf_succ I.i (n := n) (m := m) hm, Category.assoc, I.comm, ← Category.assoc, ih,
      Category.assoc]

/-- The composite `A m → A n → A m` is multiplication by `2^(m-n)`. -/
lemma down_upOf (n : ℕ) : ∀ m (h : n ≤ m),
    T.down n h ≫ T.upOf I.i n h = (2 ^ (m - n) : ℕ) • 𝟙 (T.A m) := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => rw [T.down_self, T.upOf_self, Category.comp_id, Nat.sub_self, pow_zero, one_smul]
  | succ m hm ih =>
    rw [T.down_succ hm, T.upOf_succ I.i hm, Category.assoc, ← Category.assoc (T.down n hm), ih,
      Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, I.mul_two, smul_smul,
      show m + 1 - n = (m - n) + 1 by omega, pow_succ]

/-- On the limit, `ι_*` is multiplication by `2^k`: `ι_* x_n = 2^k x_{k+n}`. -/
lemma extMap_ι (h1 : D.FiniteCohGS) (q : ℕ) (x : (T.sysH q h1).L) (n k : ℕ) :
    extMap (trivialZDisc D.G) q (I.ι n k) (T.ev h1 q x n) =
      (2 ^ k : ℕ) • T.ev h1 q x (k + n) := by
  rw [← T.extMap_down h1 q x n (k + n) (Nat.le_add_left n k), ← extMap_comp, I.down_upOf,
    extMap_nsmul_id, Nat.add_sub_cancel]

omit I in
lemma extMap_pr_succ (q n k : ℕ) (w : D.H q (T.A (k + (n + 1)))) :
    extMap (trivialZDisc D.G) q (T.pr (n + 1) k) w =
      extMap (trivialZDisc D.G) q (T.pr n k) (extMap (trivialZDisc D.G) q (T.u (k + n)) w) := by
  rw [← extMap_comp, ← T.down_succ]

/-- The connecting map `δ_n : H⁰(G, A k) → H¹(G, A n)` of `0 → A n → A (k+n) → A k → 0`. -/
def δ (n k : ℕ) : D.H 0 (T.A k) →+ D.H 1 (T.A n) :=
  (I.shortExact n k).extClass.postcomp (trivialZDisc D.G) (zero_add 1)

lemma δ_apply (n k : ℕ) (x : D.H 0 (T.A k)) :
    I.δ n k x = x.comp (I.shortExact n k).extClass (zero_add 1) := rfl

/-- The transition morphism of short exact sequences `(u n, u (k+n), 𝟙)`. -/
def sesMap (n k : ℕ) : I.ses (n + 1) k ⟶ I.ses n k where
  τ₁ := T.u n
  τ₂ := T.u (k + n)
  τ₃ := 𝟙 _
  comm₁₂ := (I.upOf_comm n (k + n) (Nat.le_add_left n k)).symm
  comm₂₃ := by
    rw [Category.comp_id]
    exact (T.down_succ _ _).symm

/-- **Naturality of the connecting maps**: `u_* ∘ δ_{n+1} = δ_n`. -/
lemma δ_natural (n k : ℕ) (x : D.H 0 (T.A k)) :
    extMap (trivialZDisc D.G) 1 (T.u n) (I.δ (n + 1) k x) = I.δ n k x := by
  rw [δ_apply, δ_apply, extMap_apply, Ext.comp_assoc_of_third_deg_zero]
  have h := (I.shortExact (n + 1) k).extClass_naturality (I.shortExact n k) (I.sesMap n k)
  change x.comp ((I.shortExact (n + 1) k).extClass.comp (Ext.mk₀ (I.sesMap n k).τ₁)
    (add_zero 1)) _ = _
  rw [h]
  change x.comp ((Ext.mk₀ (𝟙 (T.A k))).comp _ _) _ = _
  rw [Ext.mk₀_id_comp]

variable (h1 : D.FiniteCohGS)

/-- The limit of the connecting maps, `H⁰(G, A k) → M = lim_n H¹(G, A n)`. -/
def bock (k : ℕ) : D.H 0 (T.A k) →+ (T.sysH 1 h1).L where
  toFun x := ⟨fun n => I.δ n k x, fun n => I.δ_natural n k x⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero _
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add _ x y

/-- `x ∈ M[2^k]` iff `ι_* x_n = 0` for all `n`. -/
lemma mem_torsionBy_iff (y : (T.sysH 1 h1).L) (k : ℕ) :
    y ∈ Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ k) ↔
      ∀ n, extMap (trivialZDisc D.G) 1 (I.ι n k) (T.ev h1 1 y n) = 0 := by
  rw [Submodule.mem_torsionBy_iff, two_pow_smul_eq_nsmul]
  constructor
  · intro h n
    rw [I.extMap_ι h1 1 y n k, ← T.ev_nsmul, h, T.ev_zero]
  · intro h
    apply Subtype.ext
    funext m
    have e1 := (I.extMap_ι h1 1 y m k).symm.trans (h m)
    have e2 := T.extMap_down h1 1 y m (k + m) (Nat.le_add_left m k)
    show T.ev h1 1 ((2 ^ k : ℕ) • y) m = T.ev h1 1 0 m
    rw [T.ev_nsmul, T.ev_zero, ← e2, ← map_nsmul, e1, map_zero]

lemma bock_mem (k : ℕ) (x : D.H 0 (T.A k)) :
    I.bock h1 k x ∈ Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ k) := by
  rw [I.mem_torsionBy_iff]
  intro n
  change extMap _ 1 (I.ι n k) (I.δ n k x) = 0
  rw [δ_apply, extMap_apply, Ext.comp_assoc_of_third_deg_zero]
  change x.comp ((I.shortExact n k).extClass.comp (Ext.mk₀ (I.ses n k).f) (add_zero 1)) _ = 0
  rw [ShortComplex.ShortExact.extClass_comp, Ext.comp_zero]

/-- Injectivity of the limit Bockstein, given `lim_n H⁰(G, A n) = 0`. -/
lemma bock_injective (hv : ∀ x : (T.sysH 0 h1).L, x = 0) (k : ℕ) :
    Function.Injective (I.bock h1 k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hn : ∀ n, I.δ n k x = 0 := fun n =>
    (congrArg (fun z => T.ev h1 1 z n) hx).trans (T.ev_zero h1 1 n)
  let tY := shiftTrans (T.sysH 0 h1).t k
  let f : ∀ n, shiftSys (T.sysH 0 h1).X k n →+ D.H 0 (T.A k) := fun n =>
    extMap (trivialZDisc D.G) 0 (T.pr n k)
  have hf : ∀ n w, (fun _ => AddMonoidHom.id (D.H 0 (T.A k))) n (f (n + 1) w) =
      f n (tY n w) := by
    intro n w
    exact extMap_pr_succ (T := T) 0 n k w
  have hker : ∀ n, Finite (f n).ker := fun n => by
    have : Finite (shiftSys (T.sysH 0 h1).X k n) := (T.sysH 0 h1).fin (k + n)
    exact Subtype.finite
  let c : invLim (fun _ : ℕ => D.H 0 (T.A k)) (fun _ => AddMonoidHom.id _) :=
    ⟨fun _ => x, fun _ => rfl⟩
  obtain ⟨w, hw⟩ := invLim_exists_preimage (t := tY)
    (u := fun _ => AddMonoidHom.id (D.H 0 (T.A k))) f hf hker c (fun n => by
      obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (hS := I.shortExact n k) (x₃ := x)
        (hn₁ := zero_add 1) (hx₃ := hn n)
      exact ⟨x₂, by
        change extMap _ 0 (T.pr n k) x₂ = x
        exact hx₂⟩)
  have hw0 : w = 0 := by
    apply (invLimShiftEquiv (X := (T.sysH 0 h1).X) (t := (T.sysH 0 h1).t) k).injective
    rw [map_zero]
    exact hv _
  rw [hw0, map_zero] at hw
  have := congrArg (fun z : invLim (fun _ : ℕ => D.H 0 (T.A k)) (fun _ => AddMonoidHom.id _) =>
    (z : ∀ _ : ℕ, D.H 0 (T.A k)) 0) hw
  exact this.symm

/-- Every element of `M[2^k]` comes from `H⁰(G, A k)`. -/
lemma bock_surj (k : ℕ) (y : (T.sysH 1 h1).L)
    (hy : y ∈ Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ k)) :
    ∃ x, I.bock h1 k x = y := by
  rw [I.mem_torsionBy_iff] at hy
  let δs : ∀ n, D.H 0 (T.A k) →+ (T.sysH 1 h1).X n := fun n => I.δ n k
  have hf : ∀ n x, (T.sysH 1 h1).t n (δs (n + 1) x) =
      δs n ((fun _ => AddMonoidHom.id (D.H 0 (T.A k))) n x) := fun n x => I.δ_natural n k x
  have hker : ∀ n, Finite (δs n).ker := fun n => by
    have := h1 _ (T.hA k) 0
    exact Subtype.finite
  have hy' : ∀ n, (y : ∀ n, (T.sysH 1 h1).X n) n ∈ (δs n).range := fun n => by
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (hS := I.shortExact n k)
      (x₁ := T.ev h1 1 y n) (hx₁ := hy n) (hn₀ := zero_add 1)
    refine AddMonoidHom.mem_range.mpr ⟨x₃, ?_⟩
    change I.δ n k x₃ = T.ev h1 1 y n
    rw [δ_apply]
    exact hx₃
  obtain ⟨c, hc⟩ := invLim_exists_preimage (X := fun _ => D.H 0 (T.A k))
    (t := fun _ => AddMonoidHom.id (D.H 0 (T.A k))) (Y := (T.sysH 1 h1).X)
    (u := (T.sysH 1 h1).t) δs hf hker y hy'
  have hconst : ∀ n, (c : ∀ _ : ℕ, D.H 0 (T.A k)) n = (c : ∀ _ : ℕ, D.H 0 (T.A k)) 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (invLim_compat c n).trans ih
  refine ⟨(c : ∀ _ : ℕ, D.H 0 (T.A k)) 0, ?_⟩
  apply Subtype.ext
  funext n
  have := congrArg (fun z => T.ev h1 1 z n) hc
  change I.δ n k ((c : ∀ _ : ℕ, D.H 0 (T.A k)) 0) = T.ev h1 1 y n
  rw [← hconst n]
  exact this

/-- **Bockstein.** If `lim_n H⁰(G, A n) = 0`, the limit of the connecting maps is an isomorphism
`H⁰(G, A k) ≃ M[2^k]`, `M = lim_n H¹(G, A n)`. -/
def bockEquiv (hv : ∀ x : (T.sysH 0 h1).L, x = 0) (k : ℕ) :
    D.H 0 (T.A k) ≃+ Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ k) :=
  AddEquiv.ofBijective
    ({ toFun := fun x => ⟨I.bock h1 k x, I.bock_mem h1 k x⟩
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun x y => Subtype.ext (map_add _ x y) } :
      D.H 0 (T.A k) →+ Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ k))
    ⟨fun x y hxy => I.bock_injective h1 hv k (congrArg Subtype.val hxy), fun y => by
      obtain ⟨x, hx⟩ := I.bock_surj h1 k y.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

lemma bockEquiv_apply (hv : ∀ x : (T.sysH 0 h1).L, x = 0) (k : ℕ) (x : D.H 0 (T.A k))
    (n : ℕ) :
    T.ev h1 1 (I.bockEquiv h1 hv k x : (T.sysH 1 h1).L) n = I.δ n k x :=
  rfl

include I in
/-- **Vanishing of `lim_n H⁰(G, A n)` from a bound**: if `|H⁰(G, A n)| ≤ B` for all `n`, then
every compatible family vanishes, since `ι_* x_n = 2^B x_{B+n} = 0` and `ι_*` is injective. -/
theorem H0_vanish_of_bound {B : ℕ} (hB : ∀ n, Nat.card (D.H 0 (T.A n)) ≤ B) :
    ∀ x : (T.sysH 0 h1).L, x = 0 := by
  intro x
  apply Subtype.ext
  funext n
  have : Finite (D.H 0 (T.A (B + n))) := h1 _ (T.hA (B + n)) 0
  have hkill := nsmul_two_pow_eq_zero_of_card_le (E := D.H 0 (T.A (B + n)))
    (T.ext_kill_G (B + n) 0) (hB (B + n)) (T.ev h1 0 x (B + n))
  have h0 : extMap (trivialZDisc D.G) 0 (I.ι n B) (T.ev h1 0 x n) = 0 :=
    (I.extMap_ι h1 0 x n B).trans hkill
  have : Mono (I.ι n B) := (I.shortExact n B).mono_f
  change T.ev h1 0 x n = 0
  apply Ext.postcomp_mk₀_injective_of_mono (trivialZDisc D.G) (I.ι n B)
  rw [map_zero]
  exact h0

include I in
/-- The torsion of `M` is `M[2^n]` for all large `n`, under a bound on `|H⁰(G, A n)|`. -/
theorem torsion_eq {B : ℕ} (hB : ∀ k, Nat.card (D.H 0 (T.A k)) ≤ B) :
    ∃ N, ∀ n, N ≤ n → Submodule.torsion ℤ_[2] (T.sysH 1 h1).L =
      Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ n) := by
  have hv := I.H0_vanish_of_bound h1 hB
  let c : ℕ → ℕ := fun k => Nat.card (D.H 0 (T.A k))
  have hbdd : BddAbove (Set.range c) := ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty c) hbdd
  have hle : ∀ k, c k ≤ c N := fun k => hN ▸ le_csSup hbdd ⟨k, rfl⟩
  have hstab : ∀ v, N ≤ v → Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ v) ≤
      Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ N) := by
    intro v hNv x hx
    have : Finite (D.H 0 (T.A v)) := h1 _ (T.hA v) 0
    have : Finite (Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ v)) :=
      Finite.of_equiv _ (I.bockEquiv h1 hv v).toEquiv
    let incl : Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ N) →
        Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ v) :=
      fun z => ⟨z.1, torsionBy_two_pow_mono hNv z.2⟩
    have hinj : Function.Injective incl := fun a b h => Subtype.ext (by
      have h' := congrArg Subtype.val h
      exact h')
    have hcard : Nat.card (Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ v)) ≤
        Nat.card (Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ N)) := by
      rw [← Nat.card_congr (I.bockEquiv h1 hv v).toEquiv,
        ← Nat.card_congr (I.bockEquiv h1 hv N).toEquiv]
      exact hle v
    obtain ⟨z, hz⟩ := (hinj.bijective_of_nat_card_le hcard).2 ⟨x, hx⟩
    have hzx : (z : (T.sysH 1 h1).L) = x := congrArg Subtype.val hz
    rw [← hzx]
    exact z.2
  refine ⟨N, fun n hn => le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨v, hv2⟩ := isTwoPow_of_mem_torsion hx
    have hx' : x ∈ Submodule.torsionBy ℤ_[2] (T.sysH 1 h1).L (2 ^ max v n) := by
      rw [Submodule.mem_torsionBy_iff, two_pow_smul_eq_nsmul]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left v n)
      rw [hd, pow_add, mul_nsmul, hv2, nsmul_zero]
    exact torsionBy_two_pow_mono hn (hstab _ (hn.trans (le_max_right v n)) hx')
  · intro x hx
    rw [Submodule.mem_torsion_iff]
    exact ⟨⟨2 ^ n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ two_ne_zero)⟩,
      (Submodule.mem_torsionBy_iff _ _).mp hx⟩

include I in
/-- **Torsion of `M = lim_n H¹(G, A n)`.** If `|H⁰(G, A k)| ≤ B` for all `k`, the torsion of `M`
is finite, of order `|H⁰(G, A n)|` for all large `n`. -/
theorem torsion_finite_card {B : ℕ} (hB : ∀ k, Nat.card (D.H 0 (T.A k)) ≤ B) :
    Finite (Submodule.torsion ℤ_[2] (T.sysH 1 h1).L) ∧
      ∃ N, ∀ n, N ≤ n →
        Nat.card (Submodule.torsion ℤ_[2] (T.sysH 1 h1).L) = Nat.card (D.H 0 (T.A n)) := by
  have hv := I.H0_vanish_of_bound h1 hB
  obtain ⟨N, hN⟩ := I.torsion_eq h1 hB
  refine ⟨?_, N, fun n hn => ?_⟩
  · rw [hN N le_rfl]
    have : Finite (D.H 0 (T.A N)) := h1 _ (T.hA N) 0
    exact Finite.of_equiv _ (I.bockEquiv h1 hv N).toEquiv
  · rw [hN n hn]
    exact (Nat.card_congr (I.bockEquiv h1 hv n).toEquiv).symm

end TowerIncl

/-! ### `X₅ = lim_n Hom_G(A n, μ)^∨` -/

omit T in
lemma rho_inv_cancel (A : DiscMod D.G) (g : D.G) (b : A.obj.V) :
    (A.obj.ρ g).asHom.hom ((A.obj.ρ g⁻¹).asHom.hom b) = b := by
  have h := A.obj.ρ.map_mul g g⁻¹
  rw [mul_inv_cancel, map_one] at h
  have := congrArg (fun f => f.asHom.hom b) h
  simp at this
  exact this.symm

omit T in
/-- The equivariant map `y ↦ e(x, y)` attached to an invariant `x` by a pairing `e`. -/
def weilHom (A : DiscMod D.G) (e : A.obj.V →+ (A.obj.V →+ D.μ.obj.V))
    (hequiv : ∀ (g : D.G) (x y : A.obj.V),
      e ((A.obj.ρ g).asHom.hom x) ((A.obj.ρ g).asHom.hom y) = (D.μ.obj.ρ g).asHom.hom (e x y))
    (x : invariants A.obj ⊤) : A ⟶ D.μ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (e x)
      comm := fun g => by
        ext a
        change e x ((A.obj.ρ g).asHom.hom a) = (D.μ.obj.ρ g).asHom.hom (e x a)
        rw [← hequiv g x a, x.2 g (Subgroup.mem_top g)] }

omit T in
/-- **Weil pairing and invariants**: `|Hom_G(A, μ)| = |H⁰(G, A)|`. A Weil pairing
`e : A ≃ Hom(A, μ)` maps the invariants `A^G` bijectively onto `Hom_G(A, μ)`, and
`H⁰(G, A) = Ext⁰(ℤ, A) ≃ Hom_G(ℤ, A) ≃ A^G`. -/
lemma natCard_hom_eq_H0 (A : DiscMod D.G) (hW : WeilPairing A D.μ) :
    Nat.card (A ⟶ D.μ) = Nat.card (D.H 0 A) := by
  obtain ⟨e, hbij, hequiv⟩ := hW
  have e2 : Nat.card (trivialZDisc D.G ⟶ A) = Nat.card (invariants A.obj ⊤) :=
    Nat.card_congr ((coyonedaTrivialIsoInvariantsTop D.G).app A).addCommGroupIsoToAddEquiv.toEquiv
  rw [Nat.card_congr (Ext.homEquiv₀ : D.H 0 A ≃ (trivialZDisc D.G ⟶ A)), e2]
  symm
  refine Nat.card_congr (Equiv.ofBijective (weilHom A e hequiv) ⟨?_, ?_⟩)
  · intro x y h
    have h' : ∀ a, e x a = e y a := fun a =>
      congrArg (fun f : A ⟶ D.μ => f.hom.hom.hom a) h
    exact Subtype.ext (hbij.1 (AddMonoidHom.ext h'))
  · intro φ
    obtain ⟨x, hx⟩ := hbij.2 φ.hom.hom.hom
    have hinv : x ∈ invariants A.obj ⊤ := fun σ _ => hbij.1 (by
      ext b
      obtain ⟨b', rfl⟩ : ∃ b', (A.obj.ρ σ).asHom.hom b' = b :=
        ⟨(A.obj.ρ σ⁻¹).asHom.hom b, rho_inv_cancel A σ b⟩
      rw [hequiv, hx]
      exact (hom_ρ_apply φ.hom σ b').symm)
    refine ⟨⟨x, hinv⟩, DiscMod.hom_ext fun a => ?_⟩
    change e x a = _
    rw [hx]

lemma natCard_sysZ (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0}) (n : ℕ)
    (hW : WeilPairing (T.A n) D.μ) :
    Nat.card ((T.sysZ μfin).X n) = Nat.card (D.H 0 (T.A n)) := by
  have := T.hom_finite μfin n
  change Nat.card (dual (T.A n ⟶ D.μ)) = _
  rw [natCard_dual_of_two_pow_nsmul_eq_zero (T.k n) (T.hom_kill n), natCard_hom_eq_H0 _ hW]

namespace TowerIncl

variable {T} (I : T.TowerIncl)

include I in
/-- Each transition `u n` is an epimorphism (it is `π 1 n`). -/
lemma u_epi (n : ℕ) : Epi (T.u n) := by
  have h : Epi (T.pr 1 n) := (I.shortExact 1 n).epi_g
  have e : T.pr 1 n = T.u n := by
    change T.down n (Nat.le_add_right n 1) = T.u n
    rw [T.down_succ (le_refl n), T.down_self, Category.comp_id]
  rw [e] at h
  exact h

include I in
/-- The transitions of `X₅` are surjective. -/
lemma sysZ_t_surj (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0}) (n : ℕ) :
    Function.Surjective ((T.sysZ μfin).t n) := by
  have := I.u_epi n
  show Function.Surjective (GaloisPT.dualMap (T.precomp n))
  exact dualMap_surjective_of_injective (fun φ ψ h =>
    (cancel_epi (T.u n)).mp (show T.u n ≫ φ = T.u n ≫ ψ from h))

include I in
/-- **`X₅` and the torsion of `M`.** With Weil pairings on all `A n` and a bound on
`|H⁰(G, A k)|`, `X₅ = lim_n Hom_G(A n, μ)^∨` is finite, `|X₅| = |M_tors|`, and
`flen X₅ = flen M_tors`. -/
theorem X5_card (h1 : D.FiniteCohGS)
    (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0})
    (hW : ∀ n, WeilPairing (T.A n) D.μ) {B : ℕ} (hB : ∀ k, Nat.card (D.H 0 (T.A k)) ≤ B) :
    Finite (T.sysZ μfin).L ∧
      Nat.card (T.sysZ μfin).L = Nat.card (Submodule.torsion ℤ_[2] (T.sysH 1 h1).L) ∧
      flen (T.sysZ μfin).L = flen (Submodule.torsion ℤ_[2] (T.sysH 1 h1).L) := by
  obtain ⟨hfinT, N, hN⟩ := I.torsion_finite_card h1 hB
  have hcard : ∀ n, N ≤ n → Nat.card ((T.sysZ μfin).X n) = Nat.card ((T.sysZ μfin).X N) :=
    fun n hn => by
      rw [T.natCard_sysZ μfin n (hW n), T.natCard_sysZ μfin N (hW N), ← hN n hn,
        ← hN N le_rfl]
  let e := invLimEquivOfCardEventuallyConst (I.sysZ_t_surj μfin) (T.sysZ μfin).fin N hcard
  have hfinN := (T.sysZ μfin).fin N
  have hfin : Finite (T.sysZ μfin).L := Finite.of_equiv _ e.toEquiv.symm
  have hc : Nat.card (T.sysZ μfin).L = Nat.card (Submodule.torsion ℤ_[2] (T.sysH 1 h1).L) := by
    rw [Nat.card_congr e.toEquiv, T.natCard_sysZ μfin N (hW N), hN N le_rfl]
  refine ⟨hfin, hc, ?_⟩
  rw [flen_eq_log, flen_eq_log, hc]

end TowerIncl

end GSTower

end ZInQ.Contrib.GaloisPT
