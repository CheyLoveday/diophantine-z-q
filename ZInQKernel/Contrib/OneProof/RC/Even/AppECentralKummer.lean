import ZInQKernel.Contrib.OneProof.GaloisTorsionH1

/-! # Kummer sequences on the limit of a tower, in every degree

Let `T` be a tower `u n : A (n+1) ⟶ A n` of finite discrete `G`-modules of `2`-power order with
inclusion data `I` (`GSTower.TowerIncl`), and `M_q = lim_n H^q(G, A n)`. For every degree `q` and
every `k`:

* `A 0 = 0` and `A k` is killed by `2^k` (`cb_two_pow_nsmul_id`), so `H^q(G, A k)` is killed by
  `2^k` (`cb_two_pow_smul_ext`);
* **kernel of evaluation** (`cb_ev_eq_zero_iff`): `y_k = 0` for `y ∈ M_q` iff `y = 2^k x` for some
  `x ∈ M_q`. Indeed `y_{k+n} = π_* y_{k+n}`-lifts along `ι_*` exist levelwise by the long exact
  sequence of `0 → A n → A (k+n) → A k → 0`, the lifts form an inverse system of finite nonempty
  sets (König), and `ι_*` is multiplication by `2^k` on the limit;
* **cokernel of evaluation** (`cb_δ_eq_zero_iff`): with the connecting maps
  `δ_n : H^q(G, A k) → H^{q+1}(G, A n)` of the same sequences and their limit
  `cbδ : H^q(G, A k) → M_{q+1}`, a class `z` is `y_k` for some `y ∈ M_q` iff `cbδ z = 0`.

Hence `0 → M_q / 2^k M_q → H^q(G, A k) → M_{q+1}` is exact (`cb_card_le`, in cardinality form when
`M_{q+1}` is finite). Finite generation of `M_q` follows from `M_q / 2 M_q ↪ H^q(G, A 1)`
(`cb_moduleFinite`).
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

namespace GSTower

namespace TowerIncl

attribute [local instance] FinSys.md

variable {D : GSData} {T : GSTower D} (I : T.TowerIncl)

include I in
/-- **`A 0 = 0`**: the sequence `0 → A 0 → A 0 → A 0 → 0` with identity maps is exact. -/
theorem cb_id_A_zero : 𝟙 (T.A 0) = 0 := by
  have e1 : T.upOf I.i 0 (Nat.le_add_left 0 0) = 𝟙 (T.A 0) := T.upOf_self I.i 0 _
  have e2 : T.pr 0 0 = 𝟙 (T.A 0) := T.down_self 0 _
  have h := I.zero 0 0
  rw [e1, e2, Category.id_comp] at h
  exact h

include I in
/-- **`A k` is killed by `2^k`**: `2^k = π ≫ ι` factors through `A 0 = 0`. -/
theorem cb_two_pow_nsmul_id (k : ℕ) : (2 ^ k : ℕ) • 𝟙 (T.A k) = 0 := by
  have h := I.down_upOf 0 k (Nat.zero_le k)
  rw [Nat.sub_zero] at h
  rw [← h, ← Category.id_comp (T.upOf I.i 0 (Nat.zero_le k)), I.cb_id_A_zero, zero_comp, comp_zero]

include I in
/-- `H^q(G, A k)` is killed by `2^k`. -/
theorem cb_two_pow_smul_ext (q k : ℕ) (x : D.H q (T.A k)) : (2 ^ k : ℕ) • x = 0 := by
  rw [← extMap_nsmul_id (trivialZDisc D.G) q (T.A k) (2 ^ k) x, I.cb_two_pow_nsmul_id, extMap_zero]

variable (h1 : D.FiniteCohGS)

omit I in
/-- Evaluation at level `k`, `M_q → H^q(G, A k)`. -/
def cbEv (q k : ℕ) : (T.sysH q h1).L →+ D.H q (T.A k) where
  toFun y := T.ev h1 q y k
  map_zero' := rfl
  map_add' _ _ := rfl

omit I in
lemma cbEv_apply (q k : ℕ) (y : (T.sysH q h1).L) : cbEv (T := T) h1 q k y = T.ev h1 q y k := rfl

include I in
/-- **Kernel of evaluation at level `k`**: `y_k = 0` iff `y ∈ 2^k M_q`. -/
theorem cb_ev_eq_zero_iff (q k : ℕ) (y : (T.sysH q h1).L) :
    T.ev h1 q y k = 0 ↔ ∃ x : (T.sysH q h1).L, (2 ^ k : ℕ) • x = y := by
  constructor
  · intro hy
    let f : ∀ n, (T.sysH q h1).X n →+ shiftSys (T.sysH q h1).X k n := fun n =>
      extMap (trivialZDisc D.G) q (I.ι n k)
    have key : ∀ n (x : D.H q (T.A (n + 1))), extMap (trivialZDisc D.G) q (T.u (k + n))
        (extMap (trivialZDisc D.G) q (I.ι (n + 1) k) x) =
          extMap (trivialZDisc D.G) q (I.ι n k) (extMap (trivialZDisc D.G) q (T.u n) x) := by
      intro n x
      rw [← extMap_comp, ← extMap_comp]
      exact congrArg (fun g => extMap (trivialZDisc D.G) q g x)
        (I.upOf_comm n (k + n) (Nat.le_add_left n k))
    have hf : ∀ n x, shiftTrans (T.sysH q h1).t k n (f (n + 1) x) = f n ((T.sysH q h1).t n x) :=
      fun n x => key n x
    have hker : ∀ n, Finite (f n).ker := fun n => by
      have := (T.sysH q h1).fin n
      exact Subtype.finite
    have hy' : ∀ n, ((toShift (X := (T.sysH q h1).X) (t := (T.sysH q h1).t) k y :
        invLim (shiftSys (T.sysH q h1).X k) (shiftTrans (T.sysH q h1).t k)) :
          ∀ n, shiftSys (T.sysH q h1).X k n) n ∈ (f n).range := by
      intro n
      change T.ev h1 q y (k + n) ∈ (f n).range
      have hpr : extMap (trivialZDisc D.G) q (T.pr n k) (T.ev h1 q y (k + n)) = 0 := by
        rw [T.extMap_down h1 q y k (k + n) (Nat.le_add_right k n)]
        exact hy
      rw [extMap_apply] at hpr
      obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂ (trivialZDisc D.G) (I.shortExact n k)
        (T.ev h1 q y (k + n)) hpr
      refine ⟨x₁, ?_⟩
      change extMap (trivialZDisc D.G) q (I.ι n k) x₁ = T.ev h1 q y (k + n)
      rw [extMap_apply]
      exact hx₁
    obtain ⟨x, hx⟩ := invLim_exists_preimage f hf hker _ hy'
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext m
    change (2 ^ k : ℕ) • T.ev h1 q x m = T.ev h1 q y m
    have hm : f m (T.ev h1 q x m) = T.ev h1 q y (k + m) := by
      have := congrArg (fun z : invLim (shiftSys (T.sysH q h1).X k)
        (shiftTrans (T.sysH q h1).t k) => (z : ∀ n, shiftSys (T.sysH q h1).X k n) m) hx
      rw [invLimMap_apply_coe] at this
      exact this
    have e1 : T.ev h1 q y (k + m) = (2 ^ k : ℕ) • T.ev h1 q x (k + m) :=
      hm.symm.trans (I.extMap_ι h1 q x m k)
    rw [← T.extMap_down h1 q y m (k + m) (Nat.le_add_left m k), e1, map_nsmul,
      T.extMap_down h1 q x m (k + m) (Nat.le_add_left m k)]
  · rintro ⟨x, rfl⟩
    rw [T.ev_nsmul]
    exact I.cb_two_pow_smul_ext q k _

include I in
/-- **Lifting along evaluation**: a class `z ∈ H^q(G, A k)` whose connecting images in every
`H^{q+1}(G, A n)` vanish is the `k`-th component of a compatible family. -/
theorem cb_exists_ev_eq (q k : ℕ) (z : D.H q (T.A k))
    (hz : ∀ n, z.comp (I.shortExact n k).extClass (rfl : q + 1 = q + 1) = 0) :
    ∃ y : (T.sysH q h1).L, T.ev h1 q y k = z := by
  let tY := shiftTrans (T.sysH q h1).t k
  let f : ∀ n, shiftSys (T.sysH q h1).X k n →+ D.H q (T.A k) := fun n =>
    extMap (trivialZDisc D.G) q (T.pr n k)
  have hf : ∀ n w, (fun _ => AddMonoidHom.id (D.H q (T.A k))) n (f (n + 1) w) = f n (tY n w) :=
    fun n w => extMap_pr_succ (T := T) q n k w
  have hker : ∀ n, Finite (f n).ker := fun n => by
    have : Finite (shiftSys (T.sysH q h1).X k n) := (T.sysH q h1).fin (k + n)
    exact Subtype.finite
  let c : invLim (fun _ : ℕ => D.H q (T.A k)) (fun _ => AddMonoidHom.id _) :=
    ⟨fun _ => z, fun _ => rfl⟩
  obtain ⟨w, hw⟩ := invLim_exists_preimage (t := tY)
    (u := fun _ => AddMonoidHom.id (D.H q (T.A k))) f hf hker c (fun n => by
      obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (trivialZDisc D.G) (I.shortExact n k) z
        rfl (hz n)
      refine ⟨x₂, ?_⟩
      change extMap (trivialZDisc D.G) q (T.pr n k) x₂ = z
      rw [extMap_apply]
      exact hx₂)
  let e := invLimShiftEquiv (X := (T.sysH q h1).X) (t := (T.sysH q h1).t) k
  refine ⟨e w, ?_⟩
  have h0 : ((e w : (T.sysH q h1).L) : ∀ n, (T.sysH q h1).X n) (k + 0) =
      (w : ∀ n, shiftSys (T.sysH q h1).X k n) 0 :=
    congrArg (fun v : invLim (shiftSys (T.sysH q h1).X k)
      (shiftTrans (T.sysH q h1).t k) => (v : ∀ n, shiftSys (T.sysH q h1).X k n) 0)
      (e.symm_apply_apply w)
  have hw0 : f 0 ((w : ∀ n, shiftSys (T.sysH q h1).X k n) 0) = z := by
    have := congrArg (fun v : invLim (fun _ : ℕ => D.H q (T.A k)) (fun _ => AddMonoidHom.id _) =>
      (v : ∀ _ : ℕ, D.H q (T.A k)) 0) hw
    rw [invLimMap_apply_coe] at this
    exact this
  have hpr0 : T.pr 0 k = 𝟙 (T.A k) := T.down_self k _
  change extMap (trivialZDisc D.G) q (T.pr 0 k) _ = z at hw0
  rw [hpr0] at hw0
  change ((e w : (T.sysH q h1).L) : ∀ n, (T.sysH q h1).X n) (k + 0) = z
  rw [h0, ← hw0]
  exact (extMap_id (trivialZDisc D.G) q (T.A k) _).symm

/-- The degree-`q` connecting map `δ_n : H^q(G, A k) → H^{q+1}(G, A n)` of
`0 → A n → A (k+n) → A k → 0`. -/
def cbδn (q n k : ℕ) : D.H q (T.A k) →+ D.H (q + 1) (T.A n) where
  toFun z := z.comp (I.shortExact n k).extClass rfl
  map_zero' := Ext.zero_comp _ _ _ _ _
  map_add' x y := Ext.add_comp x y _ _

lemma cbδn_apply (q n k : ℕ) (z : D.H q (T.A k)) :
    I.cbδn q n k z = z.comp (I.shortExact n k).extClass rfl := rfl

/-- **Naturality of the degree-`q` connecting maps**: `u_* ∘ δ_{n+1} = δ_n`. -/
lemma cbδn_natural (q n k : ℕ) (z : D.H q (T.A k)) :
    extMap (trivialZDisc D.G) (q + 1) (T.u n) (I.cbδn q (n + 1) k z) = I.cbδn q n k z := by
  rw [cbδn_apply, cbδn_apply, extMap_apply, Ext.comp_assoc_of_third_deg_zero]
  have h := (I.shortExact (n + 1) k).extClass_naturality (I.shortExact n k) (I.sesMap n k)
  change z.comp ((I.shortExact (n + 1) k).extClass.comp (Ext.mk₀ (I.sesMap n k).τ₁)
    (add_zero 1)) _ = _
  rw [h]
  change z.comp ((Ext.mk₀ (𝟙 (T.A k))).comp _ _) _ = _
  rw [Ext.mk₀_id_comp]

/-- The limit of the connecting maps, `H^q(G, A k) → M_{q+1}`. -/
def cbδ (q k : ℕ) : D.H q (T.A k) →+ (T.sysH (q + 1) h1).L where
  toFun z := ⟨fun n => I.cbδn q n k z, fun n => I.cbδn_natural q n k z⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero _
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add _ x y

/-- **Exactness at `H^q(G, A k)`**: `cbδ z = 0` iff `z = y_k` for some `y ∈ M_q`. -/
theorem cb_δ_eq_zero_iff (q k : ℕ) (z : D.H q (T.A k)) :
    I.cbδ h1 q k z = 0 ↔ ∃ y : (T.sysH q h1).L, T.ev h1 q y k = z := by
  constructor
  · intro hz
    refine I.cb_exists_ev_eq h1 q k z fun n => ?_
    have := congrArg (fun v : (T.sysH (q + 1) h1).L => (v : ∀ n, (T.sysH (q + 1) h1).X n) n) hz
    exact this
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    funext n
    change (T.ev h1 q y k).comp (I.shortExact n k).extClass rfl = 0
    have e := T.extMap_down h1 q y k (k + n) (Nat.le_add_right k n)
    rw [extMap_apply] at e
    rw [← e, Ext.comp_assoc _ _ _ (add_zero q) (zero_add 1) (by omega)]
    change _ = (0 : D.H (q + 1) (T.A n))
    rw [show (Ext.mk₀ (T.down k (Nat.le_add_right k n))).comp (I.shortExact n k).extClass
        (zero_add 1) = 0 from (I.shortExact n k).comp_extClass, Ext.comp_zero]

include I in
/-- **The Kummer bound**: if `M_{q+1}` is finite, then
`|H^q(G, A k)| ≤ |M_q / 2^k M_q| · |M_{q+1}|`, where `M_q / 2^k M_q` is the image of evaluation. -/
theorem cb_card_le (q k : ℕ) [Finite (T.sysH (q + 1) h1).L] :
    Nat.card (D.H q (T.A k)) ≤
      Nat.card (cbEv (T := T) h1 q k).range * Nat.card (T.sysH (q + 1) h1).L := by
  have : Finite (D.H q (T.A k)) := h1 _ (T.hA k) q
  have hker : (I.cbδ h1 q k).ker = (cbEv (T := T) h1 q k).range := by
    ext z
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, I.cb_δ_eq_zero_iff]
    rfl
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (I.cbδ h1 q k).ker
  rw [hker] at h
  rw [h, mul_comm]
  apply Nat.mul_le_mul_left
  rw [← hker]
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (I.cbδ h1 q k)).toEquiv]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

include I in
/-- **The image of evaluation is `M_q / 2^k M_q`**: its cardinality is that of the quotient by the
`2^k`-multiples. -/
theorem cb_card_range_ev (q k : ℕ) :
    Nat.card (cbEv (T := T) h1 q k).range =
      Nat.card ((T.sysH q h1).L ⧸ (nsmulAddMonoidHom (α := (T.sysH q h1).L) (2 ^ k)).range) := by
  have hker : (cbEv (T := T) h1 q k).ker = (nsmulAddMonoidHom (α := (T.sysH q h1).L) (2 ^ k)).range := by
    ext y
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, cbEv_apply, I.cb_ev_eq_zero_iff]
    rfl
  rw [← hker]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (cbEv (T := T) h1 q k)).toEquiv).symm

include I in
/-- **`M_q` is finitely generated**: `M_q / 2 M_q` embeds in the finite group `H^q(G, A 1)`, and
`M_q` is `2`-adically separated. -/
theorem cb_moduleFinite (q : ℕ) : Module.Finite ℤ_[2] (T.sysH q h1).L := by
  classical
  have : Finite (D.H q (T.A 1)) := h1 _ (T.hA 1) q
  have hfinQ : Finite ((T.sysH q h1).L ⧸ (cbEv (T := T) h1 q 1).ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange (cbEv (T := T) h1 q 1)).toEquiv.symm
  have := Fintype.ofFinite ((T.sysH q h1).L ⧸ (cbEv (T := T) h1 q 1).ker)
  let rep : (T.sysH q h1).L ⧸ (cbEv (T := T) h1 q 1).ker → (T.sysH q h1).L := Quotient.out
  let S : Finset (T.sysH q h1).L := Finset.univ.image rep
  refine fg_of_separated_of_fg_mod_two S ?_ ?_
  · intro x hx
    exact invLim_two_adic_separated (T.sysH q h1).t_smul (T.sysH q h1).hk x hx
  · intro x
    let c : (T.sysH q h1).L ⧸ (cbEv (T := T) h1 q 1).ker := QuotientAddGroup.mk x
    have hc : x - rep c ∈ (cbEv (T := T) h1 q 1).ker := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact (Quotient.out_eq c).symm
    rw [AddMonoidHom.mem_ker, cbEv_apply, I.cb_ev_eq_zero_iff] at hc
    obtain ⟨y, hy⟩ := hc
    refine ⟨fun s => if s = rep c then 1 else 0, y, ?_⟩
    have hmem : rep c ∈ S := Finset.mem_image_of_mem rep (Finset.mem_univ c)
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hmem, ↓reduceIte]
    rw [pow_one] at hy
    rw [← Nat.cast_smul_eq_nsmul ℤ_[2] 2 y, Nat.cast_ofNat] at hy
    rw [hy]
    abel

end TowerIncl

end GSTower

end ZInQ.Contrib.GaloisPT
