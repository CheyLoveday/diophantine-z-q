import ZInQKernel.Contrib.OneProof.RC.Even.AppECentralKummer

/-! # Ranks of the central limits from counting

Over `ℤ_[2]`, for a finitely generated module `X` with `F = X / X_tors` (free, of rank `r`):

* `|X / 2^j X| ≥ 2^{jr}` (`cb_card_quot_ge`), via `X ↠ F ≅ ℤ_[2]^r ↠ (ℤ/2^j)^r`;
* if `X_tors` is finite and `|X / 2^{k+1} X|` is bounded above by `C · 2^k` and below by
  `2^k / C`, then `r = 1` (`cb_finrank_eq_one`);
* rank one gives a generator modulo torsion (`cb_exists_gen`), rank two a pair `e₁, e₂` spanning
  modulo torsion and an alternating form `Dv` (the determinant of the coordinates) vanishing on
  torsion with `Dv e₁ e₂ = 1` (`cb_exists_basis_two`);
* ranks add along `0 → Tp → P → ker ρ → 0` when `ρ : M → HR` has finite target
  (`cb_finrank_two`).

For a tower with inclusion data, the counts come from the Kummer sequences (`AppECentralKummer`):
`cb_finrank_H1_eq_one` gives rank `1` for `M = lim H¹(G, A n)` from finiteness of `lim H²`,
`H³(G, A n)` killed by `2`, a bound on `|H⁰(G, A n)|` and the Euler characteristic count
`|H¹(G, A_{k+1})| = |H⁰(G, A_{k+1})| · |H²(G, A_{k+1})| · 2^k`.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent Submodule

noncomputable section

namespace ZInQ.Contrib.GaloisPT

section Algebra

variable {X : Type} [AddCommGroup X] [Module ℤ_[2] X]

/-- The subgroup `2^j X`. -/
abbrev cbMul (X : Type) [AddCommGroup X] (j : ℕ) : AddSubgroup X :=
  (nsmulAddMonoidHom (α := X) (2 ^ j)).range

/-- **`|X / 2^j X| ≥ 2^{j r}`** with `r` the rank of `X / X_tors`. -/
theorem cb_card_quot_ge [Module.Finite ℤ_[2] X] (j : ℕ) [Finite (X ⧸ cbMul X j)] :
    (2 ^ j) ^ Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X) ≤ Nat.card (X ⧸ cbMul X j) := by
  have : Module.Free ℤ_[2] (X ⧸ torsion ℤ_[2] X) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ_[2] (X ⧸ torsion ℤ_[2] X) rfl
  let φ : X →+ (Fin (Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X)) → ZMod (2 ^ j)) :=
    { toFun := fun x i => PadicInt.toZModPow j (b.repr (Submodule.Quotient.mk x) i)
      map_zero' := by
        funext i
        simp
      map_add' := fun x y => by
        funext i
        simp }
  have hφ : Function.Surjective φ := by
    intro f
    let a : Fin (Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X)) → ℤ_[2] := fun i => ((f i).val : ℤ_[2])
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (torsion ℤ_[2] X)
      (b.repr.symm (Finsupp.equivFunOnFinite.symm a))
    refine ⟨x, ?_⟩
    funext i
    change PadicInt.toZModPow j (b.repr (Submodule.Quotient.mk x) i) = f i
    rw [hx, LinearEquiv.apply_symm_apply]
    simp [a]
  have hker : cbMul X j ≤ φ.ker := by
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker]
    funext i
    change PadicInt.toZModPow j (b.repr (Submodule.Quotient.mk ((2 ^ j : ℕ) • x)) i) = 0
    rw [Submodule.Quotient.mk_smul, map_nsmul, Finsupp.smul_apply, map_nsmul, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  have hsurj : Function.Surjective (QuotientAddGroup.lift (cbMul X j) φ hker) := by
    intro f
    obtain ⟨x, hx⟩ := hφ f
    exact ⟨QuotientAddGroup.mk x, hx⟩
  have h := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

/-- Every element of `X` is torsion when `X / X_tors` has rank `0`. -/
lemma cb_mem_torsion_of_finrank_zero [Module.Finite ℤ_[2] X]
    (h0 : Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X) = 0) (x : X) : x ∈ torsion ℤ_[2] X := by
  have : Module.Free ℤ_[2] (X ⧸ torsion ℤ_[2] X) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ_[2] (X ⧸ torsion ℤ_[2] X) h0
  rw [← Submodule.Quotient.mk_eq_zero]
  apply b.repr.injective
  ext i
  exact i.elim0

/-- **Rank one from two-sided counts** of `|X / 2^{k+1} X|`. -/
theorem cb_finrank_eq_one [Module.Finite ℤ_[2] X] [Finite (torsion ℤ_[2] X)]
    (hfinq : ∀ j, Finite (X ⧸ cbMul X j))
    (hlo : ∃ C, ∀ k, 2 ^ k ≤ C * Nat.card (X ⧸ cbMul X (k + 1)))
    (hhi : ∃ C, ∀ k, Nat.card (X ⧸ cbMul X (k + 1)) ≤ C * 2 ^ k) :
    Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X) = 1 := by
  obtain ⟨C₁, h₁⟩ := hlo
  obtain ⟨C₂, h₂⟩ := hhi
  rcases Nat.lt_or_ge (Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X)) 2 with hr | hr
  · rcases Nat.lt_or_ge (Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X)) 1 with hr1 | hr1
    · exfalso
      have h0 : Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X) = 0 := by omega
      have hall := cb_mem_torsion_of_finrank_zero h0
      let eX : X ≃ torsion ℤ_[2] X :=
        { toFun := fun x => ⟨x, hall x⟩
          invFun := fun y => y.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Finite X := Finite.of_equiv _ eX.symm
      have hcX : ∀ k, Nat.card (X ⧸ cbMul X (k + 1)) ≤ Nat.card (torsion ℤ_[2] X) := by
        intro k
        rw [← Nat.card_congr eX]
        exact Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk_surjective)
      have hk := h₁ (C₁ * Nat.card (torsion ℤ_[2] X))
      have hlt := Nat.lt_two_pow_self (n := C₁ * Nat.card (torsion ℤ_[2] X))
      have := Nat.mul_le_mul_left C₁ (hcX (C₁ * Nat.card (torsion ℤ_[2] X)))
      omega
    · omega
  · exfalso
    have hk := h₂ C₂
    have := hfinq (C₂ + 1)
    have hge := cb_card_quot_ge (X := X) (C₂ + 1)
    have hpow : (2 ^ (C₂ + 1)) ^ 2 ≤ (2 ^ (C₂ + 1)) ^ Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X) :=
      Nat.pow_le_pow_right (Nat.two_pow_pos _) hr
    have e : (2 ^ (C₂ + 1)) ^ 2 = 2 ^ C₂ * 2 ^ (C₂ + 2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hlt := Nat.lt_two_pow_self (n := C₂)
    have h3 : 2 ^ C₂ * 2 ^ (C₂ + 2) ≤ 2 ^ C₂ * C₂ := by
      rw [mul_comm (2 ^ C₂) C₂, ← e]
      exact hpow.trans (hge.trans hk)
    have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos _)
    have h5 : 2 ^ C₂ ≤ 2 ^ (C₂ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **A generator modulo torsion** when `X / X_tors` has rank one. -/
theorem cb_exists_gen [Module.Finite ℤ_[2] X] (h : Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X) = 1) :
    ∃ g : X, ∀ y : X, ∃ c : ℤ_[2], y - c • g ∈ torsion ℤ_[2] X := by
  have : Module.Free ℤ_[2] (X ⧸ torsion ℤ_[2] X) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ_[2] (X ⧸ torsion ℤ_[2] X) h
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective (torsion ℤ_[2] X) (b 0)
  refine ⟨g, fun y => ⟨b.repr (Submodule.Quotient.mk y) 0, ?_⟩⟩
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hg]
  have hs := b.sum_repr (Submodule.Quotient.mk y)
  rw [Fin.sum_univ_one] at hs
  rw [hs, sub_self]

/-- **A basis modulo torsion and the determinant form** when `X / X_tors` has rank two. -/
theorem cb_exists_basis_two [Module.Finite ℤ_[2] X]
    (h : Module.finrank ℤ_[2] (X ⧸ torsion ℤ_[2] X) = 2) :
    ∃ e₁ e₂ : X, (∀ v : X, ∃ c₁ c₂ : ℤ_[2], v - (c₁ • e₁ + c₂ • e₂) ∈ torsion ℤ_[2] X) ∧
      ∃ Dv : X →ₗ[ℤ_[2]] X →ₗ[ℤ_[2]] ℤ_[2], (∀ v, Dv v v = 0) ∧
        (∀ v w, v ∈ torsion ℤ_[2] X → Dv v w = 0) ∧ Dv e₁ e₂ = 1 := by
  have : Module.Free ℤ_[2] (X ⧸ torsion ℤ_[2] X) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ_[2] (X ⧸ torsion ℤ_[2] X) h
  obtain ⟨e₁, he₁⟩ := Submodule.Quotient.mk_surjective (torsion ℤ_[2] X) (b 0)
  obtain ⟨e₂, he₂⟩ := Submodule.Quotient.mk_surjective (torsion ℤ_[2] X) (b 1)
  let co : Fin 2 → X →ₗ[ℤ_[2]] ℤ_[2] := fun i => (b.coord i).comp (torsion ℤ_[2] X).mkQ
  have hco : ∀ i v, co i v = b.repr (Submodule.Quotient.mk v) i := fun _ _ => rfl
  let Dv : X →ₗ[ℤ_[2]] X →ₗ[ℤ_[2]] ℤ_[2] :=
    (LinearMap.mul ℤ_[2] ℤ_[2]).compl₁₂ (co 0) (co 1) -
      (LinearMap.mul ℤ_[2] ℤ_[2]).compl₁₂ (co 1) (co 0)
  have hDv : ∀ v w, Dv v w = co 0 v * co 1 w - co 1 v * co 0 w := fun _ _ => rfl
  refine ⟨e₁, e₂, fun v => ⟨co 0 v, co 1 v, ?_⟩, Dv, fun v => ?_, fun v w hv => ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, he₁, he₂, hco, hco]
    have hs := b.sum_repr (Submodule.Quotient.mk v)
    rw [Fin.sum_univ_two] at hs
    rw [hs, sub_self]
  · rw [hDv, mul_comm, sub_self]
  · have h0 : ∀ i, co i v = 0 := fun i => by
      rw [hco, (Submodule.Quotient.mk_eq_zero _).mpr hv, map_zero, Finsupp.zero_apply]
    rw [hDv, h0 0, h0 1, zero_mul, zero_mul, sub_zero]
  · rw [hDv, hco, hco, hco, hco, he₁, he₂, b.repr_self, b.repr_self]
    simp

/-- A finite `ℤ_[2]`-module has rank `0`. -/
lemma cb_rank_finite_eq_zero (Y : Type) [AddCommGroup Y] [Module ℤ_[2] Y] [Finite Y] :
    Module.rank ℤ_[2] Y = 0 := by
  rw [rank_eq_zero_iff]
  intro y
  refine ⟨(Nat.card Y : ℤ_[2]), Nat.cast_ne_zero.mpr Nat.card_pos.ne', ?_⟩
  rw [Nat.cast_smul_eq_nsmul]
  exact card_nsmul_eq_zero'

/-- The rank of `X / X_tors` is that of `X`. -/
lemma cb_rank_quot_torsion : Module.rank ℤ_[2] (X ⧸ torsion ℤ_[2] X) = Module.rank ℤ_[2] X := by
  have h := rank_quotient_add_rank (torsion ℤ_[2] X)
  have h0 : Module.rank ℤ_[2] (torsion ℤ_[2] X) = 0 := by
    rw [rank_eq_zero_iff]
    rintro ⟨x, hx⟩
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).mp hx
    refine ⟨a, nonZeroDivisors.ne_zero ha, ?_⟩
    exact Subtype.ext hax
  rw [h0, add_zero] at h
  exact h

/-- **Ranks add along `0 → Tp → P → ker ρ → 0`**: with `Tp ≅ ℤ_[2]`, `ρ : M → HR` of finite
target and `M / M_tors` of rank one, `P` is finitely generated and `P / P_tors` has rank two. -/
theorem cb_finrank_two {Tp P M HR : Type} [AddCommGroup Tp] [Module ℤ_[2] Tp] [AddCommGroup P]
    [Module ℤ_[2] P] [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup HR] [Module ℤ_[2] HR]
    [Finite HR] [Module.Finite ℤ_[2] M] (ρ : M →ₗ[ℤ_[2]] HR) (a : Tp →ₗ[ℤ_[2]] P)
    (π : P →ₗ[ℤ_[2]] LinearMap.ker ρ) (ha : Function.Injective a)
    (haπ : LinearMap.range a = LinearMap.ker π) (hπ : Function.Surjective π)
    (eT : Tp ≃ₗ[ℤ_[2]] ℤ_[2]) (hM : Module.finrank ℤ_[2] (M ⧸ torsion ℤ_[2] M) = 1) :
    Module.Finite ℤ_[2] P ∧ Module.finrank ℤ_[2] (P ⧸ torsion ℤ_[2] P) = 2 := by
  have : IsNoetherian ℤ_[2] Tp := isNoetherian_of_linearEquiv eT.symm
  have hnoeth : IsNoetherian ℤ_[2] P := isNoetherian_of_range_eq_ker a π haπ
  have hfin : Module.Finite ℤ_[2] P := inferInstance
  refine ⟨hfin, ?_⟩
  have hrM : Module.rank ℤ_[2] M = 1 := by
    rw [← cb_rank_quot_torsion, ← Module.finrank_eq_rank, hM, Nat.cast_one]
  have hrK : Module.rank ℤ_[2] (LinearMap.ker ρ) = 1 := by
    have h := LinearMap.rank_range_add_rank_ker ρ
    rw [cb_rank_finite_eq_zero, zero_add, hrM] at h
    exact h
  have hrT : Module.rank ℤ_[2] Tp = 1 := by
    rw [eT.rank_eq, Module.rank_self]
  have hrP : Module.rank ℤ_[2] P = 2 := by
    have h := LinearMap.rank_range_add_rank_ker π
    rw [← haπ, LinearMap.range_eq_top.mpr hπ, rank_top, hrK, rank_range_of_injective a ha,
      hrT] at h
    rw [← h]
    exact one_add_one_eq_two
  apply Module.finrank_eq_of_rank_eq
  rw [cb_rank_quot_torsion, hrP]
  rfl

end Algebra

namespace GSTower

namespace TowerIncl

attribute [local instance] FinSys.md

variable {D : GSData} {T : GSTower D} (I : T.TowerIncl) (h1 : D.FiniteCohGS)

include I in
/-- **`lim H^q` is finite when every `H^q(G, A n)` is killed by `2`**: evaluation at level `1` is
injective. -/
theorem cb_finite_of_two_nsmul (q : ℕ) (hkill : ∀ n (x : D.H q (T.A n)), (2 : ℕ) • x = 0) :
    Finite (T.sysH q h1).L := by
  have : Finite (D.H q (T.A 1)) := h1 _ (T.hA 1) q
  refine Finite.of_injective (cbEv (T := T) h1 q 1) ?_
  rw [injective_iff_map_eq_zero]
  intro y hy
  rw [cbEv_apply, I.cb_ev_eq_zero_iff, pow_one] at hy
  obtain ⟨x, rfl⟩ := hy
  apply Subtype.ext
  funext n
  change T.ev h1 q ((2 : ℕ) • x) n = 0
  rw [T.ev_nsmul]
  exact hkill n _

include I in
/-- The kernel of evaluation at level `k` is `2^k M_q`. -/
lemma cb_ker_ev (q k : ℕ) : (cbEv (T := T) h1 q k).ker = cbMul (T.sysH q h1).L k := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, cbEv_apply, I.cb_ev_eq_zero_iff]
  rfl

include I in
/-- **Rank one for `M = lim H¹(G, A n)`** from the Kummer sequences in degrees `1, 2, 3` and the
Euler characteristic count. -/
theorem cb_finrank_H1_eq_one [Finite (T.sysH 2 h1).L]
    (hkill3 : ∀ n (x : D.H 3 (T.A n)), (2 : ℕ) • x = 0)
    [Finite (torsion ℤ_[2] (T.sysH 1 h1).L)] {B : ℕ} (hB : ∀ k, Nat.card (D.H 0 (T.A k)) ≤ B)
    (hχ : ∀ k, Nat.card (D.H 1 (T.A (k + 1))) =
      Nat.card (D.H 0 (T.A (k + 1))) * Nat.card (D.H 2 (T.A (k + 1))) * 2 ^ k) :
    Module.Finite ℤ_[2] (T.sysH 1 h1).L ∧
      Module.finrank ℤ_[2] ((T.sysH 1 h1).L ⧸ torsion ℤ_[2] (T.sysH 1 h1).L) = 1 := by
  have hmf := I.cb_moduleFinite h1 1
  refine ⟨hmf, ?_⟩
  have h3 : Finite (T.sysH 3 h1).L := I.cb_finite_of_two_nsmul h1 3 hkill3
  have h2' : Finite (T.sysH (1 + 1) h1).L := ‹Finite (T.sysH 2 h1).L›
  have h3' : Finite (T.sysH (2 + 1) h1).L := h3
  have hquot : ∀ j, Nat.card ((T.sysH 1 h1).L ⧸ cbMul (T.sysH 1 h1).L j) =
      Nat.card (cbEv (T := T) h1 1 j).range := fun j => (I.cb_card_range_ev h1 1 j).symm
  have hfinq : ∀ j, Finite ((T.sysH 1 h1).L ⧸ cbMul (T.sysH 1 h1).L j) := fun j => by
    have : Finite (D.H 1 (T.A j)) := h1 _ (T.hA j) 1
    rw [← I.cb_ker_ev h1 1 j]
    exact Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange (cbEv (T := T) h1 1 j)).toEquiv.symm
  have hrange_le : ∀ q k [Finite (T.sysH q h1).L], Nat.card (cbEv (T := T) h1 q k).range ≤
      Nat.card (T.sysH q h1).L := fun q k _ =>
    Nat.card_le_card_of_surjective _ (cbEv (T := T) h1 q k).rangeRestrict_surjective
  have hH2 : ∀ k, Nat.card (D.H 2 (T.A k)) ≤
      Nat.card (T.sysH 2 h1).L * Nat.card (T.sysH 3 h1).L := fun k =>
    (I.cb_card_le h1 2 k).trans (Nat.mul_le_mul_right _ (hrange_le 2 k))
  have hpos : ∀ q k, 0 < Nat.card (D.H q (T.A k)) := fun q k => by
    have : Finite (D.H q (T.A k)) := h1 _ (T.hA k) q
    exact Nat.card_pos
  apply cb_finrank_eq_one hfinq
  · refine ⟨Nat.card (T.sysH 2 h1).L, fun k => ?_⟩
    have hle := I.cb_card_le h1 1 (k + 1)
    rw [hχ k] at hle
    have h0 := hpos 0 (k + 1)
    have h2 := hpos 2 (k + 1)
    have hk : 2 ^ k ≤ Nat.card (D.H 0 (T.A (k + 1))) * Nat.card (D.H 2 (T.A (k + 1))) * 2 ^ k := by
      have : 1 ≤ Nat.card (D.H 0 (T.A (k + 1))) * Nat.card (D.H 2 (T.A (k + 1))) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h0.ne' h2.ne')
      calc 2 ^ k = 1 * 2 ^ k := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ this
    rw [hquot, mul_comm]
    exact hk.trans hle
  · refine ⟨B * (Nat.card (T.sysH 2 h1).L * Nat.card (T.sysH 3 h1).L), fun k => ?_⟩
    rw [hquot]
    have : Finite (D.H 1 (T.A (k + 1))) := h1 _ (T.hA (k + 1)) 1
    have hr : Nat.card (cbEv (T := T) h1 1 (k + 1)).range ≤ Nat.card (D.H 1 (T.A (k + 1))) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [hχ k] at hr
    exact hr.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hB _) (hH2 _)))

end TowerIncl

end GSTower

end ZInQ.Contrib.GaloisPT
