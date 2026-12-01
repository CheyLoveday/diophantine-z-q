import ZInQKernel.Contrib.OneProof.MsAppEPerfect.FamilyCoefficients

/-!
# The leaf `E[2^∞] ≅ (ℚ₂/ℤ₂)²` from the full `2`-power torsion over `ℚ_S`

The printed leaf `SilvermanIII_6_4b_twoPower E S` (isomorphisms `E[2^i] ≅ (ℤ/2^i)²` carrying
multiplication by `2` to the coordinatewise reduction) is stated for the `2^i`-torsion
`Lev ℚ S E i` of `E` over `ℚ_S`, under the tree's class `HasFullTwoTorsion ℚ S E`
(`|E(ℚ_S)[2^n]| = 4^n` for all `n`). Given that class, the leaf is pure finite group theory, proved
here:

* multiplication by `2`, `E[2^{n+1}] → E[2^n]`, is surjective: its kernel is `E[2]`, of order `4`;
* `E[2]` is a two-dimensional `𝔽₂`-vector space; a basis lifts along the surjections to compatible
  families `(P_n, Q_n)` with `2 P_{n+1} = P_n`, `2 Q_{n+1} = Q_n`;
* `(a, b) ↦ a P_n + b Q_n` is surjective `(ℤ/2^n)² → E[2^n]` (induction on `n`), hence bijective
  (both sides have `4^n` elements), and compatible with reduction and multiplication by `2`.

So the leaf reduces to the existing class `HasFullTwoTorsion`. Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} {E : WeierstrassCurve ℚ}

theorem lev_zero_subsingleton : Subsingleton (Lev ℚ S E 0) :=
  ⟨fun P Q => by
    have hP : (1 : ℕ) • P = 0 := two_pow_nsmul_lev' P
    have hQ : (1 : ℕ) • Q = 0 := two_pow_nsmul_lev' Q
    rw [one_nsmul] at hP hQ
    rw [hP, hQ]⟩

attribute [local instance] lev_zero_subsingleton

variable [HasFullTwoTorsion ℚ S E]

theorem card_lev (n : ℕ) : Nat.card (Lev ℚ S E n) = (2 ^ n) ^ 2 :=
  HasFullTwoTorsion.full n

theorem finite_lev (n : ℕ) : Finite (Lev ℚ S E n) :=
  Nat.finite_of_card_ne_zero (by rw [card_lev]; positivity)

attribute [local instance] finite_lev

omit [HasFullTwoTorsion ℚ S E] in
theorem two_nsmul_lev_one (P : Lev ℚ S E 1) : 2 • P = 0 :=
  two_pow_nsmul_lev' P

/-- The kernel of multiplication by `2` on `E[2^{n+1}]` is `E[2]`. -/
def kerTransLevEquiv (n : ℕ) : (transLev ℚ S E n).ker ≃ Lev ℚ S E 1 where
  toFun x := ⟨((x : Lev ℚ S E (n + 1)) : Pt ℚ S E), (mem_lev_iff _).mpr (by
    have h := congrArg Subtype.val ((AddMonoidHom.mem_ker).mp x.2)
    rw [coe_transLev] at h
    exact h)⟩
  invFun y := ⟨⟨(y : Pt ℚ S E), (mem_lev_iff _).mpr (by
    have h : (2 : ℕ) • (y : Pt ℚ S E) = 0 := two_pow_nsmul_lev y
    rw [pow_succ, ← smul_smul, h, smul_zero])⟩, (AddMonoidHom.mem_ker).mpr (Subtype.ext (by
      rw [coe_transLev]
      exact two_pow_nsmul_lev y))⟩
  left_inv x := rfl
  right_inv y := rfl

/-- **Multiplication by `2`, `E[2^{n+1}] → E[2^n]`, is surjective.** -/
theorem transLev_surjective (n : ℕ) : Function.Surjective (transLev ℚ S E n) := by
  have hker : Nat.card (transLev ℚ S E n).ker = 4 := by
    rw [Nat.card_congr (kerTransLevEquiv n), card_lev]
    norm_num
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (transLev ℚ S E n).ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (transLev ℚ S E n)).toEquiv, hker,
    card_lev] at hcard
  rw [← AddMonoidHom.range_eq_top]
  apply AddSubgroup.eq_top_of_card_eq
  rw [card_lev]
  have h4 : (2 ^ (n + 1)) ^ 2 = (2 ^ n) ^ 2 * 4 := by ring
  exact (Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4) (hcard.symm.trans h4))

/-- `E[2]` as an `𝔽₂`-vector space. -/
abbrev lev1Module : Module (ZMod 2) (Lev ℚ S E 1) :=
  AddCommGroup.zmodModule (n := 2) two_nsmul_lev_one

attribute [local instance] lev1Module

theorem finrank_lev1 : Module.finrank (ZMod 2) (Lev ℚ S E 1) = 2 := by
  have : Module.Finite (ZMod 2) (Lev ℚ S E 1) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Lev ℚ S E 1)
  rw [card_lev, Nat.card_zmod] at h
  exact Nat.pow_right_injective le_rfl (h.symm.trans (by norm_num))

/-- A basis of `E[2]` over `𝔽₂`. -/
def lev1Basis : Module.Basis (Fin 2) (ZMod 2) (Lev ℚ S E 1) :=
  have : Module.Finite (ZMod 2) (Lev ℚ S E 1) := Module.Finite.of_finite
  Module.finBasisOfFinrankEq _ _ finrank_lev1

theorem lev1_expand (D : Lev ℚ S E 1) :
    D = ∑ j, ((lev1Basis (S := S) (E := E)).repr D j).val • lev1Basis j := by
  conv_lhs => rw [← (lev1Basis (S := S) (E := E)).sum_repr D]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← ZMod.natCast_zmod_val ((lev1Basis (S := S) (E := E)).repr D j)]
  exact Nat.cast_smul_eq_nsmul (ZMod 2) _ _

/-- Compatible families `(P_n, Q_n)`: a basis of `E[2]` at `n = 1`, lifted along multiplication
by `2`. -/
def tvec : ∀ n : ℕ, Fin 2 → Lev ℚ S E n
  | 0 => 0
  | 1 => lev1Basis
  | n + 2 => fun j => (transLev_surjective (n + 1) (tvec (n + 1) j)).choose

theorem transLev_tvec : ∀ (n : ℕ) (j : Fin 2),
    transLev ℚ S E n (tvec (n + 1) j) = tvec n j
  | 0, _ => Subsingleton.elim _ _
  | n + 1, j => (transLev_surjective (n + 1) (tvec (n + 1) j)).choose_spec

theorem tvec_one (j : Fin 2) : tvec (S := S) (E := E) 1 j = lev1Basis j := rfl

theorem two_pow_nsmul_tvec (n : ℕ) (j : Fin 2) :
    (2 ^ n : ℕ) • ((tvec (S := S) (E := E) (n + 1) j : Lev ℚ S E (n + 1)) : Pt ℚ S E) =
      ((tvec 1 j : Lev ℚ S E 1) : Pt ℚ S E) := by
  induction n with
  | zero => rw [pow_zero, one_nsmul]
  | succ n ih =>
    rw [pow_succ, ← smul_smul, ← coe_transLev, transLev_tvec, ih]

/-- `(a_j) ↦ Σ_j a_j P_j^{(n)}`, `(ℤ/2^n)² → E[2^n]`. -/
def tphi (n : ℕ) : (Fin 2 → ZMod (2 ^ n)) →+ Lev ℚ S E n where
  toFun c := ∑ j, (c j).val • tvec n j
  map_zero' := by simp
  map_add' c d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, ZMod.val_add, nsmul_mod_eq (two_pow_nsmul_lev' _), add_nsmul]

theorem tphi_apply (n : ℕ) (c : Fin 2 → ZMod (2 ^ n)) :
    tphi (S := S) (E := E) n c = ∑ j, (c j).val • tvec n j :=
  rfl

theorem transLev_tphi (n : ℕ) (c : Fin 2 → ZMod (2 ^ (n + 1))) :
    transLev ℚ S E n (tphi (n + 1) c) =
      tphi n (fun j => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) (c j)) := by
  rw [tphi_apply, tphi_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, transLev_tvec, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
    nsmul_mod_eq (two_pow_nsmul_lev' _)]

theorem tphi_surjective : ∀ n : ℕ, Function.Surjective (tphi (S := S) (E := E) n)
  | 0 => fun _ => ⟨0, Subsingleton.elim _ _⟩
  | n + 1 => fun R => by
    obtain ⟨c, hc⟩ := tphi_surjective n (transLev ℚ S E n R)
    let c' : Fin 2 → ZMod (2 ^ (n + 1)) := fun j => ((c j).val : ZMod (2 ^ (n + 1)))
    have hc' : (fun j => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) (c' j)) = c :=
      funext fun j => by rw [map_natCast, ZMod.natCast_zmod_val]
    have hD : transLev ℚ S E n (R - tphi (n + 1) c') = 0 := by
      rw [map_sub, transLev_tphi, hc', hc, sub_self]
    have h2 : (2 ^ 1 : ℕ) • ((R - tphi (n + 1) c' : Lev ℚ S E (n + 1)) : Pt ℚ S E) = 0 := by
      have h := congrArg Subtype.val hD
      rw [coe_transLev] at h
      exact h
    let D1 : Lev ℚ S E 1 := ⟨((R - tphi (n + 1) c' : Lev ℚ S E (n + 1)) : Pt ℚ S E),
      (mem_lev_iff _).mpr h2⟩
    let e := (lev1Basis (S := S) (E := E)).repr D1
    have hD1 : tphi (n + 1) (fun j => (((e j).val * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) =
        R - tphi (n + 1) c' := by
      apply Subtype.ext
      have hexp := congrArg Subtype.val (lev1_expand D1)
      change _ = ((D1 : Lev ℚ S E 1) : Pt ℚ S E)
      rw [hexp, tphi_apply, AddSubgroup.val_finsetSum, AddSubgroup.val_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, ZMod.val_natCast,
        nsmul_mod_eq (two_pow_nsmul_lev _), mul_smul, two_pow_nsmul_tvec, tvec_one]
    exact ⟨c' + fun j => (((e j).val * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))), by
      rw [map_add, hD1, add_sub_cancel]⟩

theorem tphi_bijective (n : ℕ) : Function.Bijective (tphi (S := S) (E := E) n) :=
  (tphi_surjective n).bijective_of_nat_card_le (by
    rw [card_lev, Nat.card_fun, Nat.card_zmod, Nat.card_fin])

/-- **The leaf `SilvermanIII_6_4b_twoPower` holds under `HasFullTwoTorsion`.** -/
theorem silvermanIII_6_4b_twoPower_of_full [E.IsElliptic] : SilvermanIII_6_4b_twoPower E S := by
  refine ⟨fun n => (AddEquiv.ofBijective (tphi n) (tphi_bijective n)).symm, fun i P => ?_⟩
  obtain ⟨c, rfl⟩ := tphi_surjective (i + 1) P
  have key : ∀ (n : ℕ) (d : Fin 2 → ZMod (2 ^ n)),
      (AddEquiv.ofBijective (tphi (S := S) (E := E) n) (tphi_bijective n)).symm (tphi n d) = d :=
    fun n d => (AddEquiv.ofBijective _ (tphi_bijective n)).symm_apply_apply d
  rw [transLev_tphi, key, key]

end ZInQ.Contrib.MsAppEPerfect
