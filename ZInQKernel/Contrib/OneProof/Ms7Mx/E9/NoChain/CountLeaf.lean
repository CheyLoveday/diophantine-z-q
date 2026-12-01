import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.MattuckStaged

/-!
# The local Kummer count from Milne ADT I, Lemma 3.3

Manuscript `diophantine_zq.tex`, the local count of Lemma `ex:limits-residual-bound`
(tex 4551–4556): `#E(K_w)/2E(K_w) = 2^{2+d_w}` with `d_w = [K_w : ℚ₂]` for `w ∣ 2` and `d_w = 0`
otherwise (Mattuck).

The route of this lane consumes only the COUNT, not the structure of `E(K)`. The count is printed
directly:

* `MilneADT_I_3_3_count` (a proposition, the printed leaf): Milne, *Arithmetic Duality Theorems*,
  2nd ed., Ch. I, Lemma 3.3, p. 41, for an elliptic curve: for `K/ℚ_p` finite, `E/K` elliptic and
  `n ≥ 1`, `#E(K)/nE(K) = #E(K)[n] · (R : nR)` with `R` the ring of integers of `K`. The print
  proves it at odd `p` (Lutz, Thm I/II) and at `p = 2` by citation (Mattuck; Tate).
* `index_dbl_of_count`, `index_dbl_of_count_two`, `index_dbl_of_count_odd` (PROVED from the leaf):
  the case `n = 2`, with `(R : 2R) = #(ℤ_p/2)^{[K : ℚ_p]}`;
* **`localKummerCount_of_count`** (PROVED from the leaf): the local Kummer count at a place of a
  number field, the tree's `MattuckCount.localKummerCount_of_silverman` with this leaf.

Kinds: one named printed proposition, PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.GenuineInst
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (twoDeg twoDeg_of_not_mem
  two_not_mem_of_odd)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount (dblA torsTwo
  index_dbl_integralClosure index_dbl_padicInt_two index_dbl_padicInt_odd)

/-- **Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Lemma 3.3, p. 41** (for an elliptic
curve, `dim A = 1`): for a finite extension `K/ℚ_p`, an elliptic curve `E/K` and `n ≥ 1`,
`[E(K)^{(n)}] / [E(K)_n] = (R : nR)`, i.e. `#E(K)/nE(K) = #E(K)[n] · (R : nR)`, where `R` is the
ring of integers of `K` (the integral closure of `ℤ_p` in `K`). The print proves it at odd `p` and
by citation at `p = 2`. Kind: definition (a proposition; a named printed leaf, not an axiom). -/
def MilneADT_I_3_3_count : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [DecidableEq K] [Algebra ℚ_[p] K]
    [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (n : ℕ), 1 ≤ n →
    ((nsmulAddMonoidHom (α := E.toAffine.Point) n).range).index =
      Nat.card ((nsmulAddMonoidHom (α := E.toAffine.Point) n).ker) *
        ((nsmulAddMonoidHom (α := integralClosure ℤ_[p] K) n).range).index

section Count

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [DecidableEq K] [Algebra ℚ_[p] K]
  [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- **`#E(K)/2E(K) = #E(K)[2] · #(ℤ_p/2)^{[K : ℚ_p]}`** (the leaf at `n = 2`). Kind: PROVED from
`MilneADT_I_3_3_count`. -/
theorem index_dbl_of_count (hC : MilneADT_I_3_3_count) (E : WeierstrassCurve K) [E.IsElliptic] :
    (dblA E.toAffine.Point).index =
      Nat.card (torsTwo E.toAffine.Point) * (dblA ℤ_[p]).index ^ Module.finrank ℚ_[p] K := by
  have h := hC p K E 2 (by norm_num)
  rw [← index_dbl_integralClosure p K]
  exact h

/-- **At `p = 2`: `#E(K)/2E(K) = #E(K)[2] · 2^{[K : ℚ₂]}`**. Kind: PROVED from
`MilneADT_I_3_3_count`. -/
theorem index_dbl_of_count_two {K : Type} [Field K] [DecidableEq K] [Algebra ℚ_[2] K]
    [Algebra ℤ_[2] K] [IsScalarTower ℤ_[2] ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
    (hC : MilneADT_I_3_3_count) (E : WeierstrassCurve K) [E.IsElliptic] :
    (dblA E.toAffine.Point).index =
      Nat.card (torsTwo E.toAffine.Point) * 2 ^ Module.finrank ℚ_[2] K := by
  rw [index_dbl_of_count (p := 2) hC E, index_dbl_padicInt_two]

/-- **At odd `p`: `#E(K)/2E(K) = #E(K)[2]`**. Kind: PROVED from `MilneADT_I_3_3_count`. -/
theorem index_dbl_of_count_odd (hp : p ≠ 2) (hC : MilneADT_I_3_3_count) (E : WeierstrassCurve K)
    [E.IsElliptic] :
    (dblA E.toAffine.Point).index = Nat.card (torsTwo E.toAffine.Point) := by
  rw [index_dbl_of_count (p := p) hC E, index_dbl_padicInt_odd hp, one_pow, mul_one]

end Count

/-- **The count over a finite extension of `ℚ₂`**: `#B(F)/2B(F) = 2^{2+[F : ℚ₂]}` when
`#B(F)[2] = 4`. Kind: PROVED from `MilneADT_I_3_3_count`. -/
theorem index_dbl_padic_two_count (hC : MilneADT_I_3_3_count) {F : Type} [Field F]
    [DecidableEq F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] (B : WeierstrassCurve F)
    [B.IsElliptic] (h4 : Nat.card (torsTwo B.toAffine.Point) = 4) :
    (dblA B.toAffine.Point).index = 2 ^ (2 + Module.finrank ℚ_[2] F) := by
  let _ : Algebra ℤ_[2] F := ((algebraMap ℚ_[2] F).comp (algebraMap ℤ_[2] ℚ_[2])).toAlgebra
  have : IsScalarTower ℤ_[2] ℚ_[2] F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [index_dbl_of_count_two hC B, h4, pow_add]
  rfl

/-- **The count over a finite extension of `ℚ_p`, `p` odd**: `#B(F)/2B(F) = #B(F)[2] = 4`.
Kind: PROVED from `MilneADT_I_3_3_count`. -/
theorem index_dbl_padic_odd_count (hC : MilneADT_I_3_3_count) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {F : Type} [Field F] [DecidableEq F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (B : WeierstrassCurve F) [B.IsElliptic] (h4 : Nat.card (torsTwo B.toAffine.Point) = 4) :
    (dblA B.toAffine.Point).index = 2 ^ (2 + 0) := by
  let _ : Algebra ℤ_[p] F := ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [index_dbl_of_count_odd hp hC B, h4]
  rfl

/-- **The count over a finite extension of `ℚ_p`**: `#B(F)/2B(F) = 2^{2+d}` when `#B(F)[2] = 4`.
Kind: PROVED from `MilneADT_I_3_3_count`. -/
theorem index_dbl_padic_count (hC : MilneADT_I_3_3_count) (p : ℕ) [Fact p.Prime] {F : Type}
    [Field F] [DecidableEq F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (B : WeierstrassCurve F) [B.IsElliptic] (h4 : Nat.card (torsTwo B.toAffine.Point) = 4)
    {d : ℕ} (hd2 : p = 2 → Module.finrank ℚ_[p] F = d) (hdo : p ≠ 2 → d = 0) :
    (dblA B.toAffine.Point).index = 2 ^ (2 + d) := by
  by_cases hp2 : p = 2
  · have hd := hd2 hp2
    subst hp2
    rw [← hd]
    exact index_dbl_padic_two_count hC B h4
  · rw [hdo hp2]
    exact index_dbl_padic_odd_count hC hp2 B h4

open scoped Classical in
/-- **The local Kummer count at a place `v` of a number field** (tex 4551–4556): for an elliptic
curve `B` over `K_v` with `#B(K_v)[2] = 4`, `#B(K_v)/2B(K_v) = 2^{2+d_v}`. Kind: PROVED from
`MilneADT_I_3_3_count`. -/
theorem localKummerCount_of_count (hC : MilneADT_I_3_3_count) {K : Type} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (B : WeierstrassCurve (v.adicCompletion K))
    [B.IsElliptic] (h4 : Nat.card (torsTwo B.toAffine.Point) = 4) :
    ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree.LocalKummerCount B (twoDeg v) := by
  obtain ⟨p, hp, hP⟩ := exists_primesAbove v
  let pp : Nat.Primes := ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  have hlo := placeOf_liesOver K pp v.asIdeal hP
  let _ : Algebra ℚ_[p] (v.adicCompletion K) := qpAlg K pp (placeOf K pp.2.ne_zero v.asIdeal hP)
  have hfd : FiniteDimensional ℚ_[p] (v.adicCompletion K) := qp_finiteDimensional K pp v.asIdeal hP
  have hpv := (natCast_mem_asIdeal_iff K hp v).mpr hP
  unfold ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree.LocalKummerCount
  change (dblA B.toAffine.Point).index = _
  refine index_dbl_padic_count hC p B h4 (fun hp2 => ?_) (fun hp2 => ?_)
  · have h2v : (2 : 𝓞 K) ∈ v.asIdeal := by
      subst hp2
      simpa using hpv
    unfold twoDeg
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2v)]
    exact finrank_qp K pp (placeOf K pp.2.ne_zero v.asIdeal hP)
  · exact twoDeg_of_not_mem (two_not_mem_of_odd hp hp2 v hpv)

end ZInQ.Contrib.OneProof.Ms7Mx.E9
