import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.SmithIso
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.Smith

/-!
# Clearing construction, B3: the budget on the source itself

`BudgetSrc C dK hK cE tK` states the (5.7) budget on the cohomology `Hc1`, `Hc2`, `Hc3` of the
central old complex of the limit complex `C` itself (its three central differentials over `ℤ₂`),
with the rank count in the form `m0 + m1 + m2 ≤ dK + 5`. It mentions no Smith data.

`fixedFieldBudget_rebase_iff`: for any Smith data of the limit of a source `S`, the budget
`E3Gap_fixedFieldBudget` of the re-based model is equivalent to `BudgetSrc` of the limit of `S`.
The constant bases of the Smith data conjugate the central old complex of `C` into the central
Smith form (`sd_eq`), which identifies the cohomology (`conjSF1`–`conjSF3`); the Smith form's
cohomology is the tree's `centralH` (`smithH1`–`smithH3`, `hEquivCongr`). Lengths, ranks and
exactness are unchanged under linear equivalences (`budgetInputsAt_iff_budgetSrc`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup SmithBlocks)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Contrib.CloudB3RC53.RankCounts.SmithCx
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3

section Central

variable {b : ℕ} (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))

/-- The central old differential `d⁰` over `ℤ₂`. -/
abbrev cd0 : Matrix C.D1 (Fin C.m0) ℤ_[2] := C.c0.map (φc b)
/-- The central old differential `d¹` over `ℤ₂`. -/
abbrev cd1 : Matrix C.D2 C.D1 ℤ_[2] := C.P.map (φc b)
/-- The central old differential `d²` over `ℤ₂`. -/
abbrev cd2 : Matrix (Fin C.m2) C.D2 ℤ_[2] := C.U.map (φc b)

/-- `H¹` of the central old complex. -/
abbrev Hc1 : Type := HomAt (Matrix.toLin' (cd0 C)) (Matrix.toLin' (cd1 C))
/-- `H²` of the central old complex. -/
abbrev Hc2 : Type := HomAt (Matrix.toLin' (cd1 C)) (Matrix.toLin' (cd2 C))
/-- `H³` of the central old complex. -/
abbrev Hc3 : Type :=
  HomAt (Matrix.toLin' (cd2 C)) (0 : (Fin C.m2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))

/-- **The budget on the source itself**: the (5.7) counts (tex 5355–5392, the counts of the tree's
`BudgetInputsAt`) on the cohomology of the central old complex of `C`, with the rank count in the
form `m0 + m1 + m2 ≤ dK + 5`. No Smith data enters. -/
def BudgetSrc (dK hK cE tK : ℕ) : Prop :=
  ∃ (_ : C.m0 + C.m1 + C.m2 ≤ dK + 5)
    (H1C H2C J H3C : Type) (_ : AddCommGroup H1C) (_ : Module ℤ_[2] H1C) (_ : AddCommGroup H2C)
    (_ : Module ℤ_[2] H2C) (_ : AddCommGroup J) (_ : Module ℤ_[2] J) (_ : AddCommGroup H3C)
    (_ : Module ℤ_[2] H3C)
    (_ : Hc1 C ≃ₗ[ℤ_[2]] H1C)
    (i : H2C →ₗ[ℤ_[2]] Hc2 C) (j : Hc2 C →ₗ[ℤ_[2]] J)
    (δ : J →ₗ[ℤ_[2]] H3C) (l : H3C →ₗ[ℤ_[2]] Hc3 C),
    (Function.Injective i ∧ Function.Exact i j ∧ Function.Exact j δ ∧ Function.Exact δ l ∧
      Function.Surjective l) ∧
    Module.length ℤ_[2] (Submodule.torsion ℤ_[2] H1C) = tK ∧ Module.length ℤ_[2] H3C = tK ∧
    Module.length ℤ_[2] (Submodule.torsion ℤ_[2] H2C) = hK ∧ Module.length ℤ_[2] J ≤ 2 * cE ∧
    Module.finrank ℤ_[2] H1C = 1 ∧ Module.finrank ℤ_[2] H2C = 1

end Central

section Exact

variable {R : Type*} [CommRing R] {H2 M2 M2' J H3 M3 M3' : Type*}
  [AddCommGroup H2] [Module R H2] [AddCommGroup M2] [Module R M2] [AddCommGroup M2'] [Module R M2']
  [AddCommGroup J] [Module R J] [AddCommGroup H3] [Module R H3] [AddCommGroup M3] [Module R M3]
  [AddCommGroup M3'] [Module R M3']

/-- The exactness pattern of the (5.7) counts is carried along linear equivalences of the middle
terms. -/
theorem five_conj (ψ2 : M2 ≃ₗ[R] M2') (ψ3 : M3 ≃ₗ[R] M3') {i : H2 →ₗ[R] M2} {j : M2 →ₗ[R] J}
    {δ : J →ₗ[R] H3} {l : H3 →ₗ[R] M3}
    (h : Function.Injective i ∧ Function.Exact i j ∧ Function.Exact j δ ∧ Function.Exact δ l ∧
      Function.Surjective l) :
    Function.Injective (ψ2.toLinearMap ∘ₗ i) ∧
      Function.Exact (ψ2.toLinearMap ∘ₗ i) (j ∘ₗ ψ2.symm.toLinearMap) ∧
      Function.Exact (j ∘ₗ ψ2.symm.toLinearMap) δ ∧ Function.Exact δ (ψ3.toLinearMap ∘ₗ l) ∧
      Function.Surjective (ψ3.toLinearMap ∘ₗ l) := by
  obtain ⟨hi, hij, hjδ, hδl, hl⟩ := h
  refine ⟨ψ2.injective.comp hi, fun y => ?_, fun y => ?_, fun y => ?_, ψ3.surjective.comp hl⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hij (ψ2.symm y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by simp [hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, by rw [← hx]; simp⟩
  · rw [hjδ y]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨ψ2 x, by simp [hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨ψ2.symm x, hx⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, hδl y]

end Exact

section Transfer

/-- **The budget at Smith blocks is the budget on the source**, given linear equivalences of the
cohomology and the rank count. -/
theorem budgetInputsAt_iff_budgetSrc {S : Type} [CommRing S] (B : SmithBlocks S OO) {b : ℕ}
    (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))) {dK hK cE tK : ℕ}
    (ψ1 : Hc1 C ≃ₗ[ℤ_[2]] centralH B fr₀ 1) (ψ2 : Hc2 C ≃ₗ[ℤ_[2]] centralH B fr₀ 2)
    (ψ3 : Hc3 C ≃ₗ[ℤ_[2]] centralH B fr₀ 3)
    (hrank : ∑ k : Fin 4, Module.finrank ℤ_[2] (centralCx B fr₀ k) ≤ 2 * dK + 12 ↔
      C.m0 + C.m1 + C.m2 ≤ dK + 5) :
    BudgetInputsAt B fr₀ dK hK cE tK ↔ BudgetSrc C dK hK cE tK := by
  constructor
  · rintro ⟨hr, H1C, H2C, J, H3C, a1, a2, a3, a4, a5, a6, a7, a8, e, i, j, δ, l, h5, ht1, ht3,
      hh, hJ, hr1, hr2⟩
    exact ⟨hrank.mp hr, H1C, H2C, J, H3C, a1, a2, a3, a4, a5, a6, a7, a8, ψ1.trans e,
      ψ2.symm.toLinearMap ∘ₗ i, j ∘ₗ ψ2.symm.symm.toLinearMap, δ, ψ3.symm.toLinearMap ∘ₗ l,
      five_conj ψ2.symm ψ3.symm h5, ht1, ht3, hh, hJ, hr1, hr2⟩
  · rintro ⟨hr, H1C, H2C, J, H3C, a1, a2, a3, a4, a5, a6, a7, a8, e, i, j, δ, l, h5, ht1, ht3,
      hh, hJ, hr1, hr2⟩
    exact ⟨hrank.mpr hr, H1C, H2C, J, H3C, a1, a2, a3, a4, a5, a6, a7, a8, ψ1.symm.trans e,
      ψ2.toLinearMap ∘ₗ i, j ∘ₗ ψ2.symm.toLinearMap, δ, ψ3.toLinearMap ∘ₗ l,
      five_conj ψ2 ψ3 h5, ht1, ht3, hh, hJ, hr1, hr2⟩

/-- The same, for Smith blocks with three disk degrees of sizes `m0, m1, m2` and entries
`s0, s1, s2`, given the cohomology of `C` as that of the padded Smith complex. -/
theorem budgetInputsAt_iff_of_blocks {S : Type} [CommRing S] (B : SmithBlocks S OO) {b : ℕ}
    (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))) (s0 : Fin C.m0 → ℤ_[2])
    (s1 : Fin C.m1 → ℤ_[2]) (s2 : Fin C.m2 → ℤ_[2]) (hn : B.n = 3)
    (hm : ∀ i, B.m i = dpad C.m0 C.m1 C.m2 i)
    (hs : ∀ i j, B.s i j = spad s0 s1 s2 i (Fin.cast (hm i) j))
    (φ1 : Hc1 C ≃ₗ[ℤ_[2]] H (f := fr₀) (spad s0 s1 s2) 1)
    (φ2 : Hc2 C ≃ₗ[ℤ_[2]] H (f := fr₀) (spad s0 s1 s2) 2)
    (φ3 : Hc3 C ≃ₗ[ℤ_[2]] H (f := fr₀) (spad s0 s1 s2) 3) {dK hK cE tK : ℕ} :
    BudgetInputsAt B fr₀ dK hK cE tK ↔ BudgetSrc C dK hK cE tK := by
  have hd : dpad C.m0 C.m1 C.m2 = dd B := by
    funext i
    unfold dd
    rw [hn]
    rcases i with _ | _ | _ | n
    · simp [hm]
    · simp [hm]
    · simp [hm]
    · simp [dpad]
  have hσ : ∀ i (j : Fin (dpad C.m0 C.m1 C.m2 i)),
      spad s0 s1 s2 i j = σ B i (Fin.cast (congrFun hd i) j) := by
    intro i j
    have hi : i < B.n := by
      rw [hn]
      rcases i with _ | _ | _ | n
      · norm_num
      · norm_num
      · norm_num
      · exact j.elim0
    unfold σ
    rw [dite_eq_left_of_eq_true (eq_true hi), hs]
    congr 1
  have hamp : ∀ i, 3 ≤ i → i < B.n → B.m i = 0 := fun i h3 h => by omega
  have hsum := sum_finrank_centralCx B fr₀ hamp
  have hmt : B.mTot = C.m0 + C.m1 + C.m2 := by
    unfold SmithBlocks.mTot
    rw [hn, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hm 0, hm 1, hm 2]
    rfl
  have hfr : ∑ k : Fin 4, fr₀ k = 2 := by
    simp only [Fin.sum_univ_four]
    decide
  refine budgetInputsAt_iff_budgetSrc B C (φ1.trans (hEquivCongr hd hσ 1))
    (φ2.trans (hEquivCongr hd hσ 2)) (φ3.trans (hEquivCongr hd hσ 3)) ?_
  rw [hsum, hfr, hmt]
  omega

end Transfer

section Conj

variable {b : ℕ} {C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))}
  {hY0 : C.Y.map (augR b) = 0} {hT0 : C.T.map (augR b) = 0} (D : ClrSmithData C hY0 hT0)

/-- The central Smith form `d⁰` of the data, over the index types of `C`. -/
def sd0 : Matrix C.D1 (Fin C.m0) ℤ_[2] := (smithForm C.m0 C.m1 C.m2 D.s0 D.s1 D.s2).d0
/-- The central Smith form `d¹` of the data, over the index types of `C`. -/
def sd1 : Matrix C.D2 C.D1 ℤ_[2] := (smithForm C.m0 C.m1 C.m2 D.s0 D.s1 D.s2).d1
/-- The central Smith form `d²` of the data, over the index types of `C`. -/
def sd2 : Matrix (Fin C.m2) C.D2 ℤ_[2] := (smithForm C.m0 C.m1 C.m2 D.s0 D.s1 D.s2).d2

/-- **The constant bases conjugate the central old complex into the Smith form.** -/
theorem sd_eq :
    sd0 D = D.g1 * cd0 C * D.h0 ∧ sd1 D = D.g2 * cd1 C * D.h1 ∧
      sd2 D = D.g3 * cd2 C * D.h2 := by
  have hc := D.full
  unfold CentralFullAt at hc
  rw [old_d0_central, old_d1_central, old_d2_central] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  exact ⟨h0.symm.trans (map_φc_triple D.g1 C.c0 D.h0),
    h1.symm.trans (map_φc_triple D.g2 C.P D.h1), h2.symm.trans (map_φc_triple D.g3 C.U D.h2)⟩

theorem sq0 : sd0 D * D.g0 = D.g1 * cd0 C := by
  rw [(sd_eq D).1, Matrix.mul_assoc, D.e0', Matrix.mul_one]

theorem sq1 : sd1 D * D.g1 = D.g2 * cd1 C := by
  rw [(sd_eq D).2.1, Matrix.mul_assoc, D.e1', Matrix.mul_one]

theorem sq2 : sd2 D * D.g2 = D.g3 * cd2 C := by
  rw [(sd_eq D).2.2, Matrix.mul_assoc, D.e2', Matrix.mul_one]

/-- The constant base change in degree three, with its inverse. -/
def g3Equiv : (Fin C.m2 → ℤ_[2]) ≃ₗ[ℤ_[2]] (Fin C.m2 → ℤ_[2]) :=
  matEquiv D.g3 D.g3⁻¹ (Matrix.mul_nonsing_inv _ D.hg3) (Matrix.nonsing_inv_mul _ D.hg3)

/-- `H¹` of the central old complex is `H¹` of the Smith form. -/
def conjSF1 : Hc1 C ≃ₗ[ℤ_[2]] HomAt (Matrix.toLin' (sd0 D)) (Matrix.toLin' (sd1 D)) :=
  homAtEquiv (matEquiv D.g0 D.h0 D.e0 D.e0') (matEquiv D.g1 D.h1 D.e1 D.e1')
    (matEquiv D.g2 D.h2 D.e2 D.e2') (toLin'_square (sq0 D)) (toLin'_square (sq1 D))

/-- `H²` of the central old complex is `H²` of the Smith form. -/
def conjSF2 : Hc2 C ≃ₗ[ℤ_[2]] HomAt (Matrix.toLin' (sd1 D)) (Matrix.toLin' (sd2 D)) :=
  homAtEquiv (matEquiv D.g1 D.h1 D.e1 D.e1') (matEquiv D.g2 D.h2 D.e2 D.e2') (g3Equiv D)
    (toLin'_square (sq1 D)) (toLin'_square (sq2 D))

/-- `H³` of the central old complex is `H³` of the Smith form. -/
def conjSF3 : Hc3 C ≃ₗ[ℤ_[2]]
    HomAt (Matrix.toLin' (sd2 D)) (0 : (Fin C.m2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2])) :=
  homAtEquiv (matEquiv D.g2 D.h2 D.e2 D.e2') (g3Equiv D) (LinearEquiv.refl ℤ_[2] _)
    (toLin'_square (sq2 D)) (fun _ => rfl)

end Conj

section Rebase

variable {b : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0]
  {S : HomotopyFamilySource b (Fin 2 × N0)} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  {L : FrobeniusBlocks N0}

/-- **The budget of the re-based model is the budget on the source**, for any Smith data. -/
theorem fixedFieldBudget_rebase_iff (A : E3Gap_supportBlocks S.models U hU (Equiv.refl _) L)
    (D : ClrSmithData (familyLimit S.models U hU) A.hY0 A.hT0) {dK hK cE tK : ℕ} :
    E3Gap_fixedFieldBudget (supportBlocks_rebase A D.bases) (smithRebase A D) dK hK cE tK ↔
      BudgetSrc (familyLimit S.models U hU) dK hK cE tK := by
  unfold E3Gap_fixedFieldBudget
  refine budgetInputsAt_iff_of_blocks _ (familyLimit S.models U hU) D.s0 D.s1 D.s2 rfl
    (fun i => ?_) (fun i j => ?_) ((conjSF1 D).trans (smithH1 D.s0 D.s1 D.s2))
    ((conjSF2 D).trans (smithH2 D.s0 D.s1 D.s2)) ((conjSF3 D).trans (smithH3 D.s0 D.s1 D.s2))
  · rcases i with _ | _ | _ | n
    · exact (rfl : S.m0 = S.m0)
    · exact (rfl : S.m1 = S.m1)
    · exact (rfl : S.m2 = S.m2)
    · exact (rfl : (0 : ℕ) = 0)
  · rcases i with _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · exact j.elim0

end Rebase

end ZInQ.Contrib.OneProof.Ms7Mx.E3
