import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneTrOfCount
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneDetRank
import ZInQKernel.Contrib.RC53Assist.DetDegree.Reduction

/-!
# App E, rows 6–8 bridge: rows 6 (`hDegG`) and 7 (`hCountG`) from main's Frobenius determinant form

For an integral model `W` with `Δ(W) ≠ 0` and any `S`:

* `milneAV191Count_of_ne : MilneAV191Count W S` (row 7, Milne AV 19.1(b) at `g = 1`, `m = 1`:
  `det(1 − φ | T₂Ẽ_p) = #Ẽ_p(𝔽_p)`);
* `milneEC2Deg46Frob_of_ne : MilneEC2Deg46Frob W S` (row 6, Milne EC (46) with 9.1(a):
  `det(φ | T₂Ẽ_p) = p`).

Source: main's `RC53Assist.DetDegree.frobeniusTateDetFormOne_proved`, i.e. for an elliptic curve
`Et` over `𝔽_p`, `ℓ ≠ p` and every integer `n`, `det(1 − n π | T_ℓ Et) = 1 − a n + p n²` with
`a = p + 1 − #Et(𝔽_p)`, taken at `Et = W mod p` and `ℓ = 2` (here `p ∉ S ∋ 2`, so `p ≠ 2`).
App E's Frobenius endomorphism of `T₂Ẽ_p` is main's `frobTate` (`ellRedTateFrobEndo_eq_frobTate`,
through App E's `ellRedTateFrobEndo_eq_aut`). Row 7 is the case `n = 1`; row 6 follows from the
cases `n = ±1` on a basis of the rank-two module `T₂Ẽ_p` (App E's `ellRedTate_free`,
`ellRedTate_finite`, `finrank_ellRedTate`; main's `ModularWeil.trace_det_of_detFormOne`).
-/

namespace ZInQ.Manuscript.RC.Even.Rows68

open ZInQ.Manuscript.RC.Even

attribute [local instance] Nat.fact_prime_two

section

attribute [local instance] ellRedFbarDecEq

/-- An integral model with nonzero discriminant is elliptic over `ℚ`. -/
theorem isElliptic_map_rat (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    (W.map (Int.castRingHom ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, eq_intCast]
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hΔ)

/-- App E's Frobenius endomorphism of `T₂Ẽ_p` is main's `frobTate` at `Et = W mod p`, `ℓ = 2`. -/
theorem ellRedTateFrobEndo_eq_frobTate (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    ellRedTateFrobEndo W p =
      ZInQ.Contrib.CloudB3RC53.ModularWeil.frobTate p (ellRedCurve W p) 2 := by
  have h : (ellRedFrobAut p).toAlgHom = FiniteField.frobeniusAlgHom (ZMod p) (ellRedFbar p) := by
    refine AlgHom.ext fun x => ?_
    show ellRedFrobAut p x = _
    rw [ellRedFrobAut_apply, FiniteField.frobeniusAlgHom_apply, ZMod.card]
  rw [ellRedTateFrobEndo_eq_aut, ellRedTateFrobAut, ellRedFrobAutPt, h]
  rfl

/-- Main's determinant form, at `Et = W mod p` and `ℓ = 2`, for App E's `T₂φ`. -/
theorem det_one_sub_ellRedTateFrobEndo (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hE : (ellRedCurve W p).IsElliptic) (hp2 : 2 ≠ p) (n : ℤ) :
    LinearMap.det ((1 : Module.End ℤ_[2] (ellRedTate W p)) - (n : ℤ_[2]) • ellRedTateFrobEndo W p) =
      1 - (((p : ℤ) + 1 - (ellReductionCount W p : ℤ) : ℤ) : ℤ_[2]) * n + (p : ℤ_[2]) * n ^ 2 := by
  rw [ellRedTateFrobEndo_eq_frobTate]
  exact ZInQ.Contrib.RC53Assist.DetDegree.frobeniusTateDetFormOne_proved p (ellRedCurve W p) hE 2
    hp2 n

/-- **Row 7 of App E v2.14.1, PROVED** (Milne AV 19.1(b) at `g = 1`, `m = 1`, `l = 2`):
`det(1 − φ | T₂Ẽ_p) = #Ẽ_p(𝔽_p)` for `p ∉ S ∋ 2`, for an integral model with `Δ ≠ 0`. -/
theorem milneAV191Count_of_ne (W : WeierstrassCurve ℤ) (S : Finset ℕ) (hΔ : W.Δ ≠ 0) :
    MilneAV191Count W S := by
  intro h2 hS p _ hpS
  have : (W.map (Int.castRingHom ℚ)).IsElliptic := isElliptic_map_rat W hΔ
  have hE : (ellRedCurve W p).IsElliptic := ellRedCurve_isElliptic W p (hS p Fact.out hpS)
  have hp2 : 2 ≠ p := fun h => hpS (h ▸ h2)
  have h := det_one_sub_ellRedTateFrobEndo W p hE hp2 1
  have e1 : (LinearMap.id : ellRedTate W p →ₗ[ℤ_[2]] ellRedTate W p) - ellRedTateFrobEndo W p =
      (1 : Module.End ℤ_[2] (ellRedTate W p)) - ((1 : ℤ) : ℤ_[2]) • ellRedTateFrobEndo W p := by
    rw [Int.cast_one, one_smul]
    rfl
  rw [e1, h]
  push_cast
  ring

/-- **Row 6 of App E v2.14.1, PROVED** (Milne EC (46) with 9.1(a), `ℓ = 2`):
`det(φ | T₂Ẽ_p) = p` for `p ∉ S ∋ 2`, for an integral model with `Δ ≠ 0`. -/
theorem milneEC2Deg46Frob_of_ne (W : WeierstrassCurve ℤ) (S : Finset ℕ) (hΔ : W.Δ ≠ 0) :
    MilneEC2Deg46Frob W S := by
  intro h2 hS p _ hpS
  have : (W.map (Int.castRingHom ℚ)).IsElliptic := isElliptic_map_rat W hΔ
  have hv := hS p Fact.out hpS
  have hE : (ellRedCurve W p).IsElliptic := ellRedCurve_isElliptic W p hv
  have hp2 : 2 ≠ p := fun h => hpS (h ▸ h2)
  have : Module.Free ℤ_[2] (ellRedTate W p) := ellRedTate_free W p hp2.symm hv
  have : Module.Finite ℤ_[2] (ellRedTate W p) := ellRedTate_finite W p hp2.symm hv
  have hrk : Module.finrank ℤ_[2] (ellRedTate W p) = 2 := finrank_ellRedTate W p hp2.symm hv
  let b := Module.finBasisOfFinrankEq ℤ_[2] (ellRedTate W p) hrk
  have hn : ∀ n : ℤ,
      Matrix.det (1 - (n : ℤ_[2]) • LinearMap.toMatrix b b (ellRedTateFrobEndo W p)) =
      1 - (((p : ℤ) + 1 - (ellReductionCount W p : ℤ) : ℤ) : ℤ_[2]) * n + (p : ℤ_[2]) * n ^ 2 := by
    intro n
    have hm : (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) -
        (n : ℤ_[2]) • LinearMap.toMatrix b b (ellRedTateFrobEndo W p) =
        LinearMap.toMatrix b b
          ((1 : Module.End ℤ_[2] (ellRedTate W p)) - (n : ℤ_[2]) • ellRedTateFrobEndo W p) := by
      rw [map_sub, map_smul, LinearMap.toMatrix_one]
    rw [hm, LinearMap.det_toMatrix]
    exact det_one_sub_ellRedTateFrobEndo W p hE hp2 n
  have key := (ZInQ.Contrib.CloudB3RC53.ModularWeil.trace_det_of_detFormOne _ _ _ hn).2
  rw [LinearMap.det_toMatrix] at key
  exact key

end

end ZInQ.Manuscript.RC.Even.Rows68
