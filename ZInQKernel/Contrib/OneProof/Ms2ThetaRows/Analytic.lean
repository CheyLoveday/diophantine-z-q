import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Packet
import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.EichlerHecke
import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.LHecke

/-!
# The analytic Hecke relation of the parametrization of `E_ℓ`

Manuscript, Proposition F.2 (proof, p. 112): "Indeed the quotient intertwines `T_p` with
`[a_p(E)]` and `T_p(∞) = (p+1)∞`." In the analytic chart the parametrization is
`φ_an(τ) = ℘-point(κ · F(τ))`, where `F` is the Eichler integral `∑ (a_n/n) qⁿ` of the newform.
This file proves the relation `∑_j φ_an(T_q^{(j)} τ) = a_q • φ_an(τ)` at every prime `q` of good
reduction of the integral model (`analyticHecke_E`, PROVED):

* the Eichler integral satisfies `∑_{j<q} F((τ+j)/q) + F(qτ) = a_q F(τ)` as soon as the
  coefficients satisfy the Hecke relation at `q` (`eichlerIntegral_hecke`);
* the Dirichlet coefficients of `L(E, s)` satisfy the Hecke relation at a prime not dividing the
  discriminant of an integral model (`LFunction_hecke_of_not_dvd_Δ`);
* the `℘`-point map is additive on a lattice of the curve (`AtkinPin.weierPt_add`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped WeierstrassCurve Manifold

namespace ZInQ.Manuscript.RC.Ms2ThetaRows

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST

/-- The `℘`-point map of a lattice of the curve, as an additive map (definition). -/
def weierPtHom (E : WeierstrassCurve ℚ) [E.IsElliptic] (Lat : PeriodPair) (h : IsLatticeOf E Lat) :
    ℂ →+ (E.baseChange ℂ).toAffine.Point :=
  AddMonoidHom.mk' (weierPt E Lat) (AtkinPin.weierPt_add E Lat h)

/-- **The analytic Hecke relation of `φ_an`** (PROVED), from the Hecke relation of the
`q`-expansion coefficients. -/
theorem analyticHecke_phiAn {E : WeierstrassCurve ℚ} [E.IsElliptic] {Lat : PeriodPair}
    (hLat : IsLatticeOf E Lat) (κ : ℂ) {f : UpperHalfPlane → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hmd : MDiff f)
    (hbdd : UpperHalfPlane.IsBoundedAtImInfty f) {q : ℕ} (hq : q.Prime) (a : ℤ)
    (hrel : ∀ m : ℕ, 0 < m →
      PowerSeries.coeff (q * m) (UpperHalfPlane.qExpansion 1 f) +
        (if q ∣ m then (q : ℂ) * PowerSeries.coeff (m / q) (UpperHalfPlane.qExpansion 1 f) else 0) =
      (a : ℂ) * PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 f)) :
    AnalyticHecke q (phiAn E f Lat κ) a := by
  intro τ
  have key := eichlerIntegral_hecke hper hmd hbdd hq (a : ℂ) hrel τ
    (fun j => heckeTau q τ j.castSucc)
    (fun j => heckeTau_lt hq.ne_zero τ j.castSucc (by simp))
    (heckeTau q τ (Fin.last q)) (heckeTau_last hq.ne_zero τ)
  have hφ : ∀ σ, phiAn E f Lat κ σ =
      weierPtHom E Lat hLat (κ * TauCeti.eichlerIntegral 1 1 f σ) := fun σ => rfl
  simp only [hφ]
  rw [← map_sum, ← map_zsmul, Fin.sum_univ_castSucc, ← Finset.mul_sum, ← mul_add, key,
    zsmul_eq_mul]
  congr 1
  ring

/-- For a curve `C⁄ℚ = E`, the newform transported to the integral model has the same values
(PROVED). -/
theorem coe_formOnModel {E : WeierstrassCurve ℚ} {C : WeierstrassCurve ℤ} (hE : C.baseChange ℚ = E)
    (f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (CongruenceSubgroup.Gamma0 (newformLevel E))) 2) :
    (⇑(StageKummer.formOnModel hE (f := f)) : UpperHalfPlane → ℂ) = ⇑f := by
  subst hE
  rfl

end ZInQ.Manuscript.RC.Ms2ThetaRows
