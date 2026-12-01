import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportSel
import ZInQKernel.Contrib.OneProof.Ms3Calibration.Setup
import ZInQKernel.Contrib.OneProof.Ms3Calibration.Core
import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Producer
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Pin
import ZInQKernel.Contrib.RC53Assist.CalibrationIntegral.IntegralCentralModel
import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge

/-!
# T1: the compact central complexes over isomorphic number fields

For an isomorphism `σ : K₁ ≃+* K₂` of number fields, the compact central complexes of the
genuine Kummer data `genuineKummerDataAt ℓ h m` over `K₁` and over `K₂` have isomorphic
cohomology in every degree (`trCentralEquiv`): this is `trHomologyEquiv` for an extension of `σ`
to the algebraic closures, the places above `6 h ℓ m`, and the curve identity
`σ(E_ℓ^{(h)} / K₁) = E_ℓ^{(h)} / K₂` (`trCentral_map`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain CategoryTheory
  ZInQ.Manuscript.RC53Assist.CentralKummer ZInQ.Manuscript.RC.TwistDictionary
  ZInQ.Contrib.RC53Assist.CalibrationIntegral ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

section General

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)

/-- An extension of `σ` to the algebraic closures. -/
def trTau : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂ :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure K₁) (AlgebraicClosure K₂) σ

omit [NumberField K₁] [NumberField K₂] in
theorem trTau_alg (x : K₁) : trTau σ (algebraMap K₁ (AlgebraicClosure K₁) x) =
    algebraMap K₂ (AlgebraicClosure K₂) (σ x) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ σ x

omit [NumberField K₁] [NumberField K₂] in
theorem trTwist_map (W : WeierstrassCurve K₁) (d : K₁) :
    (twistK W d).map (σ : K₁ →+* K₂) = twistK (W.map (σ : K₁ →+* K₂)) (σ d) := by
  ext <;> simp [twistK, map_div₀, map_ofNat]

theorem trBase_map (E : WeierstrassCurve ℚ) :
    (E.baseChange K₁).map (σ : K₁ →+* K₂) = E.baseChange K₂ := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg E.map (RingHom.ext_rat _ _)

variable (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] (h m : ℤ) (hℓ : 0 < ℓ) (h0 : h ≠ 0) (hm : m ≠ 0)

/-- **The central curves correspond**: `σ(E_ℓ^{(h)} / K₁) = E_ℓ^{(h)} / K₂`. -/
theorem trCentral_map :
    (centralCurve (genuineKummerDataAt (K := K₁) ℓ h m hℓ h0 hm)).map (σ : K₁ →+* K₂) =
      centralCurve (genuineKummerDataAt (K := K₂) ℓ h m hℓ h0 hm) := by
  change (twistK ((Ecurve ℓ).baseChange K₁) (h : K₁)).map (σ : K₁ →+* K₂) =
    twistK ((Ecurve ℓ).baseChange K₂) (h : K₂)
  rw [trTwist_map, trBase_map, map_intCast]

/-- **T1 for the genuine Kummer data**: the compact central complexes over `K₁` and over `K₂`
have isomorphic cohomology in every degree. -/
def trCentralEquiv (n : ℤ) :
    (compactCentralComplex (genuineKummerDataAt (K := K₁) ℓ h m hℓ h0 hm)).homology n ≃ₗ[ℤ_[2]]
      (compactCentralComplex (genuineKummerDataAt (K := K₂) ℓ h m hℓ h0 hm)).homology n :=
  (trHomologyEquiv σ (trTau σ) (trTau_alg σ) (trPlacesRel_int σ (6 * h * ℓ * m))
    (centralCurve (genuineKummerDataAt (K := K₁) ℓ h m hℓ h0 hm)) (centralFullTorsion _)
    (fun i => by
      rw [trCentral_map]
      exact centralFullTorsion _ i) n).trans
    (eqToIso (congrArg (fun C => HomologicalComplex.homology C n)
      (ZInQ.Contrib.RC53Assist.CalibrationShape.compactKummerComplex_curve_congr _ _ _
        (trCentral_map σ ℓ h m hℓ h0 hm) _
        (centralFullTorsion (genuineKummerDataAt (K := K₂) ℓ h m hℓ h0 hm))))).toLinearEquiv

end General

/-! ### The instantiation at `ℚ(√k)` -/

section Quadratic

open ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Manuscript.RC53Assist.QuadraticDescent
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ) (hℓ : 0 < ℓ)
  {F : ZInQ.Manuscript.RC.Family} (x : ZInQ.Manuscript.RC.Addr F.b) (hx0 : F.h x ≠ 0)
  (D₀ : (ℓ : ℕ) → ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (h : ℤ)
  (hkfin : W.kfin = (idxDataK D₀ kSel ℓ h).kfin) (hk : W.kfin < 0)

/-- The two models of `ℚ(√k)`: `QuadraticField W.kfin ≃+* C.K` for `C = coreCoefK D₀ kSel ℓ h hℓ`
(the generator of `C.K` is the square root `sqrtQbar` of `(idxDataK D₀ kSel ℓ h).kfin`). -/
def trQuadEquiv : QuadraticField W.kfin ≃+* (coreCoefK D₀ kSel ℓ h hℓ).K :=
  (quadFieldEquiv (hkfin ▸ hk) ((sqrtK_sq W.kfin).trans (by rw [hkfin]; rfl))
    (sqrtQbar_sq (idxDataK D₀ kSel ℓ h).kfin)).toRingEquiv

/-- **T1, the instantiation**: for `G₁ = addrG W hℓ x hx0` over `QuadraticField W.kfin` and
`G' = genuineKummerDataAt ℓ (F.h x) 1` over `C.K`, `C = coreCoefK D₀ kSel ℓ h hℓ`, with the two
values of `kfin` identified by `hkfin`, the compact central complexes have isomorphic cohomology
in every degree. -/
def trAddrEquiv (n : ℤ) :
    (compactCentralComplex (addrG W hℓ x hx0)).homology n ≃ₗ[ℤ_[2]]
      (compactCentralComplex (genuineKummerDataAt (K := (coreCoefK D₀ kSel ℓ h hℓ).K) ℓ (F.h x) 1
        hℓ hx0 one_ne_zero)).homology n :=
  trCentralEquiv (trQuadEquiv W hℓ D₀ kSel h hkfin hk) ℓ (F.h x) 1 hℓ hx0 one_ne_zero n

/-- **`e` in the agreed form**: the target is the compact Kummer complex of
`twistK (E_ℓ / C.K) (F.h x)` over the places of `C.K` above `6 (F.h x) ℓ`, for any full-torsion
proof `hFull`. -/
def trAddrKummerEquiv
    [(twistK ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K)
      ((F.h x : ℤ) : (coreCoefK D₀ kSel ℓ h hℓ).K)).IsElliptic]
    (hFull : ∀ i, ZInQ.Manuscript.RC.CoefModules.FullTorsion (coreCoefK D₀ kSel ℓ h hℓ).K
      (kummerSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ 1)
      (twistK ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K)
        ((F.h x : ℤ) : (coreCoefK D₀ kSel ℓ h hℓ).K)) (2 ^ i)) (n : ℤ) :
    (compactCentralComplex (addrG W hℓ x hx0)).homology n ≃ₗ[ℤ_[2]]
      (compactKummerComplex (kummerSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ 1)
        (twistK ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K)
          ((F.h x : ℤ) : (coreCoefK D₀ kSel ℓ h hℓ).K)) hFull).homology n :=
  trAddrEquiv W hℓ x hx0 D₀ kSel h hkfin hk n

end Quadratic

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
