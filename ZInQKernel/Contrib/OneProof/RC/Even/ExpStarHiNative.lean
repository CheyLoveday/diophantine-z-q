import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarKatoLinkCore
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlNativeNorm

/-! # T7(i) for the native local data: `hi` from the class identification and the projected coefficient

* `nativeExpStarIdentificationLat_of_value`: if `ellDexp` takes the value `2^idx · κ` at every `Ξ` matching the
  native six-term class, then `NativeExpStarIdentificationLat P hMk` holds (the `hi` form, `nativeTwistLinkLat_iff`).
* `nativeExpStarIdentificationLat_of_class`: the same from
  - `hdexp`: `ellDexp Ξ = coord_h (exp*_{V₂(E^h)} (yOf Ξ))` (definitional once `K.loc2 = loc2V2Fam …` with
    `coord_h = coordFamN coord₁ h` and `yOf Ξ = ratV2 (β (compareLocal Ξ))`);
  - `hclass`: `H¹(τ) (yOf Ξ) = H¹(pr) w` for `Ξ` matching the native class (item 4);
  - `hproj`: `D_dR(pr)(exp*_{V_m} w) = (2^idx κ) • b_U` (the projected coefficient). -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.PAdicHodge
open ZInQ.Contrib.G9.PkgI4 (GQp BdR bdrAct)
open scoped TensorProduct

attribute [local instance] decEqQ2bar v2Top v2_isModuleTopology v2_continuousSMul v2_isTopologicalAddGroup

section HiNative

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ} {K : EllKatoUniform ℓ N hℓ hNp L cE}
  {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
  (P : EllKatoCore K fam x invv invR h1 hloc C eM)
  (hMk : ZInQ.Contrib.MilneII29Printed.k16S K.Mk = famS N fam x)

/-- **`hi` from the values of `ellDexp`** at the native class. -/
theorem nativeExpStarIdentificationLat_of_value
    (hval : ∀ Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (placeTwo (famS N fam x) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L,
      (∀ m, Ξ.1 m = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) m) →
        ellDexp K fam x invv invR hloc P.hM Ξ = (2 : ℚ_[2]) ^ ZInQ.Manuscript.RC.KatoSupport.katoLatIdx P.Z.L * P.κ) :
    NativeExpStarIdentificationLat P hMk := by
  intro Ξ hΞ
  rw [hval Ξ hΞ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- **`hi` for the native family** (PROVED from `hdexp`, the class identification `hclass` and the projected
coefficient `hproj`). -/
theorem nativeExpStarIdentificationLat_of_class {r : algebraicClosure ℚ (PadicAlgCl 2)}
    (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) ((fam.h x : ℤ) : ℚ))
    {U : TopRep.{0} ℚ_[2] (GK 2 ⊥)} (pin : V2E (ellE ℓ 1) →ₗ[ℚ_[2]] U) (hpin : Function.Injective pin)
    (τ : V2E (ellE ℓ (fam.h x)) →ₗ[ℚ_[2]] U) (hτ : ∀ v, τ v = pin (V2PhiR (fam.odd x) hr v))
    (hτeq : ∀ g v, τ ((V2E (ellE ℓ (fam.h x))).ρ g v) = U.ρ g (τ v)) (hτc : Continuous τ)
    (coord1 : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2]) (f₀' : Fil (V2E (ellE ℓ 1)) 0) (hf₀ : coord1 f₀' = 1)
    (bU : Fil U 0)
    (hbU : ((bU : DdR U) : BdR 2 ⊗[ℚ_[2]] U) = rB 2 (r : PadicAlgCl 2) •
      LinearMap.lTensor (BdR 2) pin ((f₀' : DdR (V2E (ellE ℓ 1))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1)))
    {ψ : GK 2 ⊥ →* Multiplicative ℚ_[2]} (hKh : KatoFormulaInput ψ (V2E (ellE ℓ (fam.h x))))
    (hKU : KatoFormulaInput ψ U) {Vm : TopRep.{0} ℚ_[2] (GK 2 ⊥)} (hKm : KatoFormulaInput ψ Vm)
    (pr : Vm →ₗ[ℚ_[2]] U) (hpr : ∀ g v, pr (Vm.ρ g v) = U.ρ g (pr v)) (hprc : Continuous pr)
    (yOf : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (placeTwo (famS N fam x) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L →
      ZInQ.Contrib.PAdicHodge.H1 (V2E (ellE ℓ (fam.h x))))
    (hdexp : ∀ Ξ, ellDexp K fam x invv invR hloc P.hM Ξ =
      coordFamN coord1 (fam.h x) (fam.odd x) (expStar (V2E (ellE ℓ (fam.h x))) hKh (yOf Ξ)))
    (w : ZInQ.Contrib.PAdicHodge.H1 Vm)
    (hclass : ∀ Ξ, (∀ m, Ξ.1 m = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) m) →
      ZInQ.Contrib.PAdicHodge.H1.map τ hτeq hτc (yOf Ξ) = ZInQ.Contrib.PAdicHodge.H1.map pr hpr hprc w)
    (hproj : DdR.mapFil0 (V := Vm) (W := U) pr hpr (expStar Vm hKm w) =
      ((2 : ℚ_[2]) ^ ZInQ.Manuscript.RC.KatoSupport.katoLatIdx P.Z.L * P.κ) • bU) :
    NativeExpStarIdentificationLat P hMk :=
  nativeExpStarIdentificationLat_of_value P hMk fun Ξ hΞ => (hdexp Ξ).trans
    (coordFamN_expStar_eq (fam.odd x) hr pin hpin τ hτ hτeq coord1 f₀' hf₀ bU hbU hKh hKU hτc hKm pr hpr hprc
      (yOf Ξ) w (hclass Ξ hΞ) _ hproj)

end HiNative

end ZInQ.Manuscript.RC.Even.ExpStar
