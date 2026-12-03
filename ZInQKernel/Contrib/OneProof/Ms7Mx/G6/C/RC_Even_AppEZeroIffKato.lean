import ZInQKernel.Contrib.OneProof.RC.Even.AppEZeroIffKato
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEEllKatoConstituent
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEZeroIffEllC

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEZeroIffKato` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT
namespace ZInQ.Manuscript.RC.Even.ZeroIff

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.Even.AppE
  ZInQ.Contrib.CloudB3RC53
attribute [local instance] gsDataSDecEq
variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
/-- **`zero_iff` at one corank-zero constituent, from the shared Kato structure** (PROVED:
`zero_iff_ell_at'NC` with `dexp := Kx.dexp`, `z := eM Kx.z`, `hcen := Kx.central_eq_zero_iff Cc`,
`hinj := Kx.dexpKerLeKummer`, `hK3 := Kx.dexp_eq_zero_iff hℓodd`). -/
theorem ellZeroIff_of_katoNC {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    (Kx : EllKatoConstituentNC K fam x invv invR h1 hloc C eM) (hℓodd : Odd ℓ)
    (ep : ∀ n, WeilPairingData (famS N fam x) (ellE ℓ (fam.h x)) n)
    (hPR : KummerSelfAnnihilatingPR _ (ellE ℓ (fam.h x))
      (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) ep invv invR)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hcz : CorankZero (Ecurve ℓ) (fam.h x))
    {A : Subring (PowerSeries ℚ_[2])} {Mw : EvenWedgeModel A fam.b cE}
    {hΛ : ∀ l : PowerSeries ℤ_[2], ZInQ.Manuscript.RC.Even.Outer.coeLam l ∈ A} {ΛG : Type}
    [CommRing ΛG] {toOuter : ΛG →+* ZInQ.Manuscript.RC.Even.Outer.LamTwoGroupRing fam.b}
    {E : EvenCommonModel Mw hΛ ΛG toOuter} {σ₀ : ΛG →+* ℤ_[2]}
    (Cc : E.CentralAt x σ₀ C.P C.H2p (C.a Kx.t₀) Kx.b C.p₀ C.lH2p) :
    central (charEval Mw.u x) = 0 ↔ L.Lstar (fam.h x) = 0 :=
  zero_iff_ell_at'NC hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)) Kx.hM invv
    invR h1 hloc ep hPR hpr hLR hcz Kx.dexp (eM Kx.z) (Kx.central_eq_zero_iff Cc)
    Kx.dexpKerLeKummer (Kx.dexp_eq_zero_iff hℓodd)

end ZInQ.Manuscript.RC.Even.ZeroIff
