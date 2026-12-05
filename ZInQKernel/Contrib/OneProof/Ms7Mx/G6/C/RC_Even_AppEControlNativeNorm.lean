import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlNativeNorm
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlPartC

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlNativeNorm` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

noncomputable section
open scoped TensorProduct
namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

section Native

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ
open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
/-- **The native identification, lattice-normalized** (a Prop): as `NativeExpStarIdentificationNC`
with
`2^{katoLatIdx P.Z.L}` (the lattice index of the constituent's own node) in place of `2^{c_E}`. -/
def NativeExpStarIdentificationLatNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) : Prop :=
  ∀ Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L,
    (∀ m, Ξ.1 m = nativeSixNC P hMk (ctrlψ₄NC P) (ctrlψ₂_eqNC P) m) →
      ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM Ξ = P.κ

/-- **The native twist link** (a Prop; lane (d)'s residual (i)): the six-term dual exponential of
the
native class is the `χ_h`-coefficient, in the basis `f₀ ⊗ √h` (the same root `P.s` and character as
`P.hT`), of `exp*_f` of the native class read back in `V(f)`, i.e. of
`2^{katoLatIdx P.Z.L} • zlocLvlAt` (the six-term class passes through `katoPhiLat`, whose lattice
inclusion is `e(1 ⊗ ι v) = 2^{katoLatIdx} v`). -/
def NativeTwistLinkLatNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) : Prop :=
  ∀ Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L,
    (∀ m, Ξ.1 m = nativeSixNC P hMk (ctrlψ₄NC P) (ctrlψ₂_eqNC P) m) →
      katoTwistLinkOf P.Z (4 * (fam.h x).natAbs)
        ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L •
          (P.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
            (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)) :
              P.Z.H1loc (4 * (fam.h x).natAbs)))
        (algebraMap ℚ (AlgebraicClosure ℚ_[2]))
        (cycQuadChar (4 * (fam.h x).natAbs) P.s P.hs ((fam.h x : ℤ) : ℚ) P.hs2)
        ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] P.s)
        (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) (ellDexpNC K fam x invv invR hloc P.hM Ξ))

/-- **(iv): the lattice normalization** (PROVED): from the native twist link and `P.hT`, the
lattice-normalized identification holds. `hf0 : f₀ ≠ 0` is the headline's `_hSf1` (via `hZ`). -/
theorem nativeExpStarIdentificationLat_of_linkNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hf0 : P.Z.f₀ ≠ 0) (hi : NativeTwistLinkLatNC P hMk) :
    NativeExpStarIdentificationLatNC P hMk := by
  intro Ξ hΞ
  have h := katoTwistLinkOf_smul_unique P.Z (4 * (fam.h x).natAbs) _ _ _ _ P.hs hf0 (hi Ξ hΞ) P.hT
  rw [← map_mul] at h
  rw [(algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).injective h, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- **The converse** (PROVED): given `P.hT`, the lattice-normalized identification gives the native
twist link. With `nativeExpStarIdentificationLat_of_linkNC`, the two are equivalent (`hf0`). -/
theorem nativeTwistLinkLat_of_latNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hlat : NativeExpStarIdentificationLatNC P hMk) :
    NativeTwistLinkLatNC P hMk := by
  intro Ξ hΞ
  have h := katoTwistLinkOf_smul P.Z (4 * (fam.h x).natAbs) _ ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L) _ _ _
    P.hT
  have he : ellDexpNC K fam x invv invR hloc P.hM Ξ = (2 : ℚ_[2]) ^ katoLatIdx P.Z.L * P.κ := by
    rw [← hlat Ξ hΞ, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  rw [he, map_mul]
  exact h

/-- **The existing binder** (PROVED) under `hcE : cE = katoLatIdx P.Z.L` (the headline's choice
`cE := katoLatIdx L₀` with every family's node on `L₀`). -/
theorem nativeExpStarIdentification_of_linkNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hf0 : P.Z.f₀ ≠ 0) (hi : NativeTwistLinkLatNC P hMk)
    (hcE : cE = katoLatIdx P.Z.L) : NativeExpStarIdentificationNC P hMk := by
  intro Ξ hΞ
  have h := nativeExpStarIdentificationLat_of_linkNC P hMk hf0 hi Ξ hΞ
  have h2 : ((2 : ℚ_[2]) ^ cE) = (2 : ℚ_[2]) ^ katoLatIdx P.Z.L := congrArg _ hcE
  rw [h2]
  exact h

end Native

end ZInQ.Manuscript.RC.Even.ExpStar
