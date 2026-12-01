import ZInQKernel.Contrib.OneProof.K16KatoHTCoord
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituent

/-!
# Lane (d)'s twist link `hT` at a constituent, as a theorem

For a constituent `Kx : EllKatoConstituent …` (lane (d)'s v2.4 structure, unchanged):

* `EllKatoConstituent.κCoord Kx : ℚ_[2]`: the coordinate `katoHTCoord` at the constituent's node
  `Zl.toZetaDataWith zl`, level `D = 4|h|`, native class `Zl.zlocLvlAt |h|`, and `√h = s`.
* **`EllKatoConstituent.hT_coord`** (PROVED): the field `hT` with `κ := κCoord Kx`.
* **`EllKatoConstituent.κ_eq_κCoord`** (PROVED): `Kx.κ = κCoord Kx`. So in v2.4 the field `κ` is
  determined by the other fields, and a v2.5 structure without `κ`, `hT` (filling `κ := κCoord`,
  `hT := hT_coord`) is equivalent to v2.4's.
* `EllKatoConstituent.f₀_ne` (PROVED): `f₀ ≠ 0` from `hDR2`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

namespace EllKatoConstituent

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
  (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM)

/-- `f₀ ≠ 0` at the constituent's node (from `hDR2`). -/
theorem f₀_ne : (Kx.Zl.toZetaDataWith Kx.zl).f₀ ≠ 0 :=
  katoF0_ne_of_deRhamFacts2 _ Kx.hDR2

/-- **The coordinate at the constituent.** -/
def κCoord : ℚ_[2] :=
  katoHTCoord (Kx.Zl.toZetaDataWith Kx.zl) Kx.hDR2 (4 * (fam.h x).natAbs)
    (Kx.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
      (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
    Kx.s Kx.hs ((fam.h x : ℤ) : ℚ) Kx.hs2

/-- **Lane (d)'s field `hT` with `κ := κCoord`, as a theorem.** -/
theorem hT_coord :
    katoTwistLinkOf (Kx.Zl.toZetaDataWith Kx.zl) (4 * (fam.h x).natAbs)
      (Kx.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
        (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
      (algebraMap ℚ (AlgebraicClosure ℚ_[2])) (cycQuadChar (4 * (fam.h x).natAbs) Kx.s Kx.hs ((fam.h x : ℤ) : ℚ) Kx.hs2)
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] Kx.s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) (κCoord Kx)) :=
  katoHT_of_coord _ Kx.hDR2 _ _ Kx.s Kx.hs _ Kx.hs2

/-- **`κ` is determined**: `Kx.κ = κCoord Kx`. -/
theorem κ_eq_κCoord : Kx.κ = κCoord Kx :=
  katoHTCoord_unique _ Kx.hDR2 _ _ Kx.s Kx.hs _ Kx.hs2 Kx.κ Kx.hT

end EllKatoConstituent

end ZInQ.Manuscript.RC.Even.ExpStar
