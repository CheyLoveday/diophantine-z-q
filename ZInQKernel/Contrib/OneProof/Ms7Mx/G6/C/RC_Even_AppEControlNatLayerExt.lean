import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlNatLayerExt
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlPartC

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlNatLayerExt` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  etaleGaloisE2_additive

section Control

attribute [local instance] hasExt_gp2 hasExt_galQ2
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
/-- **The coefficient map of a constituent at layer `n`** (a definition): `natCoeffLocalOf` at the
constituent's data (`√h = ctrlCharEmb (4|h|) P.s`, the shared level `K.Mk`). -/
def ctrlCoeffLocalNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (n : ℕ) :
    katoLCResDecomp.obj (concA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) n) ⟶
      (toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.obj
        (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) :=
  natCoeffLocalOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (etaleGaloisLocPi_eq_locMap K.Mk) n

/-- **The six-term layers of the native class, compared to `ℚ̄₂`** (PROVED): for a local class `Ξ` whose layers
are `nativeSixNC P hMk (ctrlψ₄NC P) _`, the `n`-th level of `compareLocal Ξ` is the class of `nativeLayerNC P _ _ n`
pushed along `ctrlCoeffLocalNC P hMk n`. -/
theorem compareLocal_nativeSixNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L)
    (hΞ : ∀ n, Ξ.1 n = nativeSixNC P hMk (ctrlψ₄NC P) (ctrlψ₂_eqNC P) n) (n : ℕ) :
    (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
        (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
        (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ).1 n =
      galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1
        ((katoKLHqExtEquiv 1 _ (nativeLayerNC P (ctrlψ₄NC P) (ctrlψ₂_eqNC P) n)).comp
          (Ext.mk₀ (ctrlCoeffLocalNC P hMk n)) (add_zero 1)) := by
  change compareLevel (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) n (Ξ.1 n) = _
  rw [hΞ n]
  exact compareLevel_natLevelOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) invv invR hloc
    (etaleGaloisLocPi_eq_locMap K.Mk) n (nativeLayerNC P (ctrlψ₄NC P) (ctrlψ₂_eqNC P) n)

attribute [local instance] omegaDecEq in
attribute [local instance high] ksDecEq in
/-- **`ctrlCoeffLocalNC` on points** (PROVED): the scaling by `√h = ctrlCharEmb (4|h|) P.s` in `ℚ̄`, then the base
change along `qbarEmb (Ωp 2)`. -/
theorem ctrlCoeffLocal_applyNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (n : ℕ) (Q : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
      (ctrlCharEmb_ne_zero P.hs))) :
    Subtype.val (p := fun z => z ∈ ellTorsion (ellE ℓ (fam.h x)) (Ωp 2) n)
        ((ctrlCoeffLocalNC P hMk n).hom.hom.hom Q) =
      WeierstrassCurve.Affine.Point.map (W' := ellE ℓ (fam.h x)) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) (ctrlCharEmb P.D P.s)
          (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs))
          ((Q.pt : ellTorsion (Ecurve ℓ) Qb n) : ellPoints (Ecurve ℓ) Qb)) :=
  natCoeffLocalOf_apply ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (etaleGaloisLocPi_eq_locMap K.Mk) n Q

/-- **Kato's coefficient `Φ` of the constituent at layer `n`** (a definition): the coefficient morphism of
`katoChiPartLvl0` at the constituent's characters (`katoPhiLat` at `katoLatIdx`, lane (b)'s `ψ_N`). -/
def ctrlPhiCoeffNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (n : ℕ) :=
  katoLCResDecomp.map (katoNATAHom (katoShapCont _ (katoL1Cont P.Z.L))
    (katoRTTwistRep_cont (ctrlχNC P) (ctrlχ_isOpenNC P))
    (katoPhiLat_equivariant P.Z.L (katoLatIdx P.Z.L) (katoLatIdx_spec P.Z.L) _ (ctrlχNC P)
      (katoCrtChar_spec _ (ctrlDNC P) (katoToPNat'_four (ctrlDNC P)) (ctrlD_oddNC P) (ctrlψ₄NC P) (ctrlψNC P) (ctrlψ₂NC P)
        (ctrlψ₂_eqNC P) (ctrlχoNC P) (ctrlχNC P)
        (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        (ctrlyDNC.ctrl_hfac' P))) n)

/-- **The induced-layer form** (PROVED): the `n`-th level of `compareLocal Ξ` is the class of Kato's induced layer
`w_n = katoLvl0Layer … (P.Z.z d) n` pushed along `C_n = Φ_n ≫ Res(katoDyE n) ≫ ctrlCoeffLocalNC n`. -/
theorem compareLocal_nativeSix_inducedNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L)
    (hΞ : ∀ n, Ξ.1 n = nativeSixNC P hMk (ctrlψ₄NC P) (ctrlψ₂_eqNC P) n) (n : ℕ) :
    (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
        (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
        (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ).1 n =
      galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1
        ((katoKLHqExtEquiv 1 _ (katoLvl0Layer P.Z.L (ctrlDNC P) (Nat.toPNat' (4 * ((ctrlDNC P : ℕ+) : ℕ)))
          (katoToPNat'_four (ctrlDNC P)) (ctrlD_oddNC P) (P.Z.z (ctrlDNC P)) n)).comp
          (Ext.mk₀ (ctrlPhiCoeffNC P n ≫ katoLCResDecomp.map (katoDyE (ctrlχNC P) (ctrlχ_isOpenNC P) n).hom ≫
            ctrlCoeffLocalNC P hMk n)) (add_zero 1)) := by
  have e1 : katoKLHqExtEquiv 1 _ (nativeLayerNC P (ctrlψ₄NC P) (ctrlψ₂_eqNC P) n) =
      ((katoKLHqExtEquiv 1 _ (katoLvl0Layer P.Z.L (ctrlDNC P) (Nat.toPNat' (4 * ((ctrlDNC P : ℕ+) : ℕ)))
          (katoToPNat'_four (ctrlDNC P)) (ctrlD_oddNC P) (P.Z.z (ctrlDNC P)) n)).comp
          (Ext.mk₀ (ctrlPhiCoeffNC P n)) (add_zero 1)).comp
        (Ext.mk₀ (katoLCResDecomp.map (katoDyE (ctrlχNC P) (ctrlχ_isOpenNC P) n).hom)) (add_zero 1) := by
    unfold nativeLayerNC katoChiPartLvl0
    rw [katoKLHqExtEquiv_natural, katoKLHqExtEquiv_natural]
    rfl
  refine (compareLocal_nativeSixNC P hMk hfin Ξ hΞ n).trans ?_
  refine congrArg (galoisExtEquiv ℚ_[2] katoLCOmega2
    (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1) ?_
  rw [e1, ext_comp_mk₀_comp_mk₀, ext_comp_mk₀_comp_mk₀]

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
