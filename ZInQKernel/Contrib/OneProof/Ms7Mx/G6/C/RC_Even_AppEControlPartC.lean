import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartC
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlStep5V2

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartC` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

universe u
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
/-- The odd level `d = |h|` of the control character is odd (PROVED). -/
theorem ctrlD_oddNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : Odd ((ctrlDNC P : ℕ+) : ℕ) :=
  ctrlCharOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)

/-- **The native local class at layer `m`** (a definition): Kato's `Φ` for the level-`4d` character applied to
layer `m` of the native level-`0` class `P.Zl.zlocLvlAt d hodd` (`katoLvl0Layer … (P.Z.z d) m`, see
`KatoZetaDataLoc.zlocLvlAt_eq`), followed by `H¹(Res_ι katoDyE)` (lane (b)'s right side of `katoZDDyNat_loc_lvl0`). -/
def nativeLayerNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (ψ₄ : (ZMod 4)ˣ →* ℤˣ)
    (hψ₂ : ctrlψ₂NC P = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))) (m : ℕ) :
    (katoKLHq 1).obj (katoLCResDecomp.obj (concA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) m)) :=
  ((katoKLHq 1).map (katoLCResDecomp.map (katoDyE (ctrlχNC P) (ctrlχ_isOpenNC P) m).hom)).hom
    ((katoChiPartLvl0 P.Z (ctrlχNC P) (ctrlχ_isOpenNC P) (ctrlDNC P) (ctrlD_oddNC P) ψ₄ (ctrlψNC P)
      (katoCrtChar_spec _ (ctrlDNC P) (katoToPNat'_four (ctrlDNC P)) (ctrlD_oddNC P) ψ₄ (ctrlψNC P) (ctrlψ₂NC P) hψ₂
        (ctrlχoNC P) (ctrlχNC P)
        (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        (ctrlyDNC.ctrl_hfac' P)) m).hom
      (katoLvl0Layer P.Z.L (ctrlDNC P) (Nat.toPNat' (4 * ((ctrlDNC P : ℕ+) : ℕ))) (katoToPNat'_four (ctrlDNC P))
        (ctrlD_oddNC P) (P.Z.z (ctrlDNC P)) m))

/-- **The six-term image of the native class at layer `m`** (a definition): `natLevelOf` of `nativeLayerNC`. -/
def nativeSixNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (hψ₂ : ctrlψ₂NC P = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))) (m : ℕ) :
    (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).X m :=
  natLevelOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) invv invR hloc
    (etaleGaloisLocPi_eq_locMap K.Mk) m (nativeLayerNC P ψ₄ hψ₂ m)

/-- **Part (c) at a constituent** (PROVED, given the two DERIVABLE rows at every layer): the layers of the control
step's local class `locAdd (yD)` are the six-term images of the native class. -/
theorem locAddCtrlV2_levelNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (hβθ : ∀ m, KatoRUBetaThetaAgree K.Mk (concA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) m))
    (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (hψ₂ : ctrlψ₂NC P = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))) (m : ℕ) :
    (locAddCtrlV2NC P hMk hE hB (ctrlyDNC P)).1 m = nativeSixNC P hMk ψ₄ hψ₂ m :=
  (locCmpOf_level ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR h1 hloc
    (etaleGaloisLocPi_eq_locMap K.Mk)
    (katoZDDyNat P.Z (ctrlχoNC P) (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x)
      (fam.odd x)) (ctrlψ₂NC P) (ctrlχNC P) (ctrlχ_isOpenNC P) (ctrlyDNC.ctrl_hfac' P) (ctrlDNC P) (ctrlψNC P)
      (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
    m (hRUC m) (hβθ m)).trans
    (congrArg (natLevelOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
      (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
      (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
      (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) invv invR hloc
      (etaleGaloisLocPi_eq_locMap K.Mk) m)
      (katoZDDyNat_loc_lvl0 P.Z (ctrlχoNC P) (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2
        (fam.sqfree x) (fam.odd x)) (ctrlψ₂NC P) (ctrlχNC P) (ctrlχ_isOpenNC P) (ctrlyDNC.ctrl_hfac' P) (ctrlDNC P)
        (ctrlD_oddNC P) (ctrlψNC P) (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        ψ₄ hψ₂ m))

open Classical in
/-- **The `(ℤ/4)ˣ`-character of the dyadic part** (a definition): `1` if `ψ₂ = 1`, else `χ₄`. -/
noncomputable def ctrlψ₄NC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) : (ZMod 4)ˣ →* ℤˣ :=
  if ctrlψ₂NC P = 1 then 1 else ZMod.χ₄.toUnitHom

/-- `ψ₂ = ψ₄ ∘ ((ℤ/8)ˣ → (ℤ/4)ˣ)` (PROVED; lane (b)'s scope condition `hψ₂`). -/
theorem ctrlψ₂_eqNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM) :
    ctrlψ₂NC P = (ctrlψ₄NC P).comp (ZMod.unitsMap (by norm_num : 4 ∣ 8)) := by
  unfold ctrlψ₄NC
  split_ifs with h
  · exact h.trans (MonoidHom.one_comp _).symm
  · rcases ctrlCharPsi2_eq_one_or P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x) with h1' | h2'
    · exact absurd h1' h
    · exact h2'

/-- **(e), the dual-exponential identification on the native class** (TRANSCRIPTION; a Prop): the six-term dual
exponential of the six-term image of the native class (the element whose layers are `nativeSixNC`) is `2^{c_E} κ`. -/
def NativeExpStarIdentificationNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) : Prop :=
  ∀ Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L,
    (∀ m, Ξ.1 m = nativeSixNC P hMk (ctrlψ₄NC P) (ctrlψ₂_eqNC P) m) →
      ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM Ξ = P.κ

/-- **`hTr` from (e) and the two DERIVABLE rows** (PROVED): part (c) of `hTr` is discharged. -/
theorem hTr_of_nativeNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (hβθ : ∀ m, KatoRUBetaThetaAgree K.Mk (concA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P) m))
    (he : NativeExpStarIdentificationNC P hMk) :
    ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexpNC K fam x invv invR hloc P.hM
      (locAddCtrlV2NC P hMk hE hB (ctrlyDNC P)) = P.κ :=
  he _ (locAddCtrlV2_levelNC P hMk hE hB hRUC hβθ (ctrlψ₄NC P) (ctrlψ₂_eqNC P))

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
