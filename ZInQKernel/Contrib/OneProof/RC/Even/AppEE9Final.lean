import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Hcen
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9HlocEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9H4Model
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosElliotTower
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV27

/-! # E9 for one family: `hE9` of `ellElliot_of_tower`

`e9_hE9`: for every tower model `Mo` of `E_ℓ`, with `aΛ := realA hR Mo` and
`bΛ := e9BLam … yE (single 0 (F₂ · F_bad))` (`yE := e9EllYE … K.W (ellNode Zl zl)`), both the local clause (hloc, lane (d)'s
`e9Ell_hloc_discharged`) and the central clause (hcen, `e9HcenAt` with `e9BLamFam_spec` and `e9H4_model`) hold.

Inputs besides those of `e9Ell_hloc_discharged` (and ELLIOT's own scope): the family's `hSf1`, `hLat`, and the Kato-side
witness `hKw` at each corank-zero character, in the version-2.7 spelling `(P, hZ, hFE, hi)` with
`FE := constantCoeff (F₂ · F_bad)`. Inside, `he` is derived from `hi` (`nativeExpStarIdentification_of_link`), and the
central-value tie `FE = σ_x(single 0 (F₂ · F_bad))` is PROVED by `towCentral_single_zero` (`σ_x` evaluates the cyclotomic
variable at `T = 0` and the group part at the character, trivial at `0`).

`e9HcenFam` is the central clause at one character (split out for elaboration cost).
-/

universe w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Contrib.GaloisPT CategoryTheory ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
  ZInQ.Manuscript.RC.Even.AssembledV2 Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.K16KatoTwist

attribute [local instance] gsDataS_compact gsDataS_t2 gsDataS_td
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instModule
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instDistribMulAction
  towTw_discrete towTw_finite towTw_smulComm towTw_contSMul towTw_contSMulR
  instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier instDiscreteTopologyDiscModCarrier
  instDistribMulActionDiscModCarrier

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoEllNeZero katoEllFNeZero
attribute [local instance] Nat.fact_prime_two

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

attribute [local instance] ellE_isElliptic_fam elliotTower_isElliptic

/-- PROVED: `σ_x` of a constant-in-`G` element is its constant term (`σ_x` evaluates the cyclotomic variable at `T = 0`
and the group part at the character `x`, which is trivial at `0`). -/
theorem towCentral_single_zero {nb : ℕ} (x : Fin nb → ZMod 2) (F : PowerSeries ℤ_[2]) :
    towCentral x (AddMonoidAlgebra.single 0 F) = PowerSeries.constantCoeff F := by
  simp [towCentral, Outer.charEvalB]

/-- The central clause at one corank-zero character (for `e9_hE9`). -/
theorem e9HcenFam [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalization (Ecurve ℓ))
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hB : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
    (F₂ Fbad : PowerSeries ℤ_[2]) (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE)
    (fam : BinaryFamily N) (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord) (e : ℕ)
    (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
    (hP : KatoNorm812c (ellNode Zl zl))
    (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
    (hNSW : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hR : RealX2.RealSplit (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    [Fintype (HrealS (k16S (ellFamilyM ℓ fam)))]
    (hH : Fintype.card (HrealS (k16S (ellFamilyM ℓ fam))) = 2)
    (hfin : ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
      (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam)))).homology
        ((1 : ℕ) : ℤ)))
    (hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0)
    (hLat : katoLatIdx Zl.L = cE)
    (Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood))
    (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x))
    (hw :
      ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
          (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
          (hSix fam x hcz).C (hSix fam x hcz).eM,
        ∃ (_hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
            ⟨Zl.withNativeSpTw ellFac, zl⟩)
          (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = P.FE0),
          ExpStar.NativeTwistLinkLat P (ExpStar.hMk_ellFamilyM rfl hN6)) :
          ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
              (hSix fam x hcz).C (hSix fam x hcz).eM,
            ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
              (he : ExpStar.NativeExpStarIdentification P (ExpStar.hMk_ellFamilyM rfl hN6))
              (b : (hSix fam x hcz).C.P),
              ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
                (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6)
                  (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x)
                  (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6)
                    (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
                  (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
                  (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
              ∃ (eP : (hSix fam x hcz).C.P ≃ₗ[ℤ_[2]]
                    (baseChangeComplex (S := ℤ_[2]) (centralSpec x)
                      (Mo.posModel Outer.coeLam_mem_lamHalf (TowerModel.realA hR Mo) (e9BLam (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)) (AddMonoidAlgebra.single 0 (F₂ * Fbad)))).P).homology 1)
                (_eH : (hSix fam x hcz).C.H2p ≃ₗ[ℤ_[2]]
                    (baseChangeComplex (S := ℤ_[2]) (centralSpec x)
                      (Mo.posModel Outer.coeLam_mem_lamHalf (TowerModel.realA hR Mo) (e9BLam (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)) (AddMonoidAlgebra.single 0 (F₂ * Fbad)))).P).homology 2),
                eP ((hSix fam x hcz).C.a P.t₀) = (twoTermHomologyOneEquiv _).symm
                    (innerUnitH1 ℤ_[2] (centralSpec x) (Mo.posModel Outer.coeLam_mem_lamHalf (TowerModel.realA hR Mo) (e9BLam (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)) (AddMonoidAlgebra.single 0 (F₂ * Fbad)))).P
                      (Mo.posModel Outer.coeLam_mem_lamHalf (TowerModel.realA hR Mo) (e9BLam (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)) (AddMonoidAlgebra.single 0 (F₂ * Fbad)))).aΛ) ∧
                  eP b = (twoTermHomologyOneEquiv _).symm
                    (innerUnitH1 ℤ_[2] (centralSpec x) (Mo.posModel Outer.coeLam_mem_lamHalf (TowerModel.realA hR Mo) (e9BLam (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)) (AddMonoidAlgebra.single 0 (F₂ * Fbad)))).P
                      (Mo.posModel Outer.coeLam_mem_lamHalf (TowerModel.realA hR Mo) (e9BLam (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)) (AddMonoidAlgebra.single 0 (F₂ * Fbad)))).bΛ) := by
  obtain ⟨P0, hZ, hFE, hi⟩ := hw
  have he := ExpStar.nativeExpStarIdentification_of_link P0 (ExpStar.hMk_ellFamilyM rfl hN6)
    (f0_ne_zero_of_tie hZ hSf1) hi (cE_eq_latIdx_of_tie hZ hLat)
  have hFEΛ := (towCentral_single_zero x (F₂ * Fbad)).symm
  have hS : ellS N (fam.h x) (unusedPrimes fam.support (fam.h x)) = k16S (ellFamilyM ℓ fam) :=
    famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x
  have hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam)) := hS ▸ P0.hM
  have h2' : 2 ∈ k16S (ellFamilyM ℓ fam) :=
    two_mem_ellS ℓ fam (NeZero.ne ℓ)
  have hgood' : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0 :=
    hS ▸ hgood_ell (NeZero.ne ℓ) hN (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))
  exact e9HcenAt ℓ hN hN6 L cE K fam Zl zl e hK5 hP x (hSix fam x hcz) (hB fam x) hM W hW hgood hNSW Mo hR
    (AddMonoidAlgebra.single 0 (F₂ * Fbad)) (e9BLamFam (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)))
    (fun k => e9KC4aZ (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)) k) (fun k => e9BLamFam_spec (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)) k)
    P0 hZ _ hFE he hFEΛ hM' (ecurveTwistZ_map ℓ (fam.h x)) h2' hgood'
    (fun f y => katoK16HqU_equiv_sheafH_natural (ellFamilyM ℓ fam) 1 f y)
    (fun P hZ' k => by
      have h := ExpStar.e9H4_model P hM W hW hgood hM' (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x)) h2'
        hgood' ((hSix fam x hcz).atS hS).invv ((hSix fam x hcz).atS hS).invR ((hSix fam x hcz).atS hS).h1 hB1 k
      have hPZ : P.Z = ellNode Zl zl :=
        congrArg (fun p : (Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) => p.1.toZetaDataWith p.2) hZ'
      rw [hPZ] at h
      exact h)


/-- PROVED: **E9 for one family** (`hE9` of `ellElliot_of_tower`). -/
theorem e9_hE9 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalization (Ecurve ℓ))
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hB : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
    (F₂ Fbad : PowerSeries ℤ_[2]) (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE)
    (fam : BinaryFamily N) (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord) (e : ℕ)
    (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
    (hP : KatoNorm812c (ellNode Zl zl))
    (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
    (hNSW : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hR : RealX2.RealSplit (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    (TL : RealX2.TateLink (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood) (Ecurve ℓ))
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hNoCM : EllNoCMQbar (Ecurve ℓ))
    (hM8 : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hKN : ∀ x : Fin fam.b → ZMod 2, KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
      (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    [Fintype (HrealS (k16S (ellFamilyM ℓ fam)))]
    (hH : Fintype.card (HrealS (k16S (ellFamilyM ℓ fam))) = 2)
    (hfin : ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
      (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood) k)) (HrealS (k16S (ellFamilyM ℓ fam)))).homology
        ((1 : ℕ) : ℤ)))
    (hcd6 : Nat.Coprime ((ellNode Zl zl).c * (ellNode Zl zl).ds) (6 * K.W.N))
    (hFcop : Nat.Coprime (familyF fam) ((ellNode Zl zl).c * (ellNode Zl zl).ds)) (hN0 : K.W.N ≠ 0)
    (hWN : ∀ p, p.Prime → p ∣ K.W.N → p ∣ 6 * ℓ)
    (hB2 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 2)
    (hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0)
    (hLat : katoLatIdx Zl.L = cE)
    (hKw : ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
      ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
          (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
          (hSix fam x hcz).C (hSix fam x hcz).eM,
        ∃ (_hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
            ⟨Zl.withNativeSpTw ellFac, zl⟩)
          (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = P.FE0),
          ExpStar.NativeTwistLinkLat P (ExpStar.hMk_ellFamilyM rfl hN6)) :
    ∀ Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood),
      ∃ aΛ bΛ : ↥(twoTermDbar (twoTermComplex Mo.DA)).ker,
        (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
          Nonempty ((Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).LocalCmpPre cE x
            (Localization.AtPrime 𝔭) (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
            (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam (ellNode Zl zl) x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
            (ellCone ℓ fam x 𝔭).H2full)) ∧
        (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
              (hSix fam x hcz).C (hSix fam x hcz).eM,
            ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
              (he : ExpStar.NativeExpStarIdentification P (ExpStar.hMk_ellFamilyM rfl hN6))
              (b : (hSix fam x hcz).C.P),
              ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
                (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6)
                  (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x)
                  (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6)
                    (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
                  (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
                  (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
              ∃ (eP : (hSix fam x hcz).C.P ≃ₗ[ℤ_[2]]
                    (baseChangeComplex (S := ℤ_[2]) (centralSpec x)
                      (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).P).homology 1)
                (_eH : (hSix fam x hcz).C.H2p ≃ₗ[ℤ_[2]]
                    (baseChangeComplex (S := ℤ_[2]) (centralSpec x)
                      (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).P).homology 2),
                eP ((hSix fam x hcz).C.a P.t₀) = (twoTermHomologyOneEquiv _).symm
                    (innerUnitH1 ℤ_[2] (centralSpec x) (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).P
                      (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).aΛ) ∧
                  eP b = (twoTermHomologyOneEquiv _).symm
                    (innerUnitH1 ℤ_[2] (centralSpec x) (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).P
                      (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).bΛ)) := by
  intro Mo
  exact ⟨TowerModel.realA hR Mo, (e9BLam (e9Ell_hχ₀ ℓ fam hM W hW hgood) (e9Ell_hψ ℓ fam hM W hW hgood) (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM W hW hgood) hB1 Mo hH hfin (e9EllYE ℓ fam hM W hW hgood K.W (ellNode Zl zl)) (AddMonoidAlgebra.single 0 (F₂ * Fbad))),
    e9Ell_hloc_discharged ℓ fam hM W hW hgood Mo hR hNSW hB1 TL hSerre hNoCM hM8 hKN K.W (ellNode Zl zl) F₂ Fbad cE
      hH hfin hP hcd6 hFcop hN0 hWN hN hB2,
    fun x hcz => e9HcenFam ℓ hN hN6 L hSix cE hB F₂ Fbad K fam Zl zl e hK5 hP hM W hW hgood hNSW hR hB1 hH hfin
      hSf1 hLat Mo x hcz (hKw x hcz)⟩

end ZInQ.Manuscript.RC.Even.AppE
