import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Gam
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalKer
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNatural

/-! # The kernel of Kato's localisation map on the natural global module

For the glue's coefficients `A_m = concA E χ hχ m`:

* `katoR1KatoLoc`: Kato's localisation map `katoNAH M E χ hχ q →ₗ[Λ] katoKLHlocKato E χ hχ q` on
  the natural global module (`katoR1LocGen`).
* `katoR1GamLim`: `katoR1GamMod ≃ₗ[Λ] katoCKLim` (`Λ` acting on the glue's limit through the
  untwisted `fullProj`); `katoR1LocG_lim`: on the diagonal, `katoR1LocG` is `katoGPLocLim`.
* `katoR1EG`: `R ⊗_cyc katoCKLim ≃ₗ[R] R ⊗_Λ katoNAH` for a `cycIwasawaRing`-algebra `R` with
  `2 ∈ Rˣ` (`R` over `Λ` through `fullProj`, untwisted).
* `katoR1_hcompat`: the hypothesis `hcompat` of `katoKLKerKato` for `H = katoNAH`,
  `locK = katoR1KatoLoc`, `eG = katoR1EG`; `katoR1KerKato`:
  `ker (R ⊗ katoGPLocLim) ≃ₗ[R] R ⊗_Λ ker katoR1KatoLoc` for `R` flat over `Λ`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16Finiteness
  ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Kato

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoDCTop katoDCDiscrete

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)

/-- **(B1) Kato's localisation map on the natural global module** for the glue's coefficients
`A_m = concA E χ hχ m`: `𝐇^q_nat(T(χ)) ⟶ 𝐇^q_loc,Kato`, `Λ`-linear for the natural actions,
levelwise the coefficient-form local restriction read through `katoKOPsiIso`, `katoKLPsiIso`. -/
def katoR1KatoLoc : katoNAH M E χ hχ q →ₗ[fullIwasawaRing] katoKLHlocKato E χ hχ q :=
  katoR1LocGen M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)

theorem katoR1KatoLoc_apply (x : katoNAH M E χ hχ q) (n m : ℕ) :
    ((katoR1KatoLoc M E χ hχ q x : katoKLHlocKato E χ hχ q) :
        katoKLH q (katoKLB E χ hχ) (katoKLu E χ hχ)).1 n m =
      (katoKLPsiIso q n (katoKLB E χ hχ m)).inv ((katoR1LocT M q n (concA E χ hχ m))
        ((katoKOPsiIso M q n (concA E χ hχ m)).hom
          ((x : katoKOH M q (concA E χ hχ) (concτA E χ hχ)).1 n m))) :=
  rfl

/-- `Λ` acting on the glue's limit through the untwisted `fullProj`. -/
abbrev katoR1LimModule : Module fullIwasawaRing (katoCKLim M E χ hχ q) :=
  Module.compHom (katoCKLim M E χ hχ q) fullProj

attribute [local instance high] katoR1LimModule

/-- **The natural `Γ`-form is the glue's limit**, `Λ`-linearly (`Λ` acting on the glue's limit
through `fullProj`): `x ↦ (x_{k,k})_k`. -/
def katoR1GamLim :
    katoR1GamMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) ≃ₗ[fullIwasawaRing]
      katoCKLim M E χ hχ q where
  toAddEquiv := (katoR1GamEquiv M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).toAddEquiv.trans
    (katoCKGamEquiv M E χ hχ q)
  map_smul' l x :=
    (congrArg (katoCKGamEquiv M E χ hχ q)
      ((katoR1GamEquiv M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).map_smul l x)).trans
      ((katoCKGamEquiv_smul M E χ hχ q (katoNAInv l) _).trans
        (congrArg (fun c : cycIwasawaRing => c • katoCKGamEquiv M E χ hχ q
          (katoR1GamEquiv M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) x))
          (by rw [katoCKTwist, RingHom.comp_apply, katoNA_fullProj_inv, katoCKInv_invol]; rfl)))

/-- The `k`-th level of `katoKLTgtIso` after the local restriction, in the forms of
`katoKLTgtIso_hom`. -/
theorem katoR1_tgt_level (k : ℕ) :
    (katoGPLocResNat M (q : ℤ)).app (katoGLX M E χ hχ k) ≫
      (katoGPLocTermIso M (q : ℤ)).hom.app ((katoGLCoind k).obj (katoKLA E χ hχ k)) ≫
        (katoKLHq q).map ((katoKLResGam k).app (katoKLA E χ hχ k)).inv =
      katoR1LocResH M q (katoKLQGam k) (katoKLQGam_continuous k) (katoGLq k) (katoGLq_continuous k)
        (katoKL_hab k) (katoKLA E χ hχ k) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun φ => φ ≫ (katoKLHq q).map ((katoKLResGam k).app (katoKLA E χ hχ k)).inv)
      (katoGPLocResNat_galois M (q : ℤ) ((katoGLCoind k).obj (katoKLA E χ hχ k)))).trans
      (katoR1_comp_coeff q _ _))

theorem katoR1_tgt_level' (k : ℕ) :
    katoR1LocResH M q (katoKLQGam k) (katoKLQGam_continuous k) (katoGLq k) (katoGLq_continuous k)
        (katoKL_hab k) (katoKLA E χ hχ k) =
      katoR1LocResH M q (katoKLQGam k) (katoKLQGam_continuous k) (katoKOQGam k)
        (katoKOQGam_continuous k) (katoKL_hab k) (concA E χ hχ k) :=
  rfl

/-- **The diagonal levels**: `katoKLTgtE` after the local restriction is the `Γ`-level map. -/
theorem katoR1_tgt_elem (k : ℕ) (z : katoCKGamH M E χ hχ q k k) :
    katoKLTgtE M E χ hχ q k (((katoGPLocResNat M (q : ℤ)).app (katoGLX M E χ hχ k)).hom z) =
      katoR1LocGamLevel M q k k z := by
  rw [katoKLTgtE_apply, katoKLTgtIso_hom]
  exact congrArg (fun φ => φ.hom z) ((katoR1_tgt_level M E χ hχ q k).trans
    ((katoR1_tgt_level' M E χ hχ q k).trans (katoR1LocGamT_eq M q k (concA E χ hχ k)).symm))

theorem katoR1GamLim_apply_coe (x : katoR1GamMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
    (k : ℕ) : ((katoR1GamLim M E χ hχ q x : katoCKLim M E χ hχ q) :
        ∀ k, lamObj cycTransition (katoGLX M E χ hχ) (katoGLAct M E χ hχ)
          (k16TermJ (katoFullOpen ℚ M) (q : ℤ)) k) k =
      (x : katoCKGamDbl M E χ hχ q).1 k k :=
  rfl

theorem katoR1_tgtToDiag_apply (z : katoGPLocLimTarget M E χ hχ q) (k : ℕ) :
    (katoKLTgtToDiagLin M E χ hχ q z).1 k =
      katoKLTgtE M E χ hχ q k ((z : ∀ k, lamObj cycTransition (katoGLX M E χ hχ)
        (katoGLAct M E χ hχ) (katoGPLocTerm M (q : ℤ)) k) k) :=
  rfl

theorem katoR1_gamEquivLam_apply
    (y : katoKLGamMod q (katoKLu E χ hχ) (katoKLB_tors E χ hχ)) (k : ℕ) :
    ((katoKLGamEquivLam M E χ hχ q y : katoGPLocLimTarget M E χ hχ q) :
        ∀ k, lamObj cycTransition (katoGLX M E χ hχ) (katoGLAct M E χ hχ)
          (katoGPLocTerm M (q : ℤ)) k) k =
      (katoKLTgtE M E χ hχ q k).symm
        ((y : @katoKODbl (fun n m => katoKLGamLevel q (katoKLB E χ hχ) n m) _
          (katoKLGamTn q (katoKLB E χ hχ)) (katoKLGamTm q (katoKLB E χ hχ) (katoKLu E χ hχ))).1 k k) :=
  rfl

/-- **On the diagonal, the local restriction of the `Γ`-forms is `katoGPLocLim`.** -/
theorem katoR1LocG_lim (x : katoR1GamMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)) :
    katoKLGamEquivLam M E χ hχ q (katoR1LocG M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) x) =
      katoGPLocLim M E χ hχ q (katoR1GamLim M E χ hχ q x) := by
  refine Subtype.ext (funext fun k => ?_)
  exact (katoR1_gamEquivLam_apply M E χ hχ q
    (katoR1LocG M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) x) k).trans
    (((AddEquiv.symm_apply_eq _).mpr
      (katoR1_tgt_elem M E χ hχ q k ((x : katoCKGamDbl M E χ hχ q).1 k k)).symm).trans
      ((katoGPLocLim_apply_coe M E χ hχ q (katoR1GamLim M E χ hχ q x) k).trans
        (congrArg ((katoGPLocResNat M (q : ℤ)).app (katoGLX M E χ hχ k)).hom
          (katoR1GamLim_apply_coe M E χ hχ q x k))).symm)

attribute [local instance high] katoKLAlgOfCyc

variable (R : Type) [CommRing R] [Algebra cycIwasawaRing R] (h2 : IsUnit (2 : R))

/-- `R ⊗_cyc L ≃ R ⊗_Λ L` for the glue's limit `L` (`Λ` acting through `fullProj`). -/
def katoR1BCLim :
    R ⊗[cycIwasawaRing] katoCKLim M E χ hχ q ≃ₗ[R] R ⊗[fullIwasawaRing] katoCKLim M E χ hχ q :=
  (katoCKSurjBC fullProj katoCK_fullProj_surjective R
    (fun s r => by rw [Algebra.smul_def, Algebra.smul_def]; rfl)
    (katoCKLim M E χ hχ q) (fun _ _ => rfl)).symm

/-- The `e₊ = 𝟙` comparison for the natural global module. -/
def katoR1PlusNat :
    R ⊗[fullIwasawaRing] katoNAH M E χ hχ q ≃ₗ[R]
      R ⊗[fullIwasawaRing] katoR1GamMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) :=
  katoR1PlusEquiv R (katoR1P M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
    (katoR1S M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)) fullSign h2 (katoKL_cyc_fullSign R)
    (katoR1_sp M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
    (katoR1_ps M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))

/-- **The natural-structure equivalence** `R ⊗_cyc lim_k H^q(Y, j_*(A_k ⊗ ℤ[Γ_k])~) ≃ R ⊗_Λ 𝐇^q_nat`
(untwisted structures throughout). -/
def katoR1EG :
    R ⊗[cycIwasawaRing] katoCKLim M E χ hχ q ≃ₗ[R] R ⊗[fullIwasawaRing] katoNAH M E χ hχ q :=
  (katoR1BCLim M E χ hχ q R).trans
    ((LinearEquiv.baseChange fullIwasawaRing R _ _ (katoR1GamLim M E χ hχ q).symm).trans
      (katoR1PlusNat M E χ hχ q R h2).symm)

/-- `p₊` intertwines the base-changed localisation maps. -/
theorem katoR1_plus_comm :
    (katoKLPlusEquiv q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) R h2
        (katoKL_cyc_fullSign R)).toLinearMap ∘ₗ (katoR1KatoLoc M E χ hχ q).baseChange R =
      (katoR1LocG M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).baseChange R ∘ₗ
        (katoR1PlusNat M E χ hχ q R h2).toLinearMap := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    exact congrArg (fun w => r ⊗ₜ[fullIwasawaRing] w)
      (katoR1LocG_P M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) x).symm
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Kato

section KatoKer

attribute [local instance high] katoKLAlgOfCyc

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)
  (R : Type) [CommRing R] [Algebra cycIwasawaRing R] (h2 : IsUnit (2 : R))

theorem katoR1_h2loc_tmul (z : katoGPLocLimTarget M E χ hχ q) (r : R) :
    katoKLH2locEquivKato M E χ hχ q R h2 (r ⊗ₜ z) =
      (katoKLPlusEquiv q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) R h2
        (katoKL_cyc_fullSign R)).symm (r ⊗ₜ (katoKLGamEquivLam M E χ hχ q).symm z) :=
  rfl

theorem katoR1EG_tmul (w : katoCKLim M E χ hχ q) (r : R) :
    katoR1EG M E χ hχ q R h2 (r ⊗ₜ w) =
      (katoR1PlusNat M E χ hχ q R h2).symm (r ⊗ₜ (katoR1GamLim M E χ hχ q).symm w) :=
  rfl

/-- **(B3) The hypothesis `hcompat` of `katoKLKerKato`** for `H = 𝐇^q_nat`,
`locK = katoR1KatoLoc`, `eG = katoR1EG`. -/
theorem katoR1_hcompat :
    katoKLLocKato M E χ hχ q R h2 =
      (katoR1KatoLoc M E χ hχ q).baseChange R ∘ₗ (katoR1EG M E χ hχ q R h2).toLinearMap := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul r w =>
    have e3 : (katoKLGamEquivLam M E χ hχ q).symm (katoGPLocLim M E χ hχ q w) =
        katoR1LocG M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)
          ((katoR1GamLim M E χ hχ q).symm w) :=
      (LinearEquiv.symm_apply_eq _).mpr ((katoR1LocG_lim M E χ hχ q
        ((katoR1GamLim M E χ hχ q).symm w)).trans (congrArg (katoGPLocLim M E χ hχ q)
          ((katoR1GamLim M E χ hχ q).apply_symm_apply w))).symm
    have e4 : katoKLPlusEquiv q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) R h2 (katoKL_cyc_fullSign R)
        ((katoR1KatoLoc M E χ hχ q).baseChange R ((katoR1PlusNat M E χ hχ q R h2).symm
          (r ⊗ₜ (katoR1GamLim M E χ hχ q).symm w))) =
          r ⊗ₜ katoR1LocG M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)
            ((katoR1GamLim M E χ hχ q).symm w) :=
      (LinearMap.congr_fun (katoR1_plus_comm M E χ hχ q R h2)
        ((katoR1PlusNat M E χ hχ q R h2).symm (r ⊗ₜ (katoR1GamLim M E χ hχ q).symm w))).trans
        ((congrArg ((katoR1LocG M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).baseChange R)
          ((katoR1PlusNat M E χ hχ q R h2).apply_symm_apply _)).trans
          (LinearMap.baseChange_tmul _ r _))
    calc katoKLLocKato M E χ hχ q R h2 (r ⊗ₜ w)
        = katoKLH2locEquivKato M E χ hχ q R h2 (r ⊗ₜ katoGPLocLim M E χ hχ q w) := rfl
      _ = (katoKLPlusEquiv q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) R h2
            (katoKL_cyc_fullSign R)).symm (r ⊗ₜ (katoKLGamEquivLam M E χ hχ q).symm
              (katoGPLocLim M E χ hχ q w)) := katoR1_h2loc_tmul M E χ hχ q R h2 _ r
      _ = (katoKLPlusEquiv q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) R h2
            (katoKL_cyc_fullSign R)).symm
              (r ⊗ₜ katoR1LocG M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)
                ((katoR1GamLim M E χ hχ q).symm w)) :=
          congrArg (fun v => (katoKLPlusEquiv q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) R h2
            (katoKL_cyc_fullSign R)).symm (r ⊗ₜ v)) e3
      _ = (katoR1KatoLoc M E χ hχ q).baseChange R
            ((katoR1PlusNat M E χ hχ q R h2).symm (r ⊗ₜ (katoR1GamLim M E χ hχ q).symm w)) :=
          (LinearEquiv.symm_apply_eq _).mpr e4.symm
      _ = ((katoR1KatoLoc M E χ hχ q).baseChange R ∘ₗ (katoR1EG M E χ hχ q R h2).toLinearMap)
            (r ⊗ₜ w) :=
          congrArg ((katoR1KatoLoc M E χ hχ q).baseChange R) (katoR1EG_tmul M E χ hχ q R h2 w r).symm
  | add a b ha hb =>
    exact ((katoKLLocKato M E χ hχ q R h2).map_add a b).trans
      ((congrArg₂ (· + ·) ha hb).trans
        (((katoR1KatoLoc M E χ hχ q).baseChange R ∘ₗ
          (katoR1EG M E χ hχ q R h2).toLinearMap).map_add a b).symm)

/-- **(B3) `ker (R ⊗ katoGPLocLim) ≃ R ⊗_Λ ker katoR1KatoLoc`** for a `cycIwasawaRing`-algebra `R`
with `2 ∈ Rˣ`, flat over `Λ` through `fullProj`. -/
def katoR1KerKato [Module.Flat fullIwasawaRing R] :
    LinearMap.ker (LinearMap.baseChange R (katoGPLocLim M E χ hχ q)) ≃ₗ[R]
      R ⊗[fullIwasawaRing] LinearMap.ker (katoR1KatoLoc M E χ hχ q) :=
  katoKLKerKato M E χ hχ q R h2 (katoNAH M E χ hχ q) (katoR1KatoLoc M E χ hχ q)
    (katoR1EG M E χ hχ q R h2) (katoR1_hcompat M E χ hχ q R h2)

/-- **(B3), `q = 2`.** -/
def katoR1KerKatoTwo [Module.Flat fullIwasawaRing R] :
    LinearMap.ker (LinearMap.baseChange R (katoGPLocLim M E χ hχ 2)) ≃ₗ[R]
      R ⊗[fullIwasawaRing] LinearMap.ker (katoR1KatoLoc M E χ hχ 2) :=
  katoR1KerKato M E χ hχ 2 R h2

end KatoKer

end ZInQ.Manuscript.RC.KatoSupport
