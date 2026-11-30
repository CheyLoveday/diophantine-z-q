import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9LocBase
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalX3Desc
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalFam
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTransCoh

/-! # E9 local model comparison: the leg to `Ext` in degree one

At `S = k16S M`, for a tower `D`, a character `x` and the specialized discrete modules `towMxDisc D x k`:
* `e9LocPhi k : H¹(C⁺_ℤ(X_{x,k})) →+ Ext¹_{G_S}(ℤ, X_{x,k})`, `posToCohomology` followed by the inverse of the
  δ-compatible comparison `e9ExtCont`;
* `e9LocPhi_trans`: it carries `e9MxTrans 1` to `· ∘ Ext.mk₀ towMxMuDisc`;
* `e9LocPhi_act`: it carries the coefficient map of multiplication by `r` to `· ∘ Ext.mk₀ (towMxActDisc r)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits Abelian ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent
  IwasawaLimit ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx
  ZInQ.Manuscript.RC.Even.AppE.towMx_smulCommZ
  ZInQ.Manuscript.RC.Even.AppE.towMx_contSMulZ

variable {M : ℕ} {nb : ℕ} (D : PosTowerData (k16S M) nb) (x : Fin nb → ZMod 2)

theorem towMxDisc_topRep (k : ℕ) :
    (discModToTopRep (GS (k16S M))).obj (towMxDisc D x k) =
      TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k) := rfl

theorem towMxMuDisc_topRep (k : ℕ) :
    (discModToTopRep (GS (k16S M))).map (towMxMuDisc D x k) =
      posTrCoeffZ (RealX2.towMxMu D x k) (RealX2.towMxMu_gsmul D x k) := rfl

/-- **The level leg to `Ext`**: `posToCohomology`, then the inverse of `e9ExtCont`. -/
def e9LocPhi (k : ℕ) :
    (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k)) (HrealS (k16S M))).homology 1 →+
      Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1 :=
  (e9ExtCont (towMxDisc D x k)).symm.toAddMonoidHom.comp
    (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k)) (HrealS (k16S M)) 1).hom.toAddMonoidHom

theorem e9LocPhi_apply (k : ℕ) (c) :
    e9LocPhi D x k c = (e9ExtCont (towMxDisc D x k)).symm
      ((posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k)) (HrealS (k16S M)) 1).hom c) := rfl

/-- **The leg carries the transitions to the `Ext` transitions** (PROVED). -/
theorem e9LocPhi_trans (k : ℕ)
    (c : (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x (k + 1))) (HrealS (k16S M))).homology 1) :
    e9LocPhi D x k (e9MxTrans D x 1 k c) =
      (e9LocPhi D x (k + 1) c).comp (Ext.mk₀ (towMxMuDisc D x k)) (add_zero 1) := by
  apply (e9ExtCont (towMxDisc D x k)).injective
  refine ((e9ExtCont (towMxDisc D x k)).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (e9ExtCont_naturality (towMxMuDisc D x k) _).symm
  refine (posTr_posToCohomology_coeffZ (RealX2.towMxMu D x k) (RealX2.towMxMu_gsmul D x k)
    (HrealS (k16S M)) 1 c).trans ?_
  exact congrArg _ ((e9ExtCont (towMxDisc D x (k + 1))).apply_symm_apply _).symm

/-- Multiplication by `r` on `X_{x,k}`, equivariant. -/
theorem towMx_smul_gsmul (k : ℕ) (r : cycLevel (k + 1)) (g : GS (k16S M)) (m : towMx D x k) :
    DistribSMul.toAddMonoidHom (towMx D x k) r (g • m) =
      g • DistribSMul.toAddMonoidHom (towMx D x k) r m :=
  (smul_comm g r m).symm

/-- **The leg carries the coefficient multiplications to the `Ext` actions** (PROVED). -/
theorem e9LocPhi_act (k : ℕ) (r : cycLevel (k + 1))
    (c : (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k)) (HrealS (k16S M))).homology 1) :
    e9LocPhi D x k ((HomologicalComplex.homologyMap (posCoeffMap (HrealS (k16S M))
        (posTrCoeffZ (DistribSMul.toAddMonoidHom (towMx D x k) r) (towMx_smul_gsmul D x k r))) 1).hom c) =
      (e9LocPhi D x k c).comp (Ext.mk₀ (towMxActDisc D x k r)) (add_zero 1) := by
  apply (e9ExtCont (towMxDisc D x k)).injective
  refine ((e9ExtCont (towMxDisc D x k)).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (e9ExtCont_naturality (towMxActDisc D x k r) _).symm
  refine (posTr_posToCohomology_coeffZ (DistribSMul.toAddMonoidHom (towMx D x k) r)
    (towMx_smul_gsmul D x k r) (HrealS (k16S M)) 1 c).trans ?_
  exact congrArg _ ((e9ExtCont (towMxDisc D x k)).apply_symm_apply _).symm


/-- **The identity bridge** `H^q_cts(G_S, ofDiscreteModule ℤ X_{x,k}) ≃ H^q_cts(G_S, discModToTopRep (towMxDisc))`
(the two topological representations agree by definition). -/
def e9CohZBridge (k q : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology q (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k))) ≃+
      continuousCohomology q ((discModToTopRep (GS (k16S M))).obj (towMxDisc D x k)) :=
  AddEquiv.refl _

theorem e9CohZBridge_apply (k q : ℕ) (c) : e9CohZBridge D x k q c = c := rfl

/-- The bridge is natural along the transitions (rfl). -/
theorem e9CohZBridge_naturality_mu (k q : ℕ)
    (c : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology q (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x (k + 1))))) :
    e9CohZBridge D x k q ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
        (ContinuousMonoidHom.id (GS (k16S M))) (posTrCoeffZ (RealX2.towMxMu D x k) (RealX2.towMxMu_gsmul D x k)) q)
        |>.hom c) =
      ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M)))
        ((discModToTopRep (GS (k16S M))).map (towMxMuDisc D x k)) q (e9CohZBridge D x (k + 1) q c) := rfl

/-- The bridge is natural along the multiplications (rfl). -/
theorem e9CohZBridge_naturality_act (k q : ℕ) (r : cycLevel (k + 1))
    (c : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology q (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k)))) :
    e9CohZBridge D x k q ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
        (ContinuousMonoidHom.id (GS (k16S M)))
        (posTrCoeffZ (DistribSMul.toAddMonoidHom (towMx D x k) r) (towMx_smul_gsmul D x k r)) q) |>.hom c) =
      ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M)))
        ((discModToTopRep (GS (k16S M))).map (towMxActDisc D x k r)) q (e9CohZBridge D x k q c) := rfl

/-! ## A generic constructor of `Λ`-linear maps into `e9LimMod` -/

section LimModMk

attribute [local instance] e9LevAddCommGroup e9ActModule

universe u v

variable {A : ℕ → Type u} [∀ k, AddCommGroup (A k)] (tA : ∀ k, A (k + 1) →+ A k)
  (actA : ∀ k, cycLevel (k + 1) →+* AddMonoid.End (A k))
  (hAct : ∀ k (r : cycLevel (k + 2)) (a : A (k + 1)), tA k (actA (k + 1) r a) = actA k (cycTransition (k + 1) r) (tA k a))
  {V : Type v} [AddCommGroup V] [Module cycIwasawaRing V] (F : ∀ k, V →+ A k)
  (hF : ∀ k v, tA k (F (k + 1) v) = F k v)
  (hFs : ∀ k (l : cycIwasawaRing) v, F k (l • v) = actA k (seqRingLimProj cycTransition (k + 1) l) (F k v))

/-- **A `Λ`-linear map into `e9LimMod`** from compatible, levelwise semilinear additive maps (PROVED). -/
def e9LimModMk : V →ₗ[cycIwasawaRing] e9LimMod tA actA hAct where
  toFun v := ⟨fun k => F k v, (mem_seqLim _).mpr fun k => hF k v⟩
  map_add' v w := Subtype.ext (funext fun k => map_add (F k) v w)
  map_smul' l v := Subtype.ext (funext fun k => hFs k l v)

theorem e9LimModMk_apply (v : V) (k : ℕ) :
    ((e9LimModMk tA actA hAct F hF hFs v : e9LimMod tA actA hAct) : ∀ k, E9Lev actA k) k = F k v := rfl

end LimModMk

/-! ## The `Λ`-linear map to the domain of `ε₁` -/

section Ell

attribute [local instance] e9LevAddCommGroup e9ActModule

variable {N₀ : ℕ} (ℓ : ℕ) (fam : BinaryFamily N₀) (y : Fin fam.b → ZMod 2) [(Ecurve ℓ).IsElliptic]
  {Dl : PosTowerData (k16S (ellFamilyM ℓ fam)) fam.b} (Mo : TowerModel Dl)
  (L : E9XLink Dl (Ecurve ℓ) (familyChar Qb fam y) y)
  (hN : NSW8610ii (k16S (ellFamilyM ℓ fam))) (hS : 2 ∈ k16S (ellFamilyM ℓ fam))

/-- **SMUL-COEFF at the specialized levels** (a hypothesis, discharged by lane (c)'s
`homologyPosComplexIntAddEquiv_smul`): the scalar `r` on `H¹` of the `R`-form positive complex, read over `ℤ`,
is the coefficient map of multiplication by `r`. -/
def E9SmulCoeff (Dl : PosTowerData (k16S (ellFamilyM ℓ fam)) fam.b) (y : Fin fam.b → ZMod 2) : Prop :=
  ∀ (k : ℕ) (r : cycLevel (k + 1))
    (c : (posC (k16S (ellFamilyM ℓ fam)) (cycLevel (k + 1)) (towMx Dl y k)).homology 1),
    homologyPosComplexIntAddEquiv (towMx Dl y k) (HrealS (k16S (ellFamilyM ℓ fam))) 1 (r • c) =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS (k16S (ellFamilyM ℓ fam)))
        (posTrCoeffZ (DistribSMul.toAddMonoidHom (towMx Dl y k) r) (towMx_smul_gsmul Dl y k r))) 1).hom
        (homologyPosComplexIntAddEquiv (towMx Dl y k) (HrealS (k16S (ellFamilyM ℓ fam))) 1 c)

omit [(Ecurve ℓ).IsElliptic] in
/-- The level identification on kernels is `cycLevel`-semilinear, given SMUL-COEFF (PROVED). -/
theorem e9LocE1_smul (hsc : E9SmulCoeff ℓ fam Dl y) (k : ℕ) (r : cycLevel (k + 1)) (v : e9KerLev Mo y k) :
    e9LocE1 Mo y hN hS k (r • v) =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS (k16S (ellFamilyM ℓ fam)))
        (posTrCoeffZ (DistribSMul.toAddMonoidHom (towMx Dl y k) r) (towMx_smul_gsmul Dl y k r))) 1).hom
        (e9LocE1 Mo y hN hS k v) := by
  rw [e9LocE1_apply, e9LocE1_apply, e9LocLevelH_apply, e9LocLevelH_apply, LinearEquiv.map_smul,
    LinearMap.map_smul]
  exact hsc k r _

/-- The level component of `e9LocF`. -/
def e9LocFLev (k : ℕ) (v : LinearMap.ker (e9DLam Mo y).mulVecLin) :
    Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam)))) (towMxDisc Dl y k) 1 :=
  e9LocPhi Dl y k (e9LocE1 Mo y hN hS k ((e9LamKerLim Mo y v : ∀ k, e9KerLev Mo y k) k))

omit [(Ecurve ℓ).IsElliptic] in
theorem e9LocFLev_trans (k : ℕ) (v : LinearMap.ker (e9DLam Mo y).mulVecLin) :
    (e9LocFLev ℓ fam y Mo hN hS (k + 1) v).comp (Ext.mk₀ (towMxMuDisc Dl y k)) (add_zero 1) =
      e9LocFLev ℓ fam y Mo hN hS k v := by
  rw [e9LocFLev, e9LocFLev, ← e9LocPhi_trans, ← e9LocE1_trans]
  congr 2
  exact (e9LamKerLim Mo y v).2 k

/-- The Kato coefficient tower at the character `y`. -/
abbrev e9LocCx (k : ℕ) := (concS (Ecurve ℓ) (familyChar Qb fam y) (isOpen_ker_familyChar Qb fam y)).mod (k + 1)

/-- **The domain of `ε₁` at `y`** (the module of `e9X3Mfull` before `A_𝔭 ⊗`). -/
abbrev e9LocDom1 :=
  e9LimMod (A := e9XLevA (A := e9LocCx ℓ fam y) 1 (e9DescX L (isOpen_ker_familyChar Qb fam y)))
    (e9XTA (A := e9LocCx ℓ fam y) (q := 1)
      (fun k => (concS (Ecurve ℓ) (familyChar Qb fam y) (isOpen_ker_familyChar Qb fam y)).trans (k + 1))
      (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_transHom L (isOpen_ker_familyChar Qb fam y)))
    (e9XAct (A := e9LocCx ℓ fam y) (q := 1) (e9DescX L (isOpen_ker_familyChar Qb fam y))
      (e9DescX_actRing L (isOpen_ker_familyChar Qb fam y)))
    (e9XHAct (A := e9LocCx ℓ fam y) (q := 1)
      (fun k => (concS (Ecurve ℓ) (familyChar Qb fam y) (isOpen_ker_familyChar Qb fam y)).trans (k + 1))
      (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_transHom L (isOpen_ker_familyChar Qb fam y))
      (e9DescX_actRing L (isOpen_ker_familyChar Qb fam y)) (e9DescX_act_trans L (isOpen_ker_familyChar Qb fam y)))

/-- The level component of `e9LocF`, as an additive map. -/
def e9LocFLevHom (k : ℕ) :
    LinearMap.ker (e9DLam Mo y).mulVecLin →+ Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam)))) (towMxDisc Dl y k) 1 :=
  (e9LocPhi Dl y k).comp ((e9LocE1 Mo y hN hS k).toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom (fun k => e9KerLev Mo y k) k).comp
      ((invLim (fun k => e9KerLev Mo y k) (e9KerTrans Mo y)).subtype.comp (e9LamKerLim Mo y).toAddMonoidHom)))

omit [(Ecurve ℓ).IsElliptic] in
theorem e9LocFLev_smul (hsc : E9SmulCoeff ℓ fam Dl y) (k : ℕ) (l : cycIwasawaRing)
    (v : LinearMap.ker (e9DLam Mo y).mulVecLin) :
    e9LocFLev ℓ fam y Mo hN hS k (l • v) =
      (e9LocFLev ℓ fam y Mo hN hS k v).comp (Ext.mk₀ (towMxActDisc Dl y k
        (seqRingLimProj cycTransition (k + 1) l))) (add_zero 1) := by
  rw [e9LocFLev, e9LocFLev, e9LamKerLim_smul, e9LocE1_smul ℓ fam y Mo hN hS hsc, e9LocPhi_act]

-- The defeq checks of the transition/action arguments against `e9XTA` / `e9XAct` need depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **The `Λ`-linear degree-one map** `f : ker DΛ → lim_k Ext¹(ℤ, X_{y,k})`, levelwise
`Ext⁻¹ ∘ posToCohomology ∘ e9LocE1` (given SMUL-COEFF). -/
def e9LocF (hsc : E9SmulCoeff ℓ fam Dl y) :
    LinearMap.ker (e9DLam Mo y).mulVecLin →ₗ[cycIwasawaRing] e9LocDom1 ℓ fam y L :=
  e9LimModMk (A := e9XLevA (A := e9LocCx ℓ fam y) 1 (e9DescX L (isOpen_ker_familyChar Qb fam y)))
    (e9XTA (A := e9LocCx ℓ fam y) (q := 1)
      (fun k => (concS (Ecurve ℓ) (familyChar Qb fam y) (isOpen_ker_familyChar Qb fam y)).trans (k + 1))
      (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_transHom L (isOpen_ker_familyChar Qb fam y)))
    (e9XAct (A := e9LocCx ℓ fam y) (q := 1) (e9DescX L (isOpen_ker_familyChar Qb fam y))
      (e9DescX_actRing L (isOpen_ker_familyChar Qb fam y)))
    (e9XHAct (A := e9LocCx ℓ fam y) (q := 1)
      (fun k => (concS (Ecurve ℓ) (familyChar Qb fam y) (isOpen_ker_familyChar Qb fam y)).trans (k + 1))
      (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_transHom L (isOpen_ker_familyChar Qb fam y))
      (e9DescX_actRing L (isOpen_ker_familyChar Qb fam y)) (e9DescX_act_trans L (isOpen_ker_familyChar Qb fam y)))
    (e9LocFLevHom ℓ fam y Mo hN hS) (fun k v => e9LocFLev_trans ℓ fam y Mo hN hS k v)
    (fun k l v => e9LocFLev_smul ℓ fam y Mo hN hS hsc k l v)

-- The defeq check of the level against `e9LimMod`'s carrier needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **The levels of `e9LocF`** (rfl). -/
theorem e9LocF_apply (hsc : E9SmulCoeff ℓ fam Dl y) (v : LinearMap.ker (e9DLam Mo y).mulVecLin) (k : ℕ) :
    (e9LocF ℓ fam y Mo L hN hS hsc v).1 k =
      (e9ExtCont (towMxDisc Dl y k)).symm
        ((posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))
          (HrealS (k16S (ellFamilyM ℓ fam))) 1).hom
          ((e9LocKerLim Mo y hN hS v : ∀ k, (posComplex (TauCeti.ofDiscreteModule ℤ
            (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k)) (HrealS (k16S (ellFamilyM ℓ fam)))).homology 1) k)) := rfl

end Ell

end ZInQ.Manuscript.RC.Even.AppE
