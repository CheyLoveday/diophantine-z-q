import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9LocSq

/-! # E9 local model comparison: the limit in degree one over the Iwasawa algebra

For a tower `D`, a character `x` and a tower model `Mo`, with `Λ = cycIwasawaRing` and the `x`-specialized
matrix `DΛ := bcMat (towLamX x) Mo.DA` over `Λ`:
* `e9KerLev Mo x k := ker (bcMat (charTow x k) (Mo.Dk k))` with the transitions `e9KerTrans` (reduction
  along `cycTransition`);
* `e9LamKerLim : ker DΛ ≃+ invLim_k (e9KerLev Mo x k)` (`Λ` is the limit of its levels), level formula
  `e9LamKerLim_apply` (rfl) and semilinearity `e9LamKerLim_smul`;
* `e9LocE1 k : e9KerLev Mo x k ≃+ H¹(C⁺(X_{x,k}))` over `ℤ`, compatible with the transitions
  (`e9LocE1_trans`, from the transition squares);
* **`e9LocKerLim : ker DΛ ≃+ invLim_k H¹(C⁺(X_{x,k}))`** (over `ℤ`, along `e9MxTrans 1`), with level
  formula `e9LocKerLim_apply`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent IwasawaLimit

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx
  ZInQ.Manuscript.RC.Even.AppE.towMx_smulCommZ
  ZInQ.Manuscript.RC.Even.AppE.towMx_contSMulZ

/-! ## `Λ` is the limit of its levels -/

section LamLim

theorem cycProj_comp (k : ℕ) :
    (cycTransition (k + 1)).comp (seqRingLimProj cycTransition (k + 1 + 1)) =
      seqRingLimProj cycTransition (k + 1) :=
  RingHom.ext fun l => seqRingLimProj_compat cycTransition (k + 1) l

theorem cycProj_sep (a : cycIwasawaRing) (ha : ∀ k, seqRingLimProj cycTransition (k + 1) a = 0) :
    a = 0 := by
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    have h := a.2 0
    change cycTransition 0 (a.1 1) = a.1 0 at h
    rw [← h]
    have h1 : a.1 1 = 0 := ha 0
    rw [h1, map_zero]
    rfl
  | succ k => exact ha k

theorem cycProj_lift (v : ∀ k, cycLevel (k + 1))
    (hv : ∀ k, cycTransition (k + 1) (v (k + 1)) = v k) :
    ∃ a : cycIwasawaRing, ∀ k, seqRingLimProj cycTransition (k + 1) a = v k := by
  refine ⟨⟨fun n => Nat.casesOn (motive := fun n => cycLevel n) n (cycTransition 0 (v 0)) v, ?_⟩,
    fun k => rfl⟩
  intro n
  cases n with
  | zero => rfl
  | succ k => exact hv k

end LamLim

variable {S : Finset ℕ} {nb : ℕ} {D : PosTowerData S nb} (Mo : TowerModel D) (x : Fin nb → ZMod 2)

/-! ## The level kernels -/

section Ker

/-- The level kernel `ker (charTow x k (D_k))`. -/
abbrev e9KerLev (k : ℕ) : Submodule (cycLevel (k + 1)) (Fin Mo.n₁ → cycLevel (k + 1)) :=
  LinearMap.ker (bcMat (charTow x k) (Mo.Dk k)).mulVecLin

theorem e9Ker_map_mem (k : ℕ) (v : e9KerLev Mo x (k + 1)) :
    (fun i => cycTransition (k + 1) ((v : Fin Mo.n₁ → cycLevel (k + 1 + 1)) i)) ∈ e9KerLev Mo x k := by
  have hv : Matrix.mulVec (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1)))
      (v : Fin Mo.n₁ → cycLevel (k + 1 + 1)) = 0 := v.2
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← bcMat_cycTransition_charTow D x Mo k]
  funext j
  have hj : cycTransition (k + 1) (Matrix.mulVec (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1)))
      (v : Fin Mo.n₁ → cycLevel (k + 1 + 1)) j) = 0 := by
    rw [hv]
    exact map_zero _
  refine Eq.trans ?_ hj
  simp only [Matrix.mulVec, dotProduct, bcMat_eq, Matrix.map_apply, map_sum, map_mul]

/-- The transition of the level kernels: `v ↦ cycTransition ∘ v`. -/
def e9KerTrans (k : ℕ) : e9KerLev Mo x (k + 1) →+ e9KerLev Mo x k where
  toFun v := ⟨_, e9Ker_map_mem Mo x k v⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem e9KerTrans_apply (k : ℕ) (v : e9KerLev Mo x (k + 1)) :
    ((e9KerTrans Mo x k v : e9KerLev Mo x k) : Fin Mo.n₁ → cycLevel (k + 1)) =
      fun i => cycTransition (k + 1) ((v : Fin Mo.n₁ → cycLevel (k + 1 + 1)) i) := rfl

/-- The `x`-specialized matrix over `Λ`. -/
abbrev e9DLam : Matrix (Fin Mo.n₂) (Fin Mo.n₁) cycIwasawaRing := bcMat (towLamX x) Mo.DA

/-- **`ker DΛ` is the limit of the level kernels** (PROVED). -/
def e9LamKerLim :
    LinearMap.ker (e9DLam Mo x).mulVecLin ≃+ invLim (fun k => e9KerLev Mo x k) (e9KerTrans Mo x) :=
  (matLimKerEquiv (Rk := fun k => cycLevel (k + 1)) (e9DLam Mo x)
      (fun k => seqRingLimProj cycTransition (k + 1)) (fun k => cycTransition (k + 1))
      cycProj_comp cycProj_sep cycProj_lift).trans
    { toFun := fun v => ⟨fun k => ⟨(v : ∀ k, Fin Mo.n₁ → cycLevel (k + 1)) k, by
          have h := v.2.2 k
          change Matrix.mulVec ((e9DLam Mo x).map (seqRingLimProj cycTransition (k + 1))) _ = 0 at h
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, bcMat_charTow_level Mo x k]
          exact h⟩, fun k => Subtype.ext (funext fun i => v.2.1 k i)⟩
      invFun := fun c => ⟨fun k => (c.1 k).1, fun k i => congrFun (congrArg Subtype.val (c.2 k)) i,
        fun k => by
          have h := (c.1 k).2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, bcMat_charTow_level Mo x k] at h
          exact h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

theorem e9LamKerLim_apply (v : LinearMap.ker (e9DLam Mo x).mulVecLin) (k : ℕ) :
    (((e9LamKerLim Mo x v : invLim _ _) : ∀ k, e9KerLev Mo x k) k : Fin Mo.n₁ → cycLevel (k + 1)) =
      fun i => seqRingLimProj cycTransition (k + 1) ((v : Fin Mo.n₁ → cycIwasawaRing) i) := rfl

theorem e9LamKerLim_smul (l : cycIwasawaRing) (v : LinearMap.ker (e9DLam Mo x).mulVecLin) (k : ℕ) :
    ((e9LamKerLim Mo x (l • v) : invLim _ _) : ∀ k, e9KerLev Mo x k) k =
      seqRingLimProj cycTransition (k + 1) l •
        ((e9LamKerLim Mo x v : invLim _ _) : ∀ k, e9KerLev Mo x k) k := by
  apply Subtype.ext
  funext i
  change seqRingLimProj cycTransition (k + 1) (l * (v : Fin Mo.n₁ → cycIwasawaRing) i) = _
  rw [map_mul]
  rfl

end Ker

/-! ## The level identifications on kernels and the limit -/

section E1

variable (hN : NSW8610ii S) (hS : 2 ∈ S)

/-- The level identification on kernels (degree one), over `ℤ`. -/
def e9LocE1 (k : ℕ) :
    e9KerLev Mo x k ≃+ (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S)).homology 1 :=
  (twoTrH1Equiv (bcMat (charTow x k) (Mo.Dk k))).toAddEquiv.trans (e9LocLevelH D x k Mo hN hS 1)

theorem e9LocE1_apply (k : ℕ) (v : e9KerLev Mo x k) :
    e9LocE1 Mo x hN hS k v = e9LocLevelH D x k Mo hN hS 1 (twoTrH1Equiv (bcMat (charTow x k) (Mo.Dk k)) v) :=
  rfl

/-- The level identifications on kernels commute with the transitions (PROVED). -/
theorem e9LocE1_trans (k : ℕ) (v : e9KerLev Mo x (k + 1)) :
    e9LocE1 Mo x hN hS k (e9KerTrans Mo x k v) = e9MxTrans D x 1 k (e9LocE1 Mo x hN hS (k + 1) v) := by
  rw [e9LocE1_apply, e9LocE1_apply, ← e9LocSquare_holds D x Mo hN hS 1 k]
  congr 1
  rw [e9LocRed, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  have h1 := twoTrRedH_one (cycTransition (k + 1)) (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))) v
  erw [h1, matHom_one_twoTrH1Equiv]
  rfl

/-- **The degree-one limit** (PROVED): `ker DΛ` is the inverse limit of `H¹` of the positive complexes of the
specialized levels over `ℤ` along `e9MxTrans 1`. -/
def e9LocKerLim :
    LinearMap.ker (e9DLam Mo x).mulVecLin ≃+
      invLim (fun k => (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S)).homology 1)
        (fun k => e9MxTrans D x 1 k) :=
  (e9LamKerLim Mo x).trans
    (towInvLimCongr _ _ (e9LocE1 Mo x hN hS) (e9LocE1_trans Mo x hN hS))

theorem e9LocKerLim_apply (v : LinearMap.ker (e9DLam Mo x).mulVecLin) (k : ℕ) :
    (e9LocKerLim Mo x hN hS v : ∀ k, (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k))
      (HrealS S)).homology 1) k =
      e9LocE1 Mo x hN hS k (((e9LamKerLim Mo x v : invLim _ _) : ∀ k, e9KerLev Mo x k) k) := rfl

/-- The `x`-specialization of a `Λ[G]`-kernel vector lies in `ker DΛ`. -/
theorem towLamX_mem_ker (v : LinearMap.ker Mo.DA.mulVecLin) :
    (fun i => towLamX x ((v : Fin Mo.n₁ → Outer.LamGroupRing nb) i)) ∈ LinearMap.ker (e9DLam Mo x).mulVecLin :=
  twoTr_ker_map _ _ v

/-- **The levels of a base-changed `Λ[G]`-cycle** (PROVED): the `k`-th component of `e9LocKerLim` at
`towLamX x ∘ v` is the level identification of the reduction of the level class of `v`
(the form of lane (c)'s level statements). -/
theorem e9LocKerLim_bc (v : LinearMap.ker Mo.DA.mulVecLin) (k : ℕ) :
    (e9LocKerLim Mo x hN hS ⟨_, towLamX_mem_ker Mo x v⟩ : ∀ k, (posComplex (TauCeti.ofDiscreteModule ℤ (GS S)
      (towMx D x k)) (HrealS S)).homology 1) k =
      homologyPosComplexIntAddEquiv (towMx D x k) (HrealS S) 1
        ((HomologicalComplex.homologyMap (e9LocLev D x k Mo) 1).hom
          (twoTrRedH (charTow x k) (Mo.Dk k) 1 (twoTrH1Equiv (Mo.Dk k)
            ⟨(Mo.kerLimEquiv v : ∀ k, Fin Mo.n₁ → towR nb k) k,
              LinearMap.mem_ker.2 ((Mo.kerLimEquiv v).2.1 k)⟩))) := by
  rw [e9LocKerLim_apply, e9LocE1_apply, e9LocLevelH_apply, twoTrRedH_one]
  congr 3
  apply Subtype.ext
  funext i
  change seqRingLimProj cycTransition (k + 1) (towLamX x _) = charTow x k (towLam nb k _)
  exact (RingHom.congr_fun (charTow_comp_towLam x k) _).symm

end E1

end ZInQ.Manuscript.RC.Even.AppE
