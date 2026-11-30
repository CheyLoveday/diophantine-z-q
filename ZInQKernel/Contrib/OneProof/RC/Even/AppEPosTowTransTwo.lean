import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTrans
import ZInQKernel.Contrib.OneProof.RC.Even.E5Compat

/-!
# The two-term analogue of (α) = (β)

Let `ρ : R' →+* R` be a map of commutative rings and `D'` a matrix over `R'`.

* `twoTrRedH ρ D' i : H^i(twoTermComplex D') →+ H^i(twoTermComplex (bcMat ρ D'))`, the reduction
  `v ↦ ρ ∘ v` on cohomology, satisfies `H^i(bcTwoTermHom ρ D') ∘ twoTrRedH = posTrUnitH`
  (`twoTr_bcTwoTermHom_redH`).
* `twoTrH1Equiv D : ker D ≃ₗ H¹(twoTermComplex D)` and
  `twoTrH2Equiv D : R^{n₂} ⧸ im D ≃ₗ H²(twoTermComplex D)`, sending `v` (resp. the class of `w`) to the
  class of `(tt0 D).inv v` (resp. `(tt1 D).inv w`); through them `twoTrRedH` is `v ↦ ρ ∘ v`
  (`twoTrRedH_one`, `twoTrRedH_two`).
* The transfer corollary (`twoTr_transfer_redH`): `H^i(transfer ρ β D' g') ∘ twoTrRedH` is
  `H^i(β) ∘ posTrUnitH ∘ H^i(g')`.
-/

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

/-! ### Classes in degrees one and two of a two-term complex -/

section Concrete

variable {S : Type} [CommRing S]

/-- PROVED: the concrete homology of a short complex of modules on the class of a cycle. -/
theorem twoTr_moduleCatHomologyIso_cls (Q : ShortComplex (ModuleCat.{0} S))
    (z : LinearMap.ker Q.g.hom) :
    Q.moduleCatHomologyIso.hom.hom (posTrCls Q z) = Submodule.Quotient.mk z :=
  (Q.π_moduleCatCyclesIso_hom_apply _).trans
    (congrArg (Submodule.mkQ _) (moduleCatIso_hom_inv_apply Q.moduleCatCyclesIso z))

/-- PROVED: `twoTermHomologyOneEquiv` on the class of a cycle. -/
theorem twoTr_oneEquiv_cls (Q : CochainComplex (ModuleCat.{0} S) ℤ)
    (z : LinearMap.ker (Q.sc 1).g.hom) :
    ((twoTermHomologyOneEquiv Q (posTrCls (Q.sc 1) z) : LinearMap.ker (twoTermDbar Q)) :
      Q.X 1 ⧸ twoTermB1 Q) = Submodule.Quotient.mk z.1 := by
  have hp : (ComplexShape.up ℤ).prev 1 = 0 := by rw [CochainComplex.prev]; norm_num
  have hn : (ComplexShape.up ℤ).next 1 = 2 := by rw [CochainComplex.next]; norm_num
  have h := posTrCls_homologyMap (Q.isoSc' 0 1 2 hp hn).hom z ⟨z.1, by
    rw [← hn]; exact z.2⟩ rfl
  change ((twoTermH1OfHomology Q ((Q.sc' 0 1 2).moduleCatHomologyIso.hom.hom
    ((ShortComplex.homologyMap (Q.isoSc' 0 1 2 hp hn).hom).hom (posTrCls (Q.sc 1) z)))) :
      Q.X 1 ⧸ twoTermB1 Q) = _
  rw [h, twoTr_moduleCatHomologyIso_cls]
  rfl

variable {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) S)

/-- PROVED: `(tt0 D).inv v` is a cycle for `v ∈ ker D`. -/
theorem twoTr_mem_one (v : LinearMap.ker D.mulVecLin) :
    (E5.tt0 D).inv.hom v.1 ∈ LinearMap.ker ((twoTermComplex D).sc 1).g.hom := by
  have hn : (ComplexShape.up ℤ).next 1 = 2 := by rw [CochainComplex.next]; norm_num
  change ((twoTermComplex D).d 1 ((ComplexShape.up ℤ).next 1)).hom _ = 0
  rw [hn]
  exact twoTermComplex_d12_inv D v

/-- PROVED: every element of degree two is a cycle. -/
theorem twoTr_mem_two (w : Fin n₂ → S) :
    (E5.tt1 D).inv.hom w ∈ LinearMap.ker ((twoTermComplex D).sc 2).g.hom := by
  change ((twoTermComplex D).d 2 ((ComplexShape.up ℤ).next 2)).hom _ = 0
  rw [HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (by decide)]
  rfl

/-- **`ker D ≃ H¹`**: `v ↦ [(tt0 D).inv v]`. -/
noncomputable def twoTrH1Equiv : LinearMap.ker D.mulVecLin ≃ₗ[S] (twoTermComplex D).homology 1 :=
  (LinearEquiv.ofBijective (twoTermH1ClassMap D (𝟙 _))
    (bijective_twoTermH1ClassMap D (𝟙 _) inferInstance)).trans
      (twoTermHomologyOneEquiv (twoTermComplex D)).symm

/-- PROVED: `twoTrH1Equiv D v` is the class of `(tt0 D).inv v`. -/
theorem twoTrH1Equiv_apply (v : LinearMap.ker D.mulVecLin) :
    twoTrH1Equiv D v = posTrCls ((twoTermComplex D).sc 1) ⟨_, twoTr_mem_one D v⟩ := by
  apply (twoTermHomologyOneEquiv (twoTermComplex D)).injective
  rw [twoTrH1Equiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [twoTr_oneEquiv_cls]
  rfl

/-- PROVED: the kernel of the zero differential out of degree two is everything. -/
theorem twoTr_ker_top : LinearMap.ker ((twoTermComplex D).sc' 1 2 3).g.hom = ⊤ := by
  have h0 : (twoTermComplex D).d 2 3 = 0 := HomologicalComplex.double_d_eq_zero₀ _ _ 2 3 (by decide)
  change LinearMap.ker ((twoTermComplex D).d 2 3).hom = ⊤
  rw [h0, ModuleCat.hom_zero]
  exact LinearMap.ker_zero

/-- `R^{n₂} ≃ ker(d²)`, `w ↦ (tt1 D).inv w`. -/
noncomputable def twoTrTwoEquiv : (Fin n₂ → S) ≃ₗ[S] LinearMap.ker ((twoTermComplex D).sc' 1 2 3).g.hom :=
  (E5.tt1 D).toLinearEquiv.symm.trans (LinearEquiv.ofTop _ (twoTr_ker_top D)).symm

/-- PROVED: under `twoTrTwoEquiv`, the image of `D` is the image of `d¹`. -/
theorem twoTr_range_eq :
    (LinearMap.range D.mulVecLin).map (twoTrTwoEquiv D : (Fin n₂ → S) →ₗ[S] _) =
      LinearMap.range ((twoTermComplex D).sc' 1 2 3).moduleCatToCycles := by
  have hd : ∀ t, ((twoTermComplex D).d 1 2).hom t =
      (E5.tt1 D).inv.hom (D.mulVecLin ((E5.tt0 D).hom.hom t)) := fun t => by
    rw [E5.tt_d12]
    rfl
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, hu⟩
    refine ⟨(E5.tt0 D).inv.hom u, Subtype.ext ?_⟩
    rw [← hu]
    change ((twoTermComplex D).d 1 2).hom ((E5.tt0 D).inv.hom u) = (E5.tt1 D).inv.hom (D.mulVecLin u)
    rw [hd, moduleCatIso_hom_inv_apply]
  · rintro ⟨t, ht⟩
    refine ⟨D.mulVecLin ((E5.tt0 D).hom.hom t), ⟨_, rfl⟩, Subtype.ext ?_⟩
    change (E5.tt1 D).inv.hom (D.mulVecLin ((E5.tt0 D).hom.hom t)) = y
    rw [← hd]
    exact congrArg Subtype.val ht

/-- `coker D` as the concrete degree-two homology `ker / im` of the two-term complex. -/
noncomputable def twoTrCokerEquiv : ((Fin n₂ → S) ⧸ LinearMap.range D.mulVecLin) ≃ₗ[S]
    ((twoTermComplex D).sc' 1 2 3).moduleCatLeftHomologyData.H :=
  Submodule.Quotient.equiv _ _ (twoTrTwoEquiv D) (twoTr_range_eq D)

/-- The identification of `H²` with the concrete homology `ker / im` of `sc' 1 2 3`. -/
noncomputable def twoTrH2Iso :
    (twoTermComplex D).homology 2 ≅ ((twoTermComplex D).sc' 1 2 3).moduleCatLeftHomologyData.H :=
  (twoTermComplex D).homologyIsoSc' 1 2 3 (by rw [CochainComplex.prev]; norm_num)
    (by rw [CochainComplex.next]; norm_num) ≪≫ ((twoTermComplex D).sc' 1 2 3).moduleCatHomologyIso

/-- **`coker D ≃ H²`**: the class of `w` goes to the class of `(tt1 D).inv w`. -/
noncomputable def twoTrH2Equiv :
    ((Fin n₂ → S) ⧸ LinearMap.range D.mulVecLin) ≃ₗ[S] (twoTermComplex D).homology 2 :=
  (twoTrCokerEquiv D).trans (twoTrH2Iso D).toLinearEquiv.symm

/-- PROVED: `twoTrH2Equiv D [w]` is the class of `(tt1 D).inv w`. -/
theorem twoTrH2Equiv_mk (w : Fin n₂ → S) :
    twoTrH2Equiv D (Submodule.Quotient.mk w) =
      posTrCls ((twoTermComplex D).sc 2) ⟨_, twoTr_mem_two D w⟩ := by
  have hp : (ComplexShape.up ℤ).prev 2 = 1 := by rw [CochainComplex.prev]; norm_num
  have hn : (ComplexShape.up ℤ).next 2 = 3 := by rw [CochainComplex.next]; norm_num
  apply (twoTrH2Iso D).toLinearEquiv.injective
  rw [twoTrH2Equiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have h := posTrCls_homologyMap ((twoTermComplex D).isoSc' 1 2 3 hp hn).hom ⟨_, twoTr_mem_two D w⟩
    ⟨(E5.tt1 D).inv.hom w, by rw [twoTr_ker_top]; trivial⟩ rfl
  change _ = ((twoTermComplex D).sc' 1 2 3).moduleCatHomologyIso.hom.hom
    ((ShortComplex.homologyMap ((twoTermComplex D).isoSc' 1 2 3 hp hn).hom).hom
      (posTrCls ((twoTermComplex D).sc 2) ⟨_, twoTr_mem_two D w⟩))
  rw [h, twoTr_moduleCatHomologyIso_cls]
  rfl

end Concrete

/-! ### The reduction `v ↦ ρ ∘ v` -/

section Reduction

variable {R' R : Type} [CommRing R'] [CommRing R] (ρ : R' →+* R) {n₁ n₂ : ℕ}
  (D : Matrix (Fin n₂) (Fin n₁) R')

/-- The reduction `v ↦ ρ ∘ v` of the two-term complex of `D`, as a map of complexes of
`R'`-modules into the restriction of scalars of the two-term complex of `bcMat ρ D`. -/
noncomputable def twoTrRedHom :
    twoTermComplex D ⟶
      ((ModuleCat.restrictScalars ρ).mapHomologicalComplex _).obj (twoTermComplex (bcMat ρ D)) :=
  HomologicalComplex.mkHomFromDouble twoTermRel12 (by decide)
    (finFunRestrictHom ρ (Fin n₁) ≫ (ModuleCat.restrictScalars ρ).map (E5.tt0 (bcMat ρ D)).inv)
    (finFunRestrictHom ρ (Fin n₂) ≫ (ModuleCat.restrictScalars ρ).map (E5.tt1 (bcMat ρ D)).inv)
    (ModuleCat.hom_ext (LinearMap.ext fun v => by
      change ((twoTermComplex (bcMat ρ D)).d 1 2).hom ((E5.tt0 (bcMat ρ D)).inv.hom (fun j => ρ (v j))) =
        (E5.tt1 (bcMat ρ D)).inv.hom (fun j => ρ (D.mulVec v j))
      rw [E5.tt_d12]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Matrix.mulVecLin_apply]
      exact congrArg (E5.tt1 (bcMat ρ D)).inv.hom (funext fun j =>
        (congrArg (fun t => (bcMat ρ D).mulVec t j) (moduleCatIso_hom_inv_apply (E5.tt0 (bcMat ρ D))
          (fun j => ρ (v j)))).trans (RingHom.map_mulVec ρ D v j).symm)))
    (fun k _ => by
      change _ ≫ (ModuleCat.restrictScalars ρ).map ((twoTermComplex (bcMat ρ D)).d 2 k) = 0
      rw [HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (by decide), Functor.map_zero,
        Limits.comp_zero])

/-- PROVED: `twoTrRedHom` in degree one. -/
theorem twoTrRedHom_f_one (v : Fin n₁ → R') :
    ((twoTrRedHom ρ D).f 1).hom ((E5.tt0 D).inv.hom v) = (E5.tt0 (bcMat ρ D)).inv.hom (fun j => ρ (v j)) := by
  rw [twoTrRedHom, ← ConcreteCategory.comp_apply, HomologicalComplex.mkHomFromDouble_f₀,
    Iso.inv_hom_id_assoc]
  rfl

/-- PROVED: `twoTrRedHom` in degree two. -/
theorem twoTrRedHom_f_two (w : Fin n₂ → R') :
    ((twoTrRedHom ρ D).f 2).hom ((E5.tt1 D).inv.hom w) = (E5.tt1 (bcMat ρ D)).inv.hom (fun j => ρ (w j)) := by
  rw [twoTrRedHom, ← ConcreteCategory.comp_apply, HomologicalComplex.mkHomFromDouble_f₁,
    Iso.inv_hom_id_assoc]
  rfl

/-- **The reduction on cohomology**: `[v] ↦ [ρ ∘ v]`, as additive groups. -/
noncomputable def twoTrRedH (i : ℤ) :
    (twoTermComplex D).homology i →+ (twoTermComplex (bcMat ρ D)).homology i :=
  (HomologicalComplex.homologyMap (twoTrRedHom ρ D) i ≫
    (((twoTermComplex (bcMat ρ D)).sc i).mapHomologyIso
      (ModuleCat.restrictScalars ρ)).hom).hom.toAddMonoidHom

/-- PROVED: `twoTrRedH` on the class of a cycle. -/
theorem twoTrRedH_cls (i : ℤ) (z : LinearMap.ker ((twoTermComplex D).sc i).g.hom) :
    twoTrRedH ρ D i (posTrCls _ z) = posTrCls ((twoTermComplex (bcMat ρ D)).sc i)
      ⟨_, (posTrCyc (twoTrRedHom ρ D) i z).2⟩ := by
  change (((twoTermComplex (bcMat ρ D)).sc i).mapHomologyIso (ModuleCat.restrictScalars ρ)).hom.hom
    ((HomologicalComplex.homologyMap (twoTrRedHom ρ D) i).hom (posTrCls _ z)) = _
  rw [posTrCls_hc' (twoTrRedHom ρ D) i z]
  exact posTrCls_mapHomologyIso_hom ρ _ _ _ rfl

/-- PROVED: on complexes, the reduction followed by `bcTwoTermHom` is the unit `x ↦ 1 ⊗ x`. -/
theorem twoTr_redHom_bc :
    twoTrRedHom ρ D ≫ ((ModuleCat.restrictScalars ρ).mapHomologicalComplex _).map (bcTwoTermHom ρ D) =
      posTrUnitHom ρ (twoTermComplex D) := by
  refine HomologicalComplex.from_double_hom_ext ?_ ?_
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨v, rfl⟩ : ∃ v, x = (E5.tt0 D).inv.hom v :=
      ⟨(E5.tt0 D).hom.hom x, (moduleCatIso_inv_hom_apply _ _).symm⟩
    change ((bcTwoTermHom ρ D).f 1).hom (((twoTrRedHom ρ D).f 1).hom ((E5.tt0 D).inv.hom v)) =
      bcUnitMap ρ _ ((E5.tt0 D).inv.hom v)
    rw [twoTrRedHom_f_one]
    erw [bcTwoTermHom_f_one, bcFinFunEquiv_apply_comp]
    exact ModuleCat.ExtendScalars.map_tmul ρ _ 1 v
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨w, rfl⟩ : ∃ w, x = (E5.tt1 D).inv.hom w :=
      ⟨(E5.tt1 D).hom.hom x, (moduleCatIso_inv_hom_apply _ _).symm⟩
    change ((bcTwoTermHom ρ D).f 2).hom (((twoTrRedHom ρ D).f 2).hom ((E5.tt1 D).inv.hom w)) =
      bcUnitMap ρ _ ((E5.tt1 D).inv.hom w)
    rw [twoTrRedHom_f_two]
    erw [E5.bcTwoTermHom_f_two, bcFinFunEquiv_apply_comp]
    exact ModuleCat.ExtendScalars.map_tmul ρ _ 1 w

/-- PROVED: **the two-term analogue of (α) = (β)**: `H^i(bcTwoTermHom) ∘ twoTrRedH = posTrUnitH`. -/
theorem twoTr_bcTwoTermHom_redH (i : ℤ) (c : (twoTermComplex D).homology i) :
    (HomologicalComplex.homologyMap (bcTwoTermHom ρ D) i).hom (twoTrRedH ρ D i c) =
      posTrUnitH ρ _ i c := by
  obtain ⟨z, rfl⟩ := posTrCls_surjective _ c
  rw [twoTrRedH_cls, posTrCls_hc', posTrUnitH_cls]
  exact posTrCls_congr _ (congrArg (fun f => (f.f i).hom z.1) (twoTr_redHom_bc ρ D))

/-- PROVED: `ρ ∘ v` lies in the kernel of `bcMat ρ D` for `v ∈ ker D`. -/
theorem twoTr_ker_map (v : LinearMap.ker D.mulVecLin) :
    (fun j => ρ (v.1 j)) ∈ LinearMap.ker (bcMat ρ D).mulVecLin :=
  LinearMap.mem_ker.2 (funext fun j => (RingHom.map_mulVec ρ D v.1 j).symm.trans
    ((congrArg ρ (congrFun (LinearMap.mem_ker.1 v.2) j)).trans (map_zero ρ)))

/-- PROVED: **degree one**: through `twoTrH1Equiv`, `twoTrRedH` is `v ↦ ρ ∘ v`. -/
theorem twoTrRedH_one (v : LinearMap.ker D.mulVecLin) :
    twoTrRedH ρ D 1 (twoTrH1Equiv D v) = twoTrH1Equiv (bcMat ρ D) ⟨_, twoTr_ker_map ρ D v⟩ := by
  rw [twoTrH1Equiv_apply, twoTrH1Equiv_apply, twoTrRedH_cls]
  exact posTrCls_congr _ (twoTrRedHom_f_one ρ D v.1)

/-- PROVED: **degree two**: through `twoTrH2Equiv`, `twoTrRedH` is `[w] ↦ [ρ ∘ w]`. -/
theorem twoTrRedH_two (w : Fin n₂ → R') :
    twoTrRedH ρ D 2 (twoTrH2Equiv D (Submodule.Quotient.mk w)) =
      twoTrH2Equiv (bcMat ρ D) (Submodule.Quotient.mk (fun j => ρ (w j))) := by
  rw [twoTrH2Equiv_mk, twoTrH2Equiv_mk, twoTrRedH_cls]
  exact posTrCls_congr _ (twoTrRedHom_f_two ρ D w)

/-- PROVED: **the transfer corollary**: for `β : R ⊗ K' ⟶ K` and `g' : twoTermComplex D ⟶ K'`,
`H^i(transfer ρ β D g') ∘ twoTrRedH = H^i(β) ∘ posTrUnitH ∘ H^i(g')`. -/
theorem twoTr_transfer_redH {K' : CochainComplex (ModuleCat.{0} R') ℤ}
    {K : CochainComplex (ModuleCat.{0} R) ℤ} (β : baseChangeComplex ρ K' ⟶ K)
    (g' : twoTermComplex D ⟶ K') (i : ℤ) (c : (twoTermComplex D).homology i) :
    (HomologicalComplex.homologyMap (E5.transfer ρ β D g') i).hom (twoTrRedH ρ D i c) =
      (HomologicalComplex.homologyMap β i).hom
        (posTrUnitH ρ K' i ((HomologicalComplex.homologyMap g' i).hom c)) := by
  simp only [E5.transfer, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [twoTr_bcTwoTermHom_redH, ← posTrUnitH_naturality]

end Reduction

end ZInQ.Manuscript.RC.Even.AppE
