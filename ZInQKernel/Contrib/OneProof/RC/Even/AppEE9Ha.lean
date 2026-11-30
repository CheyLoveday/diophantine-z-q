import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9SysQ

/-! # The degree-zero square (`ha`): `coneA` is the boundary of the positive complex

The six-term map `coneA : H⁰(G_ℝ, A) → H⁰(G, Q(A))` (Shapiro followed by `CoInd → Q`) becomes, under
`levQ` (at `q = 0`), the boundary `H⁰(G_ℝ, A) → H¹(C⁺(A))` of the positive complex: the class
of an `H`-invariant vector is sent to `inr` of its degree-zero class, read in `H¹` of the fibre.

PROVED:
* `shapiroFinExt_zero_val`: in degree zero, the Shapiro isomorphism of `Ext` sends a class with
  invariant value `m` to the invariant function with value `m` at `1`;
* **`levQ_coneA_zero`**: for an `ExtContNat` whose degree-zero part is the invariants identification
  (`ExtContNat.DegZero`),
  `levQ T E 0 n (D.coneA (T.A n) 0 t) = (fibre iso)⁻¹ (H⁰(inr) (class of the invariant value of t))`.
-/

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.TopDegreeDescent

namespace ZInQ.Manuscript.RC.Even.AppE

section ShapiroZero

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G) [Finite H]
  [HasExt.{0} (DiscMod G)] [HasExt.{0} (DiscMod H)]

/-- **Shapiro in degree zero**: the value at `1` of the invariant function of `shapiroFinExt t` is the
invariant value of `t`. -/
theorem shapiroFinExt_zero_val (A : DiscMod H) (t : Abelian.Ext.{0} (trivialZDisc H) A 0) :
    ((extZeroAddEquivInvariants G ((coindFin H).obj A) (shapiroFinExt H A 0 t) :
      ((coindFin H).obj A).obj.V)).1 1 = (extZeroAddEquivInvariants H A t : A.obj.V) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Abelian.Ext.mk₀ φ = t := ⟨_, Abelian.Ext.mk₀_addEquiv₀_apply t⟩
  have h0 : ∀ {X Y : DiscMod G} (ψ : X ⟶ Y), Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ ψ) = ψ := fun ψ =>
    (Abelian.Ext.mk₀_bijective _ _).1 (Abelian.Ext.mk₀_addEquiv₀_apply (Abelian.Ext.mk₀ ψ))
  have h0H : ∀ {X Y : DiscMod H} (ψ : X ⟶ Y), Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ ψ) = ψ :=
    fun ψ => (Abelian.Ext.mk₀_bijective _ _).1 (Abelian.Ext.mk₀_addEquiv₀_apply (Abelian.Ext.mk₀ ψ))
  have hs : shapiroFinExt H A 0 (Abelian.Ext.mk₀ φ) = Abelian.Ext.mk₀ ((coindFinAdj H).homEquiv _ _
      ((pullbackTrivialIso (subgroupIncl H)).hom ≫ φ)) := by
    simp only [shapiroFinExt, AddEquiv.trans_apply]
    rw [← Adjunction.extEquiv_mk₀]
    congr 1
    exact Abelian.Ext.mk₀_comp_mk₀ _ _
  rw [hs]
  have eG : ∀ {N : DiscMod G} (ψ : trivialZDisc G ⟶ N),
      ((extZeroAddEquivInvariants G N (Abelian.Ext.mk₀ ψ)) : N.obj.V) = ψ.hom.hom.hom ⟨1⟩ := by
    intro N ψ
    change (((coyonedaTrivialIsoInvariantsTop G).app N).hom
      (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ ψ)) : N.obj.V) = _
    rw [h0]
    rfl
  have eH : ∀ {N : DiscMod H} (ψ : trivialZDisc H ⟶ N),
      ((extZeroAddEquivInvariants H N (Abelian.Ext.mk₀ ψ)) : N.obj.V) = ψ.hom.hom.hom ⟨1⟩ := by
    intro N ψ
    change (((coyonedaTrivialIsoInvariantsTop H).app N).hom
      (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ ψ)) : N.obj.V) = _
    rw [h0H]
    rfl
  rw [eG, eH, Adjunction.homEquiv_unit]
  rfl

end ShapiroZero

/-- The degree-zero normalization of an `ExtContNat`: in degree `0` it is the identification of both
sides with invariants. -/
def ExtContNat.DegZero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [HasExt.{0} (DiscMod G)] (E : ExtContNat G) : Prop :=
  ∀ (N : DiscMod G) (ξ : Abelian.Ext.{0} (trivialZDisc G) N 0),
    ((((ContinuousCohomology.zeroIso ((discModToTopRep G).obj N)).hom (E.e N 0 ξ)) :
      ((discModToTopRep G).obj N).ρ.invariants) : ((discModToTopRep G).obj N).V) =
      (extZeroAddEquivInvariants G N ξ : N.obj.V)

section Square

variable {D : GSData} (T : GSTower D) [CompactSpace D.G] [TotallyDisconnectedSpace D.G]
  [T2Space D.G] (E : ExtContNat D.G)

/-- The invariant value of a degree-zero real class. -/
def realVal (A : DiscMod D.G) (t : D.HR 0 A) : A.obj.V :=
  (extZeroAddEquivInvariants D.GR ((pullbackDisc D.φR).obj A) t : ((pullbackDisc D.φR).obj A).obj.V)

omit [CompactSpace D.G] [TotallyDisconnectedSpace D.G] [T2Space D.G] in
theorem realVal_inv (A : DiscMod D.G) (t : D.HR 0 A) (h : D.Hreal) :
    ((discModToTopRep D.Hreal).obj (resA D.Hreal A)).ρ h (realVal A t) = realVal A t :=
  (extZeroAddEquivInvariants D.GR ((pullbackDisc D.φR).obj A) t).2 h (Subgroup.mem_top h)

/-- The class of a degree-zero real class in `H⁰` of `ℤ`-indexed cochains of `D.Hreal`. -/
def realCls (A : DiscMod D.G) (t : D.HR 0 A) :
    (cochainsZ ((discModToTopRep D.Hreal).obj (resA D.Hreal A))).homology ((0 : ℕ) : ℤ) :=
  (cochainsZHomologyIso ((discModToTopRep D.Hreal).obj (resA D.Hreal A)) 0).inv
    (TauCeti.ContinuousCohomology.degreeZeroClass _ (realVal A t) (realVal_inv A t))

/-- The boundary `H⁰(G_ℝ, A) → H¹(C⁺(A))` (lane (c)'s `cohomologyToPos 0`, through `resMapD`). -/
def realBoundary (A : DiscMod D.G) :
    (cochainsZ ((discModToTopRep D.Hreal).obj (resA D.Hreal A))).homology ((0 : ℕ) : ℤ) ⟶
      (mapFiber (resMapD D.Hreal A)).homology (((0 : ℕ) : ℤ) + 1) :=
  HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr (resMapD D.Hreal A)) ((0 : ℕ) : ℤ) ≫
    (mapFiberHomologyIso (resMapD D.Hreal A) (((0 : ℕ) : ℤ) + 1) ((0 : ℕ) : ℤ) rfl).inv

theorem posCoindIso_hom_quot (A : DiscMod D.G) (q : ℤ)
    (w : (cochainsZ ((discModToTopRep D.G).obj ((coindFin D.Hreal).obj (resA D.Hreal A)))).homology q) :
    (posCoindIso D.Hreal A q).hom (HomologicalComplex.homologyMap (posQuotZ D.Hreal A) q w) =
      (mapFiberHomologyIso (resMapD D.Hreal A) (q + 1) q rfl).inv
        (HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr (resMapD D.Hreal A)) q
          (HomologicalComplex.homologyMap (posShZ D.Hreal A) q w)) := by
  have := quasiIso_posConeDesc D.Hreal A
  have hd : CochainComplex.mappingCone.inr (posUnitZ D.Hreal A) ≫ posConeDesc D.Hreal A =
      posQuotZ D.Hreal A := CochainComplex.mappingCone.inr_desc _ _ _ _
  have hm : CochainComplex.mappingCone.inr (posUnitZ D.Hreal A) ≫ posConeMap D.Hreal A =
      posShZ D.Hreal A ≫ CochainComplex.mappingCone.inr (resMapD D.Hreal A) := by
    simp only [posConeMap, CochainComplex.mappingCone.map, CochainComplex.mappingCone.inr_desc]
  have h1 : HomologicalComplex.homologyMap (posQuotZ D.Hreal A) q w =
      HomologicalComplex.homologyMap (posConeDesc D.Hreal A) q
        (HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr (posUnitZ D.Hreal A)) q w) := by
    rw [← hd, HomologicalComplex.homologyMap_comp]
    rfl
  have h2 : HomologicalComplex.homologyMap (posConeMap D.Hreal A) q
      (HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr (posUnitZ D.Hreal A)) q w) =
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr (resMapD D.Hreal A)) q
          (HomologicalComplex.homologyMap (posShZ D.Hreal A) q w) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hm]
  rw [posCoindIso_hom, h1]
  simp only [ConcreteCategory.comp_apply]
  rw [← ConcreteCategory.comp_apply (HomologicalComplex.homologyMap (posConeDesc D.Hreal A) q),
    IsIso.hom_inv_id, ConcreteCategory.id_apply, h2]

theorem shap_zero_class (hE : E.DegZero) (A : DiscMod D.G) (t : D.HR 0 A) :
    ContinuousCohomology.map (subgroupIncl D.Hreal) (shapTop D.Hreal (resA D.Hreal A)) 0
        (E.e (D.coindR A) 0 (D.shR A 0 t)) =
      TauCeti.ContinuousCohomology.degreeZeroClass _ (realVal A t) (realVal_inv A t) := by
  have hinj : ∀ a b, (ContinuousCohomology.zeroIso ((discModToTopRep D.Hreal).obj (resA D.Hreal A))).hom a =
      (ContinuousCohomology.zeroIso ((discModToTopRep D.Hreal).obj (resA D.Hreal A))).hom b → a = b :=
    fun a b h => by
      have := congrArg (ContinuousCohomology.zeroIso _).inv h
      rwa [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at this
  apply hinj
  apply Subtype.ext
  erw [TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass]
  have h0 := ConcreteCategory.congr_hom
    (TauCeti.ContinuousCohomology.map_comp_zeroIso_hom (subgroupIncl D.Hreal)
      (shapTop D.Hreal (resA D.Hreal A))) (E.e (D.coindR A) 0 (D.shR A 0 t))
  simp only [ConcreteCategory.comp_apply] at h0
  rw [h0]
  change (shapTop D.Hreal (resA D.Hreal A)).hom
    (((ContinuousCohomology.zeroIso _).hom (E.e (D.coindR A) 0 (D.shR A 0 t)) : _) : _) = _
  rw [shapTop_apply]
  have h1 := hE (D.coindR A) (D.shR A 0 t)
  have h2 := shapiroFinExt_zero_val D.Hreal ((pullbackDisc D.φR).obj A) t
  erw [h1]
  exact h2
/-- The `ha` computation for one module `A`. -/
theorem posCoindIso_coneA_zero (hE : E.DegZero) (A : DiscMod D.G) (t : D.HR 0 A) :
    (posCoindIso D.Hreal A ((0 : ℕ) : ℤ)).hom
      ((cochainsZHomologyIso ((discModToTopRep D.G).obj (D.quotR A)) 0).inv
        (E.e (D.quotR A) 0 (D.coneA A 0 t))) = realBoundary A (realCls A t) := by
  rw [GSData.coneA_apply, extMap_apply]
  have hy : E.e (D.quotR A) 0 ((D.shR A 0 t).comp (Abelian.Ext.mk₀ (coindQuotπ D.Hreal A)) (add_zero 0)) =
      ContinuousCohomology.map (ContinuousMonoidHom.id D.G)
        ((discModToTopRep D.G).map (coindQuotπ D.Hreal A)) 0 (E.e (D.coindR A) 0 (D.shR A 0 t)) :=
    E.nat _ 0 _
  rw [hy]
  have hq := ConcreteCategory.congr_hom (homologyMap_cochainsZMap_comp_iso
    (ContinuousMonoidHom.id D.G) ((discModToTopRep D.G).map (coindQuotπ D.Hreal A)) 0)
    ((cochainsZHomologyIso ((discModToTopRep D.G).obj (D.coindR A)) 0).inv
      (E.e (D.coindR A) 0 (D.shR A 0 t)))
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hq
  have hq' : (cochainsZHomologyIso ((discModToTopRep D.G).obj (D.quotR A)) 0).inv
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map (ContinuousMonoidHom.id D.G)
        ((discModToTopRep D.G).map (coindQuotπ D.Hreal A)) 0) (E.e (D.coindR A) 0 (D.shR A 0 t))) =
      HomologicalComplex.homologyMap (posQuotZ D.Hreal A) ((0 : ℕ) : ℤ)
        ((cochainsZHomologyIso ((discModToTopRep D.G).obj (D.coindR A)) 0).inv
          (E.e (D.coindR A) 0 (D.shR A 0 t))) := by
    rw [← hq, Iso.hom_inv_id_apply]
    rfl
  erw [hq']
  rw [posCoindIso_hom_quot]
  have hs := ConcreteCategory.congr_hom (homologyMap_cochainsZMap_comp_iso
    (subgroupIncl D.Hreal) (shapTop D.Hreal (resA D.Hreal A)) 0)
    ((cochainsZHomologyIso ((discModToTopRep D.G).obj (D.coindR A)) 0).inv
      (E.e (D.coindR A) 0 (D.shR A 0 t)))
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hs
  have hs' : HomologicalComplex.homologyMap (posShZ D.Hreal A) ((0 : ℕ) : ℤ)
      ((cochainsZHomologyIso ((discModToTopRep D.G).obj (D.coindR A)) 0).inv
        (E.e (D.coindR A) 0 (D.shR A 0 t))) = realCls A t := by
    rw [realCls, ← shap_zero_class E hE A t]
    erw [← hs, Iso.hom_inv_id_apply]
    rfl
  rw [hs']
  rfl

/-- **The `ha` square, levelwise**: `levQ (coneA t) = ∂(t)`. -/
theorem levQ_coneA_zero (hE : E.DegZero) (n : ℕ) (t : D.HR 0 (T.A n)) :
    levQ T E 0 n (D.coneA (T.A n) 0 t) = realBoundary (T.A n) (realCls (T.A n) t) :=
  posCoindIso_coneA_zero E hE (T.A n) t

/-- **The `ha` square at the limit**: on `sysQ 0 = H⁰(G, Q)`, `sysQPosEquiv ∘ coneA` is, level by
level, the boundary of the positive complex. -/
theorem sysQPosEquiv_coneA (hE : E.DegZero) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal)
    (t : (T.sysHR 0 h3).L) (n : ℕ) :
    (sysQPosEquiv T E 0 h1 h3 ((T.coneAHom 0 h1 h3).lim t)).1 n =
      realBoundary (T.A n) (realCls (T.A n) (t.1 n)) := by
  rw [sysQPosEquiv_apply]
  have h := FinSys.Hom.lim_apply (T.coneAHom 0 h1 h3) t n
  rw [h]
  exact levQ_coneA_zero T E hE n (t.1 n)

end Square

end ZInQ.Manuscript.RC.Even.AppE
