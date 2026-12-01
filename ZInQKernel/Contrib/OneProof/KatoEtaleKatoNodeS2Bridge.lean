import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNodeS2
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalCont
import ZInQKernel.Contrib.OneProof.HochschildSerreExt
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison

/-! # The S2 bridge: the coinduction comparison is the dimension-shifting one in degree one

For a profinite group `G` and a discrete `G`-module `A` there are two identifications of
`Ext¹_{DiscMod G}(ℤ, A)` with the explicit continuous `H¹(G, A)`:

* `ext1Equiv G A` (coinduction): the class of a cocycle `c` is `δ(π(c))`, the connecting map of
  the unit sequence `0 → A → CoInd A → Q → 0` applied to the invariant `π(c) ∈ Q^G`;
* `(explicitH1AddEquivContinuousCohomology G A).symm ∘ extContCohEquiv A 1` (dimension shifting,
  through the homogeneous continuous cochains).

**They agree, with no sign** (`katoS2_ext1Equiv_eq`). The computation (`katoS2_contCohδ`): the
connecting map of the cochain sequence of the unit sequence sends the class of the constant
`0`-cochain `π(c)` to the class of the `1`-cochain `(g₀, g₁) ↦ c(g₁) - c(g₀) = g₀ • c(g₀⁻¹ g₁)`:
lift by the orbit cochain `g ↦ g • c` of `c ∈ CoInd A`, whose differential is
`g₁ • c - g₀ • c = ι(c(g₁) - c(g₀))` (`cocCoind_smul`). The degree-zero class of `π(c)` is the
image of `1 ↦ π(c)` (`katoS2_extContCohEquiv_zero`), and `extContCohEquiv` turns the Yoneda product
with the extension class into the connecting map (`extContCohEquiv_δ`).

At `G₂ = Gal(Ω₂/ℚ₂)`:

* **`katoKLExt_ext1Equiv`**:
  `ext1Equiv G₂ N (galoisExtEquiv … e) = explicit⁻¹ (katoKLExtContEquiv 1 N e)`
  (`galoisExtEquiv` is the transport along the identity, `katoS2_galoisExtEquiv_h1Ext`);
* `katoLocLayerContEquiv_ext1Equiv`: the same at the layers of the tower;
* `katoNodeRed_phi'`, `katoNodeRed_map'`: `katoNodeRed_phi` and `katoNodeRed_map` with the layer
  read through `ext1Equiv`.

The explicit side is spelled with `DiscMod.tauV N`; `(discModToTopRep G).obj A` is
`ofDiscreteModule ℤ G (DiscMod.tauV A)` by definition (`katoS2_discModToTopRep_obj`).

All results are PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open CategoryTheory Abelian ZInQ.Contrib.GaloisPT ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Manuscript.RC.Even.AppE TauCeti.ContCohomology

section Cochains

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- `(discModToTopRep G).obj A` is `ofDiscreteModule ℤ G (DiscMod.tauV A)` (definitionally). -/
theorem katoS2_discModToTopRep_obj (A : DiscMod G) :
    (discModToTopRep G).obj A = TauCeti.ofDiscreteModule ℤ G (DiscMod.tauV A) :=
  rfl

/-- `d⁰` on homogeneous continuous cochains: `(dσ)(g₀)(g₁) = σ(g₁) - σ(g₀)`. -/
theorem katoS2_d0_apply (X : TopRep ℤ G) (σ : X.homogeneousCochains.X 0) (g₀ g₁ : G) :
    (((X.homogeneousCochains.d 0 1).hom σ).1 g₀) g₁ = σ.1 g₁ - σ.1 g₀ := by
  rw [TopRep.homogeneousCochains.d_apply X 0 σ, TopRep.hom_d_succ, TopRep.d_zero]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `ρ(a b) v = ρ(a) (ρ(b) v)` for a topological representation. -/
theorem katoS2_rho_mul_apply (X : TopRep ℤ G) (a b : G) (v : X) :
    X.ρ (a * b) v = X.ρ a (X.ρ b v) := by
  rw [map_mul]
  rfl

/-- The constant cochain of an invariant vector. -/
def katoS2Const (X : TopRep ℤ G) (u : X) (hu : ∀ g, X.ρ g u = u) : X.homogeneousCochains.X 0 :=
  ⟨ContinuousMap.const G u, fun g => ContinuousMap.ext fun _ => hu g⟩

/-- The orbit cochain `g ↦ g • v` of a vector with open stabilizer in a discrete module. -/
def katoS2Orbit (X : TopRep ℤ G) (hX : TauCeti.IsSmoothDiscrete ℤ X) (v : X) :
    X.homogeneousCochains.X 0 :=
  ⟨⟨fun g => X.ρ g v, by
    have := hX.discreteTopology
    refine continuous_discrete_rng.2 fun y => isOpen_iff_forall_mem_open.2 fun g₀ hg₀ => ?_
    refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' {g | X.ρ g v = v}, fun g hg => ?_,
      (hX.stabilizer_isOpen v).preimage (continuous_const.mul continuous_id), ?_⟩
    · have hg' : X.ρ (g₀⁻¹ * g) v = v := hg
      have hy : X.ρ g₀ v = y := hg₀
      change X.ρ g v = y
      calc X.ρ g v = X.ρ (g₀ * (g₀⁻¹ * g)) v := by rw [mul_inv_cancel_left]
        _ = X.ρ g₀ (X.ρ (g₀⁻¹ * g) v) := katoS2_rho_mul_apply X _ _ v
        _ = y := by rw [hg', hy]
    · change X.ρ (g₀⁻¹ * g₀) v = v
      rw [inv_mul_cancel, map_one]
      rfl⟩, fun h => ContinuousMap.ext fun x => by
    change X.ρ h (X.ρ (h⁻¹ * x) v) = X.ρ x v
    rw [← katoS2_rho_mul_apply, mul_inv_cancel_left]⟩

/-- The orbit cochain at `g` is `g • v`. -/
theorem katoS2Orbit_apply (X : TopRep ℤ G) (hX : TauCeti.IsSmoothDiscrete ℤ X) (v : X) (g : G) :
    (katoS2Orbit X hX v).1 g = X.ρ g v := rfl

/-- `d⁰` kills constant cochains. -/
theorem katoS2_d0_const (X : TopRep ℤ G) (u : X) (hu : ∀ g, X.ρ g u = u) :
    (X.homogeneousCochains.d 0 1).hom (katoS2Const X u hu) = 0 := by
  apply Subtype.ext
  refine ContinuousMap.ext fun g₀ => ContinuousMap.ext fun g₁ => ?_
  exact (katoS2_d0_apply X _ g₀ g₁).trans (sub_self _)

/-- The homogeneous cochain of a cocycle, in the complex of `discModToTopRep A`. -/
def katoS2Coc (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    ((discModToTopRep G).obj A).homogeneousCochains.X 1 :=
  cochainEquiv1 G (DiscMod.tauV A) ⟨c.1, Z1_le_C1 G _ c.2⟩

/-- The homogeneous cochain of a cocycle `c` at `(g₀, g₁)` is `c(g₁) - c(g₀)`
(`= g₀ • c(g₀⁻¹ g₁)` by the cocycle identity). -/
theorem katoS2Coc_apply (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) (g₀ g₁ : G) :
    ((katoS2Coc A c).1 g₀) g₁ = (c : G → DiscMod.tauV A) g₁ - (c : G → DiscMod.tauV A) g₀ := by
  change homogeneous1 (c : G → DiscMod.tauV A) g₀ g₁ = _
  rw [homogeneous1_apply]
  have h := (mem_Z1_iff.1 c.2).2 g₀ (g₀⁻¹ * g₁)
  rw [mul_inv_cancel_left] at h
  rw [h, add_sub_cancel_right]

/-- `contHomologyIso` on a homology class: the class of the corresponding topological cycle. -/
theorem katoS2_contHomologyIso_hom_π (X : TopRep ℤ G) (r : ℕ) (z : (contCochains X).cycles r) :
    (contHomologyIso X r).hom ((contCochains X).homologyπ r z) =
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map ((TopRep.homogeneousCochains X).homologyπ r)
        ((((TopRep.homogeneousCochains X).sc r).mapCyclesIso
          (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ))).hom z) :=
  ConcreteCategory.congr_hom (ShortComplex.homologyπ_comp_mapHomologyIso_hom
    ((TopRep.homogeneousCochains X).sc r) (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ))) z

/-- The topological cycle has the same underlying cochain. -/
theorem katoS2_mapCyclesIso_iCycles (X : TopRep ℤ G) (r : ℕ) (z : (contCochains X).cycles r) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map ((TopRep.homogeneousCochains X).iCycles r)
        ((((TopRep.homogeneousCochains X).sc r).mapCyclesIso
          (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ))).hom z) =
      (contCochains X).iCycles r z :=
  ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles
    ((TopRep.homogeneousCochains X).sc r) (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ))) z

end Cochains

section Delta

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

omit [CompactSpace G] in
/-- The quotient map sends the orbit cochain of `cocCoind c` to the constant cochain of `π(c)`. -/
theorem katoS2_g_orbit (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    ((contCochainsMap ((discModToTopRep G).map (uSES A).g)).f 0).hom
        (katoS2Orbit _ (discModToTopRep_isSmoothDiscrete G _) (cocCoind A c)) =
      katoS2Const _ (cocQ A c).1 (fun g => (cocQ A c).2 g (Subgroup.mem_top g)) := by
  apply Subtype.ext
  refine ContinuousMap.ext fun g => ?_
  change (uSES A).g.hom.hom.hom (((uSES A).X₂.obj.ρ g).asHom.hom (cocCoind A c)) = (cocQ A c).1
  erw [hom_ρ_apply (uSES A).g.hom g]
  exact (cocQ A c).2 g (Subgroup.mem_top g)

omit [CompactSpace G] in
/-- The unit map sends the cochain of `c` to `d⁰` of the orbit cochain of `cocCoind c`. -/
theorem katoS2_f_coc (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    ((contCochainsMap ((discModToTopRep G).map (uSES A).f)).f 1).hom (katoS2Coc A c) =
      ((contCochains ((discModToTopRep G).obj (uSES A).X₂)).d 0 1).hom
        (katoS2Orbit _ (discModToTopRep_isSmoothDiscrete G _) (cocCoind A c)) := by
  apply Subtype.ext
  refine ContinuousMap.ext fun g₀ => ContinuousMap.ext fun g₁ => ?_
  have h1 := katoS2_d0_apply ((discModToTopRep G).obj (uSES A).X₂)
    (katoS2Orbit _ (discModToTopRep_isSmoothDiscrete G _) (cocCoind A c)) g₀ g₁
  refine Eq.trans ?_ h1.symm
  change (uSES A).f.hom.hom.hom (((katoS2Coc A c).1 g₀) g₁) =
    ((uSES A).X₂.obj.ρ g₁).asHom.hom (cocCoind A c) -
      ((uSES A).X₂.obj.ρ g₀).asHom.hom (cocCoind A c)
  rw [katoS2Coc_apply]
  erw [map_sub, cocCoind_smul, cocCoind_smul, add_sub_add_left_eq_sub]


omit [CompactSpace G] in
/-- `d⁰` kills the constant cochain of `π(c)` (in the form `cyclesMk` wants). -/
theorem katoS2_hx₃ (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    (ConcreteCategory.hom ((forget₂ (ModuleCat ℤ) Ab).map
      ((contCochains ((discModToTopRep G).obj (uSES A).X₃)).d 0 1)))
        (katoS2Const _ (cocQ A c).1 (fun g => (cocQ A c).2 g (Subgroup.mem_top g))) = 0 :=
  katoS2_d0_const _ _ _

omit [CompactSpace G] in
/-- The degree-zero class of `π(c)`. -/
theorem katoS2_zeroClass (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    (contHomologyIso ((discModToTopRep G).obj (uSES A).X₃) 0).hom
        ((contCochains ((discModToTopRep G).obj (uSES A).X₃)).homologyπ 0
          ((contCochains ((discModToTopRep G).obj (uSES A).X₃)).cyclesMk
            (katoS2Const _ (cocQ A c).1 (fun g => (cocQ A c).2 g (Subgroup.mem_top g))) 1
            ((ComplexShape.up ℕ).next_eq' rfl)
            (katoS2_hx₃ A c))) =
      TauCeti.ContinuousCohomology.degreeZeroClass ((discModToTopRep G).obj (uSES A).X₃)
        (cocQ A c).1 (fun g => (cocQ A c).2 g (Subgroup.mem_top g)) := by
  rw [katoS2_contHomologyIso_hom_π]
  set w := (((TopRep.homogeneousCochains ((discModToTopRep G).obj (uSES A).X₃)).sc 0).mapCyclesIso
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ))).hom
      ((contCochains ((discModToTopRep G).obj (uSES A).X₃)).cyclesMk
        (katoS2Const _ (cocQ A c).1 (fun g => (cocQ A c).2 g (Subgroup.mem_top g))) 1
            ((ComplexShape.up ℕ).next_eq' rfl)
        (katoS2_hx₃ A c)) with hw
  have hi : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      ((TopRep.homogeneousCochains ((discModToTopRep G).obj (uSES A).X₃)).iCycles 0) w =
      katoS2Const _ (cocQ A c).1 (fun g => (cocQ A c).2 g (Subgroup.mem_top g)) :=
    (katoS2_mapCyclesIso_iCycles _ 0 _).trans
      (HomologicalComplex.i_cyclesMk (contCochains ((discModToTopRep G).obj (uSES A).X₃))
        (katoS2Const _ (cocQ A c).1 (fun g => (cocQ A c).2 g (Subgroup.mem_top g))) 1
        ((ComplexShape.up ℕ).next_eq' rfl) (katoS2_hx₃ A c))
  let e := ContinuousCohomology.zeroIso ((discModToTopRep G).obj (uSES A).X₃)
  have hz : e.hom
      ((TopRep.homogeneousCochains ((discModToTopRep G).obj (uSES A).X₃)).homologyπ 0 w) =
      ⟨(cocQ A c).1, fun g => (cocQ A c).2 g (Subgroup.mem_top g)⟩ := by
    apply Subtype.ext
    refine (TauCeti.ContinuousCohomology.coe_zeroIso_hom_π _ w).trans ?_
    exact congrArg (fun σ : ((TopRep.homogeneousCochains
      ((discModToTopRep G).obj (uSES A).X₃)).X 0) => σ.1 1) hi
  change _ = e.inv _
  rw [← hz]
  exact (ConcreteCategory.congr_hom e.hom_inv_id _).symm

omit [CompactSpace G] in
/-- The topological cycle of `c` has underlying cochain `katoS2Coc A c`. -/
theorem katoS2_iCycles_coc (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        ((TopRep.homogeneousCochains ((discModToTopRep G).obj A)).iCycles 1)
      (cocycleEquiv1 G (DiscMod.tauV A) c) = katoS2Coc A c :=
  iCycles_cocycleEquiv1 G (DiscMod.tauV A) c

omit [CompactSpace G] in
/-- `katoS2Coc A c` is a cocycle (in the form `cyclesMk` wants). -/
theorem katoS2_hx₁' (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    (ConcreteCategory.hom ((forget₂ (ModuleCat ℤ) Ab).map
      ((contCochains ((discModToTopRep G).obj A)).d 1 2))) (katoS2Coc A c) = 0 := by
  rw [← katoS2_iCycles_coc A c]
  exact ConcreteCategory.congr_hom ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).congr_map
    ((TopRep.homogeneousCochains ((discModToTopRep G).obj A)).iCycles_d 1 2)) _ |>.trans
      (by rw [Functor.map_zero]; rfl)

omit [CompactSpace G] in
/-- The degree-one class of `katoS2Coc A c` is the explicit class of `c`. -/
theorem katoS2_oneClass (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    (contHomologyIso ((discModToTopRep G).obj A) 1).hom
        ((contCochains ((discModToTopRep G).obj A)).homologyπ 1
          ((contCochains ((discModToTopRep G).obj A)).cyclesMk (katoS2Coc A c) 2
            ((ComplexShape.up ℕ).next_eq' rfl) (katoS2_hx₁' A c))) =
      explicitH1AddEquivContinuousCohomology G (DiscMod.tauV A) (c : H1 G (DiscMod.tauV A)) := by
  rw [katoS2_contHomologyIso_hom_π, explicitH1AddEquivContinuousCohomology_apply]
  let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  let Sc := (TopRep.homogeneousCochains ((discModToTopRep G).obj A)).sc 1
  have hinj := (ModuleCat.mono_iff_injective
    ((contCochains ((discModToTopRep G).obj A)).iCycles 1)).1 inferInstance
  have hz : (Sc.mapCyclesIso F).inv (cocycleEquiv1 G (DiscMod.tauV A) c) =
      (contCochains ((discModToTopRep G).obj A)).cyclesMk (katoS2Coc A c) 2
        ((ComplexShape.up ℕ).next_eq' rfl) (katoS2_hx₁' A c) := by
    apply hinj
    refine (ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_inv_comp_iCycles Sc F) _).trans ?_
    refine (katoS2_iCycles_coc A c).trans ?_
    exact (HomologicalComplex.i_cyclesMk (contCochains ((discModToTopRep G).obj A))
      (katoS2Coc A c) 2
      ((ComplexShape.up ℕ).next_eq' rfl) (katoS2_hx₁' A c)).symm
  rw [← hz]
  exact congrArg
    (fun w => F.map ((TopRep.homogeneousCochains ((discModToTopRep G).obj A)).homologyπ 1) w)
    (ConcreteCategory.congr_hom (Sc.mapCyclesIso F).inv_hom_id _)

/-- **The connecting map sends the degree-zero class of `π(c)` to the explicit class of `c`.** -/
theorem katoS2_contCohδ (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    contCohδ (uSES_shortExact A) 0 1 rfl
        (TauCeti.ContinuousCohomology.degreeZeroClass ((discModToTopRep G).obj (uSES A).X₃)
          (cocQ A c).1 (fun g => (cocQ A c).2 g (Subgroup.mem_top g))) =
      explicitH1AddEquivContinuousCohomology G (DiscMod.tauV A) (c : H1 G (DiscMod.tauV A)) := by
  have hδ := ShortComplex.ShortExact.δ_apply (contSC_shortExact (uSES_shortExact A)) 0 1 rfl
    (katoS2Const _ (cocQ A c).1 (fun g => (cocQ A c).2 g (Subgroup.mem_top g))) (katoS2_hx₃ A c)
    (katoS2Orbit _ (discModToTopRep_isSmoothDiscrete G _) (cocCoind A c)) (katoS2_g_orbit A c)
    (katoS2Coc A c) (katoS2_f_coc A c) 2 ((ComplexShape.up ℕ).next_eq' rfl)
  rw [← katoS2_zeroClass A c, ← katoS2_oneClass A c]
  change (contHomologyIso _ 1).hom (((contSC_shortExact (uSES_shortExact A)).δ 0 1 rfl).hom
    ((contHomologyIso _ 0).inv ((contHomologyIso _ 0).hom _))) = _
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  exact congrArg (fun y => (contHomologyIso ((discModToTopRep G).obj A) 1).hom y) hδ

end Delta

section Ext

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [HasExt.{0} (DiscMod G)]

/-- `Ext⁰(ℤ, X) → H⁰` on the morphism `1 ↦ q`: the degree-zero class of `q`. -/
theorem katoS2_extContCohEquiv_zero (X : DiscMod G) (q : X.obj.V)
    (hq : ∀ g : G, (X.obj.ρ g).asHom.hom q = q) :
    extContCohEquiv X 0 (Ext.mk₀ (trivHom X q hq)) =
      TauCeti.ContinuousCohomology.degreeZeroClass ((discModToTopRep G).obj X) q hq := by
  have h1 : extContCohEquiv X 0 (Ext.mk₀ (trivHom X q hq)) =
      (contCohZeroAddEquivInvariants G X).symm
        (extZeroAddEquivInvariants G X (Ext.mk₀ (trivHom X q hq))) := by
    change (contHomologyIso _ 0).hom ((contHomologyIso _ 0).inv _) = _
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
    rfl
  have h0 : Ext.addEquiv₀ (Ext.mk₀ (trivHom X q hq)) = trivHom X q hq :=
    (Ext.mk₀_bijective _ _).1 (Ext.mk₀_addEquiv₀_apply (Ext.mk₀ (trivHom X q hq)))
  have h2 : extZeroAddEquivInvariants G X (Ext.mk₀ (trivHom X q hq)) =
      ⟨q, fun g _ => hq g⟩ := by
    apply Subtype.ext
    change (((coyonedaTrivialIsoInvariantsTop G).app X).hom
      (Ext.addEquiv₀ (Ext.mk₀ (trivHom X q hq))) : X.obj.V) = q
    rw [h0]
    exact trivHom_apply X q hq
  rw [h1, h2]
  rfl

/-- **`Ext¹ → H¹_cts` on `h1Ext`**: the class of a cocycle goes to its explicit class. -/
theorem katoS2_extContCohEquiv_h1Ext (A : DiscMod G) (c : Z1 G (DiscMod.tauV A)) :
    extContCohEquiv A 1 (h1Ext A (c : DiscMod.H1 A)) =
      explicitH1AddEquivContinuousCohomology G (DiscMod.tauV A) (c : H1 G (DiscMod.tauV A)) := by
  rw [h1Ext_mk, cocExt_apply, connQ_apply]
  refine (extContCohEquiv_δ (uSES_shortExact A) 0 1 (zero_add 1) _).trans ?_
  rw [katoS2_extContCohEquiv_zero]
  exact katoS2_contCohδ A c

/-- **`ext1Equiv` against the dimension-shifting comparison** (generic `G`):
`ext1Equiv G A = explicit⁻¹ ∘ extContCohEquiv A 1`. -/
theorem katoS2_ext1Equiv_eq [T2Space G] [TotallyDisconnectedSpace G] (A : DiscMod G)
    (x : Ext.{0} (trivialZDisc G) A 1) :
    ext1Equiv G A x =
      (explicitH1AddEquivContinuousCohomology G (DiscMod.tauV A)).symm (extContCohEquiv A 1 x) := by
  obtain ⟨y, rfl⟩ : ∃ y, h1Ext A y = x := ⟨ext1Equiv G A x, (ext1Equiv G A).symm_apply_apply x⟩
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [katoS2_extContCohEquiv_h1Ext, AddEquiv.symm_apply_apply, ← ext1Equiv_symm_apply,
    AddEquiv.apply_symm_apply]

end Ext

section Galois

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
  [HasExt.{0} (DiscMod (Ω ≃ₐ[K] Ω))]

/-- `galoisExtEquiv` fixes the classes `h1Ext A y` (it is the transport along the identity). -/
theorem katoS2_galoisExtEquiv_h1Ext (A : DiscMod (Ω ≃ₐ[K] Ω)) (y : DiscMod.H1 A) :
    galoisExtEquiv K Ω A 1 (h1Ext A y) = h1Ext A y := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [h1Ext_mk, cocExt_apply, connQ_apply]
  change (Ext.mk₀ ((toFieldDiscreteGMod K Ω).toAdjunction.unit.app _)).comp
    (Ext.mapExactFunctor (toFieldDiscreteGMod K Ω).inverse
      ((Ext.mk₀ _).comp (uSES_shortExact A).extClass (zero_add 1))) (zero_add 1) = _
  erw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  exact Ext.mk₀_id_comp _

end Galois

section Node

variable [HasExt.{0} (DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))]

/-- **The S2 bridge** (`G₂ = Gal(Ω₂/ℚ₂)`): Kato's comparison `Ext¹_{G₂}(ℤ, N) ≃ H¹_cts`
(`katoKLExtContEquiv 1 N`), read in the explicit `H¹`, is lane (a)'s coinduction comparison
`ext1Equiv` after `galoisExtEquiv`, with no sign. -/
theorem katoKLExt_ext1Equiv (N : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (e : Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) N 1) :
    ext1Equiv (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) N (galoisExtEquiv ℚ_[2] katoLCOmega2 N 1 e) =
      (explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
        (DiscMod.tauV N)).symm (katoKLExtContEquiv 1 N e) := by
  obtain ⟨y, rfl⟩ : ∃ y, h1Ext N y = e :=
    ⟨ext1Equiv _ N e, (ext1Equiv _ N).symm_apply_apply e⟩
  rw [katoS2_galoisExtEquiv_h1Ext]
  exact katoS2_ext1Equiv_eq N (h1Ext N y)

/-- **The S2 bridge at the layers**: the explicit reading of the levelwise comparison
`katoLocLayerContEquiv 1 A k` is `ext1Equiv` of the `Ext¹` class `katoKLHqExtEquiv 1 _ y`. -/
theorem katoLocLayerContEquiv_ext1Equiv (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (k : ℕ) (y : katoLocLayer 1 A k) :
    (explicitH1AddEquivContinuousCohomology (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
        (DiscMod.tauV (@id (DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
          (katoLCResDecomp.obj (A k))))).symm (katoLocLayerContEquiv 1 A k y) =
      ext1Equiv (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLCResDecomp.obj (A k))
        (galoisExtEquiv ℚ_[2] katoLCOmega2 (katoLCResDecomp.obj (A k)) 1
          (katoKLHqExtEquiv 1 (katoLCResDecomp.obj (A k)) y)) :=
  (katoKLExt_ext1Equiv _ _).symm

end Node

section Layers

open ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.Tate22 IsLocalRing ZInQ.Contrib.PAdicHodge

attribute [local instance] katoLTLevelAddCommGroup katoLTLevelTop katoLTLevelAction
  katoLTLevel_discreteTopology katoLTLevel_isTopologicalAddGroup katoLTLevel_continuousSMul
  katoLT_isTopologicalAddGroup IsModuleTopology.toContinuousSMul

variable {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
  (ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')) (hc' : KatoContinuous T' ρ')
  {u : T →ₗ[ℤ_[2]] T'}
  [TopologicalSpace T] [IsModuleTopology ℤ_[2] T]
  [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T]
  (hact : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T), σ • x = ρ (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T] [Module.Free ℤ_[2] T]
  [Module.Finite ℤ_[2] T]
  [TopologicalSpace T'] [IsModuleTopology ℤ_[2] T']
  [DistribMulAction (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T']
  (hact' : ∀ (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (x : T'), σ • x = ρ' (katoLCIota σ) x)
  [ContinuousSMul (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) T'] [Module.Free ℤ_[2] T']
  [Module.Finite ℤ_[2] T']
  [HasExt.{0} (DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))]

/-- **`katoNodeRed_phi` through `ext1Equiv`**: the `k`-th reduction of `katoRPhi x` is
`ext1Equiv` of the `k`-th layer of `x` (read in `Ext¹` by `katoKLHqExtEquiv` and
`galoisExtEquiv`). -/
theorem katoNodeRed_phi'
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) (k : ℕ) :
    katoRRed ρ hc hact k (katoRPhi ρ hc hact x) =
      ext1Equiv (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLCResDecomp.obj (katoNATA T ρ hc k))
        (galoisExtEquiv ℚ_[2] katoLCOmega2 (katoLCResDecomp.obj (katoNATA T ρ hc k)) 1
          (katoKLHqExtEquiv 1 (katoLCResDecomp.obj (katoNATA T ρ hc k))
            ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k))) :=
  (katoNodeRed_phi ρ hc hact x k).trans (katoLocLayerContEquiv_ext1Equiv _ k _)

/-- **`katoNodeRed_map` through `ext1Equiv`**: for an equivariant `u : T → T'`, the `k`-th reduction
of `H1Z.map u (katoRPhi x)` is the level map `u_k` applied to `ext1Equiv` of the `k`-th layer. -/
theorem katoNodeRed_map' (hu : KatoEquivariant u ρ ρ')
    (x : katoLocLim 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)) (k : ℕ) :
    katoRRed ρ' hc' hact' k
        (H1Z.map (T := katoRTT ρ) (T' := katoRTT ρ') u (katoRTT_equivariant ρ ρ' hu)
          (IsModuleTopology.continuous_of_linearMap u) (katoRPhi ρ hc hact x)) =
      explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)
        (katoRLevelMap ρ hc ρ' hc' hu k) continuous_of_discreteTopology
        (ext1Equiv (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLCResDecomp.obj (katoNATA T ρ hc k))
          (galoisExtEquiv ℚ_[2] katoLCOmega2 (katoLCResDecomp.obj (katoNATA T ρ hc k)) 1
            (katoKLHqExtEquiv 1 (katoLCResDecomp.obj (katoNATA T ρ hc k))
              ((x : katoLocPi 1 (katoNATA T ρ hc) (katoNATA_tors T ρ hc)) k)))) :=
  (katoNodeRed_map ρ hc ρ' hc' hact hact' hu x k).trans
    (congrArg (explicitCoeff1 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (katoLTLevel ρ hc k)
      (katoRLevelMap ρ hc ρ' hc' hu k) continuous_of_discreteTopology)
      (katoLocLayerContEquiv_ext1Equiv _ k _))

end Layers

end ZInQ.Manuscript.RC.KatoSupport
