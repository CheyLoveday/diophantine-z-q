import ZInQKernel.Contrib.OneProof.AppEK1.LimH1Lambda

/-!
# `LimH1` and `H¹` of completed cochains: the comparison map and the remaining statement

The manuscript (tex 7057–7064) passes from the compatible family of finite-level classes to a
degree-one class in completed cochains: the degree-zero groups `H⁰(G_{ℚ,S}, M_{n,i})` are finite,
so the system satisfies Mittag-Leffler, `lim¹ H⁰ = 0`, and the inverse-limit sequence (Nekovář,
Selmer complexes, Cor. 4.1.3, p. 96) identifies `H¹` of the inverse limit of the cochain complexes
with `lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})`.

This file builds the objects of that comparison for the family modules
`M_{n,i} = ℤ[Γ_n × G](χ₀ψκ⁻¹) ⊗ E[2^i]`:

* `CompCochain q`: the completed cochains in degree `q`, i.e. the compatible families
  `(c_{n,i}) ∈ ∏_{n,i} C^q_cont(G_{ℚ,S}, M_{n,i})` (for the precision and level coefficient maps);
  for profinite `G_{ℚ,S}` these are the continuous cochains with values in the compact module
  `lim_{n,i} M_{n,i}`. They form the cochain complex `compCx`;
* the projections `compProj k i : compCx → C^•_cont(G_{ℚ,S}, M_{n,i})` (chain maps) and the
  induced comparison map `compMap : H¹(compCx) → LimH1` (`compProj_prec`, `compProj_level`).

The remaining statement is `CompletedComparison`: `compMap` is bijective (injectivity is
`lim¹ H⁰ = 0`; surjectivity is the vanishing of the obstruction in `lim¹` of degree-one cochains).
It is stated, not proved. All coefficients are finite torsion modules or their inverse limits;
no cohomology of a `ℚ`-module is formed.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

section Family

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)

variable (E) in
/-- The precision transition on cochains. -/
abbrev precCochain (k i : ℕ) :
    contCochains ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k (i + 1)) ⟶
      contCochains ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i) :=
  contCochainsMap (ContinuousMonoidHom.id _) (precMap E (famAction fam hN k) i)
    continuous_of_discreteTopology (precMap_smul E (famAction fam hN k) i)

variable (E) in
/-- The level transition on cochains. -/
abbrev levelCochain (k i : ℕ) :
    contCochains ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN (k + 1) i) ⟶
      contCochains ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i) :=
  contCochainsMap (ContinuousMonoidHom.id _)
    (coefChange (levelRing (k + 2) (FamG fam)) (famAction fam hN (k + 1)) (famAction fam hN k))
    continuous_of_discreteTopology (coefChange_smul _ _ _ (levelRing_famAction fam hN k))

variable (E) in
/-- **Completed cochains in degree `q`**: compatible families of continuous cochains. -/
def CompCochain (q : ℕ) : Submodule ℤ (∀ k i : ℕ,
    (contCochains ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i)).X q) where
  carrier := {c | ∀ k i, ((precCochain E fam hN k i).f q).hom (c k (i + 1)) = c k i ∧
    ((levelCochain E fam hN k i).f q).hom (c (k + 1) i) = c k i}
  add_mem' {c c'} hc hc' k i :=
    ⟨by simp only [Pi.add_apply, map_add, (hc k i).1, (hc' k i).1],
     by simp only [Pi.add_apply, map_add, (hc k i).2, (hc' k i).2]⟩
  zero_mem' k i := ⟨map_zero _, map_zero _⟩
  smul_mem' n {c} hc k i :=
    ⟨by simp only [Pi.smul_apply, map_zsmul, (hc k i).1],
     by simp only [Pi.smul_apply, map_zsmul, (hc k i).2]⟩

theorem cochain_comm_apply {K L : CochainComplex (ModuleCat ℤ) ℕ} (φ : K ⟶ L) (q : ℕ)
    (c : K.X q) : (φ.f (q + 1)).hom ((K.d q (q + 1)).hom c) = (L.d q (q + 1)).hom ((φ.f q).hom c) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← φ.comm, ModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- The differential of completed cochains, componentwise. -/
def compD (q : ℕ) : CompCochain E fam hN q →ₗ[ℤ] CompCochain E fam hN (q + 1) where
  toFun c := ⟨fun k i =>
    ((contCochains ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i)).d q (q + 1)).hom (c.1 k i),
    fun k i =>
    ⟨by rw [cochain_comm_apply, (c.2 k i).1], by rw [cochain_comm_apply, (c.2 k i).2]⟩⟩
  map_add' c c' := Subtype.ext <| funext fun k => funext fun i => map_add _ _ _
  map_smul' n c := Subtype.ext <| funext fun k => funext fun i => map_zsmul _ _ _

variable (E) in
/-- **The complex of completed cochains** `lim_{n,i} C^•_cont(G_{ℚ,S}, M_{n,i})`. -/
def compCx : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℤ (CompCochain E fam hN q))
    (fun q => ModuleCat.ofHom (compD fam hN q)) fun q => by
      refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      refine Subtype.ext <| funext fun k => funext fun i => ?_
      change ((contCochains ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i)).d (q + 1)
        (q + 1 + 1)).hom (((contCochains ℤ (GKS ℚ (familyPlaces fam))
          (FamMod E fam hN k i)).d q (q + 1)).hom (c.1 k i)) = 0
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
      rfl

theorem compCx_d (q : ℕ) :
    (compCx E fam hN).d q (q + 1) = ModuleCat.ofHom (compD fam hN q) := by
  delta compCx
  exact CochainComplex.of_d (fun q => ModuleCat.of ℤ (CompCochain E fam hN q))
    (fun q => ModuleCat.ofHom (compD fam hN q)) q

variable (E) in
/-- The projection of completed cochains to level `(n, i)`, a chain map. -/
def compProj (k i : ℕ) :
    compCx E fam hN ⟶ contCochains ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i) where
  f q := ModuleCat.ofHom
    { toFun := fun c => (c : CompCochain E fam hN q).1 k i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm' q q' h := by
    obtain rfl : q + 1 = q' := h
    ext c
    change ((contCochains ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i)).d q (q + 1)).hom
        ((c : CompCochain E fam hN q).1 k i) =
      (((compCx E fam hN).d q (q + 1)).hom c : CompCochain E fam hN (q + 1)).1 k i
    rw [compCx_d]
    rfl

theorem compProj_prec (k i : ℕ) :
    compProj E fam hN k (i + 1) ≫ precCochain E fam hN k i = compProj E fam hN k i := by
  ext q c
  exact ((c : CompCochain E fam hN q).2 k i).1

theorem compProj_level (k i : ℕ) :
    compProj E fam hN (k + 1) i ≫ levelCochain E fam hN k i = compProj E fam hN k i := by
  ext q c
  exact ((c : CompCochain E fam hN q).2 k i).2

/-- **The comparison map** `H¹(lim_{n,i} C^•_cont(G_{ℚ,S}, M_{n,i})) → lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})`. -/
def compMap : (compCx E fam hN).homology 1 →+ LimH1 E fam hN where
  toFun h := ⟨fun k i => (HomologicalComplex.homologyMap (compProj E fam hN k i) 1).hom h,
    fun k i =>
    ⟨by
      change (HomologicalComplex.homologyMap (precCochain E fam hN k i) 1).hom
        ((HomologicalComplex.homologyMap (compProj E fam hN k (i + 1)) 1).hom h) = _
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
        compProj_prec],
     by
      change (HomologicalComplex.homologyMap (levelCochain E fam hN k i) 1).hom
        ((HomologicalComplex.homologyMap (compProj E fam hN (k + 1) i) 1).hom h) = _
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
        compProj_level]⟩⟩
  map_zero' := Subtype.ext <| funext fun k => funext fun i => map_zero _
  map_add' h h' := Subtype.ext <| funext fun k => funext fun i => map_add _ _ _

theorem compMap_apply (h : (compCx E fam hN).homology 1) (k i : ℕ) :
    (compMap fam hN h).1 k i = (HomologicalComplex.homologyMap (compProj E fam hN k i) 1).hom h :=
  rfl

variable (E) in
/-- **Remaining statement (completed cochains)**: the comparison map from `H¹` of completed
cochains to `LimH1` is bijective (manuscript tex 7059–7064: finite `H⁰`, Mittag-Leffler, Nekovář
Cor. 4.1.3). Not proved here. -/
def CompletedComparison : Prop := Function.Bijective (compMap (E := E) fam hN)

end Family

end ZInQ.Manuscript.AppEK1
