import ZInQKernel.Contrib.OneProof.AppEK1.IwasawaCohomology
import ZInQKernel.Contrib.OneProof.AppEK1.CompletedCochains

/-!
# The Iwasawa complex of a tower: compatible continuous cochains

For a tower `T` of finite coefficient modules (`IwTower`), the compatible families of continuous
cochains form a cochain complex `T.compCx = lim_{n,i} C^•_cont(G, M_{n,i})` (the integral
Iwasawa complex), with projections to every level and comparison maps
`H^q(T.compCx) → lim_{n,i} H^q(G, M_{n,i})` in every degree (`IwTower.compMap`). For the
constituent tower this is the integral form of the manuscript's complex `C_{S,x}` (`CSxInt`).
Bijectivity of the comparison is the Mittag-Leffler statement (finite levels, `lim¹ = 0`); it is
proved in degree one for the family modules in the (K1) package and is recorded here as the
proposition `CSxComparison`.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even

attribute [local instance] levTop continuousSMul_lev

namespace IwTower

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (T : IwTower G)

/-- The precision transition on cochains. -/
abbrev precC (k i : ℕ) : contCochains ℤ G (T.M k (i + 1)) ⟶ contCochains ℤ G (T.M k i) :=
  contCochainsMap (ContinuousMonoidHom.id G) (T.prec k i) continuous_of_discreteTopology
    (idCompat (T.prec_smul k i))

/-- The level transition on cochains. -/
abbrev levC (k i : ℕ) : contCochains ℤ G (T.M (k + 1) i) ⟶ contCochains ℤ G (T.M k i) :=
  contCochainsMap (ContinuousMonoidHom.id G) (T.lev k i) continuous_of_discreteTopology
    (idCompat (T.lev_smul k i))

/-- **Iwasawa cochains in degree `q`**: compatible families of continuous cochains. -/
def IwCochain (q : ℕ) : Submodule ℤ (∀ k i : ℕ, (contCochains ℤ G (T.M k i)).X q) where
  carrier := {c | ∀ k i, ((T.precC k i).f q).hom (c k (i + 1)) = c k i ∧
    ((T.levC k i).f q).hom (c (k + 1) i) = c k i}
  add_mem' {c c'} hc hc' k i :=
    ⟨by simp only [Pi.add_apply, map_add, (hc k i).1, (hc' k i).1],
     by simp only [Pi.add_apply, map_add, (hc k i).2, (hc' k i).2]⟩
  zero_mem' k i := ⟨map_zero _, map_zero _⟩
  smul_mem' n {c} hc k i :=
    ⟨by simp only [Pi.smul_apply, map_zsmul, (hc k i).1],
     by simp only [Pi.smul_apply, map_zsmul, (hc k i).2]⟩

/-- The differential of Iwasawa cochains, componentwise. -/
def iwD (q : ℕ) : T.IwCochain q →ₗ[ℤ] T.IwCochain (q + 1) where
  toFun c := ⟨fun k i => ((contCochains ℤ G (T.M k i)).d q (q + 1)).hom (c.1 k i), fun k i =>
    ⟨by rw [cochain_comm_apply, (c.2 k i).1], by rw [cochain_comm_apply, (c.2 k i).2]⟩⟩
  map_add' c c' := Subtype.ext <| funext fun k => funext fun i => map_add _ _ _
  map_smul' n c := Subtype.ext <| funext fun k => funext fun i => map_zsmul _ _ _

/-- **The integral Iwasawa complex** `lim_{n,i} C^•_cont(G, M_{n,i})`. -/
def compCx : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℤ (T.IwCochain q))
    (fun q => ModuleCat.ofHom (T.iwD q)) fun q => by
      refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      refine Subtype.ext <| funext fun k => funext fun i => ?_
      change ((contCochains ℤ G (T.M k i)).d (q + 1) (q + 1 + 1)).hom
        (((contCochains ℤ G (T.M k i)).d q (q + 1)).hom (c.1 k i)) = 0
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
      rfl

theorem compCx_d (q : ℕ) : T.compCx.d q (q + 1) = ModuleCat.ofHom (T.iwD q) := by
  delta compCx
  exact CochainComplex.of_d (fun q => ModuleCat.of ℤ (T.IwCochain q))
    (fun q => ModuleCat.ofHom (T.iwD q)) q

/-- The projection of the Iwasawa complex to level `(n, i)`, a chain map. -/
def compProj (k i : ℕ) : T.compCx ⟶ contCochains ℤ G (T.M k i) where
  f q := ModuleCat.ofHom
    { toFun := fun c => (c : T.IwCochain q).1 k i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm' q q' h := by
    obtain rfl : q + 1 = q' := h
    ext c
    change ((contCochains ℤ G (T.M k i)).d q (q + 1)).hom ((c : T.IwCochain q).1 k i) =
      ((T.compCx.d q (q + 1)).hom c : T.IwCochain (q + 1)).1 k i
    rw [compCx_d]
    rfl

theorem compProj_prec (k i : ℕ) : T.compProj k (i + 1) ≫ T.precC k i = T.compProj k i := by
  ext q c
  exact ((c : T.IwCochain q).2 k i).1

theorem compProj_lev (k i : ℕ) : T.compProj (k + 1) i ≫ T.levC k i = T.compProj k i := by
  ext q c
  exact ((c : T.IwCochain q).2 k i).2

/-- **The comparison map** `H^q(lim C^•_cont(G, M_{n,i})) → lim H^q(G, M_{n,i})`, any degree. -/
def compMap (q : ℕ) : T.compCx.homology q →+ T.lim q where
  toFun h := ⟨fun k i => (HomologicalComplex.homologyMap (T.compProj k i) q).hom h, fun k i =>
    ⟨by
      change (HomologicalComplex.homologyMap (T.precC k i) q).hom
        ((HomologicalComplex.homologyMap (T.compProj k (i + 1)) q).hom h) = _
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
        compProj_prec],
     by
      change (HomologicalComplex.homologyMap (T.levC k i) q).hom
        ((HomologicalComplex.homologyMap (T.compProj (k + 1) i) q).hom h) = _
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
        compProj_lev]⟩⟩
  map_zero' := Subtype.ext <| funext fun k => funext fun i => map_zero _
  map_add' h h' := Subtype.ext <| funext fun k => funext fun i => map_add _ _ _

end IwTower

section Constituent

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **The integral global Iwasawa complex of the constituent** `x`:
`lim_{n,i} C^•_cont(G_{ℚ,S}, ℤ[Γ_n](χ_x κ⁻¹) ⊗ E[2^i])`. The manuscript's rational complex
`C_{S,x}` is its rationalization; its cohomology is read as `ℚ ⊗ H^q_Iw` (`HCSx`). -/
abbrev CSxInt : CochainComplex (ModuleCat ℤ) ℕ := (primTower E fam hN x).compCx

/-- **The comparison of `C_{S,x}` with Iwasawa cohomology in degree `q`** (Mittag-Leffler):
`H^q(CSxInt) → H^q_Iw` is bijective. Not proved here in degree two. -/
def CSxComparison (q : ℕ) : Prop := Function.Bijective ((primTower E fam hN x).compMap q)

end Constituent

end ZInQ.Manuscript.AppEK1
