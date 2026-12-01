import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarPointsComplete
import ZInQKernel.Contrib.OneProof.GaloisCentralFinal

/-! # The Kummer submodule at `2` is the image of `E(ℚ₂)`

* `ptsQ2Equiv E : E(ℚ₂) ≃+ Hom_{G₂}(ℤ, E(ℚ̄₂))`: `E(ℚ₂) → E(ℚ̄₂)` (`Point.map` along `ℚ₂ → ℚ̄₂`) is
  injective with image the `G₂`-fixed points (the fixed field of `Gal(ℚ̄₂/ℚ₂)` is `ℚ₂`,
  `InfiniteGalois.mem_bot_iff_fixed`), and fixed points are morphisms `ℤ → E(ℚ̄₂)` (`ofInv`).
* `KΩ2_eq_range_points`: from Milne, *Arithmetic Duality Theorems*, 2nd ed., I Lemma 3.3, p. 41
  ("A(K) contains an open subgroup of finite index isomorphic to R^{dim(A)}", the existing leaf
  `MilneADT_I_3_3_printed 2`, openness dropped), the Kummer submodule `KΩ2` of
  `lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))` is the image of `E(ℚ₂)` under `P ↦ (δₙ P)ₙ`. Only the open-subgroup clause
  of the lemma is used; the surjectivity of `E(ℚ₂) → lim_n E(ℚ₂)/2ⁿE(ℚ₂)` is PROVED
  (`toCompletion_surjective`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

section Bridge

variable (E : WeierstrassCurve ℚ)

/-- The embedding `ℚ₂ → ℚ̄₂` as a `ℚ`-algebra map. -/
abbrev embQ2 : ℚ_[2] →ₐ[ℚ] Ωp 2 := (Algebra.ofId ℚ_[2] (Ωp 2)).restrictScalars ℚ

/-- `E(ℚ₂) → E(ℚ̄₂)`. -/
def ptsIncl : (E.baseChange ℚ_[2]).toAffine.Point →+ ellPoints E (Ωp 2) :=
  WeierstrassCurve.Affine.Point.map (W' := E) (embQ2)

theorem ptsIncl_injective : Function.Injective (ptsIncl E) :=
  WeierstrassCurve.Affine.Point.map_injective _

/-- Points of `E(ℚ₂)` are fixed by `G₂`. -/
theorem galPt_ptsIncl (σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2) (P : (E.baseChange ℚ_[2]).toAffine.Point) :
    galPt E σ (ptsIncl E P) = ptsIncl E P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨σ.commutes x, σ.commutes y⟩

/-- `G₂`-fixed points of `E(ℚ̄₂)` come from `E(ℚ₂)` (the fixed field of `G₂` is `ℚ₂`). -/
theorem exists_ptsIncl_of_fixed (P : ellPoints E (Ωp 2)) (hP : ∀ σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2, galPt E σ P = P) :
    ∃ Q, ptsIncl E Q = P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hxy : ∀ σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2, σ x = x ∧ σ y = y := fun σ => by
      have := hP σ
      change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _ at this
      rw [WeierstrassCurve.Affine.Point.some.injEq] at this
      exact this
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (k := ℚ_[2]) x).mpr fun σ => (hxy σ).1)
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (k := ℚ_[2]) y).mpr fun σ => (hxy σ).2)
    have hns : (E.baseChange ℚ_[2]).toAffine.Nonsingular a b := by
      have hmap : ((E.baseChange ℚ_[2]).map (embQ2 : ℚ_[2] →+* Ωp 2)) = E.baseChange (Ωp 2) :=
        WeierstrassCurve.map_baseChange E embQ2
      have h' := (WeierstrassCurve.Affine.map_nonsingular (E.baseChange ℚ_[2]).toAffine
        (f := (embQ2 : ℚ_[2] →+* Ωp 2)) (algebraMap ℚ_[2] (Ωp 2)).injective a b).mp
      apply h'
      change (WeierstrassCurve.Affine.baseChange E (Ωp 2)).Nonsingular _ _ at h
      rw [show ((E.baseChange ℚ_[2]).toAffine.map (embQ2 : ℚ_[2] →+* Ωp 2)) =
        WeierstrassCurve.Affine.baseChange E (Ωp 2) from hmap]
      exact h
    exact ⟨WeierstrassCurve.Affine.Point.some a b hns, rfl⟩

/-- An invariant point gives a morphism `ℤ → E(ℚ̄₂)`. -/
def ptsOfQ2 (P : (E.baseChange ℚ_[2]).toAffine.Point) : ptsH0 E :=
  ofInv (M := ptsMod E (MonoidHom.id (Gp 2)) isOpenStab2) (ptsIncl E P) (fun σ => galPt_ptsIncl E σ P)

theorem ptsOfQ2_apply (P : (E.baseChange ℚ_[2]).toAffine.Point) (n : ULift.{0, 0} ℤ) :
    (ptsOfQ2 E P).hom.hom.hom n = n.down • ptsIncl E P :=
  ofInv_apply _ _ n

/-- `E(ℚ₂) → Hom_{G₂}(ℤ, E(ℚ̄₂))`, additively. -/
def ptsOfQ2Hom : (E.baseChange ℚ_[2]).toAffine.Point →+ ptsH0 E where
  toFun := ptsOfQ2 E
  map_zero' := DiscMod.hom_ext fun n =>
    (ptsOfQ2_apply E 0 n).trans (by rw [map_zero, smul_zero]; rfl)
  map_add' P Q := DiscMod.hom_ext fun n => by
    have h1 := ptsOfQ2_apply E P n
    have h2 := ptsOfQ2_apply E Q n
    have h3 := ptsOfQ2_apply E (P + Q) n
    rw [map_add, smul_add] at h3
    exact h3.trans (congrArg₂ (· + ·) h1 h2).symm

theorem ptsOfQ2Hom_bijective : Function.Bijective (ptsOfQ2Hom E) := by
  constructor
  · intro P Q h
    apply ptsIncl_injective E
    have h1 := ptsOfQ2_apply E P (ULift.up 1)
    have h2 := ptsOfQ2_apply E Q (ULift.up 1)
    have h3 := congrArg (fun f : ptsH0 E => f.hom.hom.hom (ULift.up 1)) h
    simp only [one_smul] at h1 h2
    exact h1.symm.trans (h3.trans h2)
  · intro f
    set m : ellPoints E (Ωp 2) := f.hom.hom.hom (ULift.up 1) with hm
    have hinv : ∀ σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2, galPt E σ m = m := by
      intro σ
      have := ConcreteCategory.congr_hom (f.hom.comm σ) (ULift.up 1)
      exact this.symm
    obtain ⟨Q, hQ⟩ := exists_ptsIncl_of_fixed E m hinv
    refine ⟨Q, DiscMod.hom_ext fun n => ?_⟩
    have hn : n.down • (ULift.up 1 : ULift.{0, 0} ℤ) = n := by
      ext; simp
    exact (ptsOfQ2_apply E Q n).trans ((congrArg (n.down • ·) hQ).trans
      ((map_zsmul f.hom.hom.hom n.down (ULift.up 1)).symm.trans (congrArg _ hn)))

/-- **`E(ℚ₂) ≃+ Hom_{G₂}(ℤ, E(ℚ̄₂))`.** -/
def ptsQ2Equiv : (E.baseChange ℚ_[2]).toAffine.Point ≃+ ptsH0 E :=
  AddEquiv.ofBijective (ptsOfQ2Hom E) (ptsOfQ2Hom_bijective E)

end Bridge

section Final

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

omit [E.IsElliptic] in
/-- A finite-index subgroup of `E(ℚ₂)` isomorphic to `ℤ₂` gives one of `Hom_{G₂}(ℤ, E(ℚ̄₂))`. -/
theorem exists_finiteIndex_ptsH0 (U : AddSubgroup (E.baseChange ℚ_[2]).toAffine.Point) (hU : U.FiniteIndex)
    (ψ : U ≃+ (Fin 1 → ℤ_[2])) :
    ∃ (U' : AddSubgroup (ptsH0 E)) (_ : U'.FiniteIndex), Nonempty (U' ≃+ ℤ_[2]) := by
  let e := ptsQ2Equiv E
  let U' : AddSubgroup (ptsH0 E) := U.comap e.symm.toAddMonoidHom
  have hidx : U'.index = U.index := AddSubgroup.index_comap_of_surjective U e.symm.surjective
  have hfi : U'.FiniteIndex := ⟨by rw [hidx]; exact hU.index_ne_zero⟩
  let χ : U' ≃+ U :=
    { toFun := fun x => ⟨e.symm x, x.2⟩
      invFun := fun y => ⟨e y, by
        show e.symm (e y) ∈ U
        rw [AddEquiv.symm_apply_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply _)
      right_inv := fun y => Subtype.ext (e.symm_apply_apply _)
      map_add' := fun x y => Subtype.ext (map_add e.symm _ _) }
  exact ⟨U', hfi, ⟨(χ.trans ψ).trans (AddEquiv.piUnique fun _ : Fin 1 => ℤ_[2])⟩⟩

/-- **The image of `E(ℚ₂)` under `P ↦ (δₙ P)ₙ` is the Kummer submodule `KΩ2`**, from Milne, ADT I
Lemma 3.3 (`MilneADT_I_3_3_printed 2`) and the PROVED completion results. -/
theorem KΩ2_eq_range_points (hpr : MilneADT_I_3_3_printed 2) :
    ∀ y, y ∈ KΩ2 E hfin ↔ ∃ P : (E.baseChange ℚ_[2]).toAffine.Point,
      kummerFamily E hfin (ptsQ2Equiv E P) = y := by
  obtain ⟨U, hU, ⟨ψ⟩⟩ := hpr (E.baseChange ℚ_[2]) inferInstance
  obtain ⟨U', hU', ⟨φ⟩⟩ := exists_finiteIndex_ptsH0 E U hU ψ
  intro y
  rw [KΩ2_eq_range_of_finiteIndex E hfin U' φ]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(ptsQ2Equiv E).symm f, by rw [AddEquiv.apply_symm_apply]⟩
  · rintro ⟨P, rfl⟩
    exact ⟨_, rfl⟩

end Final

end ZInQ.Manuscript.RC.Even.ExpStar
