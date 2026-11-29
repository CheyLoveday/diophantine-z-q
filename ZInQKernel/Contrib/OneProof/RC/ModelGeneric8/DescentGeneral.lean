import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.Descent

/-! **The descent for any good-reduction model** (rc-model-generic8, item 2 (e1)(iv)).

* `reduceHom_changePoints`: an integral variable change commutes with reduction on
  prime-to-residue torsion (coordinates: the inverse change of variables is polynomial in the
  coordinates and in `u⁻¹, r, s, t ∈ A`).
* `Y0LevelPoints_residue_of_model`: `Y0LevelPoints_residue` for a good-reduction model `V` over `A`
  that need not be short: put `V` in short form over `A` by Mathlib's `toShortNF` (`2` and `3` are
  units of `A`), descend there, and come back with the reduced variable change.

Provenance: on the spot (c). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.ModelLevels
  WeierstrassCurve.ModelTorsion IsLocalRing
open ZInQ.Manuscript.RC.ModelGeneric7 (Red resL resL_of_mem red_resL mem_of_torsion PtRel
  ptRel_some ptRel_zero ptRel_pointCast)

section VC

variable {L : Type} [Field L] [DecidableEq L] {A : ValuationSubring L}
  [DecidableEq (ResidueField A)]

theorem variableChange_map_inv {R S : Type*} [CommRing R] [CommRing S] (C : VariableChange R)
    (φ : R →+* S) : (C.map φ)⁻¹ = C⁻¹.map φ :=
  (map_inv (VariableChange.mapHom φ) C).symm

theorem ptRel_changePoints {K : Type*} [Field K] [DecidableEq K] (W V : WeierstrassCurve K)
    (v : VariableChange K) (h : v • W = V) (P : W.toAffine.Point) :
    PtRel (changePoints W V v h P) ((Point.addEquivVariableChange W v).symm P) := by
  subst h
  exact ModelGeneric7.PtRel.refl _

/-- **An integral variable change commutes with reduction** on prime-to-residue torsion. -/
theorem reduceHom_changePoints (V : WeierstrassCurve A) (v : VariableChange A)
    (hΔ : (V.map (residue A)).Δ ≠ 0) (hΔ' : ((v • V).map (residue A)).Δ ≠ 0) {m : ℕ}
    (hm : (m : ResidueField A) ≠ 0) (P : (V.map A.subtype).toAffine.Point) (hP : m • P = 0) :
    PtRel (reduceHom hΔ' (changePoints (V.map A.subtype) ((v • V).map A.subtype) (v.map A.subtype)
        (map_variableChange V v A.subtype) P))
      (changePoints (V.map (residue A)) ((v • V).map (residue A)) (v.map (residue A))
        (map_variableChange V v (residue A)) (reduceHom hΔ P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · change PtRel (reduceHom hΔ' (changePoints _ _ _ _ 0)) (changePoints _ _ _ _ (reduceHom hΔ 0))
    rw [map_zero, map_zero, map_zero, map_zero]
    exact ptRel_zero
  obtain ⟨hx, hy⟩ := mem_of_torsion hΔ hm h hP
  -- the reduced point
  have hns : (V.map (residue A)).toAffine.Nonsingular (resL (A := A) x) (resL (A := A) y) := by
    rw [resL_of_mem hx, resL_of_mem hy]
    exact Affine.nonsingular_residue V hΔ (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) h.1
  have hred : reduceHom hΔ (Point.some x y h) =
      Point.some (resL (A := A) x) (resL (A := A) y) hns :=
    (reducePoint_some_of_mem hΔ h hx).trans (by congr 1 <;> rw [resL_of_mem])
  rw [hred]
  -- the changed point over `L`
  set Q := changePoints (V.map A.subtype) ((v • V).map A.subtype) (v.map A.subtype)
    (map_variableChange V v A.subtype) (Point.some x y h) with hQdef
  have hQ := ptRel_changePoints _ _ _ (map_variableChange V v A.subtype) (Point.some x y h)
  rw [← hQdef, Point.coe_addEquivVariableChange_symm, Point.equivVariableChange_symm_some] at hQ
  have hR := ptRel_changePoints _ _ _ (map_variableChange V v (residue A))
    (Point.some (resL (A := A) x) (resL (A := A) y) hns)
  rw [Point.coe_addEquivVariableChange_symm, Point.equivVariableChange_symm_some] at hR
  have fu : ∀ {S : Type} [Field S] (φ : A →+* S), (((v.map φ)⁻¹).u : S) = φ (v⁻¹.u : A) := by
    intro S _ φ; rw [variableChange_map_inv]; rfl
  have fr : ∀ {S : Type} [Field S] (φ : A →+* S), ((v.map φ)⁻¹).r = φ v⁻¹.r := by
    intro S _ φ; rw [variableChange_map_inv]; rfl
  have fs : ∀ {S : Type} [Field S] (φ : A →+* S), ((v.map φ)⁻¹).s = φ v⁻¹.s := by
    intro S _ φ; rw [variableChange_map_inv]; rfl
  have ft : ∀ {S : Type} [Field S] (φ : A →+* S), ((v.map φ)⁻¹).t = φ v⁻¹.t := by
    intro S _ φ; rw [variableChange_map_inv]; rfl
  -- the coordinates of the changed point reduce
  have hX : Red A ((((v.map A.subtype)⁻¹).u : L) ^ 2 * x + ((v.map A.subtype)⁻¹).r)
      ((((v.map (residue A))⁻¹).u : ResidueField A) ^ 2 * resL (A := A) x +
        ((v.map (residue A))⁻¹).r) := by
    rw [fu, fr, fu, fr]
    exact (((Red.coe (v⁻¹.u : A)).pow 2).mul (red_resL hx)).add (Red.coe v⁻¹.r)
  have hY : Red A ((((v.map A.subtype)⁻¹).u : L) ^ 3 * y +
        (((v.map A.subtype)⁻¹).u : L) ^ 2 * ((v.map A.subtype)⁻¹).s * x +
          ((v.map A.subtype)⁻¹).t)
      ((((v.map (residue A))⁻¹).u : ResidueField A) ^ 3 * resL (A := A) y +
        (((v.map (residue A))⁻¹).u : ResidueField A) ^ 2 * ((v.map (residue A))⁻¹).s *
          resL (A := A) x + ((v.map (residue A))⁻¹).t) := by
    rw [fu, fs, ft, fu, fs, ft]
    exact ((((Red.coe (v⁻¹.u : A)).pow 3).mul (red_resL hy)).add
      ((((Red.coe (v⁻¹.u : A)).pow 2).mul (Red.coe v⁻¹.s)).mul (red_resL hx))).add (Red.coe v⁻¹.t)
  obtain ⟨hXA, hXr⟩ := hX
  obtain ⟨hYA, hYr⟩ := hY
  rcases hQ' : Q with _ | ⟨X, Y, hXY⟩
  · rw [hQ'] at hQ
    exact absurd (hQ.1.mp rfl) (Point.some_ne_zero _)
  rw [hQ'] at hQ
  have hc := hQ.2
  simp only [Point.coordsOrZero, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  rw [show reduceHom hΔ' (Point.some _ _ hXY) = _ from reducePoint_some_of_mem hΔ' hXY hXA]
  refine (ptRel_some _ _ ?_ ?_).trans hR.symm
  · exact hXr
  · exact hYr

end VC

section General

variable {ell : ℕ} [Fact ell.Prime] {n : ℕ} [NeZero (n + 2)] (h₅ : 5 ≤ ell)
  (htame : ¬ ell ∣ (n + 2) * (n + 2).totient)
  {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Algebra (LocalIntegers ell) L]
  (A : ValuationSubring L) [DecidableEq (ResidueField A)] [IsAlgClosed (ResidueField A)]
  [Algebra (LocalIntegers ell) A]

theorem addOrderOf_changePoints {K : Type*} [Field K] [DecidableEq K] (W V : WeierstrassCurve K)
    (v : VariableChange K) (h : v • W = V) (P : W.toAffine.Point) :
    addOrderOf (changePoints W V v h P) = addOrderOf P :=
  addOrderOf_injective (changePoints W V v h).toAddMonoidHom (changePoints W V v h).injective P

theorem mapAddSubgroup_zmultiples {G H : Type*} [AddGroup G] [AddGroup H] (e : G ≃+ H) (a : G) :
    e.mapAddSubgroup (AddSubgroup.zmultiples a) = AddSubgroup.zmultiples (e a) :=
  AddMonoidHom.map_zmultiples e.toAddMonoidHom a

set_option maxHeartbeats 4000000 in
/-- **The descent for any good-reduction model** (not necessarily short). -/
theorem Y0LevelPoints_residue_of_model (h₂ : 2 ≤ n + 2)
    (hN : ((n + 2 : ℕ) : ResidueField A) ≠ 0) (h2 : (2 : ResidueField A) ≠ 0)
    (h3 : (3 : ResidueField A) ≠ 0)
    (y : Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell] A)
    (V : WeierstrassCurve A) (hΔ : (V.map (residue A)).Δ ≠ 0)
    (d : (V.map A.subtype).toAffine.Point) (hd : addOrderOf d = n + 2)
    (hy : haveI := isElliptic_map_subtype V hΔ
      Pinned.Y0LevelPoints h₅ htame h₂ ((subtypeAlg A).comp y) =
        Quot.mk _ ⟨V.map A.subtype, inferInstance, subgroupOfGenerator ⟨d, hd⟩⟩) :
    haveI := isElliptic_map_residue V hΔ
    Pinned.Y0LevelPoints h₅ htame h₂ ((residueAlg A).comp y) =
      Quot.mk _ ⟨V.map (residue A), inferInstance,
        subgroupOfGenerator ⟨reduceHom hΔ d, addOrderOf_reduceHom A hΔ hN d hd⟩⟩ := by
  haveI := isElliptic_map_subtype V hΔ
  haveI := isElliptic_map_residue V hΔ
  have hu2 : IsUnit (2 : A) := (residue_ne_zero_iff_isUnit _).mp (by rwa [map_ofNat])
  have hu3 : IsUnit (3 : A) := (residue_ne_zero_iff_isUnit _).mp (by rwa [map_ofNat])
  letI : Invertible (2 : A) := hu2.invertible
  letI : Invertible (3 : A) := hu3.invertible
  haveI : (V.toShortNF • V).IsShortNF := V.toShortNF_spec
  have hΔs : ((V.toShortNF • V).map (residue A)).Δ ≠ 0 := by
    rw [← map_variableChange, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  haveI := isElliptic_map_subtype (V.toShortNF • V) hΔs
  haveI := isElliptic_map_residue (V.toShortNF • V) hΔs
  have hPs := (addOrderOf_changePoints _ _ _ (map_variableChange V V.toShortNF A.subtype) d).trans hd
  have hclassL : (Quot.mk _ ⟨V.map A.subtype, inferInstance, subgroupOfGenerator ⟨d, hd⟩⟩ :
      PairClasses L (n + 2)) = Quot.mk _ ⟨(V.toShortNF • V).map A.subtype, inferInstance,
        subgroupOfGenerator ⟨_, hPs⟩⟩ :=
    (pairClasses_eq_iff _ _).mpr ⟨V.toShortNF.map A.subtype,
      map_variableChange V V.toShortNF A.subtype,
      mapAddSubgroup_zmultiples _ d⟩
  rw [Y0LevelPoints_residue h₅ htame A h₂ hN y (V.toShortNF • V) hΔs _ hPs (hy.trans hclassL)]
  have hred := (reduceHom_changePoints V V.toShortNF hΔ hΔs hN d
    (hd ▸ addOrderOf_nsmul_eq_zero d)).eq
  symm
  refine (pairClasses_eq_iff _ _).mpr ⟨V.toShortNF.map (residue A),
    map_variableChange V V.toShortNF (residue A), ?_⟩
  refine (mapAddSubgroup_zmultiples _ _).trans ?_
  exact congrArg AddSubgroup.zmultiples hred.symm

end General

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.reduceHom_changePoints
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.Y0LevelPoints_residue_of_model
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.variableChange_map_inv
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.ptRel_changePoints
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.addOrderOf_changePoints
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mapAddSubgroup_zmultiples
