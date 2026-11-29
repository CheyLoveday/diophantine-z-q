import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.Classes
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.Readings

/-! **The Atkin–Lehner class on the residue field of a valuation subring of `K'`**
(rc-model-generic8, item 2 (e1), assembled from (d), (e3), (e1)(ii)-(iv)).

Setting: `L` algebraically closed of characteristic 0 with `#L = 𝔠` and a
`LocalIntegers ell`-algebra structure; `A` a valuation subring of `L` with algebraically closed residue field
and a `LocalIntegers ell`-algebra structure; `W` over `A` with good reduction; `P` a point of order
`N = n + 2` of `W_L` with `N, 2, 3` nonzero in the residue field; `y` an `A`-point of the pinned
level algebra with `Y0LevelPoints (y_L) = [(W_L, ⟨P⟩)]`.

* `Y0LevelPoints_residue_atkin`: for every R0 seam `G` of `W_res` at `c̃ = (N/Q) • reduce P` (generic7's
  `FormulaSeam`, kernel `C̃_Q`), `Y0LevelPoints (y_res ∘ atkinLevelAlg)` is the class of
  `(W_res.cyclicQuotientCurve C̃_Q Q, G(W_res[Q] ⊔ C̃))`, `C̃ = ⟨reduce P⟩`. Proof: item 2 over `L`
  at the R0 seam `g'` at `(N/Q) • P` (`Y0LevelPoints_atkinLevel_formulaSeam`); R4
  (`formulaSeam_reduce`) gives a good-reduction model `V` of the composite with
  `G (reduce t) ~ reduce (g' t)` on `N`-torsion; the descent (`Y0LevelPoints_residue_of_model`)
  moves the class `[(V_L, ⟨d⟩)]` to `[(V_res, ⟨reduce d⟩)]`; and reduction maps `W_L[Q] ⊔ ⟨P⟩`
  onto `W_res[Q] ⊔ C̃` (`map_atkinSum_reduceHom`).

Provenance: on the spot (c). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.ModelLevels
  WeierstrassCurve.ModelTorsion IsLocalRing
open ZInQ.Manuscript.RC.ModelGeneric7 (PtRel ptRel_pointCast pointCast pointCast_injective
  FormulaSeam exists_formulaSeam atkinLevelAlg)
open ZInQ.Manuscript.RC.ModelGeneric6 (smulSubgroup atkinSum atkinImage)
open scoped TauCeti.ExactDivisor

variable {ell : ℕ} [Fact ell.Prime] {n : ℕ} [NeZero (n + 2)] (h₅ : 5 ≤ ell)
  (htame : ¬ ell ∣ (n + 2) * (n + 2).totient) (h₂ : 2 ≤ n + 2)
  {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [CharZero L]
  [Algebra (LocalIntegers ell) L]
  (A : ValuationSubring L) [DecidableEq (ResidueField A)] [IsAlgClosed (ResidueField A)]
  [Algebra (LocalIntegers ell) A]

/-- The reduced generator. -/
theorem addOrderOf_reduceHom' {W : WeierstrassCurve A} (hΔ : (W.map (residue A)).Δ ≠ 0)
    (hN : ((n + 2 : ℕ) : ResidueField A) ≠ 0) (P : (W.map A.subtype).toAffine.Point)
    (hP : addOrderOf P = n + 2) : addOrderOf (reduceHom hΔ P) = n + 2 :=
  addOrderOf_reduceHom A hΔ hN P hP

theorem smulSubgroup_zmultiples {X : Type*} [AddCommGroup X] (m : ℕ) (a : X) :
    smulSubgroup m (AddSubgroup.zmultiples a) = AddSubgroup.zmultiples (m • a) := by
  rw [smulSubgroup, AddMonoidHom.map_zmultiples]
  rfl

theorem addOrderOf_div_nsmul {X : Type*} [AddCommGroup X] {a : X} {N Q : ℕ} (ha : addOrderOf a = N)
    (hQ : Q ∣ N) (hN : N ≠ 0) : addOrderOf ((N / Q) • a) = Q := by
  have hm : N / Q ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hQ
    rw [h, zero_mul] at this
    exact hN this.symm
  rw [addOrderOf_nsmul' (x := a) hm, ha, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hQ),
    Nat.div_div_self hQ hN]

set_option maxHeartbeats 8000000 in
/-- **The Atkin–Lehner class on the residue field.** -/
theorem Y0LevelPoints_residue_atkin (hcard : Cardinal.mk L = Cardinal.continuum)
    (hN : ((n + 2 : ℕ) : ResidueField A) ≠ 0) (h2 : (2 : ResidueField A) ≠ 0)
    (h3 : (3 : ResidueField A) ≠ 0)
    {q e Q : ℕ} (hq : q.Prime) (he : 0 < e) (hQe : Q = q ^ e) (hQ : Q ∥ (n + 2))
    (y : Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell] A)
    (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0)
    (P : (W.map A.subtype).toAffine.Point) (hP : addOrderOf P = n + 2)
    (hy : haveI := isElliptic_map_subtype W hΔ
      Pinned.Y0LevelPoints h₅ htame h₂ ((subtypeAlg A).comp y) =
        Quot.mk _ ⟨W.map A.subtype, inferInstance, subgroupOfGenerator ⟨P, hP⟩⟩)
    [hEt : ((W.map (residue A)).cyclicQuotientCurve
      (smulSubgroup ((n + 2) / Q) (subgroupOfGenerator
        ⟨reduceHom hΔ P, addOrderOf_reduceHom' A hΔ hN P hP⟩).1) Q).IsElliptic]
    (G : (W.map (residue A)).toAffine.Point →+ ((W.map (residue A)).cyclicQuotientCurve
      (smulSubgroup ((n + 2) / Q) (subgroupOfGenerator
        ⟨reduceHom hΔ P, addOrderOf_reduceHom' A hΔ hN P hP⟩).1) Q).toAffine.Point)
    (hG : G.ker = smulSubgroup ((n + 2) / Q) (subgroupOfGenerator
        ⟨reduceHom hΔ P, addOrderOf_reduceHom' A hΔ hN P hP⟩).1)
    (hGF : FormulaSeam (W.map (residue A)) (smulSubgroup ((n + 2) / Q) (subgroupOfGenerator
        ⟨reduceHom hΔ P, addOrderOf_reduceHom' A hΔ hN P hP⟩).1)
      (((n + 2) / Q) • reduceHom hΔ P) Q G) :
    haveI := isElliptic_map_residue W hΔ
    Pinned.Y0LevelPoints h₅ htame h₂ ((residueAlg A).comp (y.comp (atkinLevelAlg h₅ htame h₂ hQ))) =
      Quot.mk _ ⟨_, hEt, atkinImage (W.map (residue A)) hq he hQe
        (Nat.mul_div_cancel' hQ.dvd).symm hQ.coprime hN h2
        (subgroupOfGenerator ⟨reduceHom hΔ P, addOrderOf_reduceHom' A hΔ hN P hP⟩) G hG⟩ := by
  haveI := isElliptic_map_subtype W hΔ
  haveI := isElliptic_map_residue W hΔ
  have hN0 : n + 2 ≠ 0 := by omega
  have hQres : (Q : ResidueField A) ≠ 0 := by
    intro h; apply hN
    rw [← Nat.mul_div_cancel' hQ.dvd, Nat.cast_mul, h, zero_mul]
  -- the `L`-side R0 seam at `(N/Q) • P`
  set CL := subgroupOfGenerator (⟨P, hP⟩ : Generators (W.map A.subtype).toAffine.Point (n + 2))
    with hCL
  have hcC : smulSubgroup ((n + 2) / Q) CL.1 = AddSubgroup.zmultiples (((n + 2) / Q) • P) :=
    smulSubgroup_zmultiples _ _
  have hc' : addOrderOf (((n + 2) / Q) • P) = Q := addOrderOf_div_nsmul hP hQ.dvd hN0
  obtain ⟨hE'L, ι, hι, -, -, g', hg'ker, -, hgF⟩ :=
    exists_formulaSeam (k := L) Q (by rw [hQe]; exact pow_ne_zero _ hq.ne_zero)
      (fun ℓ hℓ _ => Nat.cast_ne_zero.mpr hℓ.ne_zero)
      (W.map A.subtype) (smulSubgroup ((n + 2) / Q) CL.1) (((n + 2) / Q) • P) hcC hc'
  haveI := hE'L
  have hL := Y0LevelPoints_atkinLevel_formulaSeam h₅ htame h₂ hcard hq he hQe hQ
    ((subtypeAlg A).comp y) (W.map A.subtype) CL hy.symm (((n + 2) / Q) • P) hcC hc' g' hg'ker hgF
  -- R4
  have hcc : PtRel (((n + 2) / Q) • reduceHom hΔ P)
      (reduceHom hΔ (pointCast (rfl : W.map A.subtype = W.map A.subtype) (((n + 2) / Q) • P))) := by
    rw [ModelGeneric8.pointCast_rfl, map_nsmul]; exact ModelGeneric7.PtRel.refl _
  obtain ⟨V, hΔV, hV₁, hV₂, hrel⟩ := formulaSeam_reduce hgF W hΔ rfl hGF rfl hcc hQres
  haveI := isElliptic_map_subtype V hΔV
  haveI := isElliptic_map_residue V hΔV
  -- a generator of the `L`-side image, moved to `V_L`
  set DL := atkinImage (W.map A.subtype) hq he hQe (Nat.mul_div_cancel' hQ.dvd).symm hQ.coprime
    (Nat.cast_ne_zero.mpr (NeZero.ne (n + 2))) two_ne_zero CL g' hg'ker with hDL
  haveI := DL.2.1
  obtain ⟨⟨d₀, hd₀D⟩, hd₀⟩ := IsAddCyclic.exists_generator (α := DL.1)
  have hDz : DL.1 = AddSubgroup.zmultiples d₀ := by
    ext z
    constructor
    · intro hz
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hd₀ ⟨z, hz⟩)
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, congrArg Subtype.val hm⟩
    · intro hz
      obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
      exact DL.1.zsmul_mem hd₀D m
  have hod₀ : addOrderOf d₀ = n + 2 := by rw [← Nat.card_zmultiples, ← hDz, DL.2.2]
  let d := pointCast hV₁.symm d₀
  have hod : addOrderOf d = n + 2 :=
    (addOrderOf_injective _ (pointCast_injective hV₁.symm) d₀).trans hod₀
  have hclassL : (Quot.mk _ ⟨_, hE'L, DL⟩ : PairClasses L (n + 2)) =
      Quot.mk _ ⟨V.map A.subtype, inferInstance, subgroupOfGenerator ⟨d, hod⟩⟩ := by
    apply quot_mk_eq_of_ptRel hV₁.symm
    intro P₁ P₂ hP₁₂
    have hP₂ : P₂ = pointCast hV₁.symm P₁ := ((ptRel_pointCast _ _).trans hP₁₂).eq.symm
    subst hP₂
    change P₁ ∈ DL.1 ↔ pointCast hV₁.symm P₁ ∈ AddSubgroup.zmultiples (pointCast hV₁.symm d₀)
    rw [hDz, ← AddMonoidHom.map_zmultiples, AddSubgroup.mem_map_iff_mem
      (pointCast_injective hV₁.symm)]
  -- the descent
  have hyA : Pinned.Y0LevelPoints h₅ htame h₂
      ((subtypeAlg A).comp (y.comp (atkinLevelAlg h₅ htame h₂ hQ))) =
        Quot.mk _ ⟨V.map A.subtype, inferInstance, subgroupOfGenerator ⟨d, hod⟩⟩ := by
    rw [← AlgHom.comp_assoc, hL]
    exact hclassL
  rw [Y0LevelPoints_residue_of_model h₅ htame A h₂ hN h2 h3 _ V hΔV d hod hyA]
  -- the special-fibre image
  apply quot_mk_eq_of_ptRel hV₂
  intro P₁ P₂ hP₁₂
  have hT : AddSubgroup.zmultiples (reduceHom hΔV d) =
      (atkinSum Q CL.1).map ((reduceHom hΔV).comp ((pointCast hV₁.symm).comp g')) := by
    rw [← AddSubgroup.map_map, ← AddSubgroup.map_map]
    change AddSubgroup.zmultiples (reduceHom hΔV d) = ((DL.1).map (pointCast hV₁.symm)).map _
    rw [hDz, AddMonoidHom.map_zmultiples, AddMonoidHom.map_zmultiples]
  have hS : atkinSum Q (subgroupOfGenerator
      ⟨reduceHom hΔ P, addOrderOf_reduceHom' A hΔ hN P hP⟩).1 =
      (atkinSum Q CL.1).map (reduceHom hΔ) := by
    rw [map_atkinSum_reduceHom W hΔ hQres]
    congr 1
    change AddSubgroup.zmultiples (reduceHom hΔ P) = (AddSubgroup.zmultiples P).map _
    rw [AddMonoidHom.map_zmultiples]
  change P₁ ∈ AddSubgroup.zmultiples (reduceHom hΔV d) ↔
    P₂ ∈ (atkinSum Q (subgroupOfGenerator
      ⟨reduceHom hΔ P, addOrderOf_reduceHom' A hΔ hN P hP⟩).1).map G
  rw [hT, hS]
  refine mem_map_iff_of_ptRel _ _ _ G (fun t ht => ?_) P₁ P₂ hP₁₂
  have htor : (n + 2) • t = 0 := atkinSum_le_torsion hQ.dvd CL.1 (fun c hc => by
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hc
    have h0 : (n + 2) • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
    change (n + 2) • (m • P) = 0
    rw [smul_comm, h0, smul_zero]) t ht
  exact hrel (n + 2) hN t htor (reduceHom hΔ t) (ModelGeneric7.PtRel.refl _)

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.Y0LevelPoints_residue_atkin
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.addOrderOf_reduceHom'
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.smulSubgroup_zmultiples
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.addOrderOf_div_nsmul
