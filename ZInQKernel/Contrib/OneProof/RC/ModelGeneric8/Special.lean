import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.ResidueAtkin
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.Residue

/-! **The special-fibre moduli action of `atkinLevelAlg`** (rc-model-generic8, item 2 (g)).

* `pairClassesMap_atkinImage`: along a ring isomorphism `ψ` of algebraically closed fields, the
  class `[(E.cyclicQuotientCurve C_Q Q, G(E[Q] ⊔ C))]` of an R0 seam `G` at `(N/Q) • P`,
  `C = ⟨P⟩`, goes to the class of the R0 seam `g` of `E^ψ` at `(N/Q) • ψ(P)` (generic7's T2
  `cyclicQuotientCurve_map`, `formulaSeam_rel` and `torsionBy_map_ringEquiv`).
* `atkinLevel_moduli_special_aux`: the statement of the INTERFACE theorem
  `ModelGeneric7.atkinLevel_moduli_special`, proved here and restated verbatim in
  `RC/ModelGeneric8/Interface.lean`. Route: `x = f ∘ Y0LevelInclusion` (generic7's
  `exists_comp_inclusion`); `f` lifts to `F` over `W(k)` (`exists_wittLift`); `A` a valuation subring of
  `K' = AlgebraicClosure (FractionRing W(k))` dominating `W(k)` with `ψ : ResidueField A ≃+* k`
  (`Residue.lean`); the cover point `F_A` gives a short good-reduction curve `W_A` over `A` with a
  point `P` of order `N` (`exists_coverPoint`); the base reading
  `Y0LevelPoints x = [(W_A^ψ, ⟨ψ(P̄)⟩)]` (descent and naturality along `ψ`); the Atkin class on
  `ResidueField A` (`Y0LevelPoints_residue_atkin`, with `#K' = 𝔠` from `mk_liftField`), moved to
  `k` along `ψ` (`Y0LevelPoints_comp`, `pairClassesMap_atkinImage`), at the `k`-side R0 seam of
  `W_A^ψ` (`exists_formulaSeam`); and the representative change (e2) to the given `(E, C)`.

Provenance: on the spot (c). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.ModelLevels
  WeierstrassCurve.ModelTorsion IsLocalRing AlgebraicCurve
open ZInQ.Manuscript.RC.ModelGeneric7 (PtRel ptRel_pointCast pointCast FormulaSeam
  exists_formulaSeam atkinLevelAlg pointMapAlong pairClassesMap pairClassesMap_mk enhancedMap
  cyclicMap formulaSeam_rel cyclicQuotientCurve_map torsionBy_map_ringEquiv smulSubgroup_map)
open ZInQ.Manuscript.RC.ModelGeneric6 (smulSubgroup atkinSum atkinImage)
open scoped TauCeti.ExactDivisor

section Transport

variable {R k : Type} [Field R] [Field k] [DecidableEq R] [DecidableEq k] [IsAlgClosed R]
  [IsAlgClosed k]

theorem atkinSum_map_ringEquiv (ψ : R ≃+* k) (E : WeierstrassCurve R) (Q : ℕ)
    (C : AddSubgroup E.toAffine.Point) :
    atkinSum Q (C.map (pointMapAlong (ψ : R →+* k) E)) =
      (atkinSum Q C).map (pointMapAlong (ψ : R →+* k) E) := by
  rw [atkinSum, atkinSum, AddSubgroup.map_sup, torsionBy_map_ringEquiv]

set_option maxHeartbeats 8000000 in
/-- **The R0 Atkin–Lehner class along a ring isomorphism.** -/
theorem pairClassesMap_atkinImage (ψ : R ≃+* k) {N : ℕ} [NeZero N] (hNR : (N : R) ≠ 0)
    (h2R : (2 : R) ≠ 0) (hNk : (N : k) ≠ 0) (h2k : (2 : k) ≠ 0)
    {q e Q : ℕ} (hq : q.Prime) (he : 0 < e) (hQe : Q = q ^ e) (hQ : Q ∥ N)
    (E : WeierstrassCurve R) [E.IsElliptic] (P : E.toAffine.Point) (hP : addOrderOf P = N)
    [hE' : (E.cyclicQuotientCurve (smulSubgroup (N / Q) (subgroupOfGenerator ⟨P, hP⟩).1) Q).IsElliptic]
    (G : E.toAffine.Point →+
      (E.cyclicQuotientCurve (smulSubgroup (N / Q) (subgroupOfGenerator ⟨P, hP⟩).1) Q).toAffine.Point)
    (hG : G.ker = smulSubgroup (N / Q) (subgroupOfGenerator ⟨P, hP⟩).1)
    (hGF : FormulaSeam E (smulSubgroup (N / Q) (subgroupOfGenerator ⟨P, hP⟩).1) ((N / Q) • P) Q G)
    (hPk : addOrderOf (pointMapAlong (ψ : R →+* k) E P) = N)
    [hEk : ((E.map (ψ : R →+* k)).cyclicQuotientCurve (smulSubgroup (N / Q)
      (subgroupOfGenerator ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩).1) Q).IsElliptic]
    (g : (E.map (ψ : R →+* k)).toAffine.Point →+ ((E.map (ψ : R →+* k)).cyclicQuotientCurve
      (smulSubgroup (N / Q) (subgroupOfGenerator ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩).1)
        Q).toAffine.Point)
    (hg : g.ker = smulSubgroup (N / Q)
      (subgroupOfGenerator ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩).1)
    (hgF : FormulaSeam (E.map (ψ : R →+* k)) (smulSubgroup (N / Q)
      (subgroupOfGenerator ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩).1)
      ((N / Q) • pointMapAlong (ψ : R →+* k) E P) Q g) :
    pairClassesMap (ψ : R →+* k) N (Quot.mk _ ⟨_, hE', atkinImage E hq he hQe
        (Nat.mul_div_cancel' hQ.dvd).symm hQ.coprime hNR h2R (subgroupOfGenerator ⟨P, hP⟩) G hG⟩) =
      Quot.mk _ ⟨_, hEk, atkinImage (E.map (ψ : R →+* k)) hq he hQe
        (Nat.mul_div_cancel' hQ.dvd).symm hQ.coprime hNk h2k
        (subgroupOfGenerator ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩) g hg⟩ := by
  rw [pairClassesMap_mk]
  have hC : (subgroupOfGenerator ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩).1 =
      (subgroupOfGenerator ⟨P, hP⟩).1.map (pointMapAlong (ψ : R →+* k) E) :=
    (AddMonoidHom.map_zmultiples _ P).symm
  have hH : smulSubgroup (N / Q) (subgroupOfGenerator
      ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩).1 =
      (smulSubgroup (N / Q) (subgroupOfGenerator ⟨P, hP⟩).1).map
        (pointMapAlong (ψ : R →+* k) E) := by
    rw [hC, smulSubgroup_map]
  have hcurve : (E.cyclicQuotientCurve (smulSubgroup (N / Q) (subgroupOfGenerator ⟨P, hP⟩).1) Q).map
      (ψ : R →+* k) = (E.map (ψ : R →+* k)).cyclicQuotientCurve (smulSubgroup (N / Q)
        (subgroupOfGenerator ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩).1) Q := by
    rw [hH, cyclicQuotientCurve_map]
  apply quot_mk_eq_of_ptRel hcurve
  intro P₁ P₂ hP₁₂
  change P₁ ∈ ((atkinSum Q (subgroupOfGenerator ⟨P, hP⟩).1).map G).map (pointMapAlong _ _) ↔
    P₂ ∈ (atkinSum Q (subgroupOfGenerator ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩).1).map g
  have hS : atkinSum Q (subgroupOfGenerator ⟨pointMapAlong (ψ : R →+* k) E P, hPk⟩).1 =
      (atkinSum Q (subgroupOfGenerator ⟨P, hP⟩).1).map (pointMapAlong (ψ : R →+* k) E) := by
    rw [hC, atkinSum_map_ringEquiv]
  rw [AddSubgroup.map_map, hS]
  refine mem_map_iff_of_ptRel _ _ _ g (fun t _ => ?_) P₁ P₂ hP₁₂
  have hcc : PtRel ((N / Q) • pointMapAlong (ψ : R →+* k) E P)
      (pointMapAlong (ψ : R →+* k) E ((N / Q) • P)) := by
    rw [map_nsmul]; exact ModelGeneric7.PtRel.refl _
  exact formulaSeam_rel (ψ : R →+* k) hGF hgF rfl hcc _ t (ModelGeneric7.PtRel.refl _)

end Transport

section Main

open ZInQ.Manuscript.RC.ModelGeneric7 (exists_comp_inclusion wittLocalAlgebra exists_wittLift
  localIntegers_ringHom_ext Y0LevelPoints_comp Y0LevelPoints_comp_inclusion pointMapAlong_injective)

set_option maxHeartbeats 16000000 in
/-- **The INTERFACE theorem** (statement of `ModelGeneric7.atkinLevel_moduli_special`). -/
theorem atkinLevel_moduli_special_aux {ell N : ℕ} [Fact ell.Prime] [NeZero N]
    (h₅ : 5 ≤ ell) (htame : ¬ ell ∣ N * N.totient) (h₂ : 2 ≤ N)
    {k : Type} [Field k] [DecidableEq k] [IsAlgClosed k] [Algebra (LocalIntegers ell) k]
    [CharP k ell] (hcard : Cardinal.mk k ≤ Cardinal.continuum)
    (hNk : (N : k) ≠ 0) (h2k : (2 : k) ≠ 0)
    {q e Q : ℕ} (hq : q.Prime) (he : 0 < e) (hQe : Q = q ^ e) (hQ : Q ∥ N)
    (x : Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell] k)
    (E : WeierstrassCurve k) [hE : E.IsElliptic] (C : CyclicSubgroups E.toAffine.Point N)
    (hEC : (Quot.mk _ ⟨E, hE, C⟩ : PairClasses k N) = Pinned.Y0LevelPoints h₅ htame h₂ x) :
    ∃ (hE' : (E.cyclicQuotientCurve (ModelGeneric6.smulSubgroup (N / Q) C.1) Q).IsElliptic)
      (ι : (E.cyclicQuotientCurve (ModelGeneric6.smulSubgroup (N / Q) C.1) Q).toAffine.FunctionField
        →ₐ[k] E.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral)
      (g : E.toAffine.Point →+
        (E.cyclicQuotientCurve (ModelGeneric6.smulSubgroup (N / Q) C.1) Q).toAffine.Point)
      (hg : g.ker = ModelGeneric6.smulSubgroup (N / Q) C.1),
      AlgebraicCurve.FiniteAlong k ι ∧ AlgebraicCurve.finrankAlong k ι = Q ∧
        ModelGeneric6.IsSeam ι hι g ∧
        Pinned.Y0LevelPoints h₅ htame h₂ (x.comp (atkinLevelAlg h₅ htame h₂ hQ)) =
          Quot.mk _ ⟨_, hE', ModelGeneric6.atkinImage E hq he hQe (Nat.mul_div_cancel' hQ.dvd).symm
            hQ.coprime hNk h2k C g hg⟩ := by
  obtain _ | _ | n := N
  · omega
  · omega
  have hN0 : n + 2 ≠ 0 := by omega
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  -- (1) a cover point over `k`, its lift to `W(k)`, the valuation subring `A` and `ψ`
  obtain ⟨f, rfl⟩ := exists_comp_inclusion h₅ htame h₂ x
  obtain ⟨F, hF⟩ := exists_wittLift h₅ htame f
  obtain ⟨A, hA, hloc⟩ := exists_dominating ell k
  haveI : IsLocalHom (wittToA A hA) := hloc
  haveI : IsAlgClosed (ResidueField A) :=
    SZRaynaud.Ambient.isAlgClosed_residue_of_valuationSubring A
  classical
  letI iA : Algebra (LocalIntegers ell) A :=
    ((wittToA A hA).comp
      (@algebraMap (LocalIntegers ell) (WittVector ell k) _ _ (wittLocalAlgebra ell k))).toAlgebra
  haveI : CharZero (LiftField ell k) := charZero_liftField ell k
  letI iL : Algebra (LocalIntegers ell) (LiftField ell k) :=
    ((algebraMap ℚ (LiftField ell k)).comp (algebraMap (LocalIntegers ell) ℚ)).toAlgebra
  have hcardL : Cardinal.mk (LiftField ell k) = Cardinal.continuum :=
    mk_liftField ell k (aleph0_le_mk_of_isAlgClosed k) hcard
  let ψ := residueEquiv A hA
  let Fr : UniversalExactOrderAlgebra ell (n + 2) h₅ htame →+* WittVector ell k :=
    @AlgHom.toRingHom _ _ _ _ _ _ _ (wittLocalAlgebra ell k) F
  let FA : UniversalExactOrderAlgebra ell (n + 2) h₅ htame →ₐ[LocalIntegers ell] A :=
    { (wittToA A hA).comp Fr with
      commutes' := fun r => RingHom.congr_fun (localIntegers_ringHom_ext ell
        (((wittToA A hA).comp Fr).comp
          (algebraMap (LocalIntegers ell) (UniversalExactOrderAlgebra ell (n + 2) h₅ htame)))
        (algebraMap (LocalIntegers ell) A)) r }
  let ψAlg : ResidueField A →ₐ[LocalIntegers ell] k :=
    { (ψ : ResidueField A →+* k) with
      commutes' := fun r => RingHom.congr_fun (localIntegers_ringHom_ext ell
        ((ψ : ResidueField A →+* k).comp (algebraMap (LocalIntegers ell) (ResidueField A)))
        (algebraMap (LocalIntegers ell) k)) r }
  have hf : f = ψAlg.comp ((residueAlg A).comp FA) := by
    ext s
    change f s = ψ (residue A (wittToA A hA (F s)))
    exact ((residueEquiv_residue A hA (F s)).trans (hF s)).symm
  -- (2) the cover point over `K'`: a short curve over `A` with a point of order `N`
  obtain ⟨EL, hEL, hELs, xL, yL, hsL, hoL, hFL⟩ :=
    exists_coverPoint h₅ htame ((subtypeAlg A).comp FA)
  have hval : ∀ i, ((FA (coverCoord h₅ htame i) : A) : LiftField ell k) =
      ![EL.a₄, EL.a₆, xL, yL, EL.Δ⁻¹] i := by
    intro i
    rw [← coverPoint_coord h₅ htame EL hsL hoL i, ← hFL]
    rfl
  let WA : WeierstrassCurve A :=
    ⟨0, 0, 0, FA (coverCoord h₅ htame 0), FA (coverCoord h₅ htame 1)⟩
  have hWA : WA.map A.subtype = EL := by
    ext
    · show A.subtype 0 = EL.a₁; rw [map_zero, a₁_of_isShortNF]
    · show A.subtype 0 = EL.a₂; rw [map_zero, a₂_of_isShortNF]
    · show A.subtype 0 = EL.a₃; rw [map_zero, a₃_of_isShortNF]
    · exact hval 0
    · exact hval 1
  subst hWA
  have hΔne : (WA.Δ : LiftField ell k) ≠ 0 := by
    have := hEL.isUnit.ne_zero
    rwa [map_Δ] at this
  have hΔinv : ((WA.Δ : LiftField ell k))⁻¹ ∈ A := by
    have h4 := hval 4
    have h4' : ((FA (coverCoord h₅ htame 4) : A) : LiftField ell k) = (WA.Δ : LiftField ell k)⁻¹ := by
      rw [h4]; change (WA.map A.subtype).Δ⁻¹ = _; rw [map_Δ]; rfl
    rw [← h4']
    exact (FA _).2
  have hΔunit : IsUnit WA.Δ := by
    refine IsUnit.of_mul_eq_one (⟨_, hΔinv⟩ : A) (Subtype.ext ?_)
    change (WA.Δ : LiftField ell k) * (WA.Δ : LiftField ell k)⁻¹ = 1
    exact mul_inv_cancel₀ hΔne
  have hΔ : (WA.map (residue A)).Δ ≠ 0 := by
    rw [map_Δ]; exact (residue_ne_zero_iff_isUnit _).mpr hΔunit
  haveI := isElliptic_map_residue WA hΔ
  let P : (WA.map A.subtype).toAffine.Point := Point.some xL yL hsL
  have hy : haveI := isElliptic_map_subtype WA hΔ
      Pinned.Y0LevelPoints h₅ htame h₂
        ((subtypeAlg A).comp (FA.comp (Pinned.Y0LevelInclusion h₅ htame h₂))) =
        Quot.mk _ ⟨WA.map A.subtype, inferInstance, subgroupOfGenerator ⟨P, hoL⟩⟩ := by
    rw [← AlgHom.comp_assoc, hFL, Y0LevelPoints_comp_inclusion, coverPair_coverPoint]
  -- (3) nonvanishing in the residue field
  have hres : ∀ m : ℕ, (m : k) ≠ 0 → (m : ResidueField A) ≠ 0 := fun m hm h =>
    hm (by rw [← map_natCast (ψ : ResidueField A →+* k), h, map_zero])
  have hN : ((n + 2 : ℕ) : ResidueField A) ≠ 0 := hres _ hNk
  have h2 : (2 : ResidueField A) ≠ 0 := by
    have := hres 2 (by exact_mod_cast h2k); exact_mod_cast this
  have h3k : ((3 : ℕ) : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k ell] at h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have h3 : (3 : ResidueField A) ≠ 0 := by
    have := hres 3 h3k; exact_mod_cast this
  have hchar : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Q → (ℓ : k) ≠ 0 := by
    intro ℓ _ hd h
    apply hNk
    obtain ⟨m, hm⟩ := hd.trans hQ.dvd
    rw [hm, Nat.cast_mul, h, zero_mul]
  -- (4) the base reading over `k`
  have hbase := Y0LevelPoints_residue_of_model h₅ htame A h₂ hN h2 h3
    (FA.comp (Pinned.Y0LevelInclusion h₅ htame h₂)) WA hΔ P hoL hy
  have hPk : addOrderOf (pointMapAlong (ψ : ResidueField A →+* k) _ (reduceHom hΔ P)) = n + 2 :=
    (addOrderOf_injective _ (pointMapAlong_injective _ _) _).trans
      (addOrderOf_reduceHom A hΔ hN P hoL)
  have hcomp : ∀ z : Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell]
      UniversalExactOrderAlgebra ell (n + 2) h₅ htame,
      (ψAlg.comp ((residueAlg A).comp FA)).comp z = ψAlg.comp ((residueAlg A).comp (FA.comp z)) :=
    fun z => by rw [AlgHom.comp_assoc, AlgHom.comp_assoc]
  have hEC' : (Quot.mk _ ⟨E, hE, C⟩ : PairClasses k (n + 2)) =
      Quot.mk _ ⟨(WA.map (residue A)).map (ψ : ResidueField A →+* k), inferInstance,
        subgroupOfGenerator ⟨_, hPk⟩⟩ := by
    rw [hEC, hf, hcomp, Y0LevelPoints_comp h₅ htame h₂ ψAlg, hbase]
    change pairClassesMap (ψ : ResidueField A →+* k) (n + 2) _ = _
    rw [pairClassesMap_mk]
    apply quot_mk_eq_of_ptRel rfl
    intro P₁ P₂ hP₁₂
    rw [hP₁₂.eq]
    change P₂ ∈ (AddSubgroup.zmultiples (reduceHom hΔ P)).map _ ↔ _
    rw [AddMonoidHom.map_zmultiples]
    rfl
  -- (5) the Atkin class on the residue field, at the residue-side R0 seam
  have hor : addOrderOf (reduceHom hΔ P) = n + 2 := addOrderOf_reduceHom' A hΔ hN P hoL
  obtain ⟨hEt, -, -, -, -, G, hG, -, hGF⟩ := exists_formulaSeam (k := ResidueField A) Q hQ0
    (fun ℓ hℓ hd => hres ℓ (hchar ℓ hℓ hd)) (WA.map (residue A))
    (smulSubgroup ((n + 2) / Q) (subgroupOfGenerator ⟨reduceHom hΔ P, hor⟩).1)
    (((n + 2) / Q) • reduceHom hΔ P) (smulSubgroup_zmultiples _ _)
    (addOrderOf_div_nsmul hor hQ.dvd hN0)
  haveI := hEt
  have hres_atkin := Y0LevelPoints_residue_atkin h₅ htame h₂ A hcardL hN h2 h3 hq he hQe hQ
    (FA.comp (Pinned.Y0LevelInclusion h₅ htame h₂)) WA hΔ P hoL hy G hG hGF
  -- (6) the `k`-side R0 seam and the transport along `ψ`
  obtain ⟨hEk, ι₁, hι₁, hfin₁, hrk₁, g₁, hg₁, hs₁, hg₁F⟩ := exists_formulaSeam (k := k) Q hQ0 hchar
    ((WA.map (residue A)).map (ψ : ResidueField A →+* k))
    (smulSubgroup ((n + 2) / Q) (subgroupOfGenerator ⟨_, hPk⟩).1)
    (((n + 2) / Q) • pointMapAlong (ψ : ResidueField A →+* k) _ (reduceHom hΔ P))
    (smulSubgroup_zmultiples _ _) (addOrderOf_div_nsmul hPk hQ.dvd hN0)
  haveI := hEk
  have htrans := pairClassesMap_atkinImage ψ hN h2 hNk h2k hq he hQe hQ (WA.map (residue A))
    (reduceHom hΔ P) hor G hG hGF hPk g₁ hg₁ hg₁F
  have hatk : Pinned.Y0LevelPoints h₅ htame h₂
      (((ψAlg.comp ((residueAlg A).comp FA)).comp (Pinned.Y0LevelInclusion h₅ htame h₂)).comp
        (atkinLevelAlg h₅ htame h₂ hQ)) =
      Quot.mk _ ⟨_, hEk, atkinImage ((WA.map (residue A)).map (ψ : ResidueField A →+* k)) hq he hQe
        (Nat.mul_div_cancel' hQ.dvd).symm hQ.coprime hNk h2k
        (subgroupOfGenerator ⟨_, hPk⟩) g₁ hg₁⟩ := by
    rw [hcomp, AlgHom.comp_assoc, Y0LevelPoints_comp h₅ htame h₂ ψAlg,
      AlgHom.comp_assoc (residueAlg A), hres_atkin]
    exact htrans
  -- (7) the representative change to `(E, C)`
  obtain ⟨hE₂', ι, hι, g, hg, hfin, hrk, hs, hcl⟩ := exists_seam_of_pairClasses_eq h2k hNk hq he
    hQe hQ.dvd hQ.coprime ((WA.map (residue A)).map (ψ : ResidueField A →+* k))
    (subgroupOfGenerator ⟨_, hPk⟩) E C hEC'.symm ι₁ hι₁ g₁ hg₁ hfin₁ hrk₁ hs₁
  refine ⟨hE₂', ι, hι, g, hg, hfin, hrk, hs, ?_⟩
  rw [hf]
  exact hatk.trans hcl.symm

end Main

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.atkinSum_map_ringEquiv
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.pairClassesMap_atkinImage
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.atkinLevel_moduli_special_aux
