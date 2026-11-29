import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.Interface
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.FormulaTransport
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric6.SeamLift
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.P2M.Sol.S_WeierstrassCurve_cyclicQuotientJ_variableChange_eq

/-! **The representative change over any algebraically closed field** (rc-model-generic8,
item 2 (e2)).

* `vcInvHom_eq_symm`: the vendored `vcInvHom C W` is pointwise the inverse of TauCeti's
  `Point.addEquivVariableChange W C` (the forward maps agree by `cases P <;> rfl`; the inverse
  statement follows from the vendored `vcFun_vcInvHom`).
* `cyclicQuotientCurve_smul`: `(C • W).cyclicQuotientCurve (H.map e⁻¹) N =
  C • W.cyclicQuotientCurve H N` (`e = Point.addEquivVariableChange W C`), when `2 ∣ N` forces
  `(2 : k) ≠ 0`. This re-derives the `hc` step of the vendored `cyclicQuotientJ_vc` from the public
  `iterate_cqjStep_vcState` (no copy).
* `isSeam_changePoints'`, `isSeam_changePoints_symm'`: characteristic-free variants (with
  `ModelGeneric6.IsSeam` and `finrankAlong = 1`) of `ModelGeneric6.isSeam_changePoints` and
  `ModelGeneric6.isSeam_changePoints_symm` (`RC/ModelGeneric6/SeamLift.lean:50, :76`), whose
  `[CharZero k]` is only a section variable. The proofs are those of the originals, from
  `restrictAlong_vcFunHom` (any characteristic).
* `exists_seam_of_pairClasses_eq` (the representative change): if two pairs `(E₁, C₁)` and
  `(E₂, C₂)` have the same class, a separable seam `g₁` of degree `Q` from `E₁` to its Vélu
  composite with kernel `C₁_Q` gives one, `g₂`, from `E₂` to its Vélu composite with kernel `C₂_Q`
  and the same Atkin–Lehner class. `g₂ = χ' ∘ g₁ ∘ χ⁻¹` with `χ`, `χ'` the `changePoints` maps of
  the variable change of `pairClasses_eq_iff` and of its `cyclicQuotientCurve_smul` image.

Provenance: on the spot (c). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.ModelLevels
open P2MW.S_WeierstrassCurve_cyclicQuotientJ_variableChange_eq.P2MKcCQJvc

section VC

variable {L : Type*} [Field L] [DecidableEq L]

/-- The vendored `vcInvHom` is the inverse of TauCeti's variable-change point equivalence. -/
theorem vcInvHom_eq_symm (C : VariableChange L) (W : WeierstrassCurve L) (P : W.toAffine.Point) :
    vcInvHom C W P = (Point.addEquivVariableChange W C).symm P := by
  apply (Point.addEquivVariableChange W C).injective
  rw [AddEquiv.apply_symm_apply]
  have he : ∀ R : (C • W).toAffine.Point,
      Point.vcFun C W R = Point.addEquivVariableChange W C R := by
    intro R
    cases R <;> rfl
  rw [← he, vcFun_vcInvHom]

/-- Membership in the image of a subgroup under an additive equivalence. -/
theorem mem_mapAddSubgroup {A B : Type*} [AddGroup A] [AddGroup B] (χ : A ≃+ B)
    (H : AddSubgroup A) (y : B) : y ∈ χ.mapAddSubgroup H ↔ χ.symm y ∈ H :=
  AddSubgroup.mem_map_equiv

theorem map_vcInvHom (C : VariableChange L) (W : WeierstrassCurve L)
    (H : AddSubgroup W.toAffine.Point) :
    H.map (vcInvHom C W) = (Point.addEquivVariableChange W C).symm.mapAddSubgroup H := by
  ext P
  rw [mem_mapAddSubgroup, AddEquiv.symm_symm, AddSubgroup.mem_map]
  constructor
  · rintro ⟨R, hR, rfl⟩
    rw [vcInvHom_eq_symm, AddEquiv.apply_symm_apply]
    exact hR
  · intro hP
    refine ⟨_, hP, ?_⟩
    rw [vcInvHom_eq_symm, AddEquiv.symm_apply_apply]

/-- **The vendored Vélu composite commutes with variable changes** (the `hc` step of the vendored
`cyclicQuotientJ_vc`, re-derived from the public `iterate_cqjStep_vcState`). -/
theorem cyclicQuotientCurve_smul (C : VariableChange L) (W : WeierstrassCurve L)
    (H : AddSubgroup W.toAffine.Point) (N : ℕ) (hN2 : 2 ∣ N → (2 : L) ≠ 0) :
    (C • W).cyclicQuotientCurve ((Point.addEquivVariableChange W C).symm.mapAddSubgroup H) N =
      C • W.cyclicQuotientCurve H N := by
  rw [← map_vcInvHom]
  have h := iterate_cqjStep_vcState C hN2 N.primeFactorsList.length ⟨⟨W, H⟩, N⟩ dvd_rfl
  rw [cyclicQuotientCurve_def, cyclicQuotientCurve_def, cqjIterate_def, cqjIterate_def]
  exact congrArg (fun s : CQJState L => s.1.1) h

end VC

section Seams

variable {k : Type} [Field k] [DecidableEq k] [IsAlgClosed k]

open ModelGeneric6 (IsSeam gate gate_isCentred vcFunHom vcFunHomInv vcFunHom_isIntegral
  vcFunHomInv_isIntegral vcFunHom_finiteAlong vcFunHomInv_comp vcFunHom_comp_inv vcPlaceEquiv
  restrictAlong_vcFunHom)

/-- A surjective map of function fields has degree one. -/
theorem finrankAlong_eq_one_of_surjective {F F' : Type*} [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (φ : F →ₐ[k] F') (hφ : Function.Surjective φ) : finrankAlong k φ = 1 := by
  letI := algebraAlong φ
  change Module.finrank F F' = 1
  have e : F ≃ₗ[F] F' := LinearEquiv.ofBijective (Algebra.linearMap F F')
    ⟨(algebraMap F F').injective, fun z => hφ z⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- **Characteristic-free variant of `ModelGeneric6.isSeam_changePoints`**
(`RC/ModelGeneric6/SeamLift.lean:50`): `changePoints` of a variable change is a seam of degree
one, over every algebraically closed field. -/
theorem isSeam_changePoints' (E W : WeierstrassCurve k) [E.IsElliptic] [W.IsElliptic]
    (v : VariableChange k) (h : v • E = W) :
    ∃ (ι : W.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral), FiniteAlong k ι ∧ finrankAlong k ι = 1 ∧
        IsSeam ι hι (changePoints E W v h).toAddMonoidHom := by
  subst h
  have hsurj : Function.Surjective (vcFunHomInv E v) := fun z =>
    ⟨vcFunHom E v z, AlgHom.congr_fun (vcFunHomInv_comp E v) z⟩
  -- Adapted from ZInQKernel/Contrib/OneProof/RC/ModelGeneric6/SeamLift.lean:55-72, base SHA
  -- c39148f77947715a666ddbc5547b05d9d2c03c38 (CharZero dropped; finrankAlong = 1 added).
  refine ⟨vcFunHomInv E v, vcFunHomInv_isIntegral E v, ?_,
    finrankAlong_eq_one_of_surjective _ hsurj, fun P => ?_⟩
  · change RingHom.Finite (vcFunHomInv E v).toRingHom
    exact RingHom.Finite.of_surjective _ hsurj
  · letI := gate E
    haveI := gate_isCentred E
    letI := gate (v • E)
    haveI := gate_isCentred (v • E)
    have h1 := restrictAlong_vcFunHom E v ((Point.addEquivVariableChange E v).symm P)
    rw [AddEquiv.apply_symm_apply] at h1
    change (vcPlaceEquiv E v) (placeOfPoint _) = _ at h1
    have h2 := congrArg (vcPlaceEquiv E v).symm h1
    rw [Equiv.symm_apply_apply] at h2
    change Place.restrictAlong _ (vcFunHomInv_isIntegral E v) (placeOfPoint P) =
      placeOfPoint ((Point.addEquivVariableChange E v).symm P)
    exact h2.symm
  -- End of the adapted block.

/-- **Characteristic-free variant of `ModelGeneric6.isSeam_changePoints_symm`**
(`RC/ModelGeneric6/SeamLift.lean:76`): the inverse of `changePoints` is a seam of degree one, over
every algebraically closed field. -/
theorem isSeam_changePoints_symm' (E W : WeierstrassCurve k) [E.IsElliptic] [W.IsElliptic]
    (v : VariableChange k) (h : v • E = W) :
    ∃ (ι : E.toAffine.FunctionField →ₐ[k] W.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral), FiniteAlong k ι ∧ finrankAlong k ι = 1 ∧
        IsSeam ι hι (changePoints E W v h).symm.toAddMonoidHom := by
  subst h
  have hsurj : Function.Surjective (vcFunHom E v) := fun z =>
    ⟨vcFunHomInv E v z, AlgHom.congr_fun (vcFunHom_comp_inv E v) z⟩
  -- Adapted from ZInQKernel/Contrib/OneProof/RC/ModelGeneric6/SeamLift.lean:81-87, base SHA
  -- c39148f77947715a666ddbc5547b05d9d2c03c38 (CharZero dropped; finrankAlong = 1 added).
  refine ⟨vcFunHom E v, vcFunHom_isIntegral E v, vcFunHom_finiteAlong E v,
    finrankAlong_eq_one_of_surjective _ hsurj, fun P => ?_⟩
  letI := gate E
  haveI := gate_isCentred E
  letI := gate (v • E)
  haveI := gate_isCentred (v • E)
  exact restrictAlong_vcFunHom E v P
  -- End of the adapted block.

/-- The original `ModelGeneric6.isSeam_changePoints`, recovered from the variant in
characteristic 0 (`isSeam_iff_modelGeneric4` is `Iff.rfl`). -/
theorem isSeam_changePoints_of_variant [CharZero k] (E W : WeierstrassCurve k) [E.IsElliptic]
    [W.IsElliptic] (v : VariableChange k) (h : v • E = W) :
    ∃ (ι : W.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral), FiniteAlong k ι ∧
        ModelGeneric4.IsSeam ι hι (changePoints E W v h).toAddMonoidHom := by
  obtain ⟨ι, hι, hf, -, hs⟩ := isSeam_changePoints' E W v h
  exact ⟨ι, hι, hf, hs⟩

/-- The original `ModelGeneric6.isSeam_changePoints_symm`, recovered from the variant in
characteristic 0. -/
theorem isSeam_changePoints_symm_of_variant [CharZero k] (E W : WeierstrassCurve k)
    [E.IsElliptic] [W.IsElliptic] (v : VariableChange k) (h : v • E = W) :
    ∃ (ι : E.toAffine.FunctionField →ₐ[k] W.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral), FiniteAlong k ι ∧
        ModelGeneric4.IsSeam ι hι (changePoints E W v h).symm.toAddMonoidHom := by
  obtain ⟨ι, hι, hf, -, hs⟩ := isSeam_changePoints_symm' E W v h
  exact ⟨ι, hι, hf, hs⟩

/-- Finiteness along a composite. -/
theorem finiteAlong_comp {F F' F'' : Type*} [Field F] [Field F'] [Field F'']
    [Algebra k F] [Algebra k F'] [Algebra k F''] (φ : F →ₐ[k] F') (ψ : F' →ₐ[k] F'')
    (hφ : FiniteAlong k φ) (hψ : FiniteAlong k ψ) : FiniteAlong k (ψ.comp φ) := by
  have h1 : RingHom.Finite φ.toRingHom := hφ
  have h2 : RingHom.Finite ψ.toRingHom := hψ
  exact RingHom.Finite.comp (g := ψ.toRingHom) h2 h1

end Seams

section Rep

variable {k : Type} [Field k] [DecidableEq k] [IsAlgClosed k]

open ModelGeneric6 (IsSeam isSeam_comp finrankAlong_comp' smulSubgroup atkinSum atkinImage
  mem_torsionBy_iff)

/-- The torsion subgroup is carried onto the torsion subgroup by an isomorphism. -/
theorem mapAddSubgroup_torsionBy {A B : Type*} [AddCommGroup A] [AddCommGroup B] (χ : A ≃+ B)
    (Q : ℕ) : χ.mapAddSubgroup (Submodule.torsionBy ℤ A (Q : ℤ)).toAddSubgroup =
      (Submodule.torsionBy ℤ B (Q : ℤ)).toAddSubgroup := by
  ext y
  rw [mem_mapAddSubgroup, mem_torsionBy_iff, mem_torsionBy_iff]
  constructor
  · intro h
    have := congrArg χ h
    rwa [map_nsmul, χ.apply_symm_apply, map_zero] at this
  · intro h
    rw [← map_nsmul, h, map_zero]

theorem mapAddSubgroup_atkinSum {A B : Type*} [AddCommGroup A] [AddCommGroup B] (χ : A ≃+ B)
    (Q : ℕ) (C : AddSubgroup A) :
    χ.mapAddSubgroup (atkinSum Q C) = atkinSum Q (χ.mapAddSubgroup C) := by
  rw [atkinSum, atkinSum, ← mapAddSubgroup_torsionBy χ Q]
  exact AddSubgroup.map_sup _ _ _

theorem mapAddSubgroup_smulSubgroup {A B : Type*} [AddCommGroup A] [AddCommGroup B] (χ : A ≃+ B)
    (m : ℕ) (C : AddSubgroup A) :
    χ.mapAddSubgroup (smulSubgroup m C) = smulSubgroup m (χ.mapAddSubgroup C) :=
  (ModelGeneric7.smulSubgroup_map χ.toAddMonoidHom m C).symm

/-- The conjugate `χ' ∘ g ∘ χ⁻¹` of a seam by degree-one seams is a seam of the same degree. -/
theorem seam_conj {E₁ E₂ V₁ V₂ : WeierstrassCurve k} [E₁.IsElliptic] [E₂.IsElliptic]
    [V₁.IsElliptic] [V₂.IsElliptic] (χ : E₁.toAffine.Point ≃+ E₂.toAffine.Point)
    (χ' : V₁.toAffine.Point ≃+ V₂.toAffine.Point)
    (hχ : ∃ (ι : E₁.toAffine.FunctionField →ₐ[k] E₂.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral), FiniteAlong k ι ∧ finrankAlong k ι = 1 ∧
        IsSeam ι hι χ.symm.toAddMonoidHom)
    (hχ' : ∃ (ι : V₂.toAffine.FunctionField →ₐ[k] V₁.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral), FiniteAlong k ι ∧ finrankAlong k ι = 1 ∧
        IsSeam ι hι χ'.toAddMonoidHom)
    (ι₁ : V₁.toAffine.FunctionField →ₐ[k] E₁.toAffine.FunctionField)
    (hι₁ : ι₁.toRingHom.IsIntegral) (g₁ : E₁.toAffine.Point →+ V₁.toAffine.Point) (Q : ℕ)
    (hfin₁ : FiniteAlong k ι₁) (hrk₁ : finrankAlong k ι₁ = Q) (hs₁ : IsSeam ι₁ hι₁ g₁) :
    ∃ (ι : V₂.toAffine.FunctionField →ₐ[k] E₂.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral), FiniteAlong k ι ∧ finrankAlong k ι = Q ∧
        IsSeam ι hι (χ'.toAddMonoidHom.comp (g₁.comp χ.symm.toAddMonoidHom)) := by
  obtain ⟨ιa, hιa, hfa, hra, hsa⟩ := hχ
  obtain ⟨ιb, hιb, hfb, hrb, hsb⟩ := hχ'
  have hι1 : (ιa.comp ι₁).toRingHom.IsIntegral :=
    RingHom.IsIntegral.trans (f := ι₁.toRingHom) (g := ιa.toRingHom) hι₁ hιa
  have hι2 : ((ιa.comp ι₁).comp ιb).toRingHom.IsIntegral :=
    RingHom.IsIntegral.trans (f := ιb.toRingHom) (g := (ιa.comp ι₁).toRingHom) hιb hι1
  have hs1 : IsSeam (ιa.comp ι₁) hι1 (g₁.comp χ.symm.toAddMonoidHom) :=
    isSeam_comp ιa hιa χ.symm.toAddMonoidHom ι₁ hι₁ g₁ hsa hs₁ hι1
  refine ⟨(ιa.comp ι₁).comp ιb, hι2, ?_, ?_,
    isSeam_comp (ιa.comp ι₁) hι1 _ ιb hιb χ'.toAddMonoidHom hs1 hsb hι2⟩
  · exact finiteAlong_comp ιb (ιa.comp ι₁) hfb (finiteAlong_comp ι₁ ιa hfin₁ hfa)
  · rw [finrankAlong_comp', finrankAlong_comp', hra, hrb, hrk₁]; ring

/-- Kernel of a conjugate. -/
theorem ker_conj {A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁]
    [AddCommGroup B₂] (χ : A₁ ≃+ A₂) (χ' : B₁ ≃+ B₂) (g₁ : A₁ →+ B₁) :
    (χ'.toAddMonoidHom.comp (g₁.comp χ.symm.toAddMonoidHom)).ker = χ.mapAddSubgroup g₁.ker := by
  ext P
  rw [mem_mapAddSubgroup, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  constructor
  · intro h
    simpa using congrArg χ'.symm h
  · intro h
    rw [h, map_zero]

/-- Image under a conjugate. -/
theorem map_conj {A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁]
    [AddCommGroup B₂] (χ : A₁ ≃+ A₂) (χ' : B₁ ≃+ B₂) (g₁ : A₁ →+ B₁) (S : AddSubgroup A₁) :
    (χ.mapAddSubgroup S).map (χ'.toAddMonoidHom.comp (g₁.comp χ.symm.toAddMonoidHom)) =
      χ'.mapAddSubgroup (S.map g₁) := by
  ext P
  rw [mem_mapAddSubgroup, AddSubgroup.mem_map, AddSubgroup.mem_map]
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    mem_mapAddSubgroup]
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨χ.symm R, hR, by rw [χ'.symm_apply_apply]⟩
  · rintro ⟨R, hR, hRP⟩
    refine ⟨χ R, by rwa [χ.symm_apply_apply], ?_⟩
    rw [χ.symm_apply_apply, hRP, χ'.apply_symm_apply]

/-- The representative change at `E₂ = v • E₁` and `C₂ = χ(C₁)`. -/
theorem exists_seam_variableChange {N : ℕ} [NeZero N] (h2k : (2 : k) ≠ 0)
    (hNk : (N : k) ≠ 0) {q e Q : ℕ} (hq : q.Prime) (he : 0 < e) (hQe : Q = q ^ e) (hQ : Q ∣ N)
    (hcop : Q.Coprime (N / Q))
    (E₁ : WeierstrassCurve k) [hE₁ : E₁.IsElliptic] (C₁ : CyclicSubgroups E₁.toAffine.Point N)
    (v : VariableChange k) (C₂ : CyclicSubgroups (v • E₁).toAffine.Point N)
    (hC : (changePoints E₁ (v • E₁) v rfl).mapAddSubgroup C₁.1 = C₂.1)
    [hE₁' : (E₁.cyclicQuotientCurve (smulSubgroup (N / Q) C₁.1) Q).IsElliptic]
    (ι₁ : (E₁.cyclicQuotientCurve (smulSubgroup (N / Q) C₁.1) Q).toAffine.FunctionField
        →ₐ[k] E₁.toAffine.FunctionField)
    (hι₁ : ι₁.toRingHom.IsIntegral)
    (g₁ : E₁.toAffine.Point →+
        (E₁.cyclicQuotientCurve (smulSubgroup (N / Q) C₁.1) Q).toAffine.Point)
    (hg₁ : g₁.ker = smulSubgroup (N / Q) C₁.1)
    (hfin₁ : FiniteAlong k ι₁) (hrk₁ : finrankAlong k ι₁ = Q) (hs₁ : IsSeam ι₁ hι₁ g₁) :
    ∃ (hE₂' : ((v • E₁).cyclicQuotientCurve (smulSubgroup (N / Q) C₂.1) Q).IsElliptic)
      (ι : ((v • E₁).cyclicQuotientCurve (smulSubgroup (N / Q) C₂.1) Q).toAffine.FunctionField
        →ₐ[k] (v • E₁).toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral)
      (g : (v • E₁).toAffine.Point →+
        ((v • E₁).cyclicQuotientCurve (smulSubgroup (N / Q) C₂.1) Q).toAffine.Point)
      (hg : g.ker = smulSubgroup (N / Q) C₂.1),
      FiniteAlong k ι ∧ finrankAlong k ι = Q ∧ IsSeam ι hι g ∧
        ∃ hV : v • E₁.cyclicQuotientCurve (smulSubgroup (N / Q) C₁.1) Q =
            (v • E₁).cyclicQuotientCurve (smulSubgroup (N / Q) C₂.1) Q,
          (changePoints _ _ v hV).mapAddSubgroup ((atkinSum Q C₁.1).map g₁) =
            (atkinSum Q C₂.1).map g := by
  have hχ : changePoints E₁ (v • E₁) v rfl = (Point.addEquivVariableChange E₁ v).symm := by
    ext P; rfl
  have hcurve : (v • E₁).cyclicQuotientCurve (smulSubgroup (N / Q) C₂.1) Q =
      v • E₁.cyclicQuotientCurve (smulSubgroup (N / Q) C₁.1) Q := by
    rw [← hC, ← mapAddSubgroup_smulSubgroup, hχ]
    exact cyclicQuotientCurve_smul v E₁ _ Q fun _ => h2k
  haveI hE₂' : ((v • E₁).cyclicQuotientCurve (smulSubgroup (N / Q) C₂.1) Q).IsElliptic := by
    rw [hcurve]; infer_instance
  let χ := changePoints E₁ (v • E₁) v rfl
  let χ' := changePoints _ _ v hcurve.symm
  obtain ⟨ι, hι, hf, hr, hs⟩ := seam_conj χ χ' (isSeam_changePoints_symm' E₁ (v • E₁) v rfl)
    (isSeam_changePoints' _ _ v hcurve.symm) ι₁ hι₁ g₁ Q hfin₁ hrk₁ hs₁
  have hker : (χ'.toAddMonoidHom.comp (g₁.comp χ.symm.toAddMonoidHom)).ker =
      smulSubgroup (N / Q) C₂.1 := by
    rw [ker_conj, hg₁, mapAddSubgroup_smulSubgroup, hC]
  refine ⟨hE₂', ι, hι, _, hker, hf, hr, hs, hcurve.symm, ?_⟩
  rw [← map_conj χ χ', mapAddSubgroup_atkinSum, hC]

/-- **The representative change** (item 2 (e2)). Let `(E₁, C₁)` and `(E₂, C₂)` have the same
class. Every separable seam `g₁` of degree `Q` from `E₁` to its Vélu composite at `C₁_Q` with
kernel `C₁_Q` gives a separable seam `g₂` of degree `Q` from `E₂` to its Vélu composite at `C₂_Q`
with kernel `C₂_Q`, with the same Atkin–Lehner class. -/
theorem exists_seam_of_pairClasses_eq {N : ℕ} [NeZero N] (h2k : (2 : k) ≠ 0)
    (hNk : (N : k) ≠ 0) {q e Q : ℕ} (hq : q.Prime) (he : 0 < e) (hQe : Q = q ^ e) (hQ : Q ∣ N)
    (hcop : Q.Coprime (N / Q))
    (E₁ : WeierstrassCurve k) [hE₁ : E₁.IsElliptic] (C₁ : CyclicSubgroups E₁.toAffine.Point N)
    (E₂ : WeierstrassCurve k) [hE₂ : E₂.IsElliptic] (C₂ : CyclicSubgroups E₂.toAffine.Point N)
    (hcl : (Quot.mk _ ⟨E₁, hE₁, C₁⟩ : PairClasses k N) = Quot.mk _ ⟨E₂, hE₂, C₂⟩)
    [hE₁' : (E₁.cyclicQuotientCurve (smulSubgroup (N / Q) C₁.1) Q).IsElliptic]
    (ι₁ : (E₁.cyclicQuotientCurve (smulSubgroup (N / Q) C₁.1) Q).toAffine.FunctionField
        →ₐ[k] E₁.toAffine.FunctionField)
    (hι₁ : ι₁.toRingHom.IsIntegral)
    (g₁ : E₁.toAffine.Point →+
        (E₁.cyclicQuotientCurve (smulSubgroup (N / Q) C₁.1) Q).toAffine.Point)
    (hg₁ : g₁.ker = smulSubgroup (N / Q) C₁.1)
    (hfin₁ : FiniteAlong k ι₁) (hrk₁ : finrankAlong k ι₁ = Q) (hs₁ : IsSeam ι₁ hι₁ g₁) :
    ∃ (hE₂' : (E₂.cyclicQuotientCurve (smulSubgroup (N / Q) C₂.1) Q).IsElliptic)
      (ι : (E₂.cyclicQuotientCurve (smulSubgroup (N / Q) C₂.1) Q).toAffine.FunctionField
        →ₐ[k] E₂.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral)
      (g : E₂.toAffine.Point →+
        (E₂.cyclicQuotientCurve (smulSubgroup (N / Q) C₂.1) Q).toAffine.Point)
      (hg : g.ker = smulSubgroup (N / Q) C₂.1),
      FiniteAlong k ι ∧ finrankAlong k ι = Q ∧ IsSeam ι hι g ∧
        (Quot.mk _ ⟨_, hE₂', atkinImage E₂ hq he hQe (Nat.mul_div_cancel' hQ).symm hcop hNk h2k
            C₂ g hg⟩ : PairClasses k N) =
          Quot.mk _ ⟨_, hE₁', atkinImage E₁ hq he hQe (Nat.mul_div_cancel' hQ).symm hcop hNk h2k
            C₁ g₁ hg₁⟩ := by
  obtain ⟨v, hv, hC⟩ := (pairClasses_eq_iff _ _).mp hcl
  change v • E₁ = E₂ at hv
  subst hv
  obtain ⟨hE₂', ι, hι, g, hg, hf, hr, hs, hV, himg⟩ :=
    exists_seam_variableChange h2k hNk hq he hQe hQ hcop E₁ C₁ v C₂ hC ι₁ hι₁ g₁ hg₁ hfin₁ hrk₁ hs₁
  refine ⟨hE₂', ι, hι, g, hg, hf, hr, hs, ?_⟩
  symm
  exact (pairClasses_eq_iff _ _).mpr ⟨v, hV, himg⟩

end Rep

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.vcInvHom_eq_symm
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.cyclicQuotientCurve_smul
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.isSeam_changePoints'
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.isSeam_changePoints_symm'
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.isSeam_changePoints_of_variant
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.isSeam_changePoints_symm_of_variant
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.exists_seam_of_pairClasses_eq
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mem_mapAddSubgroup
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.map_vcInvHom
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.finrankAlong_eq_one_of_surjective
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.finiteAlong_comp
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mapAddSubgroup_torsionBy
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mapAddSubgroup_atkinSum
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mapAddSubgroup_smulSubgroup
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.seam_conj
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.ker_conj
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.map_conj
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.exists_seam_variableChange
