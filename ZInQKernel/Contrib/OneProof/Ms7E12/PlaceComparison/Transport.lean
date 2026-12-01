import Mathlib

/-!
# Transport of Galois groups and points along an isomorphism of algebraic closures

Field-theoretic and point-theoretic lemmas, over Mathlib only, behind the comparison data of the
calibration leaf (row 44: `KcEmbeddingComparison`, `KcPlaceComparisonS`).

Setting: a field `Kw` with algebraic closure `Kwb = AlgebraicClosure Kw`, a field extension `L / Qp`,
an intermediate field `F` of `L / Qp`, and a ring isomorphism `ι : Kwb ≃+* L` carrying `Kw` into
`F` (`hF`). Then

* `fixConj`: an automorphism `h` of `L / Qp` fixing `F` pointwise transports to the
  `Kw`-automorphism `ι⁻¹ ∘ h ∘ ι` of `Kwb`; `fixConjHom` is the resulting homomorphism from the
  fixing subgroup of `F` to `Gal(Kwb / Kw)`, and `fixConjHom_surjective` (when `ι` carries `Kw`
  onto `F`) its surjectivity.
* `ptTransport`: for a curve `E / ℚ`, the point map `E(Kwb) → E(L)` along `ι`, read on curves equal
  to the base changes of `E` (`ptTransport_some`, `ptTransport_bijective`).

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E12

open WeierstrassCurve

section Galois

variable {Kw : Type*} [Field Kw] {Qp : Type*} [Field Qp] {L : Type*} [Field L] [Algebra Qp L]
  (F : IntermediateField Qp L) (ι : AlgebraicClosure Kw ≃+* L)
  (hF : ∀ y : Kw, ι (algebraMap Kw (AlgebraicClosure Kw) y) ∈ F)

/-- **The transport `ι⁻¹ ∘ h ∘ ι`** of an automorphism `h` of `L / Qp` fixing `F` pointwise, as a
`Kw`-automorphism of `AlgebraicClosure Kw`. Kind: definition. -/
def fixConj (h : F.fixingSubgroup) : AlgebraicClosure Kw ≃ₐ[Kw] AlgebraicClosure Kw :=
  AlgEquiv.ofRingEquiv (f := ι.trans (((h : L ≃ₐ[Qp] L) : L ≃+* L).trans ι.symm)) fun y => by
    have hy := (IntermediateField.mem_fixingSubgroup_iff F (h : L ≃ₐ[Qp] L)).1 h.2 _ (hF y)
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    rw [hy, RingEquiv.symm_apply_apply]

/-- `ι (fixConj h y) = h (ι y)`. PROVED. -/
theorem ι_fixConj (h : F.fixingSubgroup) (y : AlgebraicClosure Kw) :
    ι (fixConj F ι hF h y) = (h : L ≃ₐ[Qp] L) (ι y) := by
  simp [fixConj]

/-- **The transport homomorphism** from the fixing subgroup of `F` to `Gal(Kwb / Kw)`.
Kind: definition. -/
def fixConjHom : F.fixingSubgroup →* (AlgebraicClosure Kw ≃ₐ[Kw] AlgebraicClosure Kw) where
  toFun := fixConj F ι hF
  map_one' := AlgEquiv.ext fun y => ι.injective (by rw [ι_fixConj]; rfl)
  map_mul' a b := AlgEquiv.ext fun y => ι.injective (by
    rw [AlgEquiv.mul_apply, ι_fixConj, ι_fixConj, ι_fixConj]
    rfl)

/-- `ι (fixConjHom h y) = h (ι y)`. PROVED. -/
theorem ι_fixConjHom (h : F.fixingSubgroup) (y : AlgebraicClosure Kw) :
    ι (fixConjHom F ι hF h y) = (h : L ≃ₐ[Qp] L) (ι y) :=
  ι_fixConj F ι hF h y

/-- **Surjectivity of the transport** when `ι` carries `Kw` onto `F`: for `σ ∈ Gal(Kwb / Kw)`,
`ι ∘ σ ∘ ι⁻¹` is an automorphism of `L / Qp` fixing `F`. PROVED. -/
theorem fixConjHom_surjective
    (hF' : ∀ z ∈ F, ∃ y : Kw, ι (algebraMap Kw (AlgebraicClosure Kw) y) = z) :
    Function.Surjective (fixConjHom F ι hF) := by
  intro σ
  have hfix : ∀ z ∈ F, ι (σ (ι.symm z)) = z := by
    intro z hz
    obtain ⟨y, rfl⟩ := hF' z hz
    rw [RingEquiv.symm_apply_apply, AlgEquiv.commutes]
  let h : L ≃ₐ[Qp] L :=
    AlgEquiv.ofRingEquiv (f := ι.symm.trans ((σ : AlgebraicClosure Kw ≃+* AlgebraicClosure Kw).trans
      ι)) fun c => by
        simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
        exact hfix _ (F.algebraMap_mem c)
  have hh : h ∈ F.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff F h).2 fun z hz => by
    simp only [h, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    exact hfix z hz
  refine ⟨⟨h, hh⟩, AlgEquiv.ext fun y => ι.injective ?_⟩
  rw [ι_fixConjHom]
  simp [h]

/-- **An isomorphism `Kw ≃ F` extends to the algebraic closures**: for `L` algebraically closed and
algebraic over `Qp`, a ring isomorphism `j : Kw ≃+* F` onto an intermediate field `F` of `L / Qp`
extends to a ring isomorphism `AlgebraicClosure Kw ≃+* L`. PROVED (Mathlib's
`IsAlgClosure.equivOfEquiv`). -/
theorem exists_closure_equiv [IsAlgClosed L] [Algebra.IsAlgebraic Qp L] (j : Kw ≃+* F) :
    ∃ ι : AlgebraicClosure Kw ≃+* L,
      ∀ y : Kw, ι (algebraMap Kw (AlgebraicClosure Kw) y) = (j y : L) := by
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.tower_top (K := Qp) F
  have : Module.IsTorsionFree F L := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree Kw (AlgebraicClosure Kw) := DivisionSemiring.to_moduleIsTorsionFree
  have : IsAlgClosure F L := ⟨inferInstance, inferInstance⟩
  exact ⟨IsAlgClosure.equivOfEquiv (AlgebraicClosure Kw) L j,
    fun y => IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure Kw) L j y⟩

/-- The extension of `j` carries `Kw` into `F`. PROVED. -/
theorem closure_equiv_mem (j : Kw ≃+* F) {ι : AlgebraicClosure Kw ≃+* L}
    (hι : ∀ y : Kw, ι (algebraMap Kw (AlgebraicClosure Kw) y) = (j y : L)) (y : Kw) :
    ι (algebraMap Kw (AlgebraicClosure Kw) y) ∈ F := by
  rw [hι]
  exact (j y).2

/-- The extension of `j` carries `Kw` onto `F`. PROVED. -/
theorem closure_equiv_onto (j : Kw ≃+* F) {ι : AlgebraicClosure Kw ≃+* L}
    (hι : ∀ y : Kw, ι (algebraMap Kw (AlgebraicClosure Kw) y) = (j y : L)) :
    ∀ z ∈ F, ∃ y : Kw, ι (algebraMap Kw (AlgebraicClosure Kw) y) = z := by
  intro z hz
  refine ⟨j.symm ⟨z, hz⟩, ?_⟩
  rw [hι, RingEquiv.apply_symm_apply]

end Galois

section Points

/-- Transport of points along an equality of Weierstrass curves. Kind: definition. -/
def ptCast {A : Type*} [Field A] [DecidableEq A] {C C' : WeierstrassCurve A} (h : C = C') :
    C.toAffine.Point ≃+ C'.toAffine.Point :=
  AddEquiv.cast (M := fun D : WeierstrassCurve A => D.toAffine.Point) h

/-- Transport along an equality of curves keeps the coordinates. PROVED. -/
theorem ptCast_some {A : Type*} [Field A] [DecidableEq A] {C C' : WeierstrassCurve A} (h : C = C') {x y : A}
    (hxy : C.toAffine.Nonsingular x y) :
    ptCast h (.some x y hxy) = .some x y (h ▸ hxy) := by
  subst h
  rfl

/-- Two affine points with equal coordinates are equal. PROVED. -/
theorem some_eq_some' {A : Type*} [Field A] {C : WeierstrassCurve A} {x y x' y' : A}
    (hx : x = x') (hy : y = y') (h : C.toAffine.Nonsingular x y)
    (h' : C.toAffine.Nonsingular x' y') : (.some x y h : C.toAffine.Point) = .some x' y' h' := by
  subst hx hy
  rfl

/-- Base changes of a curve over `ℚ` along any two ring homomorphisms out of `ℚ` agree. PROVED. -/
theorem map_rat_eq {A : Type*} [CommRing A] (E : WeierstrassCurve ℚ) (f g : ℚ →+* A) :
    E.map f = E.map g := by
  rw [RingHom.ext_rat f g]

variable {M : Type*} [Field M] [CharZero M] [DecidableEq M] {L : Type*} [Field L] [CharZero L]
  [DecidableEq L] (ι : M ≃+* L)
  (E : WeierstrassCurve ℚ)

/-- **The point map `E(M) → E(L)` along a ring isomorphism `ι`**, read on curves `C = E_M` and
`D = E_L`. Kind: definition. -/
def ptTransport {C : WeierstrassCurve M} (hC : C = E.baseChange M) {D : WeierstrassCurve L}
    (hD : E.baseChange L = D) : C.toAffine.Point →+ D.toAffine.Point :=
  (ptCast hD).toAddMonoidHom.comp
    ((Affine.Point.map (W' := E) (ι : M →+* L).toRatAlgHom).comp (ptCast hC).toAddMonoidHom)

omit [DecidableEq M] [DecidableEq L] in
/-- The coordinates of a point transported by `ι` satisfy the equation of `D`. PROVED. -/
theorem ptTransport_nonsingular {C : WeierstrassCurve M} (hC : C = E.baseChange M)
    {D : WeierstrassCurve L} (hD : E.baseChange L = D) {x y : M}
    (hxy : C.toAffine.Nonsingular x y) : D.toAffine.Nonsingular (ι x) (ι y) := by
  subst hC hD
  exact (Affine.baseChange_nonsingular (W := E) (f := (ι : M →+* L).toRatAlgHom) ι.injective
    x y).mpr hxy

/-- `ptTransport` on coordinates. PROVED. -/
theorem ptTransport_some {C : WeierstrassCurve M} (hC : C = E.baseChange M)
    {D : WeierstrassCurve L} (hD : E.baseChange L = D) {x y : M}
    (hxy : C.toAffine.Nonsingular x y) :
    ptTransport ι E hC hD (.some x y hxy) =
      .some (ι x) (ι y) (ptTransport_nonsingular ι E hC hD hxy) := by
  subst hC hD
  simp only [ptTransport, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [ptCast_some, Affine.Point.map_some, ptCast_some]
  rfl

/-- `ptTransport` maps zero to zero (stated on the zero point). PROVED. -/
theorem ptTransport_zero {C : WeierstrassCurve M} (hC : C = E.baseChange M)
    {D : WeierstrassCurve L} (hD : E.baseChange L = D) :
    ptTransport ι E hC hD .zero = .zero :=
  map_zero (ptTransport ι E hC hD)

/-- **`ptTransport` is bijective.** PROVED. -/
theorem ptTransport_bijective {C : WeierstrassCurve M} (hC : C = E.baseChange M)
    {D : WeierstrassCurve L} (hD : E.baseChange L = D) :
    Function.Bijective (ptTransport ι E hC hD) := by
  subst hC hD
  constructor
  · intro P Q hPQ
    simp only [ptTransport, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      EmbeddingLike.apply_eq_iff_eq] at hPQ
    exact Affine.Point.map_injective _ hPQ
  · intro R
    refine ⟨Affine.Point.map (W' := E) (ι.symm : L →+* M).toRatAlgHom R, ?_⟩
    simp only [ptTransport, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    have e : ((ι : M →+* L).toRatAlgHom).comp ((ι.symm : L →+* M).toRatAlgHom) =
        AlgHom.id ℚ L := AlgHom.ext fun z => by
      simp only [AlgHom.comp_apply, RingHom.toRatAlgHom_apply, AlgHom.id_apply]
      exact ι.apply_symm_apply z
    change Affine.Point.map _ (Affine.Point.map _ R) = R
    rw [Affine.Point.map_map, e]
    rcases R with _ | ⟨x, y, h⟩ <;> rfl

end Points

end ZInQ.Contrib.OneProof.Ms7E12
