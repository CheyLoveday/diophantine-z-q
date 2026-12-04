import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalComparison

/-!
# The local point map at a finite place, for a general curve `E/ℚ`

The curve-specific part of `CentralBridge/LocalComparison.lean` (G-C's Kummer producer
chain): `coord_ext`, `castW`, `castE` and the point map `psiPt : E(K̄_w) → E(ℚ_[p]ˢ)`
with its injectivity, surjectivity and equivariance, with `Ecurve ℓ` replaced by an arbitrary
`E : WeierstrassCurve ℚ` (namespace `…CentralBridge.Gen`); statements and proofs verbatim up to
that substitution.
-/
noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC53Assist.QuadraticDescent ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef

namespace ZInQ.Manuscript.RC53Assist.CentralBridge.Gen

open ZInQ.Manuscript.RC53Assist.CentralBridge (Kw localIso localIso_smul decompGlocEquiv map_rat_eq
  cast_point_some)

attribute [local instance] factPrime

/-- Two additive maps of point groups into `E(ℚ_[p]ˢ)` agree if they act on coordinates through
functions that agree. -/
theorem coord_ext {E : WeierstrassCurve ℚ} {p : Nat.Primes} {R : Type*} [Field R] [DecidableEq R]
    {C : WeierstrassCurve R}
    {F G : C.toAffine.Point →+ (E.baseChange ℚ_[p]).PointCoeff}
    {φ ψ : R → SeparableClosure ℚ_[p]}
    (hF : ∀ x y (h : C.toAffine.Nonsingular x y), ∃ h',
      F (.some x y h) = (E.baseChange ℚ_[p]).pointCoeffEquiv (.some (φ x) (φ y) h'))
    (hG : ∀ x y (h : C.toAffine.Nonsingular x y), ∃ h',
      G (.some x y h) = (E.baseChange ℚ_[p]).pointCoeffEquiv (.some (ψ x) (ψ y) h'))
    (hφψ : ∀ x, φ x = ψ x) (P : C.toAffine.Point) : F P = G P := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero]
  · obtain ⟨h1, e1⟩ := hF x y h
    obtain ⟨h2, e2⟩ := hG x y h
    rw [e1, e2]
    exact congrArg _ (some_eq_some (hφψ x) (hφψ y) h1 h2)


section Points

open scoped Classical

variable (k : ℤ) (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)) (E : WeierstrassCurve ℚ)

/-- Points of `W_w` over `K̄_w` are points of `E` over `K̄_w`. -/
def castW : PtAlg (Kw k p τ) ((E.baseChange (QuadraticField k)).baseChange (Kw k p τ)) ≃+
    (E.baseChange (AlgebraicClosure (Kw k p τ))).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve (AlgebraicClosure (Kw k p τ)) => V.toAffine.Point)
    (map_rat_eq E (((algebraMap (Kw k p τ) (AlgebraicClosure (Kw k p τ))).comp
      (algebraMap (QuadraticField k) (Kw k p τ))).comp (algebraMap ℚ (QuadraticField k))) _)

/-- Points of `E` over `ℚ_[p]ˢ` are points of the base change of `E` to `ℚ_[p]`. -/
def castE : (E.baseChange (SeparableClosure ℚ_[p])).toAffine.Point ≃+
    ((E.baseChange ℚ_[p]).baseChange (SeparableClosure ℚ_[p])).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure ℚ_[p]) => V.toAffine.Point)
    (map_rat_eq E _ ((algebraMap ℚ_[p] (SeparableClosure ℚ_[p])).comp
      (algebraMap ℚ ℚ_[p])))

/-- **The point map `E(K̄_w) → E(ℚ_[p]ˢ)`** along the local identification `localIso`. -/
def psiPt : PtAlg (Kw k p τ) ((E.baseChange (QuadraticField k)).baseChange (Kw k p τ)) →+
    (E.baseChange ℚ_[p]).PointCoeff :=
  (E.baseChange ℚ_[p]).pointCoeffEquiv.toAddMonoidHom.comp <|
    (castE p E).toAddMonoidHom.comp <|
    (WeierstrassCurve.Affine.Point.map (W' := E)
      (localIso k p τ).toRingHom.toRatAlgHom).comp (castW k p τ E).toAddMonoidHom

variable {k p τ E}

theorem psiPt_apply
    (Q : PtAlg (Kw k p τ) ((E.baseChange (QuadraticField k)).baseChange (Kw k p τ))) :
    psiPt k p τ E Q = (E.baseChange ℚ_[p]).pointCoeffEquiv (castE p E
      (WeierstrassCurve.Affine.Point.map (W' := E) (localIso k p τ).toRingHom.toRatAlgHom
        (castW k p τ E Q))) :=
  rfl

theorem psiPt_some {x y : AlgebraicClosure (Kw k p τ)}
    (h : (((E.baseChange (QuadraticField k)).baseChange (Kw k p τ)).baseChange
      (AlgebraicClosure (Kw k p τ))).toAffine.Nonsingular x y) :
    ∃ h', psiPt k p τ E (ptEquiv _ _ (.some x y h)) = (E.baseChange ℚ_[p]).pointCoeffEquiv
      (.some (localIso k p τ x) (localIso k p τ y) h') := by
  obtain ⟨h1, e1⟩ : ∃ h1, castW k p τ E (ptEquiv _ _ (.some x y h)) = .some x y h1 :=
    cast_point_some _ h
  rw [psiPt_apply, e1, WeierstrassCurve.Affine.Point.map_some]
  obtain ⟨h2, e2⟩ : ∃ h2, castE p E (.some (localIso k p τ x) (localIso k p τ y)
      ((WeierstrassCurve.Affine.baseChange_nonsingular _
        (localIso k p τ).toRingHom.toRatAlgHom.injective x y).2 h1)) = .some _ _ h2 :=
    cast_point_some _ _
  exact ⟨h2, congrArg _ e2⟩

theorem psiPt_injective : Function.Injective (psiPt k p τ E) := by
  intro P Q hPQ
  rw [psiPt_apply, psiPt_apply] at hPQ
  exact (castW k p τ E).injective (WeierstrassCurve.Affine.Point.map_injective _
    ((castE p E).injective (AddEquiv.injective _ hPQ)))

theorem psiPt_surjective : Function.Surjective (psiPt k p τ E) := by
  intro Q
  have hid : ∀ P : (E.baseChange (SeparableClosure ℚ_[p])).toAffine.Point,
      WeierstrassCurve.Affine.Point.map ((localIso k p τ).toRingHom.toRatAlgHom.comp
        (localIso k p τ).symm.toRingHom.toRatAlgHom) P = P := by
    rintro (_ | ⟨x, y, h⟩)
    · exact map_zero _
    · rw [WeierstrassCurve.Affine.Point.map_some]
      exact some_eq_some ((localIso k p τ).apply_symm_apply x)
        ((localIso k p τ).apply_symm_apply y) _ _
  refine ⟨(castW k p τ E).symm (WeierstrassCurve.Affine.Point.map (W' := E)
    (localIso k p τ).symm.toRingHom.toRatAlgHom
      ((castE p E).symm ((E.baseChange ℚ_[p]).pointCoeffEquiv.symm Q))), ?_⟩
  rw [psiPt_apply, AddEquiv.apply_symm_apply, WeierstrassCurve.Affine.Point.map_map, hid,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- **The point map is equivariant**: the element of `G_{K_w}` attached to `h` acts on `E(K̄_w)`
as `h` acts on `E(ℚ_[p]ˢ)`. -/
theorem psiPt_smul (h : decomp (sqrtK k) τ)
    (Q : PtAlg (Kw k p τ) ((E.baseChange (QuadraticField k)).baseChange (Kw k p τ))) :
    psiPt k p τ E (decompGlocEquiv k p τ h • Q) = h • psiPt k p τ E Q := by
  obtain ⟨Q, rfl⟩ := (ptEquiv _ _).surjective Q
  rw [smul_ptEquiv]
  refine coord_ext
    (F := (psiPt k p τ E).comp ((ptEquiv _ _).toAddMonoidHom.comp
      (WeierstrassCurve.Affine.Point.map
        (W' := (E.baseChange (QuadraticField k)).baseChange (Kw k p τ))
        (decompGlocEquiv k p τ h).toAlgHom)))
    (G := (DistribSMul.toAddMonoidHom _ h).comp ((psiPt k p τ E).comp
      (ptEquiv _ _).toAddMonoidHom))
    (φ := fun x => localIso k p τ ((decompGlocEquiv k p τ h).toAlgHom x))
    (ψ := fun x => (h : AbsoluteGaloisGroup (QpCompletion p)) (localIso k p τ x))
    (fun x y hxy => ?_) (fun x y hxy => ?_) (fun x => localIso_smul k p τ h x) Q
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      WeierstrassCurve.Affine.Point.map_some]
    exact psiPt_some _
  · obtain ⟨h', e⟩ := psiPt_some (k := k) (p := p) (τ := τ) (E := E) hxy
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e,
      DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def, WeierstrassCurve.smul_pointCoeffEquiv,
      WeierstrassCurve.Affine.Point.map_some]
    exact ⟨_, rfl⟩


end Points

end ZInQ.Manuscript.RC53Assist.CentralBridge.Gen
