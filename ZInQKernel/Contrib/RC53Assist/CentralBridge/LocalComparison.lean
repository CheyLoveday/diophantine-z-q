import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalDecomp
import ZInQKernel.Contrib.RC53Assist.CentralBridge.CoefficientQuotient
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.LocalGlobal

/-!
# Local comparison at a finite place

Let `K = ℚ(√k) ⊂ ℚˢ`, let `τ : ℚˢ → ℚ_[p]ˢ` be an embedding of separable closures and let `w` be
the place of `K` cut out by `τ`. The algebraic closure of `K_w` is identified with `ℚ_[p]ˢ` by a
ring isomorphism extending the local embedding of `K_w` (`localIso`); it intertwines the action of
`G_{K_w}` with that of the decomposition group of `τ` (`localIso_smul`).

For an embedding `j : K_S → ℚˢ` over `K` compatible with a map `π : G_K → G_{K,S}`, the two
embeddings of `K_S` into `ℚ_[p]ˢ`, through `K̄_w` and through `τ ∘ j`, agree on `K`. As `K_S/K` is
normal they differ by some `g ∈ G_{K,S}` (`exists_embA_eq`), and the two maps from the
decomposition group to `G_{K,S}` are conjugate by `g` (`locMap_decompGlocEquiv`). So the local
cocycles obtained from a cocycle `α` of `G_{K,S}` along the two routes differ by a coboundary
(`psiPt_compPt_cocycle`), which gives the local comparison `locK_inclK_eq_zero_iff`: the
localization at `w` of the inflated class vanishes exactly when the restriction of `α` to
`G_{K_w}`, read in `E(K̄_w)`, is a coboundary.
-/
noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC53Assist.QuadraticDescent ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

attribute [local instance] factPrime

/-- The algebra structure of `K_S` over `K`, as found for a general number field (this makes it
found at once for `K = ℚ(√k)`). -/
local instance (priority := high) instAlgebraKS (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Algebra F (KS F S) :=
  inferInstance

section SepClosure

variable (F : Type*) [Field F] [CharZero F]

/-- In characteristic zero the separable closure is the whole algebraic closure. -/
def sepClosureEquivAlgClosure : SeparableClosure F ≃ₐ[F] AlgebraicClosure F :=
  (IntermediateField.equivOfEq ((separableClosure.eq_top_iff F (AlgebraicClosure F)).2
    inferInstance)).trans IntermediateField.topEquiv

end SepClosure

section LocalIso

variable (k : ℤ) (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p))

/-- The completion of `K = ℚ(√k)` at the place cut out by `τ`. -/
abbrev Kw : Type := (placeOf k p τ).adicCompletion (QuadraticField k)

/-- **The identification `K̄_w ≃ ℚ_[p]ˢ`**, extending the local embedding `embOf k p τ`. -/
def localIso : AlgebraicClosure (Kw k p τ) ≃+* SeparableClosure ℚ_[p] :=
  letI := padicAlgebra p (placeOf k p τ) (placeOf_mem k p τ)
  (sepClosureEquivAlgClosure (Kw k p τ)).symm.toRingEquiv.trans
    (separableClosureRingEquiv (QpCompletion p) (Kw k p τ) (embOf k p τ))

theorem localIso_algebraMap (a : Kw k p τ) :
    localIso k p τ (algebraMap (Kw k p τ) (AlgebraicClosure (Kw k p τ)) a) = embOf k p τ a := by
  let _ := padicAlgebra p (placeOf k p τ) (placeOf_mem k p τ)
  change separableClosureRingEquiv (QpCompletion p) (Kw k p τ) (embOf k p τ)
    ((sepClosureEquivAlgClosure (Kw k p τ)).symm (algebraMap _ _ a)) = _
  rw [AlgEquiv.commutes]
  exact separableClosureRingEquiv_algebraMap _ _ _ a

/-- **`localIso` intertwines the decomposition group with `G_{K_w}`**: the element of `G_{K_w}`
attached to `h` acts on `K̄_w` as `h` acts on `ℚ_[p]ˢ`. -/
theorem localIso_smul (h : decomp (sqrtK k) τ) (y : AlgebraicClosure (Kw k p τ)) :
    localIso k p τ ((decompGlocEquiv k p τ h).toAlgHom y) =
      (h : AbsoluteGaloisGroup (QpCompletion p)) (localIso k p τ y) := by
  let _ := padicAlgebra p (placeOf k p τ) (placeOf_mem k p τ)
  obtain ⟨x, rfl⟩ := (sepClosureEquivAlgClosure (Kw k p τ)).surjective y
  have h1 := decompGlocEquiv_symm_apply k p τ (decompGlocEquiv k p τ h) x
  rw [ContinuousMulEquiv.symm_apply_apply] at h1
  have h2 : (decompGlocEquiv k p τ h).toAlgHom (sepClosureEquivAlgClosure _ x) =
      sepClosureEquivAlgClosure _
        (absoluteGaloisGroupRestrictEquiv _ (decompGlocEquiv k p τ h) x) :=
    (coe_absoluteGaloisGroupRestrictEquiv_apply (K := Kw k p τ)
      (decompGlocEquiv k p τ h : Gal(AlgebraicClosure (Kw k p τ)/Kw k p τ)) x).symm
  rw [h2]
  change separableClosureRingEquiv (QpCompletion p) (Kw k p τ) (embOf k p τ)
      ((sepClosureEquivAlgClosure (Kw k p τ)).symm (sepClosureEquivAlgClosure _ _)) =
    (h : AbsoluteGaloisGroup (QpCompletion p)) (separableClosureRingEquiv (QpCompletion p)
      (Kw k p τ) (embOf k p τ) ((sepClosureEquivAlgClosure (Kw k p τ)).symm
        (sepClosureEquivAlgClosure _ x)))
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  exact h1.symm

end LocalIso

section Embeddings

variable (k : ℤ) (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p))
  (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))

variable {k S} in
/-- `π σ` acts on `K_S` through `j` as `σ` acts on `ℚˢ`. -/
abbrev IsInflation (j : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure ℚ)
    (π : galK (sqrtK k) →ₜ* GKS (QuadraticField k) S) : Prop :=
  ∀ (σ : galK (sqrtK k)) (x : KS (QuadraticField k) S),
    j (galS (QuadraticField k) S (π σ) x) = (σ : AbsoluteGaloisGroup ℚ) (j x)

/-- The embedding `K_S → K̄_w → ℚ_[p]ˢ`. -/
def embA : KS (QuadraticField k) S →+* SeparableClosure ℚ_[p] :=
  (localIso k p τ).toRingHom.comp (embS (QuadraticField k) S (placeOf k p τ)).toRingHom

theorem embA_algebraMap (x : QuadraticField k) :
    embA k p τ S (algebraMap (QuadraticField k) (KS (QuadraticField k) S) x) =
      τ (x : SeparableClosure ℚ) := by
  change localIso k p τ (embS (QuadraticField k) S (placeOf k p τ) (algebraMap _ _ x)) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (QuadraticField k) (Kw k p τ),
    localIso_algebraMap, embOf_algebraMap]

/-- **The two embeddings of `K_S` into `ℚ_[p]ˢ` differ by an element of `G_{K,S}`**: through
`K̄_w`, and through `τ ∘ j` for an embedding `j : K_S → ℚˢ` over `K`. -/
theorem exists_embA_eq (j : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure ℚ) :
    ∃ g : GKS (QuadraticField k) S,
      ∀ x, embA k p τ S x = τ (j (galS (QuadraticField k) S g x)) := by
  let _ : Algebra (QuadraticField k) (SeparableClosure ℚ_[p]) :=
    (τ.toRingHom.comp (algebraMap (QuadraticField k) (SeparableClosure ℚ))).toAlgebra
  let A : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure ℚ_[p] :=
    { embA k p τ S with
      commutes' := fun x => (embA_algebraMap k p τ S x).trans rfl }
  let B : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure ℚ_[p] :=
    { τ.toRingHom.comp j.toRingHom with
      commutes' := fun x => by
        change τ (j (algebraMap _ _ x)) = τ (algebraMap _ _ x)
        rw [AlgHom.commutes] }
  obtain ⟨g, hg⟩ := B.exists_comp_eq_of_normal A
  exact ⟨g, fun x => (DFunLike.congr_fun hg x).symm⟩

variable {k p τ S}

/-- **The two maps from the decomposition group to `G_{K,S}` are conjugate**, by the element
relating the two embeddings of `K_S`. -/
theorem locMap_decompGlocEquiv
    {j : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure ℚ}
    {π : galK (sqrtK k) →ₜ* GKS (QuadraticField k) S}
    (hπ : IsInflation j π)
    {g : GKS (QuadraticField k) S}
    (hg : ∀ x, embA k p τ S x = τ (j (galS (QuadraticField k) S g x)))
    (h : decomp (sqrtK k) τ) :
    locMap (QuadraticField k) S (placeOf k p τ) (decompGlocEquiv k p τ h) =
      g⁻¹ * π (decompHom (sqrtK k) τ h) * g := by
  have hinj : Function.Injective fun x : KS (QuadraticField k) S =>
      τ (j (galS (QuadraticField k) S g x)) :=
    τ.injective.comp (j.injective.comp (galS (QuadraticField k) S g).injective)
  apply AlgEquiv.ext
  intro x
  apply hinj
  change τ (j (galS _ S g (galS _ S (locMap _ S _ (decompGlocEquiv k p τ h)) x))) =
    τ (j (galS _ S g (galS _ S (g⁻¹ * π (decompHom (sqrtK k) τ h) * g) x)))
  rw [← hg, embA, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    embS_locMap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, localIso_smul]
  change (h : AbsoluteGaloisGroup (QpCompletion p)) (embA k p τ S x) = _
  rw [hg, ← absoluteGaloisGroupMap_commutes, ← coe_decompHom, ← hπ]
  congr 2
  change _ = galS _ S (g * (g⁻¹ * π (decompHom (sqrtK k) τ h) * g)) x
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rfl

end Embeddings

/-- Two additive maps of point groups into `E(ℚ_[p]ˢ)` agree if they act on coordinates through
functions that agree. -/
theorem coord_ext {ℓ : ℕ} {p : Nat.Primes} {R : Type*} [Field R] [DecidableEq R]
    {C : WeierstrassCurve R}
    {F G : C.toAffine.Point →+ ((Ecurve ℓ).baseChange ℚ_[p]).PointCoeff}
    {φ ψ : R → SeparableClosure ℚ_[p]}
    (hF : ∀ x y (h : C.toAffine.Nonsingular x y), ∃ h',
      F (.some x y h) = ((Ecurve ℓ).baseChange ℚ_[p]).pointCoeffEquiv (.some (φ x) (φ y) h'))
    (hG : ∀ x y (h : C.toAffine.Nonsingular x y), ∃ h',
      G (.some x y h) = ((Ecurve ℓ).baseChange ℚ_[p]).pointCoeffEquiv (.some (ψ x) (ψ y) h'))
    (hφψ : ∀ x, φ x = ψ x) (P : C.toAffine.Point) : F P = G P := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero]
  · obtain ⟨h1, e1⟩ := hF x y h
    obtain ⟨h2, e2⟩ := hG x y h
    rw [e1, e2]
    exact congrArg _ (some_eq_some (hφψ x) (hφψ y) h1 h2)

section Points

open scoped Classical

/-- Two base changes of a curve over `ℚ` to the same field agree. -/
theorem map_rat_eq {L : Type*} [Field L] (E : WeierstrassCurve ℚ) (f g : ℚ →+* L) :
    E.map f = E.map g := by
  rw [Subsingleton.elim f g]

/-- Transport of points along an equality of curves keeps the coordinates. -/
theorem cast_point_some {R : Type*} [Field R] [DecidableEq R] {V V' : WeierstrassCurve R}
    (hV : V = V') {x y : R} (h : V.toAffine.Nonsingular x y) :
    ∃ h', AddEquiv.cast (M := fun V : WeierstrassCurve R => V.toAffine.Point) hV (.some x y h) =
      .some x y h' := by
  subst hV
  exact ⟨h, rfl⟩

variable (k : ℤ) (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)) (ℓ : ℕ)

/-- Points of `W_w` over `K̄_w` are points of `E` over `K̄_w`. -/
def castW : PtAlg (Kw k p τ) (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ)) ≃+
    ((Ecurve ℓ).baseChange (AlgebraicClosure (Kw k p τ))).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve (AlgebraicClosure (Kw k p τ)) => V.toAffine.Point)
    (map_rat_eq (Ecurve ℓ) (((algebraMap (Kw k p τ) (AlgebraicClosure (Kw k p τ))).comp
      (algebraMap (QuadraticField k) (Kw k p τ))).comp (algebraMap ℚ (QuadraticField k))) _)

/-- Points of `E` over `ℚ_[p]ˢ` are points of the base change of `E` to `ℚ_[p]`. -/
def castE : ((Ecurve ℓ).baseChange (SeparableClosure ℚ_[p])).toAffine.Point ≃+
    (((Ecurve ℓ).baseChange ℚ_[p]).baseChange (SeparableClosure ℚ_[p])).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure ℚ_[p]) => V.toAffine.Point)
    (map_rat_eq (Ecurve ℓ) _ ((algebraMap ℚ_[p] (SeparableClosure ℚ_[p])).comp
      (algebraMap ℚ ℚ_[p])))

/-- **The point map `E(K̄_w) → E(ℚ_[p]ˢ)`** along the local identification `localIso`. -/
def psiPt : PtAlg (Kw k p τ) (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ)) →+
    ((Ecurve ℓ).baseChange ℚ_[p]).PointCoeff :=
  ((Ecurve ℓ).baseChange ℚ_[p]).pointCoeffEquiv.toAddMonoidHom.comp <|
    (castE p ℓ).toAddMonoidHom.comp <|
    (WeierstrassCurve.Affine.Point.map (W' := Ecurve ℓ)
      (localIso k p τ).toRingHom.toRatAlgHom).comp (castW k p τ ℓ).toAddMonoidHom

variable {k p τ ℓ}

theorem psiPt_apply
    (Q : PtAlg (Kw k p τ) (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ))) :
    psiPt k p τ ℓ Q = ((Ecurve ℓ).baseChange ℚ_[p]).pointCoeffEquiv (castE p ℓ
      (WeierstrassCurve.Affine.Point.map (W' := Ecurve ℓ) (localIso k p τ).toRingHom.toRatAlgHom
        (castW k p τ ℓ Q))) :=
  rfl

theorem psiPt_some {x y : AlgebraicClosure (Kw k p τ)}
    (h : ((((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ)).baseChange
      (AlgebraicClosure (Kw k p τ))).toAffine.Nonsingular x y) :
    ∃ h', psiPt k p τ ℓ (ptEquiv _ _ (.some x y h)) = ((Ecurve ℓ).baseChange ℚ_[p]).pointCoeffEquiv
      (.some (localIso k p τ x) (localIso k p τ y) h') := by
  obtain ⟨h1, e1⟩ : ∃ h1, castW k p τ ℓ (ptEquiv _ _ (.some x y h)) = .some x y h1 :=
    cast_point_some _ h
  rw [psiPt_apply, e1, WeierstrassCurve.Affine.Point.map_some]
  obtain ⟨h2, e2⟩ : ∃ h2, castE p ℓ (.some (localIso k p τ x) (localIso k p τ y)
      ((WeierstrassCurve.Affine.baseChange_nonsingular _
        (localIso k p τ).toRingHom.toRatAlgHom.injective x y).2 h1)) = .some _ _ h2 :=
    cast_point_some _ _
  exact ⟨h2, congrArg _ e2⟩

theorem psiPt_injective : Function.Injective (psiPt k p τ ℓ) := by
  intro P Q hPQ
  rw [psiPt_apply, psiPt_apply] at hPQ
  exact (castW k p τ ℓ).injective (WeierstrassCurve.Affine.Point.map_injective _
    ((castE p ℓ).injective (AddEquiv.injective _ hPQ)))

theorem psiPt_surjective : Function.Surjective (psiPt k p τ ℓ) := by
  intro Q
  have hid : ∀ P : ((Ecurve ℓ).baseChange (SeparableClosure ℚ_[p])).toAffine.Point,
      WeierstrassCurve.Affine.Point.map ((localIso k p τ).toRingHom.toRatAlgHom.comp
        (localIso k p τ).symm.toRingHom.toRatAlgHom) P = P := by
    rintro (_ | ⟨x, y, h⟩)
    · exact map_zero _
    · rw [WeierstrassCurve.Affine.Point.map_some]
      exact some_eq_some ((localIso k p τ).apply_symm_apply x)
        ((localIso k p τ).apply_symm_apply y) _ _
  refine ⟨(castW k p τ ℓ).symm (WeierstrassCurve.Affine.Point.map (W' := Ecurve ℓ)
    (localIso k p τ).symm.toRingHom.toRatAlgHom
      ((castE p ℓ).symm (((Ecurve ℓ).baseChange ℚ_[p]).pointCoeffEquiv.symm Q))), ?_⟩
  rw [psiPt_apply, AddEquiv.apply_symm_apply, WeierstrassCurve.Affine.Point.map_map, hid,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- **The point map is equivariant**: the element of `G_{K_w}` attached to `h` acts on `E(K̄_w)`
as `h` acts on `E(ℚ_[p]ˢ)`. -/
theorem psiPt_smul (h : decomp (sqrtK k) τ)
    (Q : PtAlg (Kw k p τ) (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ))) :
    psiPt k p τ ℓ (decompGlocEquiv k p τ h • Q) = h • psiPt k p τ ℓ Q := by
  obtain ⟨Q, rfl⟩ := (ptEquiv _ _).surjective Q
  rw [smul_ptEquiv]
  refine coord_ext
    (F := (psiPt k p τ ℓ).comp ((ptEquiv _ _).toAddMonoidHom.comp
      (WeierstrassCurve.Affine.Point.map
        (W' := ((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ))
        (decompGlocEquiv k p τ h).toAlgHom)))
    (G := (DistribSMul.toAddMonoidHom _ h).comp ((psiPt k p τ ℓ).comp
      (ptEquiv _ _).toAddMonoidHom))
    (φ := fun x => localIso k p τ ((decompGlocEquiv k p τ h).toAlgHom x))
    (ψ := fun x => (h : AbsoluteGaloisGroup (QpCompletion p)) (localIso k p τ x))
    (fun x y hxy => ?_) (fun x y hxy => ?_) (fun x => localIso_smul k p τ h x) Q
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      WeierstrassCurve.Affine.Point.map_some]
    exact psiPt_some _
  · obtain ⟨h', e⟩ := psiPt_some (k := k) (p := p) (τ := τ) (ℓ := ℓ) hxy
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e,
      DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def, WeierstrassCurve.smul_pointCoeffEquiv,
      WeierstrassCurve.Affine.Point.map_some]
    exact ⟨_, rfl⟩

end Points

section Comparison

open scoped Classical

/-- A cocycle changes by a coboundary under conjugation. -/
theorem smul_cocycle_conj {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    {f : G → M} (hf : ∀ a b, f (a * b) = a • f b + f a) (g b : G) :
    g • f (g⁻¹ * b * g) = b • f g + (f b + -f g) := by
  have h1 : f 1 = 0 := by
    have e := hf 1 1
    rw [mul_one, one_smul] at e
    exact left_eq_add.1 e
  have h2 : g • f g⁻¹ = -f g := by
    have e := hf g g⁻¹
    rw [mul_inv_cancel, h1] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  rw [hf (g⁻¹ * b) g, hf g⁻¹ b, smul_add, smul_add, mul_smul, smul_inv_smul, smul_inv_smul, h2]

theorem coe_smul_twoPowTorsion {F : Type} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {W : WeierstrassCurve F} (σ : GKS F S)
    (P : twoPowTorsion F S W) :
    ((σ • P : twoPowTorsion F S W) : Pt F S W) =
      WeierstrassCurve.Affine.Point.map (W' := W) (galS F S σ).toAlgHom (P : Pt F S W) :=
  rfl

variable {k : ℤ} {p : Nat.Primes} {τ : SepEmb ℚ (QpCompletion p)} {ℓ : ℕ}
  {S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))}
  {j : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure ℚ}
  {jPt : Pt (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) →+
    (Ecurve ℓ).PointCoeff}

variable (j jPt) in
/-- `jPt` applies `j` to the coordinates of affine points. -/
abbrev IsPtMap : Prop :=
  ∀ x y (h : (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange
      (KS (QuadraticField k) S)).toAffine.Nonsingular x y),
    ∃ h', jPt (.some x y h) = (Ecurve ℓ).pointCoeffEquiv (.some (j x) (j y) h')

theorem jPt_map_some (hjPt : IsPtMap j jPt) (σ : GKS (QuadraticField k) S)
    {x y : KS (QuadraticField k) S} (hxy : (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange
      (KS (QuadraticField k) S)).toAffine.Nonsingular x y) :
    ∃ h', (Ecurve ℓ).pointCoeffBaseChange τ (jPt (WeierstrassCurve.Affine.Point.map
      (W' := (Ecurve ℓ).baseChange (QuadraticField k)) (galS (QuadraticField k) S σ).toAlgHom
        (.some x y hxy))) = ((Ecurve ℓ).baseChange ℚ_[p]).pointCoeffEquiv
          (.some (τ (j (galS (QuadraticField k) S σ x))) (τ (j (galS (QuadraticField k) S σ y))) h')
      := by
  obtain ⟨hn, en⟩ : ∃ hn, WeierstrassCurve.Affine.Point.map
      (W' := (Ecurve ℓ).baseChange (QuadraticField k)) (galS (QuadraticField k) S σ).toAlgHom
      (.some x y hxy) = .some (galS (QuadraticField k) S σ x) (galS (QuadraticField k) S σ y) hn := by
    rw [WeierstrassCurve.Affine.Point.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨h1, e1⟩ := hjPt _ _ hn
  rw [en, e1, WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some]
  exact ⟨_, rfl⟩

/-- **The two point maps `E(K_S) → E(ℚ_[p]ˢ)` differ by `g`**: through `K̄_w`, and through
`τ ∘ j` after `g`, for a point map `jPt` applying `j` to coordinates. -/
theorem psiPt_compPt
    (hjPt : IsPtMap j jPt)
    {g : GKS (QuadraticField k) S}
    (hg : ∀ x, embA k p τ S x = τ (j (galS (QuadraticField k) S g x)))
    (P : Pt (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) :
    psiPt k p τ ℓ (compPt ((Ecurve ℓ).baseChange (QuadraticField k)) (placeOf k p τ) P) =
      (Ecurve ℓ).pointCoeffBaseChange τ (jPt (WeierstrassCurve.Affine.Point.map
        (W' := (Ecurve ℓ).baseChange (QuadraticField k)) (galS (QuadraticField k) S g).toAlgHom
          P)) := by
  refine coord_ext (F := (psiPt k p τ ℓ).comp (compPt _ (placeOf k p τ)))
    (G := ((Ecurve ℓ).pointCoeffBaseChange τ).comp (jPt.comp
      (WeierstrassCurve.Affine.Point.map (W' := (Ecurve ℓ).baseChange (QuadraticField k))
        (galS (QuadraticField k) S g).toAlgHom)))
    (φ := embA k p τ S) (ψ := fun x => τ (j (galS (QuadraticField k) S g x)))
    (fun x y hxy => ?_) (fun x y hxy => ?_) hg P
  · rw [AddMonoidHom.comp_apply, compPt_some]
    exact psiPt_some _
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    exact jPt_map_some hjPt g hxy

/-- **The point map through `τ ∘ j` is equivariant** along `decomp → galK → G_{K,S}`. -/
theorem pointCoeffBaseChange_jPt_smul
    {π : galK (sqrtK k) →ₜ* GKS (QuadraticField k) S}
    (hπ : IsInflation j π)
    (hjPt : IsPtMap j jPt)
    (h : decomp (sqrtK k) τ)
    (P : Pt (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) :
    (Ecurve ℓ).pointCoeffBaseChange τ (jPt (WeierstrassCurve.Affine.Point.map
        (W' := (Ecurve ℓ).baseChange (QuadraticField k))
        (galS (QuadraticField k) S (π (decompHom (sqrtK k) τ h))).toAlgHom P)) =
      h • (Ecurve ℓ).pointCoeffBaseChange τ (jPt P) := by
  refine coord_ext (F := ((Ecurve ℓ).pointCoeffBaseChange τ).comp (jPt.comp
      (WeierstrassCurve.Affine.Point.map (W' := (Ecurve ℓ).baseChange (QuadraticField k))
        (galS (QuadraticField k) S (π (decompHom (sqrtK k) τ h))).toAlgHom)))
    (G := (DistribSMul.toAddMonoidHom _ h).comp (((Ecurve ℓ).pointCoeffBaseChange τ).comp jPt))
    (φ := fun x => τ (j (galS (QuadraticField k) S (π (decompHom (sqrtK k) τ h)) x)))
    (ψ := fun x => (h : AbsoluteGaloisGroup (QpCompletion p)) (τ (j x)))
    (fun x y hxy => ?_) (fun x y hxy => ?_) (fun x => ?_) P
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    exact jPt_map_some hjPt _ hxy
  · obtain ⟨h1, e1⟩ := hjPt x y hxy
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e1,
      WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some,
      DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def, WeierstrassCurve.smul_pointCoeffEquiv,
      WeierstrassCurve.Affine.Point.map_some]
    exact ⟨_, rfl⟩
  · change τ (j (galS (QuadraticField k) S (π (decompHom (sqrtK k) τ h)) x)) = _
    rw [hπ, coe_decompHom, absoluteGaloisGroupMap_commutes]

/-- The localization of the class of `z` vanishes exactly when the cocycle
`h ↦ τ (jPt (α (π h)))` of the decomposition group is a coboundary. -/
theorem locK_inclK_eq_zero_iff_exists {π : galK (sqrtK k) →ₜ* GKS (QuadraticField k) S}
    (α : Z1 (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))))
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hz : ∀ σ, ((z.1 σ : TwoPowerCoeff (Ecurve ℓ)) : (Ecurve ℓ).PointCoeff) =
      jPt (α.1 (π σ)).1) :
    locK (sqrtK k) τ (Ecurve ℓ) (inclK (sqrtK k) (Ecurve ℓ)
        (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))) = 0 ↔
      ∃ x : ((Ecurve ℓ).baseChange (QpCompletion p)).PointCoeff, ∀ h : decomp (sqrtK k) τ,
        h • x - x = (Ecurve ℓ).pointCoeffBaseChange τ
          (jPt (α.1 (π (decompHom (sqrtK k) τ h))).1) := by
  rw [locK, inclK, explicitMap1_mk, explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff]
  refine exists_congr fun x => forall_congr' fun h => ?_
  rw [cocyclesMap1_apply, cocyclesMap1_apply, ← hz]
  rfl

/-- **The local cocycle, read through `localIso`, is the global one up to a coboundary.** -/
theorem psiPt_compPt_cocycle
    {π : galK (sqrtK k) →ₜ* GKS (QuadraticField k) S}
    (hπ : IsInflation j π)
    (hjPt : IsPtMap j jPt)
    (α : Z1 (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))))
    {g : GKS (QuadraticField k) S}
    (hg : ∀ x, embA k p τ S x = τ (j (galS (QuadraticField k) S g x)))
    (h : decomp (sqrtK k) τ) :
    psiPt k p τ ℓ (compPt ((Ecurve ℓ).baseChange (QuadraticField k)) (placeOf k p τ)
      (α.1 (locMap (QuadraticField k) S (placeOf k p τ) (decompGlocEquiv k p τ h))).1) =
      (Ecurve ℓ).pointCoeffBaseChange τ (jPt (α.1 (π (decompHom (sqrtK k) τ h))).1) +
        (h • (Ecurve ℓ).pointCoeffBaseChange τ (jPt (α.1 g).1) -
          (Ecurve ℓ).pointCoeffBaseChange τ (jPt (α.1 g).1)) := by
  have hα : ∀ a b : GKS (QuadraticField k) S, α.1 (a * b) = a • α.1 b + α.1 a :=
    (mem_Z1_iff.1 α.2).2
  have e1 := smul_cocycle_conj hα g (π (decompHom (sqrtK k) τ h))
  rw [locMap_decompGlocEquiv hπ hg h, psiPt_compPt hjPt hg, ← coe_smul_twoPowTorsion, e1]
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, map_add, map_neg]
  rw [coe_smul_twoPowTorsion, pointCoeffBaseChange_jPt_smul hπ hjPt h, add_left_comm,
    ← sub_eq_add_neg]

/-- **Local comparison at the place `w` of `K = ℚ(√k)` cut out by `τ`.** Let `α` be a continuous
cocycle of `G_{K,S}` with values in `E(K_S)[2^∞]`, and let `z` be a cocycle of `G_K` with values in
`E(ℚˢ)[2^∞]` whose value at `σ` is the image of `α (π σ)` under a point map `jPt` applying an
embedding `j : K_S → ℚˢ` over `K` to coordinates, where `j ∘ π σ = σ ∘ j`. Then the class of `z`
vanishes in `H¹(G_{K_w}, E(ℚ_[p]ˢ))`, read along the decomposition group, exactly when the
restriction of `α` to `G_{K_w}`, read in `E(K̄_w)`, is a coboundary. -/
theorem locK_inclK_eq_zero_iff
    {π : galK (sqrtK k) →ₜ* GKS (QuadraticField k) S}
    (hπ : IsInflation j π)
    (hjPt : IsPtMap j jPt)
    (α : Z1 (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))))
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hz : ∀ σ, ((z.1 σ : TwoPowerCoeff (Ecurve ℓ)) : (Ecurve ℓ).PointCoeff) =
      jPt (α.1 (π σ)).1) :
    locK (sqrtK k) τ (Ecurve ℓ) (inclK (sqrtK k) (Ecurve ℓ)
        (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))) = 0 ↔
      ∃ Q : PtAlg (Kw k p τ) (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ)),
        ∀ σ : Gloc (QuadraticField k) (placeOf k p τ),
          compPt ((Ecurve ℓ).baseChange (QuadraticField k)) (placeOf k p τ)
            (α.1 (locMap (QuadraticField k) S (placeOf k p τ) σ)).1 = σ • Q - Q := by
  obtain ⟨g, hg⟩ := exists_embA_eq k p τ S j
  rw [locK_inclK_eq_zero_iff_exists α z hz]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨Q, hQ⟩ := psiPt_surjective (k := k) (p := p) (τ := τ) (ℓ := ℓ)
      (x + (Ecurve ℓ).pointCoeffBaseChange τ (jPt (α.1 g).1))
    refine ⟨Q, fun σ => psiPt_injective ?_⟩
    obtain ⟨h, rfl⟩ := (decompGlocEquiv k p τ).surjective σ
    rw [psiPt_compPt_cocycle hπ hjPt α hg h, map_sub, psiPt_smul, hQ, ← hx h, smul_add]
    abel
  · rintro ⟨Q, hQ⟩
    refine ⟨psiPt k p τ ℓ Q - (Ecurve ℓ).pointCoeffBaseChange τ (jPt (α.1 g).1), fun h => ?_⟩
    have e := psiPt_compPt_cocycle hπ hjPt α hg h
    rw [hQ, map_sub, psiPt_smul] at e
    rw [smul_sub, eq_sub_of_add_eq e.symm]
    abel

end Comparison

end ZInQ.Manuscript.RC53Assist.CentralBridge
