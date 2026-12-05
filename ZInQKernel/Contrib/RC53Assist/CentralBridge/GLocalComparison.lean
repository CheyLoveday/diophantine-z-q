import ZInQKernel.Contrib.RC53Assist.CentralBridge.GLocalPoint

/-!
# Local comparison at a finite place, for a general curve `E/ℚ`

The curve-specific part of `CentralBridge/LocalComparison.lean` §Comparison (G-C, PR edition at
main 49b17cbe): `IsPtMap`, `jPt_map_some`,
`psiPt_compPt`, `pointCoeffBaseChange_jPt_smul`, `locK_inclK_eq_zero_iff_exists`,
`psiPt_compPt_cocycle`, `locK_inclK_eq_zero_iff`, with `Ecurve ℓ` replaced by an arbitrary
`E : WeierstrassCurve ℚ` (namespace `…CentralBridge.Gen`); statements and proofs verbatim up to that
substitution. The generic `smul_cocycle_conj`, `coe_smul_twoPowTorsion` are G-C's.
-/
noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC53Assist.QuadraticDescent ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef

namespace ZInQ.Manuscript.RC53Assist.CentralBridge.Gen

attribute [local instance] factPrime

/-- The algebra structure of `K_S` over `K`, as found for a general number field. -/
local instance (priority := high) gInstAlgebraKS (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Algebra F (KS F S) :=
  inferInstance

section Comparison

open scoped Classical

variable {k : ℤ} {p : Nat.Primes} {τ : SepEmb ℚ (QpCompletion p)} {E : WeierstrassCurve ℚ}
  {S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))}
  {j : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure ℚ}
  {jPt : Pt (QuadraticField k) S (E.baseChange (QuadraticField k)) →+
    E.PointCoeff}

variable (j jPt) in
/-- `jPt` applies `j` to the coordinates of affine points. -/
abbrev IsPtMap : Prop :=
  ∀ x y (h : ((E.baseChange (QuadraticField k)).baseChange
      (KS (QuadraticField k) S)).toAffine.Nonsingular x y),
    ∃ h', jPt (.some x y h) = E.pointCoeffEquiv (.some (j x) (j y) h')

theorem jPt_map_some (hjPt : IsPtMap j jPt) (σ : GKS (QuadraticField k) S)
    {x y : KS (QuadraticField k) S} (hxy : ((E.baseChange (QuadraticField k)).baseChange
      (KS (QuadraticField k) S)).toAffine.Nonsingular x y) :
    ∃ h', E.pointCoeffBaseChange τ (jPt (WeierstrassCurve.Affine.Point.map
      (W' := E.baseChange (QuadraticField k)) (galS (QuadraticField k) S σ).toAlgHom
        (.some x y hxy))) = (E.baseChange ℚ_[p]).pointCoeffEquiv
          (.some (τ (j (galS (QuadraticField k) S σ x))) (τ (j (galS (QuadraticField k) S σ y))) h')
      := by
  obtain ⟨hn, en⟩ : ∃ hn, WeierstrassCurve.Affine.Point.map
      (W' := E.baseChange (QuadraticField k)) (galS (QuadraticField k) S σ).toAlgHom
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
    (P : Pt (QuadraticField k) S (E.baseChange (QuadraticField k))) :
    psiPt k p τ E (compPt (E.baseChange (QuadraticField k)) (placeOf k p τ) P) =
      E.pointCoeffBaseChange τ (jPt (WeierstrassCurve.Affine.Point.map
        (W' := E.baseChange (QuadraticField k)) (galS (QuadraticField k) S g).toAlgHom
          P)) := by
  refine coord_ext (F := (psiPt k p τ E).comp (compPt _ (placeOf k p τ)))
    (G := (E.pointCoeffBaseChange τ).comp (jPt.comp
      (WeierstrassCurve.Affine.Point.map (W' := E.baseChange (QuadraticField k))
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
    (P : Pt (QuadraticField k) S (E.baseChange (QuadraticField k))) :
    E.pointCoeffBaseChange τ (jPt (WeierstrassCurve.Affine.Point.map
        (W' := E.baseChange (QuadraticField k))
        (galS (QuadraticField k) S (π (decompHom (sqrtK k) τ h))).toAlgHom P)) =
      h • E.pointCoeffBaseChange τ (jPt P) := by
  refine coord_ext (F := (E.pointCoeffBaseChange τ).comp (jPt.comp
      (WeierstrassCurve.Affine.Point.map (W' := E.baseChange (QuadraticField k))
        (galS (QuadraticField k) S (π (decompHom (sqrtK k) τ h))).toAlgHom)))
    (G := (DistribSMul.toAddMonoidHom _ h).comp ((E.pointCoeffBaseChange τ).comp jPt))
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
      (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))))
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff E))
    (hz : ∀ σ, ((z.1 σ : TwoPowerCoeff E) : E.PointCoeff) =
      jPt (α.1 (π σ)).1) :
    locK (sqrtK k) τ E (inclK (sqrtK k) E
        (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E))) = 0 ↔
      ∃ x : (E.baseChange (QpCompletion p)).PointCoeff, ∀ h : decomp (sqrtK k) τ,
        h • x - x = E.pointCoeffBaseChange τ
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
      (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))))
    {g : GKS (QuadraticField k) S}
    (hg : ∀ x, embA k p τ S x = τ (j (galS (QuadraticField k) S g x)))
    (h : decomp (sqrtK k) τ) :
    psiPt k p τ E (compPt (E.baseChange (QuadraticField k)) (placeOf k p τ)
      (α.1 (locMap (QuadraticField k) S (placeOf k p τ) (decompGlocEquiv k p τ h))).1) =
      E.pointCoeffBaseChange τ (jPt (α.1 (π (decompHom (sqrtK k) τ h))).1) +
        (h • E.pointCoeffBaseChange τ (jPt (α.1 g).1) -
          E.pointCoeffBaseChange τ (jPt (α.1 g).1)) := by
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
      (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))))
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff E))
    (hz : ∀ σ, ((z.1 σ : TwoPowerCoeff E) : E.PointCoeff) =
      jPt (α.1 (π σ)).1) :
    locK (sqrtK k) τ E (inclK (sqrtK k) E
        (z : H1 (galK (sqrtK k)) (TwoPowerCoeff E))) = 0 ↔
      ∃ Q : PtAlg (Kw k p τ) ((E.baseChange (QuadraticField k)).baseChange (Kw k p τ)),
        ∀ σ : Gloc (QuadraticField k) (placeOf k p τ),
          compPt (E.baseChange (QuadraticField k)) (placeOf k p τ)
            (α.1 (locMap (QuadraticField k) S (placeOf k p τ) σ)).1 = σ • Q - Q := by
  obtain ⟨g, hg⟩ := exists_embA_eq k p τ S j
  rw [locK_inclK_eq_zero_iff_exists α z hz]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨Q, hQ⟩ := psiPt_surjective (k := k) (p := p) (τ := τ) (E := E)
      (x + E.pointCoeffBaseChange τ (jPt (α.1 g).1))
    refine ⟨Q, fun σ => psiPt_injective ?_⟩
    obtain ⟨h, rfl⟩ := (decompGlocEquiv k p τ).surjective σ
    rw [psiPt_compPt_cocycle hπ hjPt α hg h, map_sub, psiPt_smul, hQ, ← hx h, smul_add]
    abel
  · rintro ⟨Q, hQ⟩
    refine ⟨psiPt k p τ E Q - E.pointCoeffBaseChange τ (jPt (α.1 g).1), fun h => ?_⟩
    have e := psiPt_compPt_cocycle hπ hjPt α hg h
    rw [hQ, map_sub, psiPt_smul] at e
    rw [smul_sub, eq_sub_of_add_eq e.symm]
    abel

end Comparison

end ZInQ.Manuscript.RC53Assist.CentralBridge.Gen
