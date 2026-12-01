import ZInQKernel.Contrib.OneProof.Ms7E12.PlaceComparison.Transport
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.RankOneAddress

/-!
# The pieces of a comparison datum from an isomorphism of algebraic closures

For `K = ℚ(√k)`, a set `S` of finite primes of `K`, a curve `E / ℚ`, an embedding
`τ : ℚˢ → Lˢ` and a place `w` of `K`, let `ι : K̄_w ≃ Lˢ` be a ring isomorphism restricting to
`τ` on `K` (`hK`) and carrying `K_w` into `L(τ √k)` (`hF`). This file builds, and proves the
properties of, the four pieces of the comparison datum `KcPlaceComparison` of the calibration leaf:

* `cmpPhi`: the decomposition group of `τ` maps to `G_{K_w}` by `h ↦ ι⁻¹ ∘ h ∘ ι`
  (`ι_cmpPhi`); surjective when `ι` carries `K_w` onto `L(τ √k)` (`cmpPhi_surjective`).
* `cmpPsi`: the point map `E(K̄_w) → E(Lˢ)` along `ι`, equivariant along `cmpPhi`
  (`cmpPsi_smul`) and bijective (`cmpPsi_bijective`).
* `exists_cmpG`: two `K`-embeddings `K_S → Lˢ` (through `K̄_w` and through `ℚˢ`) differ by an
  element `g` of `G_{K,S}`; then `locMap (cmpPhi h) · g = g · kcGal (decompHom h)`
  (`cmp_locMap`) and `cmpPsi (compPt (g P)) = τ (kcPt P)` (`cmp_compPt`).

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E12

open NumberField IsDedekindDomain WeierstrassCurve
open TauCeti
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent

attribute [local instance high] ZInQ.Manuscript.RC.kcAlgKS

variable {k : ℤ} {Lp : Type} [Field Lp] [Algebra ℚ Lp] [CharZero Lp] (τ : SepEmb ℚ Lp)
  {w : HeightOneSpectrum (𝓞 (QuadraticField k))}
  (ι : AlgebraicClosure (w.adicCompletion (QuadraticField k)) ≃+*
    SeparableClosure Lp)

/-! ### The group map -/

omit [CharZero Lp] in
/-- **The decomposition group of `τ` fixes `L(τ √k)` pointwise.** PROVED. -/
theorem decomp_le_fixing :
    decomp (sqrtK k) τ ≤ (IntermediateField.adjoin Lp {τ (sqrtK k)}).fixingSubgroup :=
  le_of_eq (decomp_eq_fixingAdjoin (sqrtK k) τ)

variable (hF : ∀ y : w.adicCompletion (QuadraticField k),
  ι (algebraMap _ (AlgebraicClosure (w.adicCompletion (QuadraticField k))) y) ∈
    IntermediateField.adjoin Lp {τ (sqrtK k)})

/-- **The group map `φ : decomp τ → G_{K_w}`**, `h ↦ ι⁻¹ ∘ h ∘ ι`. Kind: definition. -/
def cmpPhi : decomp (sqrtK k) τ →* Gloc (QuadraticField k) w :=
  (fixConjHom _ ι hF).comp (Subgroup.inclusion (decomp_le_fixing τ))

omit [CharZero Lp] in
/-- `ι (cmpPhi h y) = h (ι y)`. PROVED. -/
theorem ι_cmpPhi (h : decomp (sqrtK k) τ)
    (y : AlgebraicClosure (w.adicCompletion (QuadraticField k))) :
    ι ((show AlgebraicClosure (w.adicCompletion (QuadraticField k)) ≃ₐ[w.adicCompletion
        (QuadraticField k)] AlgebraicClosure (w.adicCompletion (QuadraticField k)) from
          cmpPhi τ ι hF h) y) = (h : AbsoluteGaloisGroup Lp) (ι y) :=
  ι_fixConjHom _ ι hF _ y

omit [CharZero Lp] in
/-- **`cmpPhi` is surjective** when `ι` carries `K_w` onto `L(τ √k)`. PROVED. -/
theorem cmpPhi_surjective
    (hF' : ∀ z ∈ IntermediateField.adjoin Lp {τ (sqrtK k)},
      ∃ y : w.adicCompletion (QuadraticField k),
        ι (algebraMap _ (AlgebraicClosure (w.adicCompletion (QuadraticField k))) y) = z) :
    Function.Surjective (cmpPhi τ ι hF) := by
  intro σ
  obtain ⟨h, rfl⟩ := fixConjHom_surjective _ ι hF hF' σ
  have hmem : (h : AbsoluteGaloisGroup Lp) ∈ decomp (sqrtK k) τ := by
    rw [decomp_eq_fixingAdjoin]
    exact h.2
  exact ⟨⟨h, hmem⟩, rfl⟩

/-! ### The point map -/

section Points

open scoped Classical

variable (E : WeierstrassCurve ℚ)

/-- The base change of `E_K` to `K_w` and then to `K̄_w` is the base change of `E` to `K̄_w`.
PROVED. -/
theorem baseChange_closure_eq :
    ((E.baseChange (QuadraticField k)).baseChange (w.adicCompletion (QuadraticField k))).baseChange
        (AlgebraicClosure (w.adicCompletion (QuadraticField k))) =
      E.baseChange (AlgebraicClosure (w.adicCompletion (QuadraticField k))) := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact map_rat_eq E _ _

/-- The base change of `E` to `Lˢ` is the base change of `E_{ℚ_p}` to `Lˢ`. PROVED. -/
theorem baseChange_sep_eq :
    E.baseChange (SeparableClosure Lp) =
      (E.baseChange Lp).baseChange (SeparableClosure Lp) := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact map_rat_eq E _ _

/-- **The point map `ψ : E(K̄_w) → E(Lˢ)` along `ι`.** Kind: definition. -/
def cmpPsi : PtAlg (w.adicCompletion (QuadraticField k))
      ((E.baseChange (QuadraticField k)).baseChange (w.adicCompletion (QuadraticField k))) →+
    (E.baseChange Lp).PointCoeff :=
  (E.baseChange Lp).pointCoeffEquiv.toAddMonoidHom.comp
    ((ptTransport ι E (baseChange_closure_eq E) (baseChange_sep_eq (Lp := Lp) E)).comp
      (ptEquiv _ _).symm.toAddMonoidHom)

/-- `cmpPsi` on coordinates. PROVED. -/
theorem cmpPsi_some {x y : AlgebraicClosure (w.adicCompletion (QuadraticField k))}
    (hxy : (((E.baseChange (QuadraticField k)).baseChange
      (w.adicCompletion (QuadraticField k))).baseChange
        (AlgebraicClosure (w.adicCompletion (QuadraticField k)))).toAffine.Nonsingular x y) :
    cmpPsi ι E (ptEquiv _ _ (.some x y hxy)) =
      (E.baseChange Lp).pointCoeffEquiv (.some (ι x) (ι y)
        (ptTransport_nonsingular ι E (baseChange_closure_eq E) (baseChange_sep_eq (Lp := Lp) E) hxy)) := by
  exact congrArg (E.baseChange Lp).pointCoeffEquiv (ptTransport_some ι E (baseChange_closure_eq E)
    (baseChange_sep_eq (Lp := Lp) E) hxy)

/-- **`cmpPsi` is bijective.** PROVED. -/
theorem cmpPsi_bijective : Function.Bijective (cmpPsi ι E) := by
  have hb := ptTransport_bijective ι E (baseChange_closure_eq (w := w) E)
    (baseChange_sep_eq (Lp := Lp) E)
  exact (E.baseChange Lp).pointCoeffEquiv.bijective.comp
    (hb.comp (ptEquiv _ _).symm.bijective)

/-- **`cmpPsi` is equivariant along `cmpPhi`**: `ψ (φ h • P) = h • ψ P`. PROVED. -/
theorem cmpPsi_smul (h : decomp (sqrtK k) τ)
    (P : PtAlg (w.adicCompletion (QuadraticField k))
      ((E.baseChange (QuadraticField k)).baseChange (w.adicCompletion (QuadraticField k)))) :
    cmpPsi ι E (cmpPhi τ ι hF h • P) = h • cmpPsi ι E P := by
  obtain ⟨Q, rfl⟩ := (ptEquiv _ _).surjective P
  rcases Q with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, map_zero, smul_zero, map_zero, smul_zero]
  · rw [smul_ptEquiv, Affine.Point.map_some, cmpPsi_some, cmpPsi_some]
    exact congrArg _ (some_eq_some (ι_cmpPhi τ ι hF h x) (ι_cmpPhi τ ι hF h y) _ _)

omit [CharZero Lp] in
/-- **`τ` on the coefficient modules, on coordinates**: the base change of points along
`τ : ℚˢ → Lˢ` maps the point `(x, y)` to `(τ x, τ y)`. PROVED. -/
theorem pointCoeffBaseChange_some {x y : SeparableClosure ℚ}
    (hxy : (E.baseChange (SeparableClosure ℚ)).toAffine.Nonsingular x y) {a b : SeparableClosure Lp}
    (hab : ((E.baseChange Lp).baseChange (SeparableClosure Lp)).toAffine.Nonsingular a b)
    (ha : τ x = a) (hb : τ y = b) :
    E.pointCoeffBaseChange τ (E.pointCoeffEquiv (.some x y hxy)) =
      (E.baseChange Lp).pointCoeffEquiv (.some a b hab) := by
  subst ha hb
  simp only [WeierstrassCurve.pointCoeffBaseChange, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, Affine.Point.map_some]
  congr 1

end Points

/-! ### The conjugating element -/

section Conj

variable (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))
  (hK : ∀ x : QuadraticField k,
    ι (algebraMap (w.adicCompletion (QuadraticField k))
      (AlgebraicClosure (w.adicCompletion (QuadraticField k)))
        (algebraMap (QuadraticField k) (w.adicCompletion (QuadraticField k)) x)) =
      τ (x : SeparableClosure ℚ))

include hK in
omit [CharZero Lp] in
/-- **Two `K`-embeddings of `K_S` differ by `G_{K,S}`**: the embedding through `K̄_w` and `ι`
and the embedding through `ℚˢ` and `τ` agree on `K`, and `K_S / K` is normal, so
`ι ∘ embS ∘ g = τ ∘ kcEmb` for some `g ∈ G_{K,S}`. PROVED. -/
theorem exists_cmpG : ∃ g : GKS (QuadraticField k) S, ∀ x : KS (QuadraticField k) S,
    ι (embS (QuadraticField k) S w (galS _ S g x)) = τ (kcEmb k S x) := by
  let _ : Algebra (QuadraticField k) (SeparableClosure Lp) :=
    ((τ : SeparableClosure ℚ →+* SeparableClosure Lp).comp
      (algebraMap (QuadraticField k) (SeparableClosure ℚ))).toAlgebra
  let θ : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure Lp :=
    { (ι : AlgebraicClosure (w.adicCompletion (QuadraticField k)) →+* SeparableClosure Lp).comp
        (embS (QuadraticField k) S w).toRingHom with
      commutes' := fun c => by
        change ι (embS (QuadraticField k) S w (algebraMap _ _ c)) =
          τ (algebraMap (QuadraticField k) (SeparableClosure ℚ) c)
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (QuadraticField k)
          (w.adicCompletion (QuadraticField k))
          (AlgebraicClosure (w.adicCompletion (QuadraticField k))), hK]
        rfl }
  let ν : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure Lp :=
    { (τ : SeparableClosure ℚ →+* SeparableClosure Lp).comp (kcEmb k S).toRingHom with
      commutes' := fun c => by
        change τ (kcEmb k S (algebraMap _ _ c)) =
          τ (algebraMap (QuadraticField k) (SeparableClosure ℚ) c)
        rw [AlgHom.commutes] }
  obtain ⟨σ, hσ⟩ := AlgHom.exists_comp_eq_of_normal θ ν
  exact ⟨σ, fun x => DFunLike.congr_fun hσ x⟩

variable {S}

omit [CharZero Lp] in
/-- **`locMap ∘ φ` is `ρ = kcGal ∘ decompHom` conjugated by `g`.** PROVED. -/
theorem cmp_locMap {g : GKS (QuadraticField k) S}
    (hg : ∀ x : KS (QuadraticField k) S,
      ι (embS (QuadraticField k) S w (galS _ S g x)) = τ (kcEmb k S x))
    (h : decomp (sqrtK k) τ) :
    locMap (QuadraticField k) S w (cmpPhi τ ι hF h) * g =
      g * kcGal k S (decompHom (sqrtK k) τ h) := by
  have hinj : Function.Injective fun x : KS (QuadraticField k) S =>
      ι (embS (QuadraticField k) S w x) :=
    ι.injective.comp (embS (QuadraticField k) S w).toRingHom.injective
  refine (show ∀ a b : GKS (QuadraticField k) S,
    (∀ x, galS _ S a x = galS _ S b x) → a = b from fun a b hab => AlgEquiv.ext hab) _ _
      fun x => hinj ?_
  change ι (embS (QuadraticField k) S w (galS _ S (locMap (QuadraticField k) S w
      (cmpPhi τ ι hF h)) (galS _ S g x))) =
    ι (embS (QuadraticField k) S w (galS _ S g (galS _ S (kcGal k S (decompHom (sqrtK k) τ h)) x)))
  rw [embS_locMap, hg]
  refine (ι_cmpPhi τ ι hF h _).trans ?_
  rw [hg, kcEmb_kcGal, coe_decompHom, absoluteGaloisGroupMap_commutes]

/-- **The two point maps agree up to `g`**: `ψ (compPt (g P)) = τ (kcPt P)` on `E(K_S)`.
PROVED. -/
theorem cmp_compPt (E : WeierstrassCurve ℚ) {g : GKS (QuadraticField k) S}
    (hg : ∀ x : KS (QuadraticField k) S,
      ι (embS (QuadraticField k) S w (galS _ S g x)) = τ (kcEmb k S x))
    (Q : Pt (QuadraticField k) S (E.baseChange (QuadraticField k))) :
    cmpPsi ι E (compPt (E.baseChange (QuadraticField k)) w
        (Affine.Point.map (galS _ S g).toAlgHom Q)) =
      E.pointCoeffBaseChange τ (kcPt k S E Q) := by
  rcases Q with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero, map_zero]
  · rw [Affine.Point.map_some, compPt_some, kcPt_some]
    exact (cmpPsi_some ι E _).trans
      (pointCoeffBaseChange_some τ E _ _ (hg x).symm (hg y).symm).symm

end Conj

end ZInQ.Contrib.OneProof.Ms7E12
