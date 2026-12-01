import ZInQKernel.Contrib.OneProof.K16GapAInstance

/-! # Gap A: the decomposition group acting on the strict henselization

At a deleted odd place, with `R = O_v`, `Rʰ = katoOddPlaceHensel K v`, `Rˢʰ = katoOddPlaceStrict K v Ω`
(embedded in `Ω'`), an element `g` of the decomposition group `D` preserves `Rˢʰ ⊆ Ω'` and acts on
it as the functorial map of the strict henselization along its residue automorphism
`ḡ ∈ Gal(Ω/κ)`.

* `katoGapA_decomp_algebraMap_strict`: `g (x) = mapRingHom ḡ (x)` for `x ∈ Rˢʰ`, inside `Ω'`.
* `katoGapAHensAlgebra`: `Rʰ` acts on `Ω` through `Rʰ → κ → Ω`.
* `katoGapA_strictIterated_mapRingHom`: the identification `(Rʰ)ˢʰ ≅ Rˢʰ` intertwines the
  functorial maps along `ḡ`.
* `katoGapA_decomp_algebraMap_iterated`: the combination, on `(Rʰ)ˢʰ`, with `ḡ` written through
  `katoGapAQuotientEquiv`.

All three are uniqueness statements for maps out of a strict henselization into a ring that is
local at a point (`iterStrictHens_ringHom_ext`, `strictHenselization_ringHom_ext`).
-/

open IsLocalRing NumberField StrictHenselization

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.KatoSupport

section Place

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- The residue automorphism `ḡ ∈ Gal(Ω/κ)` as an `R`-algebra map. -/
abbrev katoGapAResidueAlgHom (g : katoOddPlaceD K v Ω Ω') : Ω →ₐ[katoOddPlaceLocalRing K v] Ω :=
  ((StrictHenselizationGalois.residueGalHom (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω' g :
      Ω ≃ₐ[ResidueField (katoOddPlaceLocalRing K v)] Ω) : Ω →ₐ[ResidueField (katoOddPlaceLocalRing K v)] Ω).restrictScalars
    (katoOddPlaceLocalRing K v)

/-- `R` acts on the valuation ring `O_{Ω'}` through `Rˢʰ`. -/
abbrev katoGapAOAlgebra :
    Algebra (katoOddPlaceLocalRing K v) (StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω') :=
  ((StrictHenselizationGalois.toO (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω').comp
      (algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω))).toAlgebra

/-- **The decomposition group acts on `Rˢʰ` through its residue automorphism.** -/
theorem katoGapA_decomp_algebraMap_strict (g : katoOddPlaceD K v Ω Ω')
    (x : katoOddPlaceStrict K v Ω) :
    (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (algebraMap _ Ω' x) =
      algebraMap _ Ω' (mapRingHom (katoGapAResidueAlgHom K v Ω Ω' g) x) := by
  let _ := katoGapAOAlgebra K v Ω Ω'
  let O := StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  let toO := StrictHenselizationGalois.toO (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  let F₁ : katoOddPlaceStrict K v Ω →+* O := (MulSemiringAction.toRingHom _ O g).comp toO
  let F₂ : katoOddPlaceStrict K v Ω →+* O := toO.comp (mapRingHom (katoGapAResidueAlgHom K v Ω Ω' g))
  have key : F₁ = F₂ := by
    apply iterStrictHens_ringHom_ext (A := katoOddPlaceLocalRing K v)
      ((StrictHenselizationGalois.residueEmb (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω').comp
        (katoGapAResidueAlgHom K v Ω Ω' g).toRingHom) (residue O)
      (fun t ht => (residue_ne_zero_iff_isUnit t).mp ht)
    · intro a
      apply Subtype.ext
      change (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (algebraMap (katoOddPlaceStrict K v Ω) Ω'
          (algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω) a)) =
        algebraMap (katoOddPlaceStrict K v Ω) Ω'
          (algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω) a)
      rw [StrictHenselizationGalois.algebraMap_algebraMap (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
      exact AlgEquiv.commutes _ _
    · intro a
      change toO (mapRingHom _ (algebraMap _ _ a)) = toO (algebraMap _ _ a)
      rw [mapRingHom_algebraMap]
    · intro y
      change residue O (g • toO y) = _
      rw [← StrictHenselizationGalois.residueEmb_residueGalHom_toK]
      rfl
    · intro y
      change residue O (toO (mapRingHom _ y)) = _
      rw [← StrictHenselizationGalois.residueEmb_toK, toK_mapRingHom]
      rfl
  have := congrArg (fun f : katoOddPlaceStrict K v Ω →+* O => (f x : Ω')) key
  exact this

/-- `Rʰ` acts on `Ω` through `Rʰ → κ → Ω`. -/
abbrev katoGapAHensAlgebra : Algebra (katoOddPlaceHensel K v) Ω :=
  ((algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω).comp
    (toK : katoOddPlaceHensel K v →+* ResidueField (katoOddPlaceLocalRing K v))).toAlgebra

attribute [local instance] katoGapAHensAlgebra

omit [NumberField K] [NeZero M] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
theorem katoGapAHens_hpt (x : katoOddPlaceHensel K v) :
    algebraMap (katoOddPlaceHensel K v) Ω x =
      algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω (toK x) := rfl

/-- The residue automorphism `ḡ` as an `Rʰ`-algebra map (it fixes the image of `κ`). -/
abbrev katoGapAHensResidueAlgHom (g : katoOddPlaceD K v Ω Ω') :
    Ω →ₐ[katoOddPlaceHensel K v] Ω :=
  { (katoGapAResidueAlgHom K v Ω Ω' g).toRingHom with
    commutes' := fun x => AlgEquiv.commutes (StrictHenselizationGalois.residueGalHom
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω' g) (toK x) }

/-- `ḡ` is the image of `g` under `katoGapAQuotientEquiv`. -/
theorem katoGapAQuotientEquiv_mk_apply [IsSepClosed Ω]
    [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]
    (g : katoOddPlaceD K v Ω Ω') (z : Ω) :
    katoGapAQuotientEquiv K v Ω Ω' (QuotientGroup.mk g) z = katoGapAHensResidueAlgHom K v Ω Ω' g z :=
  rfl

theorem katoGapAHensResidueAlgHom_apply (g : katoOddPlaceD K v Ω Ω') (z : Ω) :
    katoGapAHensResidueAlgHom K v Ω Ω' g z = katoGapAResidueAlgHom K v Ω Ω' g z := rfl

/-- The functorial map along `ḡ` fixes the image of `Rʰ` in `Rˢʰ`. -/
theorem katoGapA_mapRingHom_strictHensMap (g : katoOddPlaceD K v Ω Ω')
    (x : katoOddPlaceHensel K v) :
    mapRingHom (katoGapAResidueAlgHom K v Ω Ω' g)
        (strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω x) =
      strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω x := by
  have key : (mapRingHom (katoGapAResidueAlgHom K v Ω Ω' g)).comp
      (strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω) =
      strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω := by
    apply iterStrictHens_ringHom_ext (A := katoOddPlaceLocalRing K v)
      (algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω) toK
      (fun _ ht => isUnit_of_toK_ne_zero ht)
    · intro a
      rw [RingHom.comp_apply, strictHensMap_algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω,
        mapRingHom_algebraMap]
    · intro a
      rw [strictHensMap_algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω]
    · intro y
      rw [RingHom.comp_apply, toK_mapRingHom,
        toK_strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω]
      exact AlgEquiv.commutes (StrictHenselizationGalois.residueGalHom
        (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω' g) (toK y)
    · intro y
      rw [toK_strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  exact congrArg (fun f : katoOddPlaceHensel K v →+* katoOddPlaceStrict K v Ω => f x) key

/-- **`(Rʰ)ˢʰ ≅ Rˢʰ` intertwines the functorial maps along `ḡ`.** -/
theorem katoGapA_strictIterated_mapRingHom (g : katoOddPlaceD K v Ω Ω')
    (y : StrictHenselization (katoOddPlaceHensel K v) Ω) :
    strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω (katoGapAHens_hpt K v Ω)
        (mapRingHom (katoGapAHensResidueAlgHom K v Ω Ω' g) y) =
      mapRingHom (katoGapAResidueAlgHom K v Ω Ω' g)
        (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω (katoGapAHens_hpt K v Ω) y) := by
  let _ : Algebra (katoOddPlaceHensel K v) (katoOddPlaceStrict K v Ω) :=
    (strictHensMap (ResidueField (katoOddPlaceLocalRing K v)) Ω).toAlgebra
  have key : (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω
      (katoGapAHens_hpt K v Ω)).toRingHom.comp (mapRingHom (katoGapAHensResidueAlgHom K v Ω Ω' g)) =
      (mapRingHom (katoGapAResidueAlgHom K v Ω Ω' g)).comp
        (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω
          (katoGapAHens_hpt K v Ω)).toRingHom := by
    apply iterStrictHens_ringHom_ext (A := katoOddPlaceHensel K v)
      (katoGapAResidueAlgHom K v Ω Ω' g).toRingHom toK
      (fun _ ht => isUnit_of_toK_ne_zero ht)
    · intro a
      change strictIteratedEquiv _ Ω _ (mapRingHom _ (algebraMap _ _ a)) = _
      rw [mapRingHom_algebraMap, strictIteratedEquiv_algebraMap]
      rfl
    · intro a
      change mapRingHom _ (strictIteratedEquiv _ Ω _ (algebraMap _ _ a)) = _
      rw [strictIteratedEquiv_algebraMap, katoGapA_mapRingHom_strictHensMap]
      rfl
    · intro y
      change toK (strictIteratedEquiv _ Ω _ (mapRingHom _ y)) = _
      rw [toK_strictIteratedEquiv, toK_mapRingHom]
      rfl
    · intro y
      change toK (mapRingHom _ (strictIteratedEquiv _ Ω _ y)) = _
      rw [toK_mapRingHom, toK_strictIteratedEquiv]
      rfl
  exact congrArg (fun f : StrictHenselization (katoOddPlaceHensel K v) Ω →+*
    katoOddPlaceStrict K v Ω => f y) key

/-- **The decomposition group on `(Rʰ)ˢʰ ⊆ Ω'`.** For `g ∈ D` and `y ∈ (Rʰ)ˢʰ`, embedded in `Ω'`
through `(Rʰ)ˢʰ ≅ Rˢʰ`, `g y` is the image of the functorial map along `katoGapAQuotientEquiv ḡ`. -/
theorem katoGapA_decomp_algebraMap_iterated (g : katoOddPlaceD K v Ω Ω')
    (y : StrictHenselization (katoOddPlaceHensel K v) Ω) :
    (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (algebraMap _ Ω' (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω
          (katoGapAHens_hpt K v Ω) y)) =
      algebraMap _ Ω' (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω
        (katoGapAHens_hpt K v Ω) (mapRingHom (katoGapAHensResidueAlgHom K v Ω Ω' g) y)) := by
  rw [katoGapA_decomp_algebraMap_strict, katoGapA_strictIterated_mapRingHom]

end Place

end ZInQ.Manuscript.RC.KatoSupport
