import ZInQKernel.Contrib.OneProof.StrictHenselizationResidueGaloisSurjective

/-!
# T3, step 3: `Gal(Ω/Kʰ)` is the decomposition group

Setting as in `StrictHenselizationResidueGalois`.  Let `Rʰ = StrictHenselization R κ` (the
colimit over pointed étale neighbourhoods with a `κ`-rational point, i.e. the henselization of
`R`; it is a henselian DVR by the supplier's general results) and let `Kʰ` be a fraction field
of `Rʰ`, embedded in `Ω` compatibly with the canonical map `Rʰ → Rˢʰ`.

* **Functoriality in the field** (Stacks, Lemma 10.155.10, tag 04GU, with `R = S`, applied to
  `κ ⊆ κˢ`).  An `A`-algebra map `ψ : K → K'` pushes pointed étale neighbourhoods forward,
  `(B, p) ↦ (B, ψ ∘ p)` (`StrictHenselization.Nbhd.pushPt`), and induces a local ring map
  `StrictHenselization.mapRingHom ψ : A^{h}_K → A^{h}_{K'}` with `toK ∘ mapRingHom ψ = ψ ∘ toK`.
  For `ψ : κ → κˢ` this is `henselizationToSh : Rʰ → Rˢʰ`.
* **`O_Ω` is also the integral closure of `Rʰ`** (`isIntegral_henselization_of_mem`).  The
  integral closure `C` of the henselian DVR `Rʰ` in the Galois extension `Ω / Kʰ` is a valuation
  subring (`HenselianIntegralClosure.valuationSubring`) contained in `O_Ω`.  If `x ∈ O_Ω \ C`,
  then `x⁻¹` lies in the maximal ideal of `C`; but the contraction of the maximal ideal of `O_Ω`
  to `C` is a prime lying over the maximal ideal of `Rʰ` (all maps are local), hence maximal
  since `C` is integral over `Rʰ` (going-up, `Ideal.isMaximal_of_isIntegral_of_isMaximal_comap`),
  hence the maximal ideal of `C`; so `x⁻¹` is a non-unit of `O_Ω`, a contradiction.
* **`Gal(Ω/Kʰ) ⊆ D`**: an automorphism fixing `Kʰ` preserves the integral closure of `Rʰ`.
* **`D ⊆ Gal(Ω/Kʰ)`**: for `g ∈ D` and a `κ`-pointed étale neighbourhood `B`, the maps
  `B → Rˢʰ → O_Ω` and `g ∘ (B → O_Ω)` agree on `R` and modulo the maximal ideal (the residue of
  an element of `B` is the image of its value in `κ`, which `g` fixes since `g` is `K₀`-linear),
  so they are equal because `B` is unramified over `R` (`FormallyUnramifiedResidueExt.ringHom_eq`).
  Hence `g` fixes `Rʰ`, so `Kʰ = Frac Rʰ`.

Main results: `range_restrictScalarsHom_eq_decomp` (`Gal(Ω/Kʰ) = D` inside `Gal(Ω/K₀)`),
`galContinuousMulEquivDecomp` (topological group isomorphism `Gal(Ω/Kʰ) ≃ₜ* D`), and the
compatible residue map `henselizationResidueHom : Gal(Ω/Kʰ) →* Gal(κˢ/κ)` (continuous,
surjective, kernel = image of `Gal(Ω/Kˢʰ)`), with
`quotientKerHenselizationResidueHom : Gal(Ω/Kʰ) ⧸ ker ≃ₜ* Gal(κˢ/κ)`.

References.  Stacks, Section 58.13, tag 0BSD (the tower `A ⊂ Aʰ ⊂ Aˢʰ`, `K ⊂ Kʰ ⊂ Kˢʰ` and
diagram 58.13.0.1, where `π₁(Uʰ) = Gal(K^{sep}/Kʰ)` maps onto the decomposition group), and
Lemma 58.13.1, tag 0BSW (that diagram translates into `I → D → Gal(K^{sep}/K)`).  Henselization:
Stacks, Definition 10.155.3, tag 04GQ (the colimit over `κ`-pointed étale neighbourhoods), and
Lemma 10.155.10, tag 04GU.  Incomparability in integral extensions: Stacks, Lemma 10.36.20,
tag 00GT (we use Mathlib's `Ideal.isMaximal_of_isIntegral_of_isMaximal_comap`).  Classical
sources: Serre, *Local Fields*, Ch. I, §7, and Neukirch, *Algebraic Number Theory*, Ch. II, §9,
both cited by section only.
-/

universe u v

open IsLocalRing Topology CategoryTheory Limits
open scoped Pointwise

noncomputable section

namespace StrictHenselization

variable {A : Type u} [CommRing A] {K K' : Type u} [Field K] [Field K'] [Algebra A K]
  [Algebra A K']

namespace Nbhd

/-- Pushing the geometric point of a neighbourhood forward along `ψ : K → K'`. -/
def pushPt (ψ : K →ₐ[A] K') (X : Nbhd A K) : Nbhd A K' :=
  ⟨X.n, X.I, X.etale, ψ.comp X.pt⟩

/-- Pushing forward is functorial. -/
def pushPtHom (ψ : K →ₐ[A] K') {X Y : Nbhd A K} (f : X ⟶ Y) : pushPt ψ X ⟶ pushPt ψ Y :=
  ⟨f.1, by
    change (ψ.comp Y.pt).comp f.1 = ψ.comp X.pt
    rw [AlgHom.comp_assoc, f.2]⟩

end Nbhd

/-- The cocone on the neighbourhood diagram of `K` given by the pushed-forward canonical maps. -/
def pushCocone (ψ : K →ₐ[A] K') : Cocone (Nbhd.diagram (A := A) (K := K)) where
  pt := CommRingCat.of (StrictHenselization A K')
  ι :=
    { app X := CommRingCat.ofHom (ι (Nbhd.pushPt ψ X))
      naturality X Y f := by
        ext x
        exact ι_comp (Nbhd.pushPtHom ψ f) x }

/-- Functoriality of the (strict) henselization in the field (Stacks, Lemma 10.155.10,
tag 04GU, with `R = S`). -/
def mapRingHom (ψ : K →ₐ[A] K') : StrictHenselization A K →+* StrictHenselization A K' :=
  (colimit.desc (Nbhd.diagram (A := A) (K := K)) (pushCocone ψ)).hom

theorem mapRingHom_ι (ψ : K →ₐ[A] K') (X : Nbhd A K) (b : X.Ring) :
    mapRingHom ψ (ι X b) = ι (Nbhd.pushPt ψ X) b := by
  have := colimit.ι_desc (pushCocone ψ) X
  exact congrArg (fun f => f.hom b) this

theorem toK_mapRingHom (ψ : K →ₐ[A] K') (x : StrictHenselization A K) :
    toK (mapRingHom ψ x) = ψ (toK x) := by
  obtain ⟨X, b, rfl⟩ := exists_rep x
  rw [mapRingHom_ι]
  exact (toK_ι (Nbhd.pushPt ψ X) b).trans (congrArg ψ (toK_ι X b).symm)

theorem mapRingHom_algebraMap (ψ : K →ₐ[A] K') (a : A) :
    mapRingHom ψ (algebraMap A (StrictHenselization A K) a) =
      algebraMap A (StrictHenselization A K') a := by
  rw [← ι_algebraMap Nbhd.base a, mapRingHom_ι]
  exact ι_algebraMap (Nbhd.pushPt ψ Nbhd.base) a

/-- `mapRingHom ψ` is a local homomorphism. -/
theorem isLocalHom_mapRingHom (ψ : K →ₐ[A] K') : IsLocalHom (mapRingHom ψ) := by
  refine ⟨fun x hx => ?_⟩
  rw [isUnit_iff_toK_ne_zero] at hx ⊢
  rw [toK_mapRingHom] at hx
  intro h
  apply hx
  rw [h, map_zero]

end StrictHenselization

namespace StrictHenselizationGalois

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (κs : Type u) [Field κs] [Algebra R κs] [Algebra (ResidueField R) κs]
  [IsScalarTower R (ResidueField R) κs] [IsSepClosure (ResidueField R) κs]
  (K₀ : Type v) [Field K₀] [Algebra R K₀]
  (Ksh : Type v) [Field Ksh] [Algebra (StrictHenselization R κs) Ksh]
  [IsFractionRing (StrictHenselization R κs) Ksh]
  [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh]
  [Algebra K₀ Ksh] [IsScalarTower R K₀ Ksh]
  (Ω : Type*) [Field Ω] [Algebra Ksh Ω] [IsSepClosure Ksh Ω] [Algebra K₀ Ω]
  [IsScalarTower K₀ Ksh Ω] [Algebra (StrictHenselization R κs) Ω]
  [IsScalarTower (StrictHenselization R κs) Ksh Ω]

open StrictHenselization

/-- The henselization `Rʰ = StrictHenselization R κ` (rational geometric point). -/
abbrev henselization : Type u := StrictHenselization R (ResidueField R)

/-- The canonical map `Rʰ → Rˢʰ` induced by `κ ⊆ κˢ`. -/
def henselizationToSh : henselization R →+* StrictHenselization R κs :=
  mapRingHom (IsScalarTower.toAlgHom R (ResidueField R) κs)

instance isLocalHom_henselizationToSh : IsLocalHom (henselizationToSh R κs) :=
  isLocalHom_mapRingHom _

omit [IsSepClosure (ResidueField R) κs] in
theorem henselizationToSh_algebraMap (r : R) :
    henselizationToSh R κs (algebraMap R (henselization R) r) =
      algebraMap R (StrictHenselization R κs) r :=
  mapRingHom_algebraMap _ r

omit [IsSepClosure (ResidueField R) κs] in
theorem toK_henselizationToSh (a : henselization R) :
    toK (henselizationToSh R κs a) = algebraMap (ResidueField R) κs (toK a) :=
  toK_mapRingHom _ a

variable (Kh : Type*) [Field Kh] [Algebra (henselization R) Kh]
  [IsFractionRing (henselization R) Kh] [Algebra K₀ Kh] [Algebra Kh Ω] [IsScalarTower K₀ Kh Ω]
  [Algebra (henselization R) Ω] [IsScalarTower (henselization R) Kh Ω]

include R κs K₀ Ksh in
omit [Algebra (henselization R) Kh] [IsFractionRing (henselization R) Kh]
  [Algebra (henselization R) Ω] [IsScalarTower (henselization R) Kh Ω] in
omit [IsDomain R] [IsDiscreteValuationRing R] [Algebra (ResidueField R) κs] [IsScalarTower R (ResidueField R) κs] [IsSepClosure (ResidueField R) κs] [Algebra (StrictHenselization R κs) Ω] [IsScalarTower (StrictHenselization R κs) Ksh Ω] in
/-- `Ω` is a separable closure of `Kʰ`. -/
theorem isSepClosure_henselization : IsSepClosure Kh Ω := by
  have : IsSepClosure K₀ Ω := isSepClosure R κs K₀ Ksh Ω
  have : Algebra.IsSeparable K₀ Ω := IsSepClosure.separable
  have : Algebra.IsSeparable Kh Ω := Algebra.isSeparable_tower_top_of_isSeparable K₀ Kh Ω
  exact ⟨IsSepClosure.sep_closed K₀, this⟩

omit [IsFractionRing (henselization R) Kh] in
omit [IsSepClosure (ResidueField R) κs] [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] in
/-- Elements of `Ω` integral over `Rʰ` lie in `O_Ω`. -/
theorem mem_of_isIntegral_henselization
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a))
    {x : Ω} (hx : IsIntegral (henselization R) x) :
    x ∈ integralClosureValuationSubring R κs Ksh Ω := by
  have h : (algebraMap (StrictHenselization R κs) Ω).comp (henselizationToSh R κs) =
      (RingHom.id Ω).comp (algebraMap (henselization R) Ω) :=
    RingHom.ext fun a => (hj a).symm
  exact IsIntegral.map_of_comp_eq _ _ h hx

include K₀ Kh in
omit [IsSepClosure (ResidueField R) κs] in
/-- **`O_Ω` is the integral closure of `Rʰ` in `Ω`** (the other inclusion is
`mem_of_isIntegral_henselization`). -/
theorem isIntegral_henselization_of_mem
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a))
    {x : Ω} (hx : x ∈ integralClosureValuationSubring R κs Ksh Ω) :
    IsIntegral (henselization R) x := by
  have : IsSepClosure Kh Ω := isSepClosure_henselization R κs K₀ Ksh Ω Kh
  obtain ⟨C, hC⟩ : ∃ C : ValuationSubring Ω, ∀ y, y ∈ C ↔ IsIntegral (henselization R) y :=
    ⟨HenselianIntegralClosure.valuationSubring (henselization R) Kh Ω, fun _ => Iff.rfl⟩
  let O := integralClosureValuationSubring R κs Ksh Ω
  have hle : C ≤ O := fun y hy => mem_of_isIntegral_henselization R κs Ksh Ω hj ((hC y).mp hy)
  rcases C.mem_or_inv_mem x with h | h
  · exact (hC x).mp h
  · by_contra hxC'
    have hxC : x ∉ C := fun h' => hxC' ((hC x).mp h')
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hxC (C.zero_mem)
    let ιC : C →+* O := ValuationSubring.inclusion C O hle
    let f : henselization R →+* C :=
      (algebraMap (henselization R) Ω).codRestrict C (fun _ => (hC _).mpr isIntegral_algebraMap)
    have hf : f.IsIntegral := fun c => by
      obtain ⟨p, hpm, hp⟩ := (hC _).mp c.2
      refine ⟨p, hpm, ?_⟩
      apply Subtype.ext
      change C.subtype (Polynomial.eval₂ f c p) = 0
      rw [Polynomial.hom_eval₂]
      exact hp
    let P : Ideal C := (maximalIdeal O).comap ιC
    have hcomp : ιC.comp f = (toO R κs Ksh Ω).comp (henselizationToSh R κs) :=
      RingHom.ext fun a => Subtype.ext (hj a)
    have : IsLocalHom ((toO R κs Ksh Ω).comp (henselizationToSh R κs)) := by
      refine ⟨fun a ha => ?_⟩
      exact (isUnit_of_map_unit (henselizationToSh R κs) a
        (isUnit_of_map_unit (toO R κs Ksh Ω) _ ha))
    have hPcomap : P.comap f = maximalIdeal (henselization R) := by
      change ((maximalIdeal O).comap ιC).comap f = _
      rw [Ideal.comap_comap, hcomp]
      exact IsLocalRing.maximalIdeal_comap _
    have hPmax : P.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap f hf P
        (by rw [hPcomap]; exact maximalIdeal.isMaximal _)
    have hPeq : P = maximalIdeal C := IsLocalRing.eq_maximalIdeal hPmax
    have hy : (⟨x⁻¹, h⟩ : C) ∈ maximalIdeal C := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      apply hxC
      have hv' : x⁻¹ * (v : Ω) = 1 := congrArg Subtype.val hv
      have : (v : Ω) = x := by
        rw [← inv_inv x]
        exact eq_inv_of_mul_eq_one_right hv'
      rw [← this]
      exact v.2
    rw [← hPeq] at hy
    have hy' := (IsLocalRing.mem_maximalIdeal _).mp (Ideal.mem_comap.mp hy)
    apply hy'
    refine IsUnit.of_mul_eq_one (⟨x, hx⟩ : O) ?_
    apply Subtype.ext
    change x⁻¹ * x = 1
    exact inv_mul_cancel₀ hx0

omit [IsSepClosure (ResidueField R) κs] in
/-- **`Gal(Ω/Kʰ) ⊆ D`.** -/
theorem restrictScalarsHom_mem_decomp
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a))
    (τ : Gal(Ω/Kh)) :
    AlgEquiv.restrictScalarsHom K₀ τ ∈ decomp R κs K₀ Ksh Ω := by
  have hτ : ∀ (e : Gal(Ω/Kh)) (y : Ω), y ∈ integralClosureValuationSubring R κs Ksh Ω →
      e y ∈ integralClosureValuationSubring R κs Ksh Ω := fun e y hy =>
    mem_of_isIntegral_henselization R κs Ksh Ω hj
      ((isIntegral_henselization_of_mem R κs K₀ Ksh Ω Kh hj hy).map
        (e.toAlgHom.restrictScalars (henselization R)))
  rw [MulAction.mem_stabilizer_iff]
  ext x
  rw [ValuationSubring.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hτ τ y hy
  · intro hx
    refine ⟨τ.symm x, hτ τ.symm x hx, ?_⟩
    change τ (τ.symm x) = x
    exact τ.apply_symm_apply x

omit [Algebra (henselization R) Ω] in
/-- **`D` fixes `Rʰ`**: unramified-diagonal argument with `κ`-pointed neighbourhoods. -/
theorem fix_henselization_of_mem_decomp (g : decomp R κs K₀ Ksh Ω) (a : henselization R) :
    (g : Gal(Ω/K₀)) (algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a) := by
  obtain ⟨X, b, rfl⟩ := exists_rep a
  have hjX : henselizationToSh R κs (ι X b) =
      ι (Nbhd.pushPt (IsScalarTower.toAlgHom R (ResidueField R) κs) X) b :=
    mapRingHom_ι _ X b
  rw [hjX]
  set X' := Nbhd.pushPt (IsScalarTower.toAlgHom R (ResidueField R) κs) X
  let f := (toO R κs Ksh Ω).comp (ι X')
  let g' := (MulSemiringAction.toRingHom _ (integralClosureValuationSubring R κs Ksh Ω) g).comp f
  have hfg : f = g' := by
    refine FormallyUnramifiedResidueExt.ringHom_eq (R := R) f g' (fun r => ?_) (fun c => ?_)
    · apply Subtype.ext
      change algebraMap (StrictHenselization R κs) Ω (ι X' (algebraMap R X'.Ring r)) =
        (g : Gal(Ω/K₀)) (algebraMap (StrictHenselization R κs) Ω (ι X' (algebraMap R X'.Ring r)))
      rw [ι_algebraMap, algebraMap_algebraMap R κs K₀ Ksh Ω, AlgEquiv.commutes]
    · have hres : residue _ (f c) =
          residueEmb R κs Ksh Ω (algebraMap (ResidueField R) κs (X.pt c)) := by
        change residue _ (toO R κs Ksh Ω (ι X' c)) = _
        rw [← residueEmb_toK, toK_ι]
        rfl
      change residue _ (f c) = residue _ (g • f c)
      rw [ResidueField.residue_smul, hres]
      exact (smul_residueEmb_algebraMap_base R κs K₀ Ksh Ω g _).symm
  have := congrArg (fun φ => ((φ b : integralClosureValuationSubring R κs Ksh Ω) : Ω)) hfg
  exact this.symm

/-- **T3, step 3.** Inside `Gal(Ω/K₀)`, the subgroup `Gal(Ω/Kʰ)` (`Kʰ = Frac Rʰ`) is exactly the
decomposition group `D(O_Ω | K₀)`. -/
theorem range_restrictScalarsHom_eq_decomp
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) :
    (AlgEquiv.restrictScalarsHom K₀ : Gal(Ω/Kh) →* Gal(Ω/K₀)).range =
      decomp R κs K₀ Ksh Ω := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩
    exact restrictScalarsHom_mem_decomp R κs K₀ Ksh Ω Kh hj τ
  · intro hσ
    have hfix := fix_henselization_of_mem_decomp R κs K₀ Ksh Ω ⟨σ, hσ⟩
    refine ⟨{ σ.toRingEquiv with commutes' := fun k => ?_ }, AlgEquiv.ext fun _ => rfl⟩
    obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := henselization R) k
    change σ (algebraMap Kh Ω _) = _
    rw [map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, hj, hj]
    exact congrArg₂ (· / ·) (hfix a) (hfix s)

/-- **T3, step 3, topological form.** `Gal(Ω/Kʰ) ≃ₜ* D(O_Ω | K₀)` (Krull topology on the left,
subspace topology from `Gal(Ω/K₀)` on the right), via restriction. -/
def galContinuousMulEquivDecomp
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) :
    Gal(Ω/Kh) ≃ₜ* decomp R κs K₀ Ksh Ω :=
  have : IsSepClosure K₀ Ω := isSepClosure R κs K₀ Ksh Ω
  have : IsSepClosure Kh Ω := isSepClosure_henselization R κs K₀ Ksh Ω Kh
  (galContinuousMulEquivRange K₀ Kh Ω).trans
    (subgroupContinuousMulEquiv (range_restrictScalarsHom_eq_decomp R κs K₀ Ksh Ω Kh hj))

theorem galContinuousMulEquivDecomp_apply
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) (τ : Gal(Ω/Kh)) :
    ((galContinuousMulEquivDecomp R κs K₀ Ksh Ω Kh hj τ : decomp R κs K₀ Ksh Ω) : Gal(Ω/K₀)) =
      τ.restrictScalars K₀ :=
  rfl

/-- The residue map on `Gal(Ω/Kʰ)`: restriction to `D` followed by `residueGalHom`. -/
def henselizationResidueHom
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) :
    Gal(Ω/Kh) →* Gal(κs / ResidueField R) :=
  (residueGalHom R κs K₀ Ksh Ω).comp
    (galContinuousMulEquivDecomp R κs K₀ Ksh Ω Kh hj).toMulEquiv.toMonoidHom

theorem henselizationResidueHom_apply
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) (τ : Gal(Ω/Kh)) :
    henselizationResidueHom R κs K₀ Ksh Ω Kh hj τ =
      residueGalHom R κs K₀ Ksh Ω (galContinuousMulEquivDecomp R κs K₀ Ksh Ω Kh hj τ) :=
  rfl

theorem continuous_henselizationResidueHom
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) :
    Continuous (henselizationResidueHom R κs K₀ Ksh Ω Kh hj) := by
  have : IsSepClosure K₀ Ω := isSepClosure R κs K₀ Ksh Ω
  exact (continuous_residueGalHom R κs K₀ Ksh Ω).comp
    (galContinuousMulEquivDecomp R κs K₀ Ksh Ω Kh hj).continuous

/-- The kernel of the residue map on `Gal(Ω/Kʰ)` is the image of `Gal(Ω/Kˢʰ)`. -/
theorem henselizationResidueHom_eq_one_iff
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) (τ : Gal(Ω/Kh)) :
    henselizationResidueHom R κs K₀ Ksh Ω Kh hj τ = 1 ↔
      ∃ ρ : Gal(Ω/Ksh), ρ.restrictScalars K₀ = τ.restrictScalars K₀ := by
  rw [henselizationResidueHom_apply, residueGalHom_eq_one_iff]
  rfl

section Surjective

variable [IsFractionRing R K₀]

theorem henselizationResidueHom_surjective
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) :
    Function.Surjective (henselizationResidueHom R κs K₀ Ksh Ω Kh hj) :=
  (residueGalHom_surjective R κs K₀ Ksh Ω).comp
    (galContinuousMulEquivDecomp R κs K₀ Ksh Ω Kh hj).surjective

/-- A continuous surjective homomorphism from a compact group onto a Hausdorff group induces a
topological group isomorphism from the quotient by its kernel. -/
def quotientKerContinuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H]
    (f : G →* H) (hf : Continuous f) (hs : Function.Surjective f) : (G ⧸ f.ker) ≃ₜ* H :=
  have hc : Continuous (QuotientGroup.quotientKerEquivOfSurjective f hs) := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact hf
  { QuotientGroup.quotientKerEquivOfSurjective f hs with
    continuous_toFun := hc
    continuous_invFun :=
      (hc.homeoOfEquivCompactToT2
        (f := (QuotientGroup.quotientKerEquivOfSurjective f hs).toEquiv)).symm.continuous }

/-- **T3, step 3, quotient form.** `Gal(Ω/Kʰ) / (image of Gal(Ω/Kˢʰ)) ≃ₜ* Gal(κˢ/κ)`, where the
kernel is described by `henselizationResidueHom_eq_one_iff`. -/
def quotientKerHenselizationResidueHom
    (hj : ∀ a : henselization R, algebraMap (henselization R) Ω a =
      algebraMap (StrictHenselization R κs) Ω (henselizationToSh R κs a)) :
    (Gal(Ω/Kh) ⧸ (henselizationResidueHom R κs K₀ Ksh Ω Kh hj).ker) ≃ₜ*
      Gal(κs / ResidueField R) :=
  have : IsSepClosure Kh Ω := isSepClosure_henselization R κs K₀ Ksh Ω Kh
  have : T2Space Gal(κs / ResidueField R) := krullTopology_t2
  quotientKerContinuousMulEquiv _ (continuous_henselizationResidueHom R κs K₀ Ksh Ω Kh hj)
    (henselizationResidueHom_surjective R κs K₀ Ksh Ω Kh hj)

end Surjective

/-! ### Realization with `Kʰ = FractionRing Rʰ`

The hypotheses above are realized by the fraction field of `Rʰ` embedded in `Ω` through
`Rʰ → Rˢʰ → Ω`; for this we show that `Rʰ → Rˢʰ` is injective. -/

section Realization

omit [IsSepClosure (ResidueField R) κs] in
/-- `Rʰ → Rˢʰ` is injective (both are DVRs with the uniformizer of `R`, and the map is local). -/
theorem henselizationToSh_injective : Function.Injective (henselizationToSh R κs) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rcases eq_zero_or_associated hϖ x with h | ⟨n, u, hu⟩
  · exact h
  · exfalso
    have h1 := congrArg (henselizationToSh R κs) hu
    rw [map_mul, map_pow, henselizationToSh_algebraMap, hx] at h1
    have hU : IsUnit (henselizationToSh R κs (u : henselization R)) := u.isUnit.map _
    exact algebraMap_pow_ne_zero (K := κs) hϖ.ne_zero n (hU.mul_left_eq_zero.mp h1)

omit [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] in
include Ksh in
omit [IsSepClosure Ksh Ω] [Algebra (henselization R) Ω] in
omit [IsSepClosure (ResidueField R) κs] in
theorem henselizationToΩ_injective :
    Function.Injective
      ((algebraMap (StrictHenselization R κs) Ω).comp (henselizationToSh R κs)) := by
  have h1 : Function.Injective (algebraMap (StrictHenselization R κs) Ω) := by
    rw [IsScalarTower.algebraMap_eq (StrictHenselization R κs) Ksh Ω, RingHom.coe_comp]
    exact (algebraMap Ksh Ω).injective.comp
      (IsFractionRing.injective (StrictHenselization R κs) Ksh)
  rw [RingHom.coe_comp]
  exact h1.comp (henselizationToSh_injective R κs)

/-- `Rʰ`-algebra structure on `Ω` through `Rˢʰ` (not an instance). -/
abbrev henselizationAlgebra : Algebra (henselization R) Ω :=
  ((algebraMap (StrictHenselization R κs) Ω).comp (henselizationToSh R κs)).toAlgebra

/-- `Frac Rʰ`-algebra structure on `Ω` (not an instance). -/
abbrev fracHenselizationAlgebra : Algebra (FractionRing (henselization R)) Ω :=
  (IsFractionRing.lift (K := FractionRing (henselization R))
    (henselizationToΩ_injective R κs Ksh Ω)).toAlgebra

theorem base_injective :
    Function.Injective ((algebraMap (henselization R) (FractionRing (henselization R))).comp
      (algebraMap R (henselization R))) := by
  rw [RingHom.coe_comp]
  exact (IsFractionRing.injective (henselization R) _).comp algebraMap_injective

/-- `K₀`-algebra structure on `Frac Rʰ`, for `K₀ = Frac R` (not an instance). -/
abbrev baseFracAlgebra [IsFractionRing R K₀] : Algebra K₀ (FractionRing (henselization R)) :=
  (IsFractionRing.lift (A := R) (K := K₀) (base_injective R)).toAlgebra

variable [IsFractionRing R K₀]

omit [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] [Algebra (henselization R) Ω] in
omit [IsSepClosure Ksh Ω] in
omit [IsSepClosure (ResidueField R) κs] in
theorem isScalarTower_fracHenselization :
    letI := henselizationAlgebra R κs Ω
    letI := fracHenselizationAlgebra R κs Ksh Ω
    IsScalarTower (henselization R) (FractionRing (henselization R)) Ω :=
  letI := henselizationAlgebra R κs Ω
  letI := fracHenselizationAlgebra R κs Ksh Ω
  IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap _ a).symm

omit [IsSepClosure Ksh Ω] [Algebra (henselization R) Ω] in
omit [IsSepClosure (ResidueField R) κs] in
theorem isScalarTower_baseFrac :
    letI := fracHenselizationAlgebra R κs Ksh Ω
    letI := baseFracAlgebra R K₀
    IsScalarTower K₀ (FractionRing (henselization R)) Ω := by
  let := fracHenselizationAlgebra R κs Ksh Ω
  let := baseFracAlgebra R K₀
  have h : algebraMap K₀ Ω =
      (algebraMap (FractionRing (henselization R)) Ω).comp
        (algebraMap K₀ (FractionRing (henselization R))) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext r
    simp only [RingHom.comp_apply]
    rw [← algebraMap_algebraMap R κs K₀ Ksh Ω]
    change _ = IsFractionRing.lift _ (IsFractionRing.lift _ (algebraMap R K₀ r))
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, IsFractionRing.lift_algebraMap,
      RingHom.comp_apply, henselizationToSh_algebraMap]
  exact IsScalarTower.of_algebraMap_eq fun k => congrArg (fun φ => φ k) h

omit [Algebra (henselization R) Ω] in
/-- **T3, step 3, realized.** With `Kʰ = FractionRing Rʰ` embedded in `Ω` via
`Rʰ → Rˢʰ → Ω` (and `K₀ = Frac R → Kʰ`), `Gal(Ω/Kʰ) = D(O_Ω | K₀)` inside `Gal(Ω/K₀)`. -/
theorem range_restrictScalarsHom_eq_decomp_fractionRing :
    letI := fracHenselizationAlgebra R κs Ksh Ω
    letI := baseFracAlgebra R K₀
    haveI := isScalarTower_baseFrac R κs K₀ Ksh Ω
    (AlgEquiv.restrictScalarsHom K₀ :
        Gal(Ω/FractionRing (henselization R)) →* Gal(Ω/K₀)).range =
      decomp R κs K₀ Ksh Ω :=
  letI := henselizationAlgebra R κs Ω
  letI := fracHenselizationAlgebra R κs Ksh Ω
  letI := baseFracAlgebra R K₀
  haveI := isScalarTower_fracHenselization R κs Ksh Ω
  haveI := isScalarTower_baseFrac R κs K₀ Ksh Ω
  range_restrictScalarsHom_eq_decomp R κs K₀ Ksh Ω (FractionRing (henselization R)) fun _ => rfl

/-- **T3, step 3, realized, topological form.** `Gal(Ω/Frac Rʰ) ≃ₜ* D(O_Ω | K₀)`, by
restriction (`galContinuousMulEquivDecomp_apply`). -/
def galContinuousMulEquivDecompFractionRing :
    letI := fracHenselizationAlgebra R κs Ksh Ω
    Gal(Ω/FractionRing (henselization R)) ≃ₜ* decomp R κs K₀ Ksh Ω :=
  letI := henselizationAlgebra R κs Ω
  letI := fracHenselizationAlgebra R κs Ksh Ω
  letI := baseFracAlgebra R K₀
  haveI := isScalarTower_fracHenselization R κs Ksh Ω
  haveI := isScalarTower_baseFrac R κs K₀ Ksh Ω
  galContinuousMulEquivDecomp R κs K₀ Ksh Ω (FractionRing (henselization R)) fun _ => rfl

end Realization

end StrictHenselizationGalois
