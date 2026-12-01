import ZInQKernel.Contrib.OneProof.StrictHenselizationResidueGalois
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.FieldTheory.Galois.Profinite

/-!
# T3, step 2: `D / I ≅ Gal(κˢ/κ)` as topological groups

Setting as in `StrictHenselizationResidueGalois`, and moreover `K₀` is a fraction field of `R`.

* **Functoriality of `R^{sh}` in the geometric point** (Stacks, Lemma 10.155.10, tag 04GU, in the
  special case `R = S`, `φ ∈ Gal(κˢ/κ)`).  An `A`-algebra endomorphism `φ` of `K` acts on pointed
  étale neighbourhoods by `(B, p) ↦ (B, φ ∘ p)` (`StrictHenselization.Nbhd.twist`), and this
  induces a ring map `StrictHenselization.twistRingHom φ` of the colimit with
  `toK ∘ twistRingHom φ = φ ∘ toK` (`toK_twistRingHom`).  For `φ` an automorphism we get an
  `A`-algebra automorphism `StrictHenselization.twistAlgEquiv φ`.
* **Extension to `Ω`.**  This automorphism of `R^{sh}` extends to `Kˢʰ = Frac R^{sh}`, fixing
  `K₀ = Frac R`, and then to an automorphism of the normal extension `Ω / K₀`
  (`AlgEquiv.liftNormal`; Stacks, Lemma 9.15.7, tag 0BME).  The extension preserves the integral
  closure `O_Ω` of `R^{sh}` (so lies in the decomposition group `D`) and induces `φ` on `κˢ`.
  Hence `residueGalHom : D →* Gal(κˢ/κ)` is surjective (`residueGalHom_surjective`); this is the
  surjectivity of `D → Gal(κ(𝔪^{sh})/κ)` in Stacks, Lemma 58.13.1, tag 0BSW (compare Stacks,
  Lemma 15.112.10, tag 0BRK, for the surjectivity of `D → Aut(κ(𝔮)/κ(𝔭))`).
* **Topology.**  `D` is closed in the compact group `Gal(Ω/K₀)` (`isClosed_decompositionSubgroup`),
  so `D / I` is compact; `Gal(κˢ/κ)` is Hausdorff; so the continuous bijection
  `D / I → Gal(κˢ/κ)` is a homeomorphism (`quotientInertiaContinuousMulEquiv`).
* **Compatibility with T2.**  `residueGalHom g = 1` if and only if `g` comes from `Gal(Ω/Kˢʰ)`
  through `galContinuousMulEquivInertia` (`residueGalHom_eq_one_iff`).

Classical sources: Serre, *Local Fields*, Ch. I, §7, and Neukirch, *Algebraic Number Theory*,
Ch. II, §9 (both cited by section only; proposition numbers not checked against the books).
-/

universe u v

open IsLocalRing Topology CategoryTheory Limits
open scoped Pointwise

noncomputable section

namespace StrictHenselization

variable {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra A K]

namespace Nbhd

/-- Twisting the geometric point of a neighbourhood by an `A`-algebra endomorphism of `K`. -/
def twist (φ : K →ₐ[A] K) (X : Nbhd A K) : Nbhd A K :=
  ⟨X.n, X.I, X.etale, φ.comp X.pt⟩

/-- Twisting is functorial. -/
def twistHom (φ : K →ₐ[A] K) {X Y : Nbhd A K} (f : X ⟶ Y) : twist φ X ⟶ twist φ Y :=
  ⟨f.1, by
    change (φ.comp Y.pt).comp f.1 = φ.comp X.pt
    rw [AlgHom.comp_assoc, f.2]⟩

/-- Twisting by `φ` and then by a left inverse `ψ` of `φ` gives back the neighbourhood. -/
def homTwistTwist {φ ψ : K →ₐ[A] K} (h : ∀ x, ψ (φ x) = x) (X : Nbhd A K) :
    X ⟶ twist ψ (twist φ X) :=
  ⟨AlgHom.id A X.Ring, by
    ext b
    change ψ (φ (X.pt b)) = X.pt b
    exact h _⟩

end Nbhd

/-- The cocone on the neighbourhood diagram given by the twisted canonical maps. -/
def twistCocone (φ : K →ₐ[A] K) : Cocone (Nbhd.diagram (A := A) (K := K)) where
  pt := CommRingCat.of (StrictHenselization A K)
  ι :=
    { app X := CommRingCat.ofHom (ι (Nbhd.twist φ X))
      naturality X Y f := by
        ext x
        exact ι_comp (Nbhd.twistHom φ f) x }

/-- Functoriality of the strict henselization in the geometric point (Stacks, Lemma 10.155.10,
tag 04GU, with `R = S`): the ring map induced by an `A`-algebra endomorphism `φ` of `K`. -/
def twistRingHom (φ : K →ₐ[A] K) : StrictHenselization A K →+* StrictHenselization A K :=
  (colimit.desc (Nbhd.diagram (A := A) (K := K)) (twistCocone φ)).hom

theorem twistRingHom_ι (φ : K →ₐ[A] K) (X : Nbhd A K) (b : X.Ring) :
    twistRingHom φ (ι X b) = ι (Nbhd.twist φ X) b := by
  have := colimit.ι_desc (twistCocone φ) X
  exact congrArg (fun f => f.hom b) this

/-- `twistRingHom φ` induces `φ` on the residue field. -/
theorem toK_twistRingHom (φ : K →ₐ[A] K) (x : StrictHenselization A K) :
    toK (twistRingHom φ x) = φ (toK x) := by
  obtain ⟨X, b, rfl⟩ := exists_rep x
  rw [twistRingHom_ι]
  exact (toK_ι (Nbhd.twist φ X) b).trans (congrArg φ (toK_ι X b).symm)

theorem twistRingHom_algebraMap (φ : K →ₐ[A] K) (a : A) :
    twistRingHom φ (algebraMap A (StrictHenselization A K) a) =
      algebraMap A (StrictHenselization A K) a := by
  rw [← ι_algebraMap Nbhd.base a, twistRingHom_ι]
  exact ι_algebraMap (Nbhd.twist φ Nbhd.base) a

theorem twistRingHom_twistRingHom {φ ψ : K →ₐ[A] K} (h : ∀ x, ψ (φ x) = x)
    (x : StrictHenselization A K) : twistRingHom ψ (twistRingHom φ x) = x := by
  obtain ⟨X, b, rfl⟩ := exists_rep x
  rw [twistRingHom_ι]
  exact (twistRingHom_ι ψ (Nbhd.twist φ X) b).trans (ι_comp (Nbhd.homTwistTwist h X) b)

/-- The `A`-algebra automorphism of `A^{sh}` induced by an `A`-automorphism of `K`. -/
def twistAlgEquiv (φ : K ≃ₐ[A] K) : StrictHenselization A K ≃ₐ[A] StrictHenselization A K where
  toFun := twistRingHom φ.toAlgHom
  invFun := twistRingHom φ.symm.toAlgHom
  left_inv := twistRingHom_twistRingHom (fun x => φ.symm_apply_apply x)
  right_inv := twistRingHom_twistRingHom (fun x => φ.apply_symm_apply x)
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' := twistRingHom_algebraMap _

theorem twistAlgEquiv_apply (φ : K ≃ₐ[A] K) (x : StrictHenselization A K) :
    twistAlgEquiv φ x = twistRingHom φ.toAlgHom x := rfl

theorem twistAlgEquiv_symm_apply (φ : K ≃ₐ[A] K) (x : StrictHenselization A K) :
    (twistAlgEquiv φ).symm x = twistRingHom φ.symm.toAlgHom x := rfl

theorem toK_twistAlgEquiv (φ : K ≃ₐ[A] K) (x : StrictHenselization A K) :
    toK (twistAlgEquiv φ x) = φ (toK x) :=
  toK_twistRingHom φ.toAlgHom x

end StrictHenselization

namespace StrictHenselizationGalois

section Closed

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- For `x ∈ L` and any set `T`, the set of `g ∈ Gal(L/K)` with `g • x ∈ T` is open. -/
theorem isOpen_setOf_smul_mem [Algebra.IsIntegral K L] (x : L) (T : Set L) :
    IsOpen {g : Gal(L/K) | g • x ∈ T} := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hU := stabilizer_isOpen_of_isIntegral (K := K) x
  refine Filter.mem_of_superset ((hU.leftCoset g).mem_nhds
    (Set.mem_smul_set.mpr ⟨1, one_mem _, mul_one g⟩)) ?_
  intro g' hg'
  obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.mp hg'
  have hhx : h • x = x := MulAction.mem_stabilizer_iff.mp hh
  change (g * h) • x ∈ T
  rw [mul_smul, hhx]
  exact hg

/-- The decomposition group of a valuation subring is closed in the Krull topology. -/
theorem isClosed_decompositionSubgroup [Algebra.IsIntegral K L] (O : ValuationSubring L) :
    IsClosed ((O.decompositionSubgroup K : Subgroup Gal(L/K)) : Set Gal(L/K)) := by
  have hcl : ∀ x : L, IsClosed {g : Gal(L/K) | g • x ∈ O} := fun x => by
    rw [← isOpen_compl_iff]
    exact isOpen_setOf_smul_mem K L x ((O : Set L)ᶜ)
  have h1 : IsClosed {g : Gal(L/K) | ∀ x ∈ O, g • x ∈ O} := by
    have : {g : Gal(L/K) | ∀ x ∈ O, g • x ∈ O} = ⋂ x ∈ O, {g : Gal(L/K) | g • x ∈ O} := by
      ext g
      simp
    rw [this]
    exact isClosed_biInter fun x _ => hcl x
  have h2 : IsClosed {g : Gal(L/K) | ∀ x ∈ O, g⁻¹ • x ∈ O} := h1.preimage continuous_inv
  convert h1.inter h2 using 1
  ext g
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have : g • x ∈ g • O :=
        (ValuationSubring.mem_smul_pointwise_iff_exists g (g • x) O).mpr ⟨x, hx, rfl⟩
      rwa [h] at this
    · rw [← h] at hx
      obtain ⟨y, hy, rfl⟩ := (ValuationSubring.mem_smul_pointwise_iff_exists g x O).mp hx
      rwa [inv_smul_smul]
  · rintro ⟨h1, h2⟩
    ext x
    rw [ValuationSubring.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact h1 y hy
    · intro hx
      exact ⟨g⁻¹ • x, h2 x hx, smul_inv_smul g x⟩

/-- The inertia subgroup is normal in the decomposition group (it is a kernel). -/
instance inertiaSubgroup_normal (O : ValuationSubring L) : (O.inertiaSubgroup K).Normal :=
  MonoidHom.normal_ker _

end Closed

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

section Surjective

variable [IsFractionRing R K₀]

/-- The `R`-automorphism of `R^{sh}` induced by `φ ∈ Gal(κˢ/κ)`. -/
def shAut (φ : Gal(κs / ResidueField R)) :
    StrictHenselization R κs ≃ₐ[R] StrictHenselization R κs :=
  twistAlgEquiv (φ.restrictScalars R)

/-- Its extension to `Kˢʰ = Frac R^{sh}`, as a ring automorphism. -/
def fracAut (φ : Gal(κs / ResidueField R)) : Ksh ≃+* Ksh :=
  IsFractionRing.ringEquivOfRingEquiv (shAut R κs φ).toRingEquiv

omit [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] [IsFractionRing R K₀] in
omit [IsSepClosure (ResidueField R) κs] in
theorem fracAut_algebraMap (φ : Gal(κs / ResidueField R)) (a : StrictHenselization R κs) :
    fracAut R κs Ksh φ (algebraMap (StrictHenselization R κs) Ksh a) =
      algebraMap (StrictHenselization R κs) Ksh (shAut R κs φ a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a

omit [IsScalarTower (StrictHenselization R κs) Ksh Ω] in
omit [IsSepClosure (ResidueField R) κs] in
theorem fracAut_commutes (φ : Gal(κs / ResidueField R)) (k : K₀) :
    fracAut R κs Ksh φ (algebraMap K₀ Ksh k) = algebraMap K₀ Ksh k := by
  obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := R) k
  have hr : ∀ t : R, fracAut R κs Ksh φ (algebraMap K₀ Ksh (algebraMap R K₀ t)) =
      algebraMap K₀ Ksh (algebraMap R K₀ t) := fun t => by
    rw [← IsScalarTower.algebraMap_apply R K₀ Ksh,
      IsScalarTower.algebraMap_apply R (StrictHenselization R κs) Ksh, fracAut_algebraMap,
      AlgEquiv.commutes]
  rw [map_div₀, map_div₀, hr, hr]

/-- The extension of `shAut φ` to `Kˢʰ`, as a `K₀`-algebra automorphism. -/
def fracAlgAut (φ : Gal(κs / ResidueField R)) : Ksh ≃ₐ[K₀] Ksh :=
  AlgEquiv.ofRingEquiv (f := fracAut R κs Ksh φ) (fracAut_commutes R κs K₀ Ksh φ)

/-- A lift of `φ ∈ Gal(κˢ/κ)` to `Gal(Ω/K₀)` (Stacks, Lemma 9.15.7, tag 0BME). -/
def galLift (φ : Gal(κs / ResidueField R)) : Gal(Ω/K₀) :=
  have : IsSepClosure K₀ Ω := isSepClosure R κs K₀ Ksh Ω
  (fracAlgAut R κs K₀ Ksh φ).liftNormal Ω

omit [IsSepClosure (ResidueField R) κs] in
theorem galLift_algebraMap (φ : Gal(κs / ResidueField R)) (a : StrictHenselization R κs) :
    galLift R κs K₀ Ksh Ω φ (algebraMap (StrictHenselization R κs) Ω a) =
      algebraMap (StrictHenselization R κs) Ω (shAut R κs φ a) := by
  have : IsSepClosure K₀ Ω := isSepClosure R κs K₀ Ksh Ω
  rw [IsScalarTower.algebraMap_apply (StrictHenselization R κs) Ksh Ω]
  change (fracAlgAut R κs K₀ Ksh φ).liftNormal Ω _ = _
  rw [AlgEquiv.liftNormal_commutes]
  change algebraMap Ksh Ω (fracAut R κs Ksh φ _) = _
  rw [fracAut_algebraMap, ← IsScalarTower.algebraMap_apply]

omit [IsSepClosure (ResidueField R) κs] in
theorem galLift_symm_algebraMap (φ : Gal(κs / ResidueField R)) (a : StrictHenselization R κs) :
    (galLift R κs K₀ Ksh Ω φ).symm (algebraMap (StrictHenselization R κs) Ω a) =
      algebraMap (StrictHenselization R κs) Ω ((shAut R κs φ).symm a) := by
  apply (galLift R κs K₀ Ksh Ω φ).injective
  rw [AlgEquiv.apply_symm_apply, galLift_algebraMap, AlgEquiv.apply_symm_apply]

omit [IsSepClosure (ResidueField R) κs] in
/-- The lift lies in the decomposition group: it preserves the integral closure `O_Ω`. -/
theorem galLift_mem_decomp (φ : Gal(κs / ResidueField R)) :
    galLift R κs K₀ Ksh Ω φ ∈ decomp R κs K₀ Ksh Ω := by
  set σ := galLift R κs K₀ Ksh Ω φ
  have hσ : (algebraMap (StrictHenselization R κs) Ω).comp (shAut R κs φ).toRingEquiv.toRingHom =
      σ.toRingEquiv.toRingHom.comp (algebraMap (StrictHenselization R κs) Ω) :=
    RingHom.ext fun a => (galLift_algebraMap R κs K₀ Ksh Ω φ a).symm
  have hσ' : (algebraMap (StrictHenselization R κs) Ω).comp
      (shAut R κs φ).symm.toRingEquiv.toRingHom =
      σ.symm.toRingEquiv.toRingHom.comp (algebraMap (StrictHenselization R κs) Ω) :=
    RingHom.ext fun a => (galLift_symm_algebraMap R κs K₀ Ksh Ω φ a).symm
  rw [MulAction.mem_stabilizer_iff]
  ext x
  rw [ValuationSubring.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact IsIntegral.map_of_comp_eq _ _ hσ (hy : IsIntegral (StrictHenselization R κs) y)
  · intro hx
    refine ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩
    exact IsIntegral.map_of_comp_eq _ _ hσ' (hx : IsIntegral (StrictHenselization R κs) x)

/-- The lift induces `φ` on the residue field. -/
theorem residueGalHom_galLift (φ : Gal(κs / ResidueField R)) :
    residueGalHom R κs K₀ Ksh Ω ⟨galLift R κs K₀ Ksh Ω φ, galLift_mem_decomp R κs K₀ Ksh Ω φ⟩ =
      φ := by
  ext x
  obtain ⟨a, rfl⟩ := toK_surjective (A := R) (K := κs) x
  apply residueEmb_injective R κs Ksh Ω
  rw [residueEmb_residueGalHom_toK]
  have h : φ (toK a) = toK (shAut R κs φ a) := (toK_twistAlgEquiv (φ.restrictScalars R) a).symm
  rw [h, residueEmb_toK]
  congr 1
  apply Subtype.ext
  exact galLift_algebraMap R κs K₀ Ksh Ω φ a

/-- **T3, step 2.** `D(O_Ω | K₀) → Gal(κˢ/κ)` is surjective. -/
theorem residueGalHom_surjective : Function.Surjective (residueGalHom R κs K₀ Ksh Ω) :=
  fun φ => ⟨_, residueGalHom_galLift R κs K₀ Ksh Ω φ⟩

end Surjective

omit [IsSepClosure (ResidueField R) κs] in
/-- `D(O_Ω | K₀)` is a compact space. -/
theorem compactSpace_decomp : CompactSpace (decomp R κs K₀ Ksh Ω) := by
  have : IsSepClosure K₀ Ω := isSepClosure R κs K₀ Ksh Ω
  have hc : IsCompact ((decomp R κs K₀ Ksh Ω : Subgroup Gal(Ω/K₀)) : Set Gal(Ω/K₀)) :=
    (isClosed_decompositionSubgroup K₀ Ω _).isCompact
  exact isCompact_iff_compactSpace.mp hc

/-- **T3, step 1 + 2, compatibility with T2.**  An element of `D` acts trivially on `κˢ` if and
only if it is (the restriction of) an element of `Gal(Ω/Kˢʰ)`, via
`galContinuousMulEquivInertia`. -/
theorem residueGalHom_eq_one_iff (g : decomp R κs K₀ Ksh Ω) :
    residueGalHom R κs K₀ Ksh Ω g = 1 ↔
      ∃ τ : Gal(Ω/Ksh), (galContinuousMulEquivInertia R κs K₀ Ksh Ω τ : Gal(Ω/K₀)) = g := by
  rw [← MonoidHom.mem_ker, ker_residueGalHom]
  constructor
  · intro hg
    let y : ((integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀).map
        ((integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup K₀).subtype :=
      ⟨g, ⟨g, hg, rfl⟩⟩
    refine ⟨(galContinuousMulEquivInertia R κs K₀ Ksh Ω).symm y, ?_⟩
    rw [ContinuousMulEquiv.apply_symm_apply]
  · rintro ⟨τ, hτ⟩
    obtain ⟨g', hg', hg'eq⟩ := (galContinuousMulEquivInertia R κs K₀ Ksh Ω τ).2
    have : g' = g := Subtype.ext (hg'eq.trans hτ)
    rw [← this]
    exact hg'

/-- **T3, step 1 + 2, compatibility with T2**, pointwise: elements of `Gal(Ω/Kˢʰ)` act
trivially on `κˢ`. -/
theorem residueGalHom_galContinuousMulEquivInertia (τ : Gal(Ω/Ksh))
    (h : (galContinuousMulEquivInertia R κs K₀ Ksh Ω τ : Gal(Ω/K₀)) ∈ decomp R κs K₀ Ksh Ω) :
    residueGalHom R κs K₀ Ksh Ω ⟨_, h⟩ = 1 :=
  (residueGalHom_eq_one_iff R κs K₀ Ksh Ω ⟨_, h⟩).mpr ⟨τ, rfl⟩

section Iso

variable [IsFractionRing R K₀]

/-- The algebraic isomorphism `D / I ≅ Gal(κˢ/κ)`. -/
def quotientInertiaMulEquiv :
    (decomp R κs K₀ Ksh Ω ⧸ (integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀) ≃*
      Gal(κs / ResidueField R) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_residueGalHom R κs K₀ Ksh Ω).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (residueGalHom_surjective R κs K₀ Ksh Ω))

theorem quotientInertiaMulEquiv_mk (g : decomp R κs K₀ Ksh Ω) :
    quotientInertiaMulEquiv R κs K₀ Ksh Ω (QuotientGroup.mk g) = residueGalHom R κs K₀ Ksh Ω g :=
  rfl

theorem continuous_quotientInertiaMulEquiv :
    Continuous (quotientInertiaMulEquiv R κs K₀ Ksh Ω) := by
  have : IsSepClosure K₀ Ω := isSepClosure R κs K₀ Ksh Ω
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
  exact continuous_residueGalHom R κs K₀ Ksh Ω

/-- **T3, step 2, topological form.** `D(O_Ω | K₀) / I(O_Ω | K₀) ≅ Gal(κˢ/κ)` as topological
groups (quotient topology on the left, Krull topology on the right). -/
def quotientInertiaContinuousMulEquiv :
    (decomp R κs K₀ Ksh Ω ⧸ (integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀) ≃ₜ*
      Gal(κs / ResidueField R) :=
  have := compactSpace_decomp R κs K₀ Ksh Ω
  have : T2Space Gal(κs / ResidueField R) := krullTopology_t2
  { quotientInertiaMulEquiv R κs K₀ Ksh Ω with
    continuous_toFun := continuous_quotientInertiaMulEquiv R κs K₀ Ksh Ω
    continuous_invFun :=
      ((continuous_quotientInertiaMulEquiv R κs K₀ Ksh Ω).homeoOfEquivCompactToT2
        (f := (quotientInertiaMulEquiv R κs K₀ Ksh Ω).toEquiv)).symm.continuous }

theorem quotientInertiaContinuousMulEquiv_mk (g : decomp R κs K₀ Ksh Ω) :
    quotientInertiaContinuousMulEquiv R κs K₀ Ksh Ω (QuotientGroup.mk g) =
      residueGalHom R κs K₀ Ksh Ω g :=
  rfl

end Iso

end StrictHenselizationGalois
