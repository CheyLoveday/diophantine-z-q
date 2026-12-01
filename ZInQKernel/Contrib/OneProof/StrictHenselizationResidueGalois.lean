import ZInQKernel.Contrib.OneProof.StrictHenselizationGaloisTopology
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# T3, step 1: the decomposition group acts on `κˢ`, with kernel the inertia group

Setting as in `StrictHenselizationGaloisInertia`: `R` a DVR, `K₀` a field over `R`, `κ` the
residue field of `R`, `κˢ` a separable closure of `κ`, `R^{sh} = StrictHenselization R κˢ`,
`Kˢʰ = Frac R^{sh}`, `Ω` a separable closure of `Kˢʰ` (hence of `K₀`), and `O_Ω` the integral
closure of `R^{sh}` in `Ω`, a valuation subring of `Ω`.  Write `ℓ` for the residue field of `O_Ω`,
`D = D(O_Ω | K₀)` for Mathlib's `ValuationSubring.decompositionSubgroup` and
`I = I(O_Ω | K₀)` for `ValuationSubring.inertiaSubgroup`.

We construct a continuous group homomorphism `residueGalHom : D →* Gal(κˢ/κ)` whose kernel is
exactly `I` (`ker_residueGalHom`).

Construction.  `κˢ` embeds into `ℓ` through the residue field of `R^{sh}`
(`StrictHenselization.residueFieldEquiv`, Stacks Lemma 10.155.2, tag 0BSK) and the local map
`R^{sh} → O_Ω` (`residueEmb`).  Every `g ∈ D` acts on `ℓ` by a `κ`-automorphism
(`residueAutHom`).  The extension `ℓ / κˢ` is algebraic over the separably closed field `κˢ`,
hence purely inseparable, and `κˢ / κ` is normal; so restriction to `κˢ`
(`AlgEquiv.restrictNormalHom`) defines `residueGalHom`, and it is injective on `Gal(ℓ/κ)`
(`restrictNormalHom_injective_of_isPurelyInseparable`).  Hence the kernel of `residueGalHom` is the
kernel of the action of `D` on `ℓ`, which is `I` by definition.

Continuity: the value of `residueGalHom g` at `toK a` (`a ∈ R^{sh}`) only depends on
`g (a) ∈ Ω`, and stabilizers of elements of `Ω` are open in the Krull topology.

References.  This is the exact sequence `1 → I → D → Gal(κ^{sep}/κ) → 1` of Stacks,
Lemma 58.13.1, tag 0BSW (Section 58.13, tag 0BSD), in the generality of Stacks,
Lemma 15.112.10, tag 0BRK (decomposition and inertia groups of an infinite Galois extension of
a valuation ring, where `D → Aut(κ(𝔪')/κ(𝔪))` has kernel `I`).
Classical sources: Serre, *Local Fields*, Ch. I, §7, and Neukirch, *Algebraic Number Theory*,
Ch. II, §9 (both cited by section only).  Restriction to a normal subextension: Stacks,
Lemma 9.15.7, tag 0BME (first part), Mathlib's `AlgEquiv.restrictNormalHom`.  A purely
inseparable extension has no nontrivial automorphisms over the base: Mathlib's
`instSubsingletonAlgHomOfIsPurelyInseparable`.
-/

universe u v

open IsLocalRing Topology
open scoped Pointwise

noncomputable section

namespace StrictHenselizationGalois

section Abstract

variable (k L M : Type*) [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M] [Algebra L M]
  [IsScalarTower k L M]

/-- If `M / L` is purely inseparable and `L / k` is normal, restriction `Gal(M/k) → Gal(L/k)` is
injective. -/
theorem restrictNormalHom_injective_of_isPurelyInseparable [Normal k L]
    [IsPurelyInseparable L M] :
    Function.Injective (AlgEquiv.restrictNormalHom L : Gal(M/k) →* Gal(L/k)) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hL : ∀ x : L, g (algebraMap L M x) = algebraMap L M x := fun x => by
    rw [← AlgEquiv.restrictNormal_commutes g L x]
    have : g.restrictNormal L = 1 := hg
    rw [this]
    rfl
  let gL : M →ₐ[L] M := { g.toRingEquiv.toRingHom with commutes' := hL }
  have hgL : gL = AlgHom.id L M := Subsingleton.elim _ _
  ext x
  exact congrArg (fun φ : M →ₐ[L] M => φ x) hgL

end Abstract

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

/-- The residue field `ℓ` of `O_Ω`. -/
abbrev ResO : Type _ := ResidueField (integralClosureValuationSubring R κs Ksh Ω)

/-- The decomposition group `D(O_Ω | K₀)`. -/
abbrev decomp : Subgroup Gal(Ω/K₀) :=
  (integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup K₀

/-- The embedding `κˢ ≅ κ(R^{sh}) → ℓ`. -/
def residueEmb : κs →+* ResO R κs Ksh Ω :=
  (ResidueField.map (toO R κs Ksh Ω)).comp
    (residueFieldEquiv (A := R) (K := κs)).symm.toRingHom

omit [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] in
theorem residueEmb_toK (a : StrictHenselization R κs) :
    residueEmb R κs Ksh Ω (toK a) = residue _ (toO R κs Ksh Ω a) := by
  have h : (residueFieldEquiv (A := R) (K := κs)).symm (toK a) = residue _ a :=
    (RingEquiv.symm_apply_eq _).mpr (residueFieldEquiv_residue a).symm
  change ResidueField.map (toO R κs Ksh Ω) ((residueFieldEquiv (A := R) (K := κs)).symm (toK a))
    = _
  rw [h, ResidueField.map_residue]

omit [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] in
theorem residueEmb_injective : Function.Injective (residueEmb R κs Ksh Ω) :=
  (residueEmb R κs Ksh Ω).injective

/-- `κˢ`-algebra structure on `ℓ` (not a global instance). -/
abbrev algebraSep : Algebra κs (ResO R κs Ksh Ω) := (residueEmb R κs Ksh Ω).toAlgebra

/-- `κ`-algebra structure on `ℓ` (not a global instance). -/
abbrev algebraBase : Algebra (ResidueField R) (ResO R κs Ksh Ω) :=
  ((residueEmb R κs Ksh Ω).comp (algebraMap (ResidueField R) κs)).toAlgebra

/-- Elements of the decomposition group fix the image of `R` in `ℓ`. -/
theorem smul_residueEmb_algebraMap (g : decomp R κs K₀ Ksh Ω) (r : R) :
    g • residueEmb R κs Ksh Ω (algebraMap R κs r) = residueEmb R κs Ksh Ω (algebraMap R κs r) := by
  rw [← toK_algebraMap (A := R) (K := κs) r, residueEmb_toK, ← ResidueField.residue_smul]
  congr 1
  apply Subtype.ext
  change (g : Gal(Ω/K₀)) (algebraMap (StrictHenselization R κs) Ω
      (algebraMap R (StrictHenselization R κs) r)) =
    algebraMap (StrictHenselization R κs) Ω (algebraMap R (StrictHenselization R κs) r)
  rw [algebraMap_algebraMap R κs K₀ Ksh Ω, AlgEquiv.commutes]

theorem smul_residueEmb_algebraMap_base (g : decomp R κs K₀ Ksh Ω) (c : ResidueField R) :
    g • residueEmb R κs Ksh Ω (algebraMap (ResidueField R) κs c) =
      residueEmb R κs Ksh Ω (algebraMap (ResidueField R) κs c) := by
  obtain ⟨r, rfl⟩ := residue_surjective c
  have : algebraMap (ResidueField R) κs (residue R r) = algebraMap R κs r := by
    rw [IsScalarTower.algebraMap_apply R (ResidueField R) κs]
    rfl
  rw [this]
  exact smul_residueEmb_algebraMap R κs K₀ Ksh Ω g r

section LocalInstances

attribute [local instance] algebraSep algebraBase

omit [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] in
theorem isScalarTower_res : IsScalarTower (ResidueField R) κs (ResO R κs Ksh Ω) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

omit [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] in
/-- `ℓ` is algebraic over `κˢ`. -/
theorem residue_isIntegral_sep : Algebra.IsIntegral κs (ResO R κs Ksh Ω) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective z
  obtain ⟨p, hpm, hp⟩ := (x.2 : IsIntegral (StrictHenselization R κs) (x : Ω))
  refine ⟨p.map toK, hpm.map _, ?_⟩
  have hpx : Polynomial.eval₂ (toO R κs Ksh Ω) x p = 0 := by
    apply Subtype.ext
    change (integralClosureValuationSubring R κs Ksh Ω).subtype
      (Polynomial.eval₂ (toO R κs Ksh Ω) x p) = 0
    rw [Polynomial.hom_eval₂]
    exact hp
  have hc : (algebraMap κs (ResO R κs Ksh Ω)).comp toK =
      (residue (integralClosureValuationSubring R κs Ksh Ω)).comp (toO R κs Ksh Ω) :=
    RingHom.ext fun a => residueEmb_toK R κs Ksh Ω a
  rw [Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, hpx, map_zero]

omit [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] in
/-- `ℓ / κˢ` is purely inseparable. -/
theorem isPurelyInseparable_res : IsPurelyInseparable κs (ResO R κs Ksh Ω) := by
  have : Algebra.IsIntegral κs (ResO R κs Ksh Ω) := residue_isIntegral_sep R κs Ksh Ω
  have : IsSepClosed κs := IsSepClosure.sep_closed (ResidueField R)
  infer_instance

/-- The action of `D` on `ℓ` by `κ`-automorphisms. -/
def residueAutHom : decomp R κs K₀ Ksh Ω →* Gal(ResO R κs Ksh Ω / ResidueField R) where
  toFun g := AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingEquiv _ (ResO R κs Ksh Ω) g)
    (fun c => by
      change g • residueEmb R κs Ksh Ω (algebraMap (ResidueField R) κs c) = _
      exact smul_residueEmb_algebraMap_base R κs K₀ Ksh Ω g c)
  map_one' := AlgEquiv.ext fun z => by
    rw [AlgEquiv.ofRingEquiv_apply, AlgEquiv.one_apply, map_one]
    rfl
  map_mul' g h := AlgEquiv.ext fun z => by
    rw [AlgEquiv.ofRingEquiv_apply, AlgEquiv.mul_apply, AlgEquiv.ofRingEquiv_apply,
      AlgEquiv.ofRingEquiv_apply, map_mul]
    rfl

theorem residueAutHom_apply (g : decomp R κs K₀ Ksh Ω) (z : ResO R κs Ksh Ω) :
    residueAutHom R κs K₀ Ksh Ω g z = g • z := by
  unfold residueAutHom
  rw [MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.ofRingEquiv_apply,
    MulSemiringAction.toRingEquiv_apply_apply]

/-- **T3, step 1.** The homomorphism `D(O_Ω | K₀) → Gal(κˢ/κ)` given by the action on the
residue field of `O_Ω`, restricted to `κˢ`. -/
def residueGalHom : decomp R κs K₀ Ksh Ω →* Gal(κs / ResidueField R) :=
  have := isScalarTower_res R κs Ksh Ω
  (AlgEquiv.restrictNormalHom κs).comp (residueAutHom R κs K₀ Ksh Ω)

/-- Defining property of `residueGalHom`. -/
theorem residueEmb_residueGalHom (g : decomp R κs K₀ Ksh Ω) (x : κs) :
    residueEmb R κs Ksh Ω (residueGalHom R κs K₀ Ksh Ω g x) = g • residueEmb R κs Ksh Ω x := by
  have := isScalarTower_res R κs Ksh Ω
  rw [← residueAutHom_apply]
  exact AlgEquiv.restrictNormal_commutes (residueAutHom R κs K₀ Ksh Ω g) κs x

/-- **T3, step 1, kernel.** The kernel of `residueGalHom` is the inertia group. -/
theorem ker_residueGalHom :
    (residueGalHom R κs K₀ Ksh Ω).ker =
      (integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀ := by
  have := isScalarTower_res R κs Ksh Ω
  have := isPurelyInseparable_res R κs Ksh Ω
  have hinj := restrictNormalHom_injective_of_isPurelyInseparable (ResidueField R) κs
    (ResO R κs Ksh Ω)
  ext g
  rw [MonoidHom.mem_ker, ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
  constructor
  · intro h
    have h1 : residueAutHom R κs K₀ Ksh Ω g = 1 := by
      apply hinj
      rw [map_one]
      exact h
    refine RingEquiv.ext fun z => ?_
    have h2 := congrArg (fun e : Gal(ResO R κs Ksh Ω / ResidueField R) => e z) h1
    simp only [residueAutHom_apply, AlgEquiv.one_apply] at h2
    exact h2
  · intro h
    have h1 : residueAutHom R κs K₀ Ksh Ω g = 1 :=
      AlgEquiv.ext fun z => by
        rw [residueAutHom_apply, AlgEquiv.one_apply]
        exact congrArg (fun e : RingAut (ResO R κs Ksh Ω) => e z) h
    change AlgEquiv.restrictNormalHom κs (residueAutHom R κs K₀ Ksh Ω g) = 1
    rw [h1, map_one]

end LocalInstances

/-- `residueGalHom g` at `toK a` is computed from `g a`. -/
theorem residueEmb_residueGalHom_toK (g : decomp R κs K₀ Ksh Ω) (a : StrictHenselization R κs) :
    residueEmb R κs Ksh Ω (residueGalHom R κs K₀ Ksh Ω g (toK a)) =
      residue _ (g • toO R κs Ksh Ω a) := by
  rw [residueEmb_residueGalHom, residueEmb_toK, ResidueField.residue_smul]

/-- If `g ∈ D` fixes `a ∈ R^{sh}` (inside `Ω`), then `residueGalHom g` fixes `toK a`. -/
theorem residueGalHom_toK_of_fix (g : decomp R κs K₀ Ksh Ω) (a : StrictHenselization R κs)
    (hg : (g : Gal(Ω/K₀)) (algebraMap (StrictHenselization R κs) Ω a) =
      algebraMap (StrictHenselization R κs) Ω a) :
    residueGalHom R κs K₀ Ksh Ω g (toK a) = toK a := by
  apply residueEmb_injective R κs Ksh Ω
  rw [residueEmb_residueGalHom_toK, residueEmb_toK]
  congr 1
  exact Subtype.ext hg

/-- **T3, step 1, continuity.** `residueGalHom` is continuous for the subspace topology on `D`
(from the Krull topology of `Gal(Ω/K₀)`) and the Krull topology on `Gal(κˢ/κ)`. -/
theorem continuous_residueGalHom [Algebra.IsIntegral K₀ Ω] :
    Continuous (residueGalHom R κs K₀ Ksh Ω) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  refine Filter.tendsto_def.mpr fun s hs => ?_
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff (ResidueField R) κs s).mp hs
  have hsurj := toK_surjective (A := R) (K := κs)
  let a : Fin _ → StrictHenselization R κs := fun i =>
    (hsurj (Module.finBasis (ResidueField R) E i : κs)).choose
  have ha : ∀ i, toK (a i) = (Module.finBasis (ResidueField R) E i : κs) := fun i =>
    (hsurj (Module.finBasis (ResidueField R) E i : κs)).choose_spec
  let b : Fin _ → Ω := fun i => algebraMap (StrictHenselization R κs) Ω (a i)
  have hW := isOpen_iInter_stabilizer Ω (K := K₀) b
  have hW1 : (1 : Gal(Ω/K₀)) ∈ ⋂ i, (MulAction.stabilizer Gal(Ω/K₀) (b i) : Set Gal(Ω/K₀)) := by
    simp
  have hmem : ((↑) : decomp R κs K₀ Ksh Ω → Gal(Ω/K₀)) ⁻¹'
      (⋂ i, (MulAction.stabilizer Gal(Ω/K₀) (b i) : Set Gal(Ω/K₀))) ∈
        𝓝 (1 : decomp R κs K₀ Ksh Ω) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hW.mem_nhds hW1)
  refine Filter.mem_of_superset hmem fun g hg => ?_
  apply hEs
  refine mem_fixingSubgroup_of_basis κs E _ fun i => ?_
  have hgi := (MulAction.mem_stabilizer_iff).mp (Set.mem_iInter.mp hg i)
  rw [← ha i]
  exact residueGalHom_toK_of_fix R κs K₀ Ksh Ω g (a i) hgi

end StrictHenselizationGalois
