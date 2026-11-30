import ZInQKernel.Contrib.OneProof.StrictHenselizationGaloisSeparable
import ZInQKernel.Contrib.OneProof.HenselianIntegralClosureValuation
import ZInQKernel.Contrib.OneProof.FormallyUnramifiedResidueExt
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# T2: `Gal(Ω/Kˢʰ)` is the inertia subgroup

Setting as in `StrictHenselizationGaloisSeparable`: `R` a DVR with fraction field `K₀`, residue
field `κ`, `κˢ` a separable closure of `κ`, `R^{sh} = StrictHenselization R κˢ`,
`Kˢʰ = Frac R^{sh}` and `Ω` a separable closure of `Kˢʰ` (hence of `K₀`, T1).

Let `O_Ω` be the integral closure of `R^{sh}` in `Ω`; it is a valuation ring of `Ω` because
`R^{sh}` is a henselian DVR (`HenselianIntegralClosure.valuationSubring`).  We prove

  `Gal(Ω/Kˢʰ) = I(O_Ω | K₀) ⊆ Gal(Ω/K₀)`

where `I` is Mathlib's `ValuationSubring.inertiaSubgroup` (the kernel of the action of the
decomposition group `ValuationSubring.decompositionSubgroup`, the stabilizer of `O_Ω`, on the
residue field of `O_Ω`).

References.  The statement is the first half of Stacks, Lemma 58.13.1, tag 0BSW (proof:
"`A^{sh} = ((A^{sep})_{𝔪^{sep}})^I`. Hence `K^{sh} = (K^{sep})^I`"), in the setting of Stacks,
Section 58.13, tag 0BSD.  Strict henselization: Stacks, Definition 10.155.3, tag 04GQ, and
Lemma 10.155.11, tag 04GW.  Decomposition and inertia groups of an infinite Galois extension:
Stacks, Lemma 15.112.10, tag 0BRK.  Classical sources: Serre, *Local Fields*, Ch. I, §7
("Galois extensions"), and Neukirch, *Algebraic Number Theory*, Ch. II, §7 ("Unramified and
Tamely Ramified Extensions") and §9 ("Galois Theory of Valuations"), where the inertia field is
the maximal unramified subextension.  The proof below does not go through the maximal
unramified extension; it uses the unramified-diagonal argument instead.

Proof.
* (`⊆`) An element `τ` of `Gal(Ω/Kˢʰ)` fixes `R^{sh}`, so it preserves the integral closure
  `O_Ω`, and it acts on the residue field `ℓ` of `O_Ω` by an automorphism over the residue field
  `κˢ` of `R^{sh}`.  As `ℓ` is algebraic over the separably closed field `κˢ`, the extension
  `ℓ / κˢ` is purely inseparable, so this automorphism is the identity
  (`IsPurelyInseparable.injective_comp_algebraMap`).
* (`⊇`) Let `σ` be in the inertia group.  For a pointed étale neighbourhood `B` of `R`, the two
  maps `B → R^{sh} → O_Ω` and `σ ∘ (B → O_Ω)` agree on `R` and modulo the maximal ideal of the
  local ring `O_Ω`; since `B` is unramified over `R` they are equal
  (`FormallyUnramifiedResidueExt.ringHom_eq`).  Hence `σ` fixes `R^{sh}`, so `Kˢʰ = Frac R^{sh}`.
-/

universe u v

open IsLocalRing
open scoped Pointwise

noncomputable section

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

/-- `O_Ω`: the integral closure of `R^{sh}` in `Ω`, a valuation subring of `Ω`. -/
abbrev integralClosureValuationSubring : ValuationSubring Ω :=
  HenselianIntegralClosure.valuationSubring (StrictHenselization R κs) Ksh Ω

omit [IsSepClosure (ResidueField R) κs] [Algebra R Ksh]
  [IsScalarTower R (StrictHenselization R κs) Ksh] in
theorem mem_integralClosureValuationSubring_iff (x : Ω) :
    x ∈ integralClosureValuationSubring R κs Ksh Ω ↔ IsIntegral (StrictHenselization R κs) x :=
  Iff.rfl

omit [IsDomain R] [IsDiscreteValuationRing R] [Algebra (ResidueField R) κs]
  [IsScalarTower R (ResidueField R) κs] [IsSepClosure (ResidueField R) κs]
  [IsFractionRing (StrictHenselization R κs) Ksh] [IsSepClosure Ksh Ω] in
include Ksh in
/-- The two routes `R → Ω` agree. -/
theorem algebraMap_algebraMap (r : R) :
    algebraMap (StrictHenselization R κs) Ω (algebraMap R (StrictHenselization R κs) r) =
      algebraMap K₀ Ω (algebraMap R K₀ r) := by
  rw [IsScalarTower.algebraMap_apply (StrictHenselization R κs) Ksh Ω,
    ← IsScalarTower.algebraMap_apply R (StrictHenselization R κs) Ksh,
    IsScalarTower.algebraMap_apply R K₀ Ksh, ← IsScalarTower.algebraMap_apply K₀ Ksh Ω]

/-- The inclusion `R^{sh} → O_Ω`. -/
def toO : StrictHenselization R κs →+* integralClosureValuationSubring R κs Ksh Ω :=
  (algebraMap (StrictHenselization R κs) Ω).codRestrict
    (integralClosureValuationSubring R κs Ksh Ω) (fun _ => isIntegral_algebraMap)

omit [IsSepClosure (ResidueField R) κs] [Algebra R Ksh]
  [IsScalarTower R (StrictHenselization R κs) Ksh] in
@[simp] theorem coe_toO (x : StrictHenselization R κs) :
    (toO R κs Ksh Ω x : Ω) = algebraMap (StrictHenselization R κs) Ω x := rfl

/-- `R^{sh} → O_Ω` is a local homomorphism (`R^{sh}` is integrally closed). -/
instance isLocalHom_toO : IsLocalHom (toO R κs Ksh Ω) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨⟨u, v, huv, hvu⟩, hu⟩ := ha
  have hv : IsIntegral (StrictHenselization R κs) (v : Ω) := v.2
  have huv' : algebraMap (StrictHenselization R κs) Ω a * (v : Ω) = 1 := by
    rw [← coe_toO R κs Ksh Ω, ← hu]
    exact congrArg Subtype.val huv
  have ha0 : algebraMap (StrictHenselization R κs) Ksh a ≠ 0 := by
    intro h0
    rw [IsScalarTower.algebraMap_apply (StrictHenselization R κs) Ksh Ω, h0, map_zero,
      zero_mul] at huv'
    exact zero_ne_one huv'
  have hvinv : (v : Ω) = algebraMap Ksh Ω (algebraMap (StrictHenselization R κs) Ksh a)⁻¹ := by
    rw [map_inv₀, ← IsScalarTower.algebraMap_apply]
    exact (eq_inv_of_mul_eq_one_right huv')
  rw [hvinv, isIntegral_algebraMap_iff] at hv
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hv
  refine isUnit_iff_exists_inv.mpr ⟨c, ?_⟩
  apply IsFractionRing.injective (StrictHenselization R κs) Ksh
  rw [map_mul, hc, map_one, mul_inv_cancel₀ ha0]

/-- The residue field of `O_Ω` as an algebra over the residue field `κˢ` of `R^{sh}`. -/
abbrev residueAlgebra :
    Algebra (ResidueField (StrictHenselization R κs))
      (ResidueField (integralClosureValuationSubring R κs Ksh Ω)) :=
  (ResidueField.map (toO R κs Ksh Ω)).toAlgebra

omit [IsSepClosure (ResidueField R) κs] [Algebra R Ksh]
  [IsScalarTower R (StrictHenselization R κs) Ksh] in
/-- The residue field of `O_Ω` is algebraic over the residue field of `R^{sh}`. -/
theorem residue_isIntegral :
    letI := residueAlgebra R κs Ksh Ω
    Algebra.IsIntegral (ResidueField (StrictHenselization R κs))
      (ResidueField (integralClosureValuationSubring R κs Ksh Ω)) := by
  let _ := residueAlgebra R κs Ksh Ω
  refine ⟨fun z => ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective z
  obtain ⟨p, hpm, hp⟩ := (x.2 : IsIntegral (StrictHenselization R κs) (x : Ω))
  refine ⟨p.map (residue _), hpm.map _, ?_⟩
  have hpx : Polynomial.eval₂ (toO R κs Ksh Ω) x p = 0 := by
    apply Subtype.ext
    change (integralClosureValuationSubring R κs Ksh Ω).subtype
      (Polynomial.eval₂ (toO R κs Ksh Ω) x p) = 0
    rw [Polynomial.hom_eval₂]
    exact hp
  rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, ResidueField.map_comp_residue,
    ← Polynomial.hom_eval₂, hpx, map_zero]

omit [Algebra R K₀] [Algebra K₀ Ksh] [IsScalarTower R K₀ Ksh]
  [IsScalarTower K₀ Ksh Ω] [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh] in
/-- An element of the decomposition group fixing `R^{sh}` lies in the inertia group: it acts on
the residue field `ℓ` of `O_Ω` by a `κˢ`-automorphism, and `ℓ / κˢ` is purely inseparable. -/
theorem mem_inertia_of_fix
    (g : (integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup K₀)
    (hg : ∀ a : StrictHenselization R κs,
      (g : Gal(Ω/K₀)) (algebraMap (StrictHenselization R κs) Ω a) =
        algebraMap (StrictHenselization R κs) Ω a) :
    g ∈ (integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀ := by
  let _ := residueAlgebra R κs Ksh Ω
  have := residue_isIntegral R κs Ksh Ω
  have hinj := IsPurelyInseparable.injective_comp_algebraMap
    (ResidueField (StrictHenselization R κs))
    (ResidueField (integralClosureValuationSubring R κs Ksh Ω))
    (ResidueField (integralClosureValuationSubring R κs Ksh Ω))
  have heq : MulSemiringAction.toRingHom _
      (ResidueField (integralClosureValuationSubring R κs Ksh Ω)) g =
      RingHom.id (ResidueField (integralClosureValuationSubring R κs Ksh Ω)) := by
    apply hinj
    ext z
    obtain ⟨a, rfl⟩ := residue_surjective z
    change g • ResidueField.map (toO R κs Ksh Ω) (residue _ a) =
      ResidueField.map (toO R κs Ksh Ω) (residue _ a)
    rw [ResidueField.map_residue, ← ResidueField.residue_smul]
    congr 1
    apply Subtype.ext
    exact hg a
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
  ext z
  exact congrArg (fun φ : _ →+* _ => φ z) heq

include R κs in
omit [IsSepClosure (ResidueField R) κs] [Algebra R K₀] [Algebra R Ksh]
  [IsScalarTower R (StrictHenselization R κs) Ksh] [IsScalarTower R K₀ Ksh] in
/-- An automorphism of `Ω / Kˢʰ` preserves `O_Ω`. -/
theorem smul_integralClosureValuationSubring (τ : Gal(Ω/Ksh)) :
    AlgEquiv.restrictScalarsHom K₀ τ • integralClosureValuationSubring R κs Ksh Ω =
      integralClosureValuationSubring R κs Ksh Ω := by
  have hτ : ∀ y : Ω, IsIntegral (StrictHenselization R κs) y →
      IsIntegral (StrictHenselization R κs) (τ y) := fun y hy =>
    hy.map (τ.toAlgHom.restrictScalars (StrictHenselization R κs))
  ext x
  rw [ValuationSubring.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hτ y hy
  · intro hx
    refine ⟨τ.symm x, ?_, ?_⟩
    · have := hτ x hx
      exact (hx.map (τ.symm.toAlgHom.restrictScalars (StrictHenselization R κs)))
    · change τ (τ.symm x) = x
      exact τ.apply_symm_apply x

omit [IsSepClosure (ResidueField R) κs] in
/-- An element of the inertia group fixes `R^{sh}`: the étale neighbourhoods defining `R^{sh}`
are unramified, so maps out of them into the local ring `O_Ω` are determined modulo its maximal
ideal. -/
theorem fix_of_mem_inertia
    (g : (integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup K₀)
    (hg : g ∈ (integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀)
    (a : StrictHenselization R κs) :
    (g : Gal(Ω/K₀)) (algebraMap (StrictHenselization R κs) Ω a) =
      algebraMap (StrictHenselization R κs) Ω a := by
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker] at hg
  have hres : ∀ z : ResidueField (integralClosureValuationSubring R κs Ksh Ω), g • z = z :=
    fun z => congrArg (fun e : RingAut _ => e z) hg
  obtain ⟨X, b, rfl⟩ := exists_rep a
  let f := (toO R κs Ksh Ω).comp (ι X)
  let g' := (MulSemiringAction.toRingHom _ (integralClosureValuationSubring R κs Ksh Ω) g).comp f
  have hfg : f = g' := by
    refine FormallyUnramifiedResidueExt.ringHom_eq (R := R) f g' (fun r => ?_) (fun c => ?_)
    · apply Subtype.ext
      change algebraMap (StrictHenselization R κs) Ω (ι X (algebraMap R X.Ring r)) =
        (g : Gal(Ω/K₀)) (algebraMap (StrictHenselization R κs) Ω (ι X (algebraMap R X.Ring r)))
      rw [ι_algebraMap, algebraMap_algebraMap R κs K₀ Ksh Ω, AlgEquiv.commutes]
    · change residue _ (f c) = residue _ (g • f c)
      rw [ResidueField.residue_smul, hres]
  have := congrArg (fun φ => ((φ b : integralClosureValuationSubring R κs Ksh Ω) : Ω)) hfg
  exact this.symm

/-- **T2.** `Gal(Ω/Kˢʰ)`, viewed inside `Gal(Ω/K₀)`, is the inertia subgroup of the integral
closure `O_Ω` of `R^{sh}` in `Ω`. -/
theorem range_restrictScalarsHom_eq_inertiaSubgroup :
    (AlgEquiv.restrictScalarsHom K₀ : Gal(Ω/Ksh) →* Gal(Ω/K₀)).range =
      ((integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀).map
        ((integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup K₀).subtype := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩
    have hD := smul_integralClosureValuationSubring R κs K₀ Ksh Ω τ
    refine ⟨⟨_, hD⟩, mem_inertia_of_fix R κs K₀ Ksh Ω _ (fun a => ?_), rfl⟩
    change τ (algebraMap (StrictHenselization R κs) Ω a) = _
    rw [IsScalarTower.algebraMap_apply (StrictHenselization R κs) Ksh Ω, AlgEquiv.commutes]
  · rintro ⟨g, hg, rfl⟩
    have hfix := fix_of_mem_inertia R κs K₀ Ksh Ω g hg
    refine ⟨{ (g : Gal(Ω/K₀)).toRingEquiv with commutes' := fun k => ?_ },
      AlgEquiv.ext fun _ => rfl⟩
    obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (StrictHenselization R κs) k
    change (g : Gal(Ω/K₀)) (algebraMap Ksh Ω _) = _
    rw [map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      hfix, hfix]

/-- **T2**, membership form: an automorphism `σ` of `Ω / K₀` fixes `Kˢʰ` if and only if it
stabilizes `O_Ω` and acts trivially on its residue field. -/
theorem mem_range_iff (σ : Gal(Ω/K₀)) :
    σ ∈ (AlgEquiv.restrictScalarsHom K₀ : Gal(Ω/Ksh) →* Gal(Ω/K₀)).range ↔
      ∃ h : σ ∈ (integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup K₀,
        (⟨σ, h⟩ : (integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup K₀) ∈
          (integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀ := by
  rw [range_restrictScalarsHom_eq_inertiaSubgroup R κs K₀ Ksh Ω]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.2, hg⟩
  · rintro ⟨h, hI⟩
    exact ⟨_, hI, rfl⟩

end StrictHenselizationGalois
