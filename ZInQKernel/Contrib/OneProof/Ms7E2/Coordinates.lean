import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Switch
import ZInQKernel.Contrib.OneProof.MsProp96.NonquadCoord

/-!
# Derivative classes and the common strict determinant factor

The remaining comparison is stated in terms of the actual finite and
singular class-functional determinant coordinates (4900–4906, 5147–5152),
including their common strict factor and integral unit normalizations.
The sign's integral representative is proved, rather than supplied.

A derivative cycle without a nonvanishing field can acquire that field
from an exact raw-coordinate unit relation. This does not derive a
retained determinant identification from equality of valuations alone.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E2

open NumberField IsDedekindDomain Matrix Module
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.CloudB3RC53.UniformSwitch

/-- Exact determinant identification still to be supplied by the retained
arithmetic triangles. `X` contains the finite/singular localization maps,
(4.2), the strict alternating volume, and admissible fractional complements.
No primitivity or integral complement is required. M/I, 4900–4906, 5147–5152. -/
structure RetainedDeterminantIdentification
    {A F : Type*} [CommRing A] [Field F] (ι : A →+* F) (u u' : F) where
  X : SwitchCoordData F
  mF : A
  mS : A
  hmF : IsUnit mF
  hmS : IsUnit mS
  hμF : X.μF = ι mF
  hμS : X.μS = ι mS
  hu : u = X.uF
  hu' : u' = X.uS

/-- A square-one sign in a field is the image of an integral sign. -/
theorem integral_sign_of_square_one
    {A F : Type*} [CommRing A] [Field F] (ι : A →+* F)
    {σ : F} (hσ : σ * σ = 1) : ∃ σ₀ : A, σ = ι σ₀ := by
  rcases mul_self_eq_one_iff.mp hσ with h | h
  · exact ⟨1, by rw [h, map_one]⟩
  · exact ⟨-1, by rw [h, map_neg, map_one]⟩

/-- Adapter to the exact coordinate step, with its integral sign proved.
The retained determinant identification itself is not asserted here. -/
def RetainedDeterminantIdentification.toCoordStep
    {A F : Type*} [CommRing A] [Field F] {ι : A →+* F} {u u' : F}
    (I : RetainedDeterminantIdentification ι u u') : CoordStep ι u u' :=
  let h := integral_sign_of_square_one ι I.X.hσ
  ⟨I.X, I.mF, I.mS, Classical.choose h, I.hmF, I.hmS,
    I.hμF, I.hμS, Classical.choose_spec h, I.hu, I.hu'⟩

/-- Forgetting the integral sign adds no satisfiability obstruction. -/
def RetainedDeterminantIdentification.ofCoordStep
    {A F : Type*} [CommRing A] [Field F] {ι : A →+* F} {u u' : F}
    (I : CoordStep ι u u') : RetainedDeterminantIdentification ι u u' :=
  ⟨I.X, I.mF, I.mS, I.hmF, I.hmS, I.hμF, I.hμS, I.hu, I.hu'⟩

/-- Exact non-vacuity equivalence for every coordinate and coefficient ring.
This is not a construction of arithmetic data from a surrogate plane. -/
theorem retainedDeterminantIdentification_iff_coordStep
    {A F : Type*} [CommRing A] [Field F] {ι : A →+* F} {u u' : F} :
    Nonempty (RetainedDeterminantIdentification ι u u') ↔ Nonempty (CoordStep ι u u') :=
  ⟨fun ⟨I⟩ => ⟨I.toCoordStep⟩, fun ⟨I⟩ => ⟨.ofCoordStep I⟩⟩

/-- The preserved factor is an integral unit, not merely an integral scalar. -/
theorem retained_identification_unit_relation
    {A F : Type*} [CommRing A] [Nontrivial A] [Field F]
    {ι : A →+* F} (hι : Function.Injective ι) {u u' : F}
    (I : RetainedDeterminantIdentification ι u u') :
    ∃ c : A, IsUnit c ∧ u = ι c * u' :=
  ZInQ.Contrib.OneProof.MsProp96.coordStep_relation_isUnit hι I.toCoordStep

/-- Exact determinant valuation preservation; a divisible localization
adds no valuation. -/
theorem retained_identification_equal_valuation
    {A F : Type*} [CommRing A] [Nontrivial A] [Field F]
    {ι : A →+* F} (hι : Function.Injective ι) {u u' : F}
    (I : RetainedDeterminantIdentification ι u u')
    (ν : AddValuation F (WithTop ℤ)) (hν : ∀ a : A, 0 ≤ ν (ι a)) : ν u = ν u' :=
  ZInQ.Contrib.OneProof.MsProp96.coordStep_valuation_eq hι I.toCoordStep ν hν

section Derivative

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite}
  {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  {A : AddressPackage C D F x Ψ U hU h28 hI}
  {T : Finset A.P.ι}
  {V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))}
  {v : ℕ → HeightOneSpectrum (𝓞 C.K)}

/-- The actual derivative data, before generic nonvanishing is read from
its determinant comparison. M/I, (4.2) and 5137–5153. -/
structure DerivativeData (X : TiedAt A T V v) (zF : Fin 2 → Lambda) where
  z : X.ι1 ⊕ Fin 2 → Lambda
  lam : X.ι2 → Lambda
  hz : X.cxS.d1 *ᵥ z = 0
  hlam : lam ᵥ* X.cxS.d1 = 0
  σ : (X.ι0 ⊕ Unit) ⊕ X.ι2 ≃ (X.ι1 ⊕ Fin 2) ⊕ (X.ι3 ⊕ Unit)
  n : ℕ
  hn1 : Fintype.card (X.ι1 ⊕ Fin 2) = Fintype.card X.ι0 + (n + 1)
  hn2 : Fintype.card X.ι2 = Fintype.card X.ι3 + (n + 1)
  J : Matrix (Fin 2) (Fin 2) Lambda
  hJ : J * J = 1
  h42 : z ∘ Sum.inr = J *ᵥ zF

/-- The raw determinant coordinate, retaining the actual cycle and functional. -/
def DerivativeData.rawCoord {X : TiedAt A T V v} {zF : Fin 2 → Lambda}
    (N : DerivativeData X zF) : FractionRing Lambda :=
  kmCoord (ZInQ.Contrib.OneProof.MsProp96.fcMap X.cxS lamToF)
    (lamToF ∘ N.z) (lamToF ∘ N.lam)
    (ZInQ.Contrib.OneProof.MsProp96.fcMap_hz _ _ N.hz)
    (ZInQ.Contrib.OneProof.MsProp96.fcMap_hlam _ _ N.hlam) N.σ

/-- The data become the exact existing derivative configuration, without
changing the cycle, the functional, or (4.2). -/
def DerivativeData.toNewCfg {X : TiedAt A T V v} {zF : Fin 2 → Lambda}
    (N : DerivativeData X zF) (hne : N.rawCoord ≠ 0) : NewCfg X zF where
  z := N.z
  lam := N.lam
  hz := N.hz
  hlam := N.hlam
  σ := N.σ
  n := N.n
  hn1 := N.hn1
  hn2 := N.hn2
  hne := hne
  J := N.J
  hJ := N.hJ
  h42 := N.h42

/-- Every existing derivative configuration supplies these data. Thus their
introduction is not a stronger satisfiability requirement. -/
def derivativeData_of_newCfg {X : TiedAt A T V v} {zF : Fin 2 → Lambda}
    (N : NewCfg X zF) : DerivativeData X zF :=
  ⟨N.z, N.lam, N.hz, N.hlam, N.σ, N.n, N.hn1, N.hn2, N.J, N.hJ, N.h42⟩

/-- An exact raw-coordinate relation with a unit of the height-one local
ring supplies generic nonvanishing. No global unit is demanded. -/
theorem derivative_nonzero_of_raw_unit_comparison
    {P : Ideal Lambda} [P.IsPrime] {X : TiedAt A T V v} {zF : Fin 2 → Lambda}
    (L : LimCfg) (N : DerivativeData X zF)
    (c : (Localization.AtPrime P)ˣ)
    (hcoord : N.rawCoord = toFracAt P (c : Localization.AtPrime P) *
      kmCoord (ZInQ.Contrib.OneProof.MsProp96.fcMap L.C lamToF)
        (lamToF ∘ L.z) (lamToF ∘ L.lam)
        (ZInQ.Contrib.OneProof.MsProp96.fcMap_hz _ _ L.hz)
        (ZInQ.Contrib.OneProof.MsProp96.fcMap_hlam _ _ L.hlam) L.σ) :
    N.rawCoord ≠ 0 := by
  rw [hcoord]
  exact mul_ne_zero ((c.isUnit.map (toFracAt P)).ne_zero) L.hne

/-- Adapter producing the exact derivative configuration from the actual
derivative data and common-factor comparison. -/
def newCfg_of_raw_unit_comparison
    {P : Ideal Lambda} [P.IsPrime] {X : TiedAt A T V v} {zF : Fin 2 → Lambda}
    (L : LimCfg) (N : DerivativeData X zF)
    (c : (Localization.AtPrime P)ˣ)
    (hcoord : N.rawCoord = toFracAt P (c : Localization.AtPrime P) *
      kmCoord (ZInQ.Contrib.OneProof.MsProp96.fcMap L.C lamToF)
        (lamToF ∘ L.z) (lamToF ∘ L.lam)
        (ZInQ.Contrib.OneProof.MsProp96.fcMap_hz _ _ L.hz)
        (ZInQ.Contrib.OneProof.MsProp96.fcMap_hlam _ _ L.hlam) L.σ) :
    NewCfg X zF :=
  N.toNewCfg (derivative_nonzero_of_raw_unit_comparison L N c hcoord)

/-- Exact remaining common-factor equation for the raw determinant coordinates
of the retained actual old and derivative classes. M/I, 4900–4906, 5147–5152.
The factor is a unit only of the specified height-one local ring. -/
def RawDerivativeUnitGap
    (P : Ideal Lambda) [P.IsPrime] {X : TiedAt A T V v} {zF : Fin 2 → Lambda}
    (L : LimCfg) (N : DerivativeData X zF) : Prop :=
  ∃ c : (Localization.AtPrime P)ˣ,
    N.rawCoord = toFracAt P (c : Localization.AtPrime P) *
      kmCoord (ZInQ.Contrib.OneProof.MsProp96.fcMap L.C lamToF)
        (lamToF ∘ L.z) (lamToF ∘ L.lam)
        (ZInQ.Contrib.OneProof.MsProp96.fcMap_hz _ _ L.hz)
        (ZInQ.Contrib.OneProof.MsProp96.fcMap_hlam _ _ L.hlam) L.σ

/-- A raw common-factor equation supplies the exact derivative configuration;
the existence of that equation for the arithmetic diagrams remains open. -/
theorem newCfg_of_rawUnitGap
    {P : Ideal Lambda} [P.IsPrime] {X : TiedAt A T V v} {zF : Fin 2 → Lambda}
    (L : LimCfg) (N : DerivativeData X zF) (I : RawDerivativeUnitGap P L N) :
    Nonempty (NewCfg X zF) := by
  obtain ⟨c, hc⟩ := I
  exact ⟨newCfg_of_raw_unit_comparison L N c hc⟩

/-- An involution preserves nonvanishing without any lattice primitivity. -/
theorem involution_mulVec_ne_zero {R : Type*} [CommRing R]
    (J : Matrix (Fin 2) (Fin 2) R) (hJ : J * J = 1)
    {w : Fin 2 → R} (hw : w ≠ 0) : J *ᵥ w ≠ 0 := by
  intro h
  apply hw
  calc
    w = J *ᵥ (J *ᵥ w) := by rw [mulVec_mulVec, hJ, one_mulVec]
    _ = 0 := by rw [h, mulVec_zero]

/-- Equation (4.2) makes the singular localization of the same actual
derivative nonzero whenever the old generic finite localization is nonzero.
This does not infer nonvanishing of its paired determinant coordinate. -/
theorem derivative_singular_nonzero
    {X : TiedAt A T V v} {zF : Fin 2 → Lambda}
    (N : DerivativeData X zF) (hzF : lamToF ∘ zF ≠ 0) :
    (lamToF ∘ N.z) ∘ Sum.inr ≠ 0 := by
  have hJ : N.J.map lamToF * N.J.map lamToF = 1 := by
    rw [← Matrix.map_mul, N.hJ, Matrix.map_one _ (map_zero _) (map_one _)]
  have h42 : (lamToF ∘ N.z) ∘ Sum.inr =
      N.J.map lamToF *ᵥ (lamToF ∘ zF) := by
    change lamToF ∘ (N.z ∘ Sum.inr) = _
    rw [N.h42]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  rw [h42]
  exact involution_mulVec_ne_zero _ hJ hzF

/-- The derivative relation at a zero old localization remains consistent;
no nonvanishing assertion is made in this case. -/
theorem derivative_singular_zero
    {X : TiedAt A T V v} {zF : Fin 2 → Lambda}
    (N : DerivativeData X zF) (hzF : zF = 0) : N.z ∘ Sum.inr = 0 := by
  calc
    N.z ∘ Sum.inr = N.J *ᵥ zF := N.h42
    _ = N.J *ᵥ (0 : Fin 2 → Lambda) := congrArg (fun w : Fin 2 → Lambda => N.J *ᵥ w) hzF
    _ = 0 := by rw [mulVec_zero]

end Derivative

end ZInQ.Contrib.OneProof.Ms7E2
