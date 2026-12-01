import ZInQKernel.Contrib.OneProof.EvenDensity.Symbol
import ZInQKernel.Contrib.OneProof.EvenDensity.Core
import ZInQKernel.Contrib.OneProof.RC.KSplitOldUnit.Transport

/-!
# The even density models from explicit inputs

Manuscript `diophantine_zq.tex`, App G (tex 10288–10318: "for the even source the divisions are
exact at every `U`", tex 9450–9452, 9570–9573, 9916) and App F (tex 9638–9976, proof of
Proposition F.5).

`EvenDensityModels W D (RevGen S G.r)` asks, at every operator budget `B`, for a density model of
the reading of the transported source `G`. It is reduced here to one package per budget,
`EvenModelPackage`, whose fields are exactly the data of the constituent model on the actual
forms `F_U = θ H_U` that the tree cannot construct:

* `core`: the constituent representations, the integral module, its Fourier expansion, the forms,
  the readings, the two ELLIOT orbit identities and the finite fields with inertia bounds
  (`ConstituentCore`); the fields `kummer`, `finiteIndex`, `chebotarev` are PROVED from it;
* `ι`: the coefficient place, a ring map from the valuation ring of the phases;
* `A`, `hecke`: the positive Fourier coordinates and the good Hecke formula on the forms;
* `forms`: the Fourier coefficients of `F_U` are those of `θ H_U`, where `H_U` is the divided
  (O.11) form of the transported source (`evenHOf`) — this pins the forms to the source;
* `localData`: the local structure at the added primes (`O12.LocalInput`; Casselman, Carayol).

Everything else is PROVED: the source hypotheses at every truncation (`transported_sourceHyp`),
the phase condition (`transported_eta_phase`), the source symbol (`transported_symbol`), the theta
data and both ELLIOT inputs `reading`, `o12` (`inputs_of_exactSource`), the density form with
Chebotarev from the density theorem (`evenDensityModels_of_constituent_fields`).

Main results:
* `evenDensityModels_of_packages`: `EvenDensityModels` from the label support, the lower bound,
  the order provenance of the App E witness, a place, and a package at every budget;
* `evenDensityModels_of_oldUnit`: the same with the lower bound from the old source and the old
  unit at the companion (`transported_lower_of_companion_old_unit`);
* `evenDensityModels_forall`: the form quantified over every transported source on `S`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits KSplitOldUnit
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open NumberField

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]

/-- **The type character of the even labels detects the radicals of its support** (PROVED,
`typChar_detects_radicals`: `4p ∣ m₂` for every prime `p ∣ m₂`). -/
theorem evenRadicals (D : LabelData W) :
    TypeDetectsRadicals (L := SqClass D.m₂) (typChar D.m₂) D.T₂.m.primeFactors := by
  apply typChar_detects_radicals
  · exact D.four₂
  · intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    change p ∣ D.m₂ at hpd
    by_cases h2 : p = 2
    · subst h2
      exact D.eight₂
    · have hc : Nat.Coprime 4 p := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hpp).mpr (Ne.symm h2))
      exact hc.mul_dvd_of_dvd_of_dvd D.four₂ hpd

/-- The type character of the even labels reads the types (PROVED). -/
theorem evenTypeChar (D : LabelData W) : IsTypeChar D.T₂ (typChar D.m₂) :=
  isTypeChar_typeData D.m₂ D.m₂_pos D.four₂

section Package

variable (D : LabelData W) (G : GenuineEvenSource L hk S) (V : Place F)
  (H : PhaseScalarsAt G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))

/-- The source hypotheses of the transported source in a coefficient ring receiving the
valuation ring (PROVED). -/
theorem mappedHyp {O : Type*} [CommRing O] (ι : V.complexIntegers →+* O) (t : ℕ) :
    SourceHyp t 0 (fun n => ι (etaLift G H n)) D.T₂.Good (S0Filter S 1) (apk W)
      (fun n => ι (transportedLift D G H hS hlow n)) :=
  sourceHyp_map ι (transported_sourceHyp D G H hS hlow t)

/-- **The package of the constituent model on `F_U = θ H_U` at one budget** (the inputs of
App F that the tree does not construct; kinds in the module docstring). -/
structure EvenModelPackage (B : ℕ) where
  /-- the constituent data with finite fields -/
  core : ConstituentCore D.T₂ B (typChar D.m₂)
  charZero : CharZero core.K
  /-- the residue field of the coefficient ring -/
  maximal : core.m.IsMaximal
  /-- the coefficient place on the phases and character values -/
  ι : V.complexIntegers →+* core.O
  /-- the positive Fourier coordinates and the coefficient-one reading -/
  A : FourierData (core.toModel (RevGen S G.r) (apk W) (evenRadicals D))
  /-- the good Hecke formula on the forms -/
  hecke : A.FormwiseHecke
  /-- the parity of the unary correction -/
  i : Fin 2
  /-- the forms are `θ H_U` for the divided transported source -/
  forms : ∀ U : Finset ℕ, (∀ p ∈ U, D.T₂.Good p) → U.card + 1 ≤ B → ∀ n, n ≠ 0 →
    A.coeff n ((core.toModel (RevGen S G.r) (apk W) (evenRadicals D)).F U) =
      ThetaCoeff.timesTheta
        (evenHOf (mappedHyp D G V H hS hlow ι) i U) n
  /-- the local structure at the added primes -/
  localData : LocalInput A

variable {D G V H hS hlow}

namespace EvenModelPackage

variable {B : ℕ} (P : EvenModelPackage D G V H hS hlow B)

/-- The constituent model of the package. -/
abbrev model : GaloisConstituentModel D.T₂ (RevGen S G.r) (apk W) B (typChar D.m₂) :=
  P.core.toModel (RevGen S G.r) (apk W) (evenRadicals D)

/-- **Both ELLIOT inputs of the package's model** (PROVED: theta data of the transported source,
`inputs_of_exactSource`). -/
theorem inputs (hG : PhaseOrigin G.P) : P.model.Inputs := by
  let _ : CharZero P.model.K := P.charZero
  refine inputs_of_exactSource P.A (mappedHyp D G V H hS hlow P.ι) P.i P.maximal ?_ P.hecke
    P.forms ?_ P.localData (evenTypeChar D)
  · intro p hp
    obtain ⟨t, ht⟩ := transported_eta_phase D G H hS hG hp
    have h := congrArg P.ι ht
    rw [map_pow, map_one] at h
    exact ⟨t, h⟩
  · intro U q hU hq hqU _ b hb
    exact transported_symbol D G H hS hlow P.A.integral_inclusion P.maximal P.core.two_mem P.ι
      hU hq hqU b hb

end EvenModelPackage

/-- **`EvenDensityModels` from a package at every budget** (PROVED). Inputs: the label support
`D.m₂.primeFactors = S`, the lower bound `hlow`, the order provenance of the App E witness
`hG`, a place `V` above two carrying the phases (`H`), and `EvenModelPackage` at every `B`. -/
theorem evenDensityModels_of_packages (hG : PhaseOrigin G.P)
    (P : ∀ B, EvenModelPackage D G V H hS hlow B) : EvenDensityModels W D (RevGen S G.r) :=
  evenDensityModels_of_constituent_fields D G fun B =>
    ⟨(P B).model, (P B).inputs hG,
      (P B).core.toModel_fields (RevGen S G.r) (apk W) (evenRadicals D)⟩

end Package

/-- **`EvenDensityModels` with the lower bound from the old unit** (PROVED): the lower bound is
`transported_lower_of_companion_old_unit` for an old source `O` whose supports lie in `S`, with
the old unit at the companion; a place is chosen by `common_phase_scalars`. -/
theorem evenDensityModels_of_oldUnit (D : LabelData W) (G : GenuineEvenSource L hk S)
    (hS : D.m₂.primeFactors = S) {S₀ B₀ : Finset ℕ} {D₀ : ℕ} (O : OldSource L S₀ B₀ D₀)
    (hS₀ : S₀ ⊆ S) (hB₀ : B₀ ⊆ S) (hkS : W.kfin.natAbs.primeFactors ⊆ S)
    (hunit : CompanionOldUnit O W.kfin) (hG : PhaseOrigin G.P)
    (P : ∀ (e : ℕ) (V : Place (PhaseField e)) (H : PhaseScalarsAt G.P V) (B : ℕ),
      Nonempty (EvenModelPackage D G V H hS
        (transported_lower_of_companion_old_unit O G hS₀ hB₀ hkS hunit) B)) :
    EvenDensityModels W D (RevGen S G.r) := by
  obtain ⟨e, V, H, -⟩ := common_phase_scalars hG hG
  exact evenDensityModels_of_packages hG fun B => Classical.choice (P e V H B)

/-- **The form for every transported source on `S`** (PROVED), as required by the address
reduction (the even half of its even inputs): for every normalization `C` with `C.Lstar =
W.Lstar` and every transported source `G` on `S`, the lower bound, the order provenance, a place
and the packages. -/
theorem evenDensityModels_forall (D : LabelData W) (hS : D.m₂.primeFactors = S)
    (h : ∀ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0)
      (G : GenuineEvenSource C hk S), C.Lstar = W.Lstar →
      ∃ (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
        (e : ℕ) (V : Place (PhaseField e)) (H : PhaseScalarsAt G.P V),
        PhaseOrigin G.P ∧ ∀ B, Nonempty (EvenModelPackage D G V H hS hlow B)) :
    ∀ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0)
      (G : GenuineEvenSource C hk S), C.Lstar = W.Lstar →
        EvenDensityModels W D (RevGen S G.r) := by
  intro C hk G hC
  obtain ⟨hlow, e, V, H, hG, P⟩ := h C hk G hC
  exact evenDensityModels_of_packages hG fun B => Classical.choice (P B)

end ZInQ.Manuscript.RC.EvenDensity
