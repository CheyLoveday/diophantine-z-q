import ZInQKernel.Contrib.OneProof.K16PlaceFrobLiftTransport
import ZInQKernel.Contrib.OneProof.KatoOddPlaceActiveCone
import ZInQKernel.Contrib.OneProof.K16InertiaH1ComparisonFrobenius

/-!
# The Frobenius lift at the K16 odd place

Setting: the deleted odd place `v` of the K16 lane, `R = katoOddPlaceLocalRing K v` with residue
field `κ` (finite, `katoOddPlace_residueField_finite`) and fraction field `K₀ = Frac R`, `Ω` a
separable closure of `κ`, `R' = katoOddPlaceStrict K v Ω` (the strict henselization),
`Kˢʰ = Frac R'`, `Ω'` a separable closure of `Kˢʰ`, `O = O_{Ω'}` the integral closure of `R'`
in `Ω'`, `D = katoOddPlaceD ⊆ Gal(Ω'/K₀)` and `I = katoOddPlaceI ⊆ D` (Mathlib's decomposition
and inertia subgroups of `O`), `q = #κ`.

F1 (identification). `katoOddPlaceInertiaEquivI : Gal(Ω'/Kˢʰ) ≃ₜ* I` (restriction of scalars,
`k16Place_inertiaEquivI_coe`), built from `katoOddPlaceInertiaEquiv`. The field-level setting of
the tame files is `k16PlaceIVD : InertiaValuationData Kˢʰ Ω' O ϖ` with `ϖ` the image of a
uniformizer of `R` (so `ϖ ∈ K₀`). `HasTwoAdicFrobenius` moves along `katoOddPlaceInertiaEquivI`
(`k16Place_hq`) and so does continuous `H¹` (`contH1PullEquiv`, `k16Place_h1TrivEquiv_transport`).

F2 (Frobenius lift). Any `Φ ∈ D` with `Φ I = katoOddPlaceFrob` (e.g. `k16PlaceFrobLift`, the
canonical lift `galLift` of the arithmetic Frobenius, or any element given by
`k16Place_exists_frobLift`) induces `x ↦ x ^ q` on `Ω` (`k16Place_residueGalHom`) and satisfies
the three hypotheses of the tame files: `k16Place_hΦK`, `k16Place_hϖ`, `k16Place_hres`. Hence
`k16Place_htame_field` and `k16Place_h1TrivEquiv_frob`.

F3 (bridge to the `D`/`I`-level files). `conjInv I Φ` corresponds to `frobConj Φ` under
`katoOddPlaceInertiaEquivI` (`k16Place_conjInv_eq`). With `N' = k16PlaceN'` (image of
`kummerN`) and
`F = k16PlaceF` (image of the Kummer generator `k16PlaceKummerGen` that also serves the field
level), `k16Place_hq : HasTwoAdicFrobenius N' F` and `k16Place_htame` gives the tame relation
`∀ U ≤ I open, F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U` in exactly the shape consumed by
`levelCohEquiv_frob_inv` and `levelCycEquiv_frob_sub`.
-/

universe u

noncomputable section

attribute [local instance] IsSepClosure.sep_closed

namespace ZInQ.Contrib.K16LocalCone

open IsLocalRing StrictHenselizationGalois ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.TwoAdicCohomology ZInQ.Contrib.TwoAdicInertia

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-! ### F1: the identification `Gal(Ω'/Kˢʰ) ≃ₜ* I` and the field-level setting -/

/-- `katoOddPlaceInertiaEquivI : Gal(Ω'/Kˢʰ) ≃ₜ* I_v` (base tree) is restriction of scalars. -/
theorem k16Place_inertiaEquivI_coe (τ : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) :
    (((katoOddPlaceInertiaEquivI K v Ω Ω' τ : katoOddPlaceI K v Ω Ω') : katoOddPlaceD K v Ω Ω') :
        Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) =
      τ.restrictScalars (FractionRing (katoOddPlaceLocalRing K v)) := by
  rw [katoOddPlaceInertiaEquivI, ContinuousMulEquiv.trans_apply,
    subgroupMapSubtypeContinuousMulEquiv_coe, katoOddPlaceInertiaEquiv_apply]

omit [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **The field-level inertia setting at the K16 place**: `InertiaValuationData Kˢʰ Ω' O ϖ` with
`ϖ` the image of the uniformizer `placeUniformizer R K₀ ∈ K₀`. -/
theorem k16PlaceIVD :
    InertiaValuationData (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
      (integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω')
      (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
        (FractionRing (katoOddPlaceStrict K v Ω))
        (placeUniformizer (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v)))) :=
  placeInertiaValuationData (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω' (katoOddPlace_two_isUnit' K v)

/-- The Kummer subgroup `N ≤ Gal(Ω'/Kˢʰ)` fixing all `2`-power roots of `ϖ`. -/
abbrev k16PlaceKummerN : Subgroup Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) :=
  kummerN (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v Ω))
      (placeUniformizer (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v))))
    (k16PlaceIVD K v Ω Ω').two_ne_zero

/-- The Kummer generator `F₀ ∈ Gal(Ω'/Kˢʰ)` (negating `√ϖ`), chosen by
`exists_kummerFrobenius`. -/
def k16PlaceKummerGen : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) :=
  Classical.choose (exists_kummerFrobenius (k16PlaceIVD K v Ω Ω'))

omit [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
theorem k16Place_hq₀ :
    HasTwoAdicFrobenius (k16PlaceKummerN K v Ω Ω') (k16PlaceKummerGen K v Ω Ω') :=
  ⟨kummerN_normal (k16PlaceIVD K v Ω Ω'), fun U hU => kummerN_odd_index (k16PlaceIVD K v Ω Ω') U hU,
    Classical.choose_spec (exists_kummerFrobenius (k16PlaceIVD K v Ω Ω'))⟩

/-- `N' ≤ I_v`: the image of the Kummer subgroup. -/
def k16PlaceN' : Subgroup (katoOddPlaceI K v Ω Ω') :=
  (k16PlaceKummerN K v Ω Ω').map (katoOddPlaceInertiaEquivI K v Ω Ω').toMulEquiv.toMonoidHom

/-- `F ∈ I_v`: the image of the Kummer generator. -/
def k16PlaceF : katoOddPlaceI K v Ω Ω' := katoOddPlaceInertiaEquivI K v Ω Ω' (k16PlaceKummerGen K v Ω Ω')

/-- **`HasTwoAdicFrobenius` for `I_v`** (Mathlib's inertia subgroup), transported. -/
theorem k16Place_hq : HasTwoAdicFrobenius (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') :=
  hasTwoAdicFrobenius_map_equiv (k16Place_hq₀ K v Ω Ω') (katoOddPlaceInertiaEquivI K v Ω Ω')

/-- **Continuous `H¹` transport**: for a `2`-primary group `M` with trivial actions of `I_v`
and of `Gal(Ω'/Kˢʰ)`, the evaluation isomorphisms `H¹(I_v, M) ≃+ M` (at `F`) and
`H¹(Gal(Ω'/Kˢʰ), M) ≃+ M` (at `F₀`) agree through `contH1PullEquiv`. -/
theorem k16Place_h1TrivEquiv_transport {A : Type u} [AddCommGroup A]
    [DistribMulAction (katoOddPlaceI K v Ω Ω') A]
    [DistribMulAction Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) A]
    (htrivI : ∀ (g : katoOddPlaceI K v Ω Ω') (m : A), g • m = m)
    (htrivG : ∀ (g : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) (m : A), g • m = m)
    (hA : IsTwoPrimary A) (x : contH1 (katoOddPlaceI K v Ω Ω') A) :
    h1TrivEquiv (k16Place_hq K v Ω Ω') htrivI hA x =
      h1TrivEquiv (k16Place_hq₀ K v Ω Ω') htrivG hA
        (contH1PullEquiv (katoOddPlaceInertiaEquivI K v Ω Ω')
          (fun g m => by rw [htrivI, htrivG]) x) :=
  h1TrivEquiv_contH1PullEquiv _ _ (k16Place_hq₀ K v Ω Ω') htrivG htrivI hA x

/-! ### F2: the Frobenius lift -/

/-- The residue Galois map of `D_v`, `D_v → Gal(Ω/κ)`. -/
abbrev k16PlaceResidueGalHom :
    katoOddPlaceD K v Ω Ω' →* Gal(Ω / ResidueField (katoOddPlaceLocalRing K v)) :=
  residueGalHom (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

/-- A lift `Φ ∈ D_v` of `katoOddPlaceFrob` induces `x ↦ x ^ #κ` on `Ω`. -/
theorem k16Place_residueGalHom (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (x : Ω) :
    k16PlaceResidueGalHom K v Ω Ω' Φ x = x ^ Nat.card (ResidueField (katoOddPlaceLocalRing K v)) := by
  have h := congrArg (katoOddPlaceQuotientInertiaEquiv K v Ω Ω') hΦ
  rw [katoOddPlaceFrob, ContinuousMulEquiv.apply_symm_apply] at h
  have h1 : k16PlaceResidueGalHom K v Ω Ω' Φ =
      ZInQ.Contrib.FiniteFieldGalois.frobenius (ResidueField (katoOddPlaceLocalRing K v)) Ω := h
  rw [h1]
  have h2 := ZInQ.Contrib.FiniteFieldGalois.frobenius_pow_apply
    (ResidueField (katoOddPlaceLocalRing K v)) Ω 1 x
  rw [pow_one, pow_one] at h2
  exact h2

/-- **Existence of a Frobenius lift in `D_v`.** -/
theorem k16Place_exists_frobLift : ∃ Φ : katoOddPlaceD K v Ω Ω',
    (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω' :=
  QuotientGroup.mk_surjective _

/-- **The canonical Frobenius lift**: the extension `galLift` of the arithmetic Frobenius of
`Ω/κ` (through the twist of `R'`) to `Ω'`. -/
def k16PlaceFrobLift : katoOddPlaceD K v Ω Ω' :=
  ⟨galLift (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
      (ZInQ.Contrib.FiniteFieldGalois.frobenius (ResidueField (katoOddPlaceLocalRing K v)) Ω),
    galLift_mem_decomp _ _ _ _ _ _⟩

theorem k16PlaceFrobLift_mk :
    (k16PlaceFrobLift K v Ω Ω' : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') =
      katoOddPlaceFrob K v Ω Ω' := by
  apply (katoOddPlaceQuotientInertiaEquiv K v Ω Ω').injective
  rw [katoOddPlaceFrob, ContinuousMulEquiv.apply_symm_apply]
  exact residueGalHom_galLift _ _ _ _ _ _

/-- **`hΦK`** at the K16 place: every `Φ ∈ D_v` maps `Kˢʰ` into `Kˢʰ`. -/
theorem k16Place_hΦK (Φ : katoOddPlaceD K v Ω Ω') (c : FractionRing (katoOddPlaceStrict K v Ω)) :
    ∃ c' : FractionRing (katoOddPlaceStrict K v Ω),
      (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
          (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' c) =
        algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' c' :=
  decomp_mapsTo_Ksh (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω' Φ c

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- **`hϖ`** at the K16 place. -/
theorem k16Place_hϖ (Φ : katoOddPlaceD K v Ω Ω') :
    (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
          (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
            (FractionRing (katoOddPlaceStrict K v Ω))
            (placeUniformizer (katoOddPlaceLocalRing K v)
              (FractionRing (katoOddPlaceLocalRing K v))))) =
      algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
        (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
          (FractionRing (katoOddPlaceStrict K v Ω))
          (placeUniformizer (katoOddPlaceLocalRing K v)
            (FractionRing (katoOddPlaceLocalRing K v)))) :=
  placeFrob_hϖ (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω' Φ

/-- **`hres`** at the K16 place: a lift of `katoOddPlaceFrob` acts on the residue field of `O`
as `x ↦ x ^ #κ`. -/
theorem k16Place_hres (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω') :
    ∀ y ∈ integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω',
      (integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω').valuation
          ((Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) y -
            y ^ Nat.card (ResidueField (katoOddPlaceLocalRing K v))) < 1 :=
  placeFrob_hres (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω' Φ _ (k16Place_residueGalHom K v Ω Ω' Φ hΦ)

/-- **Field-level tame relation at the K16 place**, all hypotheses on `Φ` discharged. -/
theorem k16Place_htame_field (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (F : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) :
    ∀ U : Subgroup Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)),
      IsOpen (U : Set Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) →
        F⁻¹ * frobConj (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
            (k16Place_hΦK K v Ω Ω' Φ) F ^ Nat.card (ResidueField (katoOddPlaceLocalRing K v)) ∈
          k16PlaceKummerN K v Ω Ω' ⊔ U :=
  htame_of_frobLift (k16PlaceIVD K v Ω Ω') _ (k16Place_hΦK K v Ω Ω' Φ) (k16Place_hϖ K v Ω Ω' Φ) _
    (k16Place_hres K v Ω Ω' Φ hΦ) F

/-- **Frobenius on `H¹(Gal(Ω'/Kˢʰ), M)` at the K16 place** (`h1TrivEquiv_frob_of_frobLift` with
the Kummer generator `F₀` and all hypotheses on `Φ` discharged):
`q • e [Φ · f] = Fr_M (e [f])`. -/
theorem k16Place_h1TrivEquiv_frob (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    {A : Type u} [AddCommGroup A] [DistribMulAction Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) A]
    (htriv : ∀ (g : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) (m : A), g • m = m)
    (hA : IsTwoPrimary A) (FrM : A →+ A)
    (f : contCocycles1 Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) A) :
    haveI : Algebra.IsIntegral (FractionRing (katoOddPlaceStrict K v Ω)) Ω' :=
      ⟨Algebra.IsSeparable.isIntegral _⟩
    Nat.card (ResidueField (katoOddPlaceLocalRing K v)) •
        h1TrivEquiv (k16Place_hq₀ K v Ω Ω') htriv hA (QuotientAddGroup.mk
          (frobCocycle htriv (frobConj (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
            (k16Place_hΦK K v Ω Ω' Φ)) (frobConj_continuous _ (k16Place_hΦK K v Ω Ω' Φ)) FrM f)) =
      FrM (h1TrivEquiv (k16Place_hq₀ K v Ω Ω') htriv hA (QuotientAddGroup.mk f)) :=
  h1TrivEquiv_frob_of_frobLift (k16PlaceIVD K v Ω Ω') _ (k16Place_hΦK K v Ω Ω' Φ)
    (k16Place_hϖ K v Ω Ω' Φ) _ (k16Place_hres K v Ω Ω' Φ hΦ) (k16Place_hq₀ K v Ω Ω') htriv hA FrM f

/-! ### F3: bridge to the `D`/`I`-level files -/

/-- **`conjInv I Φ` is `frobConj Φ`** under `Gal(Ω'/Kˢʰ) ≃ₜ* I_v`. -/
theorem k16Place_conjInv_eq (Φ : katoOddPlaceD K v Ω Ω')
    (τ : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) :
    conjInv (katoOddPlaceI K v Ω Ω') Φ (katoOddPlaceInertiaEquivI K v Ω Ω' τ) =
      katoOddPlaceInertiaEquivI K v Ω Ω'
        (frobConj (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
          (k16Place_hΦK K v Ω Ω' Φ) τ) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [conjInv_coe, k16Place_inertiaEquivI_coe, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, k16Place_inertiaEquivI_coe]
  ext y
  rfl

/-- **The tame relation at the K16 place, in the `D`/`I` shape** of `levelCohEquiv_frob_inv`
and `levelCycEquiv_frob_sub`: for a lift `Φ ∈ D_v` of `katoOddPlaceFrob`,
`∀ U ≤ I_v open, F⁻¹ * conjInv I_v Φ F ^ q ∈ N' ⊔ U`, with `N' = k16PlaceN'`, `F = k16PlaceF`
(`k16Place_hq : HasTwoAdicFrobenius N' F`), `q = #κ`. -/
theorem k16Place_htame (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω') :
    ∀ U : Subgroup (katoOddPlaceI K v Ω Ω'), IsOpen (U : Set (katoOddPlaceI K v Ω Ω')) →
      (k16PlaceF K v Ω Ω')⁻¹ * conjInv (katoOddPlaceI K v Ω Ω') Φ (k16PlaceF K v Ω Ω') ^
          Nat.card (ResidueField (katoOddPlaceLocalRing K v)) ∈ k16PlaceN' K v Ω Ω' ⊔ U := by
  intro U hU
  set e := katoOddPlaceInertiaEquivI K v Ω Ω'
  have hUo : IsOpen ((U.comap e.toMulEquiv.toMonoidHom :
      Subgroup Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) :
        Set Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) := hU.preimage e.continuous
  have h := k16Place_htame_field K v Ω Ω' Φ hΦ (k16PlaceKummerGen K v Ω Ω') _ hUo
  have hmem := Subgroup.mem_map_of_mem e.toMulEquiv.toMonoidHom h
  rw [Subgroup.map_sup] at hmem
  have hle := sup_le_sup_left (Subgroup.map_comap_le e.toMulEquiv.toMonoidHom U)
    ((k16PlaceKummerN K v Ω Ω').map e.toMulEquiv.toMonoidHom)
  have hx := hle hmem
  rw [k16PlaceF, k16Place_conjInv_eq, ← map_pow, ← map_inv, ← map_mul]
  exact hx

/-- **The `D`/`I`-level package at the K16 place**: explicit `N' ≤ I_v`, `F ∈ I_v` with
`HasTwoAdicFrobenius N' F`, and the tame relation for every lift of `katoOddPlaceFrob`; the same
`F` is the image of the Kummer generator used at the field level. -/
theorem k16Place_tame_package :
    HasTwoAdicFrobenius (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') ∧
      k16PlaceF K v Ω Ω' = katoOddPlaceInertiaEquivI K v Ω Ω' (k16PlaceKummerGen K v Ω Ω') ∧
      ∀ Φ : katoOddPlaceD K v Ω Ω',
        (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω' →
        ∀ U : Subgroup (katoOddPlaceI K v Ω Ω'), IsOpen (U : Set (katoOddPlaceI K v Ω Ω')) →
          (k16PlaceF K v Ω Ω')⁻¹ * conjInv (katoOddPlaceI K v Ω Ω') Φ (k16PlaceF K v Ω Ω') ^
              Nat.card (ResidueField (katoOddPlaceLocalRing K v)) ∈ k16PlaceN' K v Ω Ω' ⊔ U :=
  ⟨k16Place_hq K v Ω Ω', rfl, k16Place_htame K v Ω Ω'⟩

end ZInQ.Contrib.K16LocalCone
