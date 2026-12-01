import ZInQKernel.Contrib.OneProof.K16IwasawaGlueMod
import ZInQKernel.Contrib.OneProof.K16CoeffModDeck
import ZInQKernel.Contrib.OneProof.K16CoeffTate
import ZInQKernel.Contrib.OneProof.RC.Even.EllPlaces
import ZInQKernel.Contrib.OneProof.RC.Even.K16RSide

/-! # The K16 cone data of `E_ℓ` and a constituent of a binary family, at every `A_𝔭`

All choices are fixed:
* `K = ℚ`, `M = ellFamilyM ℓ fam`, `Ω_K = Qbar = AlgebraicClosure ℚ`, `π = id`;
* at every deleted odd place `v`: `Ω v = SeparableClosure κ(R_v)`, `Ω' v = SeparableClosure (Frac Rˢʰ_v)`
  (`katoGapAΩ`, `katoGapAΩ'`), the embedding `coeffEmbedding`, the closed Gap A instance;
* the coefficient system `M_n = T/2ⁿ(χ) ⊗ ℤ/2ⁿ[Γ_n]` (`concS`), with `χ = familyChar` the
  constituent's quadratic character, `ιs` / `hτ` / `hg` / `hNfin` from the coefficient lane;
* `P_{v,n} = concPd`, with its `ℤ/2ⁿ`-coordinates `concEPmod` and deck character
  `deckGamma n (concDeckChar)`, through `katoK16ConeDataMod` (integral deck lifts);
* the lattice `T_v = T₂E` with the `χ`-twisted action `concTateTwist`, the reductions `concRed`, and
  the twisted representation `twistRep (concρT) (χ ∘ ρ_v)`, whose `2`-adic continuity is
  `isTwoAdicContinuous_twist`;
* `R = A_𝔭` with the inputs `k16RSide 𝔭`.

`katoK16ConeDataConc` (any elliptic `E`, any `χ` with open kernel, any `R`) and
`katoK16EllConeData ℓ hℓ fam x 𝔭 : K16ConeData (Localization.AtPrime 𝔭)` take no further
hypotheses.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Conc

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel

variable {M : ℕ} [NeZero M]

/-- The field structure of `Ω v` (named, so that families over `v` resolve). -/
@[instance_reducible]
def katoK16ConcΩField (v : oddClosedSupport ℚ M) : Field (katoGapAΩ ℚ v) := inferInstance

/-- The field structure of `Ω' v`. -/
@[instance_reducible]
def katoK16ConcΩ'Field (v : oddClosedSupport ℚ M) : Field (katoGapAΩ' ℚ v) := inferInstance

attribute [local instance] katoK16ConcΩField katoK16ConcΩ'Field

/-- `κ_v → Ω v`. -/
@[instance_reducible]
def katoK16ConcΩResAlgebra (v : oddClosedSupport ℚ M) :
    Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) (katoGapAΩ ℚ v) := inferInstance

/-- `Frac Rˢʰ_v → Ω' v`. -/
@[instance_reducible]
def katoK16ConcΩ'FracStrictAlgebra (v : oddClosedSupport ℚ M) :
    Algebra (FractionRing (katoOddPlaceStrict ℚ v (katoGapAΩ ℚ v))) (katoGapAΩ' ℚ v) :=
  inferInstance

attribute [local instance] katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra

omit [NeZero M] in
theorem katoK16ConcΩ_isSepClosure (v : oddClosedSupport ℚ M) :
    IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) (katoGapAΩ ℚ v) := inferInstance

theorem katoK16ConcΩ'_isSepClosure (v : oddClosedSupport ℚ M) :
    IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (katoGapAΩ ℚ v))) (katoGapAΩ' ℚ v) :=
  inferInstance

omit [NeZero M] in
theorem katoK16ConcΩ_isSepClosed (v : oddClosedSupport ℚ M) : IsSepClosed (katoGapAΩ ℚ v) :=
  inferInstance

theorem katoK16ConcΩ'_isSepClosed (v : oddClosedSupport ℚ M) : IsSepClosed (katoGapAΩ' ℚ v) :=
  inferInstance

attribute [local instance] katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure
  katoK16ConcΩ_isSepClosed katoK16ConcΩ'_isSepClosed

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- The embedding data at `v` for the separable closures. -/
abbrev katoK16ConcEmb (v : oddClosedSupport ℚ M) :
    OddPlaceEmbedding v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) Qb :=
  concEmb v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)

/-- The `χ`-twisted representation of `D_v` on `T₂E`. -/
abbrev katoK16ConcρT (v : oddClosedSupport ℚ M) :
    katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) →* AddMonoid.End (ellTate E Qb) :=
  twistRep (concρT E (katoK16ConcEmb v)) (concχD χ (katoK16ConcEmb v))

omit [E.IsElliptic] in
include hχ in
theorem katoK16ConcρT_cont (v : oddClosedSupport ℚ M) :
    IsTwoAdicContinuous (katoK16ConcρT E χ v) :=
  isTwoAdicContinuous_twist _ (concρT_cont E (katoK16ConcEmb v)) _
    (hχ.preimage (katoK16ConcEmb v).hρ)

/-- **The K16 cone data for `T₂E(χ) ⊗ ℤ/2ⁿ[Γ_n]` over `ℚ`**, any coefficient ring `R`. -/
def katoK16ConeDataConc
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R)) :
    K16ConeData R :=
  letI _iT : ∀ v : oddClosedSupport ℚ M,
      DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) (ellTate E Qb) :=
    fun v => concTateTwist E χ (katoK16ConcEmb v)
  haveI _iC : ∀ v : oddClosedSupport ℚ M,
      SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2] (ellTate E Qb) :=
    fun v => concTateTwist_smulComm E χ (katoK16ConcEmb v)
  katoK16ConeDataMod (K := ℚ) (M := M) (X := concX (M := M) E χ hχ)
    (τ := coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ))
    (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ))
    (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
    (T := fun _ => ellTate E Qb)
    (N := fun v n => concN E χ hχ (katoK16ConcEmb v) n)
    (πN := fun v n => concπN E χ hχ (katoK16ConcEmb v) n)
    (red := fun v k => concRed E χ hχ (katoK16ConcEmb v) k)
    (hr := fun v k => concRed_isLevelReduction E χ hχ (katoK16ConcEmb v) k)
    (hπr := fun v k t => concRed_hπr E χ hχ (katoK16ConcEmb v) k t)
    (hred := fun v k t => concRed_twist E χ hχ (katoK16ConcEmb v) k _ t)
    (ρT := katoK16ConcρT E χ) (hcont := katoK16ConcρT_cont E χ hχ)
    (hρ := fun _ _ _ => rfl)
    (Pmod := fun v n => concPd (katoK16ConcEmb v) n)
    (πPmod := fun v n => concπP (katoK16ConcEmb v) n)
    (ePmod := fun v n => concEPmod (katoK16ConcEmb v) n)
    (γ := fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
    (hdeck := fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
    (hcPmod := fun v => conc_hcPmod (katoK16ConcEmb v))
    (hNtors := fun v n m => (concRed_isLevelReduction E χ hχ (katoK16ConcEmb v) n).two_pow_nsmul m)
    (rmulMod := fun v n g => concRmul (katoK16ConcEmb v) n g)
    (hrmulMod := fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
      (concEPmod (katoK16ConcEmb v) n p))
    (hPmod := fun v n => conc_hPmod_frob (katoK16ConcEmb v)
      (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
    (ιs := fun v n => concιsK16 E χ hχ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (hτ := fun v n => conc_hτ E χ hχ (katoK16ConcEmb v) coeff_hGS n)
    (hg := fun v n g => conc_hg E χ hχ (katoK16ConcEmb v) coeff_hGS n g)
    (hc := conc_hc E χ hχ) (htors := conc_htors E χ hχ)
    (hNfin := fun v n => conc_hNfinK16 E χ hχ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (hrk := fun _ => finrank_ellTate E Qb) R hR h2

include E hχ in
/-- **The cone data at `A_𝔭`**, with the `R`-side inputs `k16RSide 𝔭`. -/
def katoK16ConeDataConcAtPrime (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    K16ConeData (Localization.AtPrime 𝔭) :=
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := (k16RSide 𝔭).alg
  haveI _iD : IsDomain (Localization.AtPrime 𝔭) := (k16RSide 𝔭).isDomain
  haveI _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := (k16RSide 𝔭).flat
  katoK16ConeDataConc (M := M) E χ hχ (Localization.AtPrime 𝔭) (k16RSide 𝔭).hR (k16RSide 𝔭).h2

end Conc

section Ell

variable {N₀ : ℕ}

/-- **The K16 cone data of `E_ℓ` and the constituent `x` of `fam`, at every prime `𝔭` of
`A = Λ[1/2]`**: `E = Ecurve ℓ` (elliptic for `ℓ ≠ 0`), `M = ellFamilyM ℓ fam`,
`χ = familyChar Qbar fam x`. No further hypotheses. -/
def katoK16EllConeData (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : K16ConeData (Localization.AtPrime 𝔭) :=
  haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  katoK16ConeDataConcAtPrime (M := ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
    (isOpen_ker_familyChar Qb fam x) 𝔭

end Ell

end ZInQ.Manuscript.RC.KatoSupport
