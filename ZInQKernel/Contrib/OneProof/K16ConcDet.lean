import ZInQKernel.Contrib.OneProof.K16IwasawaGlueDet
import ZInQKernel.Contrib.OneProof.K16CoeffModDeck
import ZInQKernel.Contrib.OneProof.K16CoeffTate
import ZInQKernel.Contrib.OneProof.K16BadTwistBasisK16
import ZInQKernel.Contrib.OneProof.K16DeletedPlaceSpecialGood

/-! # The cone of `T₂E(χ) ⊗ ℤ/2ⁿ[Γ_n]` over `ℚ` and its local determinants (generic `E`, `χ`, `Ω`)

`katoK16ConeDataConcGen E χ hχ R hR h2` is the K16 cone data of the concrete coefficient system
`concS E χ hχ` over `ℚ` for any elliptic `E/ℚ`, any `χ : Gal(Q̄/ℚ) →* ℤˣ` with open kernel, and any
families `Ω`, `Ω'` of separable closures (the construction of `katoK16ConeDataConc`, with the
separable-closure choices left generic). At every deleted odd place `v`, with
`Em = coeffEmbedding`, `Φ = k16PlaceFrobLift`, `q = #κ(v)`:

* `katoK16ConcGen_det`: `det (C.φ v) = algebraMap Λ R (badConeDet W_v FrW_v σ_v)`;
* `katoK16ConcGen_det_active`: `det (C.φ v) = 1`, from L4's curve inputs at `v` (untwisted
  `ρT = concρT`, `Fr₀ = ρT(Φ)`, `ε = χ ∘ ρ_v`) at a good active place;
* `katoK16ConcGen_det_inactive`: `det (C.φ v) = algebraMap Λ R (katoEulerFactor a c q)`,
  `c = χ(ρ_v Φ)`, from the curve inputs at a good place where `χ ∘ ρ_v` is unramified;
* `katoK16ConeData_det_ne_zero` (in `K16IwasawaGlueDet`): `det (C.φ v) ≠ 0` for every cone datum
  (all places, the old bad ones in particular).

The hypotheses are exactly the place data: `K16CurveInputs` at `v` (rank, continuity, charpoly,
nos, frob, quad_*), `good`, `active` (resp. `hχI`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport


section ConcGen

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {M : ℕ} [NeZero M]
  {Ω : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  {Ω' : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]

variable (Ω Ω') in
/-- The embedding data at `v` (`coeffEmbedding`). -/
abbrev katoK16GenEmb (v : oddClosedSupport ℚ M) : OddPlaceEmbedding v (Ω v) (Ω' v) Qb :=
  concEmb v (Ω v) (Ω' v)

variable (Ω Ω') in
/-- The Frobenius lift at `v`. -/
abbrev katoK16GenΦ (v : oddClosedSupport ℚ M) : katoOddPlaceD ℚ v (Ω v) (Ω' v) :=
  k16PlaceFrobLift ℚ v (Ω v) (Ω' v)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

variable (Ω Ω') in
/-- The `χ`-twisted representation of `D_v` on `T₂E`. -/
abbrev katoK16GenρT (v : oddClosedSupport ℚ M) :
    katoOddPlaceD ℚ v (Ω v) (Ω' v) →* AddMonoid.End (ellTate E Qb) :=
  twistRep (concρT E (katoK16GenEmb Ω Ω' v)) (concχD χ (katoK16GenEmb Ω Ω' v))

include hχ in
omit [E.IsElliptic] [∀ v, IsSepClosed (Ω v)]
  [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)] in
theorem katoK16GenρT_cont (v : oddClosedSupport ℚ M) :
    IsTwoAdicContinuous (katoK16GenρT Ω Ω' E χ v) :=
  isTwoAdicContinuous_twist _ (concρT_cont E (katoK16GenEmb Ω Ω' v)) _
    (hχ.preimage (katoK16GenEmb Ω Ω' v).hρ)

variable (Ω Ω') in
/-- **The K16 cone data for `T₂E(χ) ⊗ ℤ/2ⁿ[Γ_n]` over `ℚ`**, generic separable closures. -/
def katoK16ConeDataConcGen
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R)) :
    K16ConeData R :=
  letI _iT : ∀ v : oddClosedSupport ℚ M,
      DistribMulAction (katoOddPlaceD ℚ v (Ω v) (Ω' v)) (ellTate E Qb) :=
    fun v => concTateTwist E χ (katoK16GenEmb Ω Ω' v)
  haveI _iC : ∀ v : oddClosedSupport ℚ M,
      SMulCommClass (katoOddPlaceD ℚ v (Ω v) (Ω' v)) ℤ_[2] (ellTate E Qb) :=
    fun v => concTateTwist_smulComm E χ (katoK16GenEmb Ω Ω' v)
  katoK16ConeDataMod (K := ℚ) (M := M) (X := concX (M := M) E χ hχ)
    (τ := coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ))
    (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ))
    (Ω := Ω) (Ω' := Ω')
    (T := fun _ => ellTate E Qb)
    (N := fun v n => concN E χ hχ (katoK16GenEmb Ω Ω' v) n)
    (πN := fun v n => concπN E χ hχ (katoK16GenEmb Ω Ω' v) n)
    (red := fun v k => concRed E χ hχ (katoK16GenEmb Ω Ω' v) k)
    (hr := fun v k => concRed_isLevelReduction E χ hχ (katoK16GenEmb Ω Ω' v) k)
    (hπr := fun v k t => concRed_hπr E χ hχ (katoK16GenEmb Ω Ω' v) k t)
    (hred := fun v k t => concRed_twist E χ hχ (katoK16GenEmb Ω Ω' v) k _ t)
    (ρT := katoK16GenρT Ω Ω' E χ) (hcont := katoK16GenρT_cont E χ hχ)
    (hρ := fun _ _ _ => rfl)
    (Pmod := fun v n => concPd (katoK16GenEmb Ω Ω' v) n)
    (πPmod := fun v n => concπP (katoK16GenEmb Ω Ω' v) n)
    (ePmod := fun v n => concEPmod (katoK16GenEmb Ω Ω' v) n)
    (γ := fun v n => deckGamma n (concDeckChar (katoK16GenEmb Ω Ω' v) n))
    (hdeck := fun v n => concPd_isModDeckAction (katoK16GenEmb Ω Ω' v) n)
    (hcPmod := fun v => conc_hcPmod (katoK16GenEmb Ω Ω' v))
    (hNtors := fun v n m =>
      (concRed_isLevelReduction E χ hχ (katoK16GenEmb Ω Ω' v) n).two_pow_nsmul m)
    (rmulMod := fun v n g => concRmul (katoK16GenEmb Ω Ω' v) n g)
    (hrmulMod := fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
      (concEPmod (katoK16GenEmb Ω Ω' v) n p))
    (hPmod := fun v n => conc_hPmod_frob (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v)
      (k16PlaceFrobLift_mk ℚ v (Ω v) (Ω' v)) (katoK16PlaceQ_odd ℚ v (Ω v) (Ω' v)) n)
    (ιs := fun v n => concιsK16 E χ hχ v (Ω v) (Ω' v) n)
    (hτ := fun v n => conc_hτ E χ hχ (katoK16GenEmb Ω Ω' v) coeff_hGS n)
    (hg := fun v n g => conc_hg E χ hχ (katoK16GenEmb Ω Ω' v) coeff_hGS n g)
    (hc := conc_hc E χ hχ) (htors := conc_htors E χ hχ)
    (hNfin := fun v n => conc_hNfinK16 E χ hχ v (Ω v) (Ω' v) n)
    (hrk := fun _ => finrank_ellTate E Qb) R hR h2

variable (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
  [Module.Flat cycIwasawaRing R] (hR : Function.Injective (algebraMap cycIwasawaRing R))
  (h2 : IsUnit (2 : R))


/-- The module structure of `C.W v`, indexed by the place `v` (named, for statements about
`C.φ v` at `v : oddClosedSupport ℚ M`). -/
abbrev katoK16ConcGenAcgW (v : oddClosedSupport ℚ M) :
    AddCommGroup ((katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).W v) :=
  (katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).acgW v

/-- The `R`-module structure of `C.W v`. -/
abbrev katoK16ConcGenModW (v : oddClosedSupport ℚ M) :
    letI := (katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).acgW v
    Module R ((katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).W v) :=
  (katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).modW v

attribute [local instance] katoK16ConcGenAcgW katoK16ConcGenModW

/-- **Active places: `det (C.φ v) = 1`.** `h` is L4's curve inputs at `v` for the untwisted
`concρT`, `Fr₀ = ρT(Φ)` and `ε = χ ∘ ρ_v`; `v` good and active. -/
theorem katoK16ConcGen_det_active (v : oddClosedSupport ℚ M) {a : ℤ} {qa : ℕ} {good active : Prop}
    (h : K16CurveInputs ℚ v (Ω v) (Ω' v) (concρT E (katoK16GenEmb Ω Ω' v))
      (concFr₀ E (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v)) a qa (katoK16GenΦ Ω Ω' v) good active
      (concχD χ (katoK16GenEmb Ω Ω' v)))
    (hg : good) (ha : active) :
    LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).φ v) = 1 := by
  let := concTateTwist E χ (katoK16GenEmb Ω Ω' v)
  have := concTateTwist_smulComm E χ (katoK16GenEmb Ω Ω' v)
  refine (LinearMap.det_baseChange _).trans ?_
  refine (congrArg (algebraMap cycIwasawaRing R)
    (k16Place_active_badConeDet h hg ha
      (concTateTwist_hactInt E χ (katoK16GenEmb Ω Ω' v)) _ _)).trans ?_
  exact map_one _

/-- **Good places with `χ ∘ ρ_v` unramified: `det (C.φ v) = algebraMap (E_q(χ))`**,
`E_q(χ) = 1 − (a χ(ρ_v Φ) q⁻¹) σ_q⁻¹ + q⁻¹ σ_q⁻²`, `q = #κ(v)`. -/
theorem katoK16ConcGen_det_inactive (v : oddClosedSupport ℚ M) {a : ℤ} {good active : Prop}
    (h : K16CurveInputs ℚ v (Ω v) (Ω' v) (concρT E (katoK16GenEmb Ω Ω' v))
      (concFr₀ E (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v)) a
      (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) (katoK16GenΦ Ω Ω' v) good active
      (concχD χ (katoK16GenEmb Ω Ω' v)))
    (hg : good)
    (hχI : ∀ σ ∈ katoOddPlaceI ℚ v (Ω v) (Ω' v), concχZ2 χ (katoK16GenEmb Ω Ω' v) σ = 1) :
    LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).φ v) =
      algebraMap cycIwasawaRing R
        (katoEulerFactor a (concχq χ (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v))
          (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) (k16Place_q_odd ℚ v (Ω v) (Ω' v))) := by
  let := concTateTwist E χ (katoK16GenEmb Ω Ω' v)
  have := concTateTwist_smulComm E χ (katoK16GenEmb Ω Ω' v)
  refine (LinearMap.det_baseChange _).trans ?_
  refine congrArg (algebraMap cycIwasawaRing R) ?_
  exact h.badConeDet_good_eulerFactor hg
    (Module.finBasisOfFinrankEq ℤ_[2] _ (finrank_ellTate E Qb))
    (concχZ2 χ (katoK16GenEmb Ω Ω' v)) hχI
    (concTateTwist_hact E χ (katoK16GenEmb Ω Ω' v)) _ _
    (concχq χ (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v))
    (qinvZ2 _ (k16Place_q_odd ℚ v (Ω v) (Ω' v)))
    (concχq_sq χ (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v))
    (natCast_mul_qinvZ2 _ _) _
    (conc_isInducedFrob E χ (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v) _ _ _ _ _) _

/-- **`det (C.φ v) = algebraMap Λ R (badConeDet W_v FrW_v σ_v)`** for the generic concrete cone. -/
theorem katoK16ConcGen_det (v : oddClosedSupport ℚ M) :
    letI := concTateTwist E χ (katoK16GenEmb Ω Ω' v)
    haveI := concTateTwist_smulComm E χ (katoK16GenEmb Ω Ω' v)
    LinearMap.det ((katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2).φ v) =
      algebraMap cycIwasawaRing R
        (badConeDet (invNSub (k16PlaceN' ℚ v (Ω v) (Ω' v)) (ellTate E Qb) ⧸
            frobRangeSub (k16PlaceN' ℚ v (Ω v) (Ω' v)) (k16PlaceF ℚ v (Ω v) (Ω' v)) (ellTate E Qb))
          (badFrobW (katoOddPlaceI ℚ v (Ω v) (Ω' v)) (k16Place_hq ℚ v (Ω v) (Ω' v))
            (conc_isTwoAdicDiscrete E χ hχ (katoK16GenEmb Ω Ω' v)
              (Module.finBasisOfFinrankEq ℤ_[2] _ (finrank_ellTate E Qb)))
            (katoK16GenΦ Ω Ω' v) (k16Place_conjInv_mem_N' ℚ v (Ω v) (Ω' v) _)
            (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) (k16Place_q_odd ℚ v (Ω v) (Ω' v))
            (k16Place_htame ℚ v (Ω v) (Ω' v) _ (k16PlaceFrobLift_mk ℚ v (Ω v) (Ω' v)))
            (frobTOfAction (T := ellTate E Qb) (katoK16GenΦ Ω Ω' v))
            (frobTOfAction_equivariant (katoOddPlaceI ℚ v (Ω v) (Ω' v)) _))
          (cycFrobUnit (katoK16PlaceQ ℚ v) (katoK16PlaceQ_odd ℚ v (Ω v) (Ω' v)))) :=
  LinearMap.det_baseChange _

end ConcGen

end ZInQ.Manuscript.RC.KatoSupport
