import ZInQKernel.Contrib.OneProof.K16ActivePlaceInputsCoeff
import ZInQKernel.Contrib.OneProof.K16ActivePlaceInputsTate
import ZInQKernel.Contrib.OneProof.K16ActivePlaceInputsK

/-! # The active-place system with its coefficient inputs discharged

At an active odd place `v` (notation of `K16ActivePlaceErrorShape`, `D = D_v`, `I = I_v`, `α`
the square root of the uniformizer), take the concrete coefficients

* `N n = tateLevel ρT hT n = T/2ⁿT` with reduction `rN = tateRed ρT hT`
  (`K16ActivePlaceInputsTate`);
* `P n = deckCoeff χ ε hχ hε n = ℤ/2ⁿ[Γ_n]` with `g • x = ε(g) [γ_n g]⁻¹ x`, reduction
  `rP = deckCoeffRed ε hχ hε hc`, and `Λ = cycIwasawaRing` acting by `actP = deckCoeffAct`,
  compatible with `rP` by `hrP = deckCoeffAct_comm` (`K16ActivePlaceInputsCoeff`).

The quadratic-character hypotheses on `P n` follow from: `χ n` trivial on `I`, and `ε` equal to
`+1` on the `σ ∈ I` fixing `α` and to `-1` on the others (`deckCoeff_quadFix`,
`deckCoeff_quadNeg`).

* `activePlaceSystemConcrete … i : ActiveErrorSystem cycIwasawaRing` is `activePlaceSystem` with
  `N P k hN hNI hPfix hPneg rN rP actP hrP` all instantiated (`activePlaceSystemConcrete_eq`);
  only the Galois data `ρT, hT, hTI` (the module `T`), `χ, hχ, hc, hχI` (the cyclotomic
  characters) and `ε, hε, hεfix, hεneg` (the quadratic character) remain.
* `activePlaceSystemConcrete_E`, `_p_apply`, `_smul`: its levels are
  `H^i(cone(T/2ⁿT ⊗ ℤ/2ⁿ[Γ_n]))`, its transitions are induced by the reductions, and `Λ` acts
  through `seqRingLimProj cycTransition n` on the group-ring factor.
* `activePlaceSystemConcreteK … i := (activePlaceSystemConcrete … i).toK`, the killed-by-`2 ^ 1`
  form, and `activePlaceSystemConcrete_lim_tensor_subsingleton`.
-/

open CategoryTheory Limits NumberField IsLocalRing TensorProduct DerivedCategory
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.DiscreteTensor ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit

noncomputable section

universe w

namespace ZInQ.Contrib.K16LocalCone

section Place

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

section Quad

variable (χ : ∀ n, katoOddPlaceD K v Ω Ω' →* (ZMod (2 ^ (n + 2)))ˣ)
  (ε : katoOddPlaceD K v Ω Ω' →* ℤˣ)
  (hχ : ∀ n, IsOpen ((χ n).ker : Set (katoOddPlaceD K v Ω Ω')))
  (hε : IsOpen (ε.ker : Set (katoOddPlaceD K v Ω Ω')))

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **`hPfix` for the concrete coefficient**: if `χ n` is trivial on `I` and `ε σ = 1` for the
`σ ∈ I` fixing `α`, these `σ` act trivially on `P_n`. -/
theorem deckCoeff_quadFix (n : ℕ) (hχI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', χ n σ = 1)
    (hεfix : ∀ σ ∈ katoOddPlaceI K v Ω Ω',
      (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (katoOddPlaceSqrtUniformizer K v Ω Ω') =
        katoOddPlaceSqrtUniformizer K v Ω Ω' → ε σ = 1) :
    KatoOddPlaceQuadFix K v Ω Ω' (deckCoeff χ ε hχ hε n) := by
  intro σ hσ hα (m : cycLevel n)
  change deckTwist χ ε n σ * m = m
  rw [deckTwist_eq_one (hχI σ hσ) (hεfix σ hσ hα), one_mul]

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **`hPneg` for the concrete coefficient**: if `χ n` is trivial on `I` and `ε σ = -1` for the
`σ ∈ I` moving `α`, these `σ` act by `-1` on `P_n`. -/
theorem deckCoeff_quadNeg (n : ℕ) (hχI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', χ n σ = 1)
    (hεneg : ∀ σ ∈ katoOddPlaceI K v Ω Ω',
      (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠
        katoOddPlaceSqrtUniformizer K v Ω Ω' → ε σ = -1) :
    KatoOddPlaceQuadNeg K v Ω Ω' (deckCoeff χ ε hχ hε n) := by
  intro σ hσ hα (m : cycLevel n)
  change deckTwist χ ε n σ * m = -m
  have hγ : deckGamma n (χ n) σ = 1 := by
    change ZInQ.Manuscript.RC.Even.cycProjHom n (χ n σ) = 1
    rw [hχI σ hσ, map_one]
  rw [deckTwist_apply, hγ, hεneg σ hσ hα, inv_one, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, MonoidAlgebra.single_neg, ← MonoidAlgebra.one_def, neg_one_mul]

end Quad

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

variable {T : Type} [AddCommGroup T] (ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T)
  (hT : IsTwoAdicContinuous ρT)
  (hTI : ∀ n, ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ x : T, ρT σ x - x ∈ twoPowSub T n)
  {χ : ∀ n, katoOddPlaceD K v Ω Ω' →* (ZMod (2 ^ (n + 2)))ˣ}
  (hχ : ∀ n, IsOpen ((χ n).ker : Set (katoOddPlaceD K v Ω Ω'))) (hc : IsCycCharCompat χ)
  (hχI : ∀ n, ∀ σ ∈ katoOddPlaceI K v Ω Ω', χ n σ = 1)
  (ε : katoOddPlaceD K v Ω Ω' →* ℤˣ) (hε : IsOpen (ε.ker : Set (katoOddPlaceD K v Ω Ω')))
  (hεfix : ∀ σ ∈ katoOddPlaceI K v Ω Ω',
    (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (katoOddPlaceSqrtUniformizer K v Ω Ω') =
      katoOddPlaceSqrtUniformizer K v Ω Ω' → ε σ = 1)
  (hεneg : ∀ σ ∈ katoOddPlaceI K v Ω Ω',
    (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠
      katoOddPlaceSqrtUniformizer K v Ω Ω' → ε σ = -1)

/-- **The active summand of one active odd place with concrete coefficients**, degree `i`:
`activePlaceSystem` at `N n = T/2ⁿT`, `P n = ℤ/2ⁿ[Γ_n]` (twisted by `ε`), with the
reductions `tateRed`, `deckCoeffRed` and the action `deckCoeffAct`. -/
def activePlaceSystemConcrete (i : ℤ) : ActiveErrorSystem cycIwasawaRing :=
  activePlaceSystem K v Ω Ω' (tateLevel ρT hT) (deckCoeff χ ε hχ hε) (fun n => n)
    (tateLevel_two_pow_nsmul ρT hT)
    (fun n => tateLevel_trivial ρT hT (katoOddPlaceI K v Ω Ω') n (hTI n))
    (fun n => deckCoeff_quadFix K v Ω Ω' χ ε hχ hε n (hχI n) hεfix)
    (fun n => deckCoeff_quadNeg K v Ω Ω' χ ε hχ hε n (hχI n) hεneg)
    (tateRed ρT hT) (deckCoeffRed ε hχ hε hc) (deckCoeffAct χ ε hχ hε)
    (deckCoeffAct_comm ε hχ hε hc) i

/-- It is `activePlaceSystem` at the concrete inputs (definitional). -/
lemma activePlaceSystemConcrete_eq (i : ℤ) :
    activePlaceSystemConcrete K v Ω Ω' ρT hT hTI hχ hc hχI ε hε hεfix hεneg i =
      activePlaceSystem K v Ω Ω' (tateLevel ρT hT) (deckCoeff χ ε hχ hε) (fun n => n)
        (tateLevel_two_pow_nsmul ρT hT)
        (fun n => tateLevel_trivial ρT hT (katoOddPlaceI K v Ω Ω') n (hTI n))
        (fun n => deckCoeff_quadFix K v Ω Ω' χ ε hχ hε n (hχI n) hεfix)
        (fun n => deckCoeff_quadNeg K v Ω Ω' χ ε hχ hε n (hχI n) hεneg)
        (tateRed ρT hT) (deckCoeffRed ε hχ hε hc) (deckCoeffAct χ ε hχ hε)
        (deckCoeffAct_comm ε hχ hε hc) i := rfl

lemma activePlaceSystemConcrete_E (i : ℤ) (n : ℕ) :
    (activePlaceSystemConcrete K v Ω Ω' ρT hT hTI hχ hc hχI ε hε hεfix hεneg i).E n =
      (activeConeH (katoOddPlaceI K v Ω Ω') i).obj
        (tensObj (tateLevel ρT hT n) (deckCoeff χ ε hχ hε n)) := rfl

/-- The transitions are induced by `T/2ⁿ⁺¹T ⊗ ℤ/2ⁿ⁺¹[Γ_{n+1}] → T/2ⁿT ⊗ ℤ/2ⁿ[Γ_n]`. -/
lemma activePlaceSystemConcrete_p_apply (i : ℤ) (n : ℕ)
    (x : (activePlaceSystemConcrete K v Ω Ω' ρT hT hTI hχ hc hχI ε hε hεfix hεneg i).E (n + 1)) :
    (activePlaceSystemConcrete K v Ω Ω' ρT hT hTI hχ hc hχI ε hε hεfix hεneg i).p n x =
      ((activeConeH (katoOddPlaceI K v Ω Ω') i).map
        (tensMapBoth (tateRed ρT hT n) (deckCoeffRed ε hχ hε hc n))).hom x := rfl

/-- `Λ` acts through multiplication by `seqRingLimProj cycTransition n a` on the group-ring
factor. -/
lemma activePlaceSystemConcrete_smul (i : ℤ) (n : ℕ) (a : cycIwasawaRing)
    (x : (activePlaceSystemConcrete K v Ω Ω' ρT hT hTI hχ hc hχI ε hε hεfix hεneg i).E n) :
    a • x = ((activeConeH (katoOddPlaceI K v Ω Ω') i).map
      (tensMapSnd (tateLevel ρT hT n)
        (deckCoeffMul χ ε hχ hε n (seqRingLimProj cycTransition n a)))).hom x := rfl

/-- The killed-by-`2 ^ 1` form of the concrete active summand. -/
def activePlaceSystemConcreteK (i : ℤ) : ActiveErrorSystemK cycIwasawaRing 1 :=
  (activePlaceSystemConcrete K v Ω Ω' ρT hT hTI hχ hc hχI ε hε hεfix hεneg i).toK

/-- **`R ⊗_Λ lim = 0`** for the concrete active summand, for every `Λ`-algebra `R` in which `2`
is a unit. -/
theorem activePlaceSystemConcrete_lim_tensor_subsingleton (i : ℤ) {R : Type} [CommRing R]
    [Algebra cycIwasawaRing R] (h2 : IsUnit (2 : R)) :
    Subsingleton (R ⊗[cycIwasawaRing]
      (activePlaceSystemConcreteK K v Ω Ω' ρT hT hTI hχ hc hχI ε hε hεfix hεneg i).lim) :=
  ActiveErrorSystemK.lim_tensor_subsingleton _ h2

end Place

end ZInQ.Contrib.K16LocalCone
