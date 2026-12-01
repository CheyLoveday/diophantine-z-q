import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Assembly
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.TwoFresh
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Main

/-!
# Lane N4-ODD: the coefficient ring and the complex expansions at an odd stage

Manuscript `diophantine_zq.tex`, App F (tex 9500–9548, 9618–9668) at an actual odd stage whose
character ring is the valuation ring `𝒪_v` of a number field `F ⊆ ℂ` at a place `v ∣ 2` (as for
the actual stages, `ThetaClose.Coefficients`).

* The coefficient ring of the odd model is the compact Noetherian subring `R.R` of a coefficient
  field `CoeffRealization V` (INFRA, the even lane's structure, reused), `V = (v, 2 ∈ v)`; the
  inclusion of the character ring is `ιR` (`𝒪_v ≅ V.complexIntegers`, then `R.ι`).
* The complex expansions of the stage forms (`aQ`, `ηQ`, `BC`, `unaryC`), and their comparison
  with the lift `actualE (ιR R) st` over `R.R` through `σ : ℚ̄ → K` (`B_eq`, `unary_eq'`;
  PROVED).
* `OddBUForm`, `OddThetaJForm` (MANUSCRIPT, NOT PROVED): `B_U` at the actual stage and `Θ_J` are
  forms of weight `3/2` in Shimura's sense with these expansions, levels and characters.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.ThetaCoeff
open ZInQ.Manuscript.RC.MsOddModel ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.Ms2Constituents.Even
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

section Ring

variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F} (R : CoeffRealization V)

theorem algR_inj : Function.Injective (algebraMap R.R R.K) :=
  R.inj.comp Subtype.val_injective

instance isDomain_O : IsDomain R.O := R.inj.isDomain (algebraMap R.O R.K)

instance isDomain_R : IsDomain R.R := (algR_inj R).isDomain (algebraMap R.R R.K)

instance charZero_R : CharZero R.R :=
  ⟨fun a b hab => by
    have := congrArg (algebraMap R.R R.K) hab
    rwa [map_natCast, map_natCast, Nat.cast_inj] at this⟩

/-- The maximal ideal of `R.R`. -/
def mR : Ideal R.R := R.m.comap R.R.subtype

theorem two_mem_mR : (2 : R.R) ∈ mR R := by
  change ((2 : R.R) : R.O) ∈ R.m
  have e : ((2 : R.R) : R.O) = 2 := rfl
  rw [e]
  exact R.two_mem

theorem mR_maximal : (mR R).IsMaximal := by
  have : Finite (R.R ⧸ mR R) := R.finRes
  have := R.maximal.isPrime
  have hp : (mR R).IsPrime := Ideal.comap_isPrime _ _
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr (Finite.isDomain_to_isField _)

theorem top_coe : ((⊤ : Subring R.R) : Set R.R) = Set.univ := Subring.coe_top

theorem localRings_top : EigenSystem.LocalRings (fun _ : Finset ℕ => (⊤ : Subring R.R)) := by
  have := R.compact
  have := R.noetherian
  refine ⟨fun _ => isCompact_iff_compactSpace.mp (by rw [top_coe]; exact isCompact_univ),
    fun _ => isNoetherianRing_of_ringEquiv R.R Subring.topEquiv.symm⟩

theorem finRes_top (_ : Finset ℕ) :
    Finite ((⊤ : Subring R.R) ⧸ (mR R).comap (⊤ : Subring R.R).subtype) := by
  have : Finite (R.R ⧸ mR R) := R.finRes
  exact Finite.of_injective _ (Ideal.quotientMap_injective (I := mR R)
    (f := (⊤ : Subring R.R).subtype))

/-- The valuation ring `𝒪_v` as the `V`-integers in `ℂ`. -/
def toC (V : Place F) : LocalWeights.coefficientRing F V.v →+* V.complexIntegers where
  toFun x := ⟨((x : F) : ℂ), Subring.mem_map.mpr ⟨x, x.2, rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion of the character ring into the coefficient ring `R.R`. -/
def ιR : LocalWeights.coefficientRing F V.v →+* R.R :=
  (R.ι.comp (toC V)).codRestrict R.R fun _ => R.ι_mem _

/-- The character ring as algebraic numbers. -/
def qS (V : Place F) : LocalWeights.coefficientRing F V.v →+* QbarC := (toQ V).comp (toC V)

theorem algebraMap_ιR (x : LocalWeights.coefficientRing F V.v) :
    algebraMap R.R R.K (ιR R x) = R.σ (qS V x) := R.ι_spec _

end Ring

section Stage

variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N M : ℕ} {hN : 0 < N} {m : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N M hN m)

/-- The coefficients `a(n)` of the stage form, as algebraic numbers. -/
def aQ (n : ℕ) : QbarC := qS V (Visibility.thetaCoeff st.visibility ((st.weights.m * n : ℕ) : ℚ))

/-- The phases `η(n)`, as algebraic numbers. -/
def ηQ (n : ℕ) : QbarC := qS V (st.weights.η n)

/-- **The coefficients of `B_U = 2^{-n_U} ∏_{p ∈ U}(U_p − η(p) V_p) g` in `ℂ`** (tex 9500–9520),
`n_U = δ + |U|`. -/
def BC (δ : ℤ) (U : Finset ℕ) (n : ℕ) : ℂ :=
  (2 : ℂ) ^ (-(nU δ U)) * ((TL (ηQ st) (U.sort (· ≤ ·)) (aQ st) n : QbarC) : ℂ)

/-- **The coefficients of `Θ_J` in `ℂ`** (tex 9618–9621), from the unary series of the stage. -/
def unaryC (J n : ℕ) : ℂ :=
  (qS V ((actualE (RingHom.id (LocalWeights.coefficientRing F V.v)) st).unary J n) : ℂ)

theorem BC_mem (δ : ℤ) (U : Finset ℕ) (n : ℕ) : BC st δ U n ∈ QbarC :=
  mul_mem (zpow_mem (natCast_mem QbarC 2) _) (Subtype.mem _)

theorem unaryC_mem (J n : ℕ) : unaryC st J n ∈ QbarC := Subtype.mem _

variable (R : CoeffRealization V)

theorem aθ_alg (n : ℕ) : algebraMap R.R R.K ((actualE (ιR R) st).aθ n) = R.σ (aQ st n) := by
  rw [actualE_aθ, algebraMap_ιR]
  rfl

theorem η_alg (n : ℕ) : algebraMap R.R R.K ((actualE (ιR R) st).η n) = R.σ (ηQ st n) :=
  algebraMap_ιR R _

theorem raw_alg (U : Finset ℕ) (n : ℕ) :
    algebraMap R.R R.K ((actualE (ιR R) st).raw U n) =
      R.σ (TL (ηQ st) (U.sort (· ≤ ·)) (aQ st) n) := by
  unfold Lift.raw
  rw [TL_map, TL_map]
  congr 1
  · funext k; exact η_alg st R k
  · funext k; exact aθ_alg st R k

/-- **`B_U` in `K` is `σ` of `B_U` in `ℂ`** (PROVED). -/
theorem B_eq {δ : ℤ} {Wc : ℕ} {adm : ℕ → Prop} {U : Finset ℕ}
    (h : Valid (actualE (ιR R) st) δ Wc adm U) (n : ℕ) :
    algebraMap R.R R.K ((actualE (ιR R) st).B h.1 h.2 n) = R.σ ⟨BC st δ U n, BC_mem st δ U n⟩ := by
  have hs := congrArg (algebraMap R.R R.K) (B_spec (actualE (ιR R) st) h.1 h.2 n)
  rw [map_mul, map_mul, map_pow, map_pow, map_ofNat, raw_alg] at hs
  have e1 : (⟨BC st δ U n, BC_mem st δ U n⟩ : QbarC) =
      (2 : QbarC) ^ (-(nU δ U)) * TL (ηQ st) (U.sort (· ≤ ·)) (aQ st) n := by
    apply Subtype.ext
    simp only [BC]
    push_cast
    rfl
  rw [e1, map_mul, map_zpow₀, map_ofNat]
  have h2 : (2 : R.K) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (nU δ U).toNat h2)
  rw [hs, ← mul_assoc]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h2]
  congr 1
  omega

/-- **`Θ_J` in `K` is `σ` of `Θ_J` in `ℂ`** (PROVED). -/
theorem unary_eq' (J n : ℕ) :
    algebraMap R.R R.K ((actualE (ιR R) st).unary J n) =
      R.σ ⟨unaryC st J n, unaryC_mem st J n⟩ := by
  have e : (actualE (ιR R) st).unary J n =
      ιR R ((actualE (RingHom.id (LocalWeights.coefficientRing F V.v)) st).unary J n) := by
    simp only [Lift.unary, apply_dite (ιR R), map_zero, map_mul, map_intCast]
    rfl
  rw [e, algebraMap_ιR]
  rfl

end Stage

section Gaps

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N M : ℕ} {hN : 0 < N} {m : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N M hN m)

/-- **MANUSCRIPT (tex 9500–9548, 9655–9660; NOT PROVED): `B_U` at the actual odd stage is a form
of weight `3/2`.** For every set `U` of good primes within the budget `|U| ≤ W`, the undivided
form `B_U = 2^{-n_U} ∏_{p ∈ U}(U_p − η(p) V_p) g` of the actual stage form `g` (tex 9500–9520:
"These are operations on the actual form `g`. We verify the level at a new odd prime using the
classical theta multiplier … Hence `V_p g` has level `4Ap` and character `ψ(p/·)` … both terms of
`U_p − η(p) V_p` have level exponent at most one at `p` and character `ψ(p/·)`") is a form of
weight `3/2` in Shimura's sense, of level `4 N_U` and character `ψ_U`, with `q`-expansion `BC`,
such that the good primes of the level lie in `U`, each `p ∈ U` enters exactly once with the
added quadratic character, and `ψ_U / η` is quadratic at the good primes outside `U`
(tex 9658–9660). -/
def OddBUForm (δ : ℤ) (Wc : ℕ) : Prop :=
  ∀ U : Finset ℕ, EigenSystem.GoodSet T U → U.card ≤ Wc →
    ∃ (N' : ℕ) (_ : NeZero N') (ψ : DirichletCharacter ℂ (4 * N')) (f : ThreeHalvesForm N' ψ),
      HasQExp f.toFun (BC st δ U) ∧ LevelChar T U N' ψ ∧
      ∀ r, T.Good r → r ∉ U →
        ψ (r : ZMod (4 * N')) = (ηQ st r : ℂ) ∨ ψ (r : ZMod (4 * N')) = -(ηQ st r : ℂ)

/-- **MANUSCRIPT (tex 9549–9554, 9618–9625; NOT PROVED): `Θ_J` is a form of weight `3/2` with
character `η χ₋₄^i (−J/·)`** ("Poisson summation gives this genuine unary weight-3/2 form. Its
scalar character is `η χ₋₄^i (−J/·)` and every `p ∣ J` enters the level at exponent one"), with
`q`-expansion `unaryC` (the sieved unary series of the stage), good level primes dividing `J`,
each exactly once with the added quadratic character. -/
def OddThetaJForm : Prop :=
  ∀ J : ℕ, Squarefree J → (∀ p ∈ J.primeFactors, T.Good p) →
    ∃ (N' : ℕ) (_ : NeZero N') (φ : DirichletCharacter ℂ (4 * N')) (f : ThreeHalvesForm N' φ),
      HasQExp f.toFun (unaryC st J) ∧ LevelChar T J.primeFactors N' φ ∧
      ∀ r, T.Good r → ¬ r ∣ J →
        φ (r : ZMod (4 * N')) = (ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^
          ((actualE (RingHom.id (LocalWeights.coefficientRing F V.v)) st).parity : ℕ) *
          ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ)

end Gaps

end ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
