import ZInQKernel.Contrib.OneProof.RC.O12StageVal.Apply
import ZInQKernel.Contrib.OneProof.RC.AddressGenuine.DensityLeaf
import ZInQKernel.Contrib.OneProof.RC.TraceLimits.Model
import ZInQKernel.Contrib.OneProof.RC.O12Theta.AtPrecision

/-!
# The odd density models at one valid stage

`OddDensityModels W D` asks, for every cutoff `Wc`, on a set of stages of the ultrafilter, for a
`GaloisDensityModel` of the intrinsic odd reading `Rodd W D θ` over the stage type data
`D.T₁ θ`, with budget `Wc + 1`. This file builds that model at one stage from the inputs of
App F (tex 9638–9976) read at the actual theta stage `T.S θ` of a theta side `T` of the data,
with the stage truncation of tex 9697–9700 (`M_θ ≥ max(0, δ + W) + R`, `R = 2`).

* `StageModel W D T Wc θ`: the inputs at stage `θ` and budget `Wc + 1`. The finite-precision
  stage `S` and its characteristic-zero lift `E` have the theta series of the actual stage: the
  lift's coefficients are the images, under the inclusion `ι` of the character ring of the
  actual stage into the coefficient ring of the constituent model, of the coefficients of
  `T.S θ` (`hH`); the index is `m = -h_*` (`hm`). No other theta series enters.
* `StageModel.comparison` (PROVED): (O.7) on the intrinsic odd filter at that stage, from the
  coefficient congruence of the theta side `T.coeff` on the stage support and the named
  extension `extend` off the stage support (the primes of `k`).
* `StageModel.inputs` (PROVED): `GaloisConstituentModel.Inputs` (the fresh reading and (O.12) at
  coefficient one), through the existing finite-precision consumer `inputs_at_precision` with
  `stageValuation` on the same stage, and `rodd_eq_intrinsic` for the reading.
* `StageModel.unramified` (PROVED): hypothesis (b) of the density form from the unramifiedness
  of the constituents occurring in the forms `F_{U'}`, `U' ⊆ U`, outside a finite set.
* `StageModel.isOpen` (PROVED): hypothesis (a) from the continuity of the constituent operators
  and the openness of `𝔪Λ` (`consN_isOpen`), with the stage type character open
  (`exists_fixingSubgroup_le_ker_stageChar`).
* `StageModel.densityModel` (definition): the density model `toGaloisDensityModel`.
* `oddDensityModels_of_stageModels` (PROVED): `OddDensityModels W D` from the App F lower bound,
  the attained minimum on the intrinsic odd filter (giving the eventual stage truncation by
  `integerDepth_of_data`) and stage models eventually on the ultrafilter for every cutoff.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.OddDensity

open ZInQ.Manuscript ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Symbols
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12 ZInQ.Manuscript.RC.O12Theta
open ZInQ.Manuscript.RC.O12StageVal ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary Filter
open scoped MatrixGroups

/-- The stage type character reads the stage types (PROVED, `isTypeChar_stage`). -/
theorem isTypeChar_T₁ {ℓ : ℕ} {W : WData ℓ} (D : LabelData W) (θ : ℕ) :
    IsTypeChar (D.T₁ θ) (stageChar D.m₁ (D.ℓ₀ θ)) :=
  isTypeChar_stage (D.T₁ θ) (D.T₁_m θ) (D.T₁_typ θ) (D.ℓ₀_prime θ)
    (ne_two_of_coprime_even (dvd_trans (by norm_num) D.four) (D.ℓ₀_cop θ))

/-- The stage type character is open (PROVED, `exists_fixingSubgroup_le_ker_stageChar`). -/
theorem openTypeKernel_stageChar (m₁ ℓ₀ : ℕ) [NeZero m₁] :
    OpenTypeKernel (L := SqClass m₁ × ZMod 2) (stageChar m₁ ℓ₀) :=
  exists_fixingSubgroup_le_ker_stageChar m₁ ℓ₀

/-- **The inputs of App F at one valid odd stage** (tex 9638–9976, 9697–9700). The constituent
model `X` is over the stage type data, the intrinsic odd reading, `a_p(E_ℓ)`, the budget
`Wc + 1` and the stage type character. Kinds:

* `X`, `A`: the constituent model of the forms `F_U = θ H_U` and its Fourier coordinates
  (definition of the construction, tex 9638–9668; the representations `X.ρ` are PRINT);
* `ι`, `S`, `E`, `hm`, `hH`: the finite stage and its integral lift, with the theta series of
  the actual stage `T.S θ` (definition; tex 8462–8621, 9112–9113);
* `hgood`, `hap`, `hbad`: the good primes of the types are good for the stage, the stage's
  elliptic coefficients are `a_p(E_ℓ)`, its good primes avoid `6ℓ` (definition; tex 9471–9478);
* `zero`, `sieve`, `off`: the integral support of the lift and the stage zero off the intrinsic
  filter (manuscript; tex 2530–2532, 9092, 9471–9478, 9702–9704);
* `hζ`: the phases of the theta side are two-power roots of unity (manuscript; tex 8567–8570,
  9697–9698);
* `extend`: (O.7) on the intrinsic odd filter off the stage support, i.e. at the indices
  divisible by a prime excluded only by the enlarged support (manuscript; tex 2027–2029,
  9481–9483, 10594–10596);
* `hphase`, `hmax`, `hexp`, `ops`, `DF`, `hDF`, `hhecke`, `localData`: the remaining inputs of
  the finite-precision consumer `inputs_at_precision` (manuscript and PRINT; tex 9655–9668,
  9686–9704, 9754–9871);
* `unr`, `hcont`, `hmfrak`: unramifiedness and continuity of the constituents and openness of
  `𝔪Λ` (PRINT for the representations; manuscript for the levels of the constituents of
  `F_U`; tex 9524–9548, 9663–9668). -/
structure StageModel {ℓ : ℕ} (W : WData ℓ) (D : LabelData W) {O : Type} [CommRing O]
    (T : Visibility.ThetaSide W.toRCData O) (Wc θ : ℕ) : Type 1 where
  /-- the constituent model at this stage and budget -/
  X : GaloisConstituentModel (D.T₁ θ) (Rodd W D θ) (apo ℓ) (Wc + 1) (stageChar D.m₁ (D.ℓ₀ θ))
  [czO : CharZero X.O]
  [domO : IsDomain X.O]
  [czK : CharZero X.K]
  [topK : TopologicalSpace X.K]
  [trK : IsTopologicalRing X.K]
  /-- the inclusion of the character ring of the actual stage -/
  ι : O →+* X.O
  /-- the finite-precision stage -/
  S : AppF.ThetaStage (ZInQ.Manuscript.RC.Odd.StageRing X.O (W.Mθ θ))
  /-- its integral lift -/
  E : Lift S
  /-- the index of the stage is `m = -h_*` -/
  hm : (S.m : ℤ) = -W.hstar
  /-- the lift has the theta series of the actual stage -/
  hH : ∀ x : ℕ, E.H x = ι (Visibility.thetaCoeff (T.S θ) (x : ℚ))
  hgood : ∀ p, (D.T₁ θ).Good p → S.Good p
  hap : S.ap = apo ℓ
  hbad : ∀ p, S.Good p → ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ)
  zero : E.aθ 0 = 0
  sieve : ∀ p, p.Prime → ¬ S.Good p → ∀ n, p ∣ n → E.aθ n = 0
  off : ∀ n : ℕ, Squarefree n → ¬ D.oddAdmissible θ n → S.aθ n = 0
  hζ : ∀ n : ℕ, Squarefree n → W.admissible θ n → ∃ k : ℕ, T.ζ θ n ^ (2 ^ k : ℕ) = 1
  extend : ∀ n : ℕ, Squarefree n → D.oddAdmissible θ n → ¬ W.admissible θ n →
    ∃ ζ : X.O, (∃ k : ℕ, ζ ^ (2 ^ k : ℕ) = 1) ∧
      S.aθ n = stageReduction X.O (W.Mθ θ) (ζ * (W.aθ θ n : X.O))
  hphase : ∀ p, (D.T₁ θ).Good p → ∃ k : ℕ, E.η p ^ (2 ^ k) = 1
  hmax : X.m.IsMaximal
  A : FourierData X
  hexp : ∀ (Dv : Divisions E W.δo Wc 2 (fun n => D.oddAdmissible θ n)) (U : Finset ℕ)
    (hu : Admissible S Wc U), (∀ p ∈ U, (D.T₁ θ).Good p) → U.card + 1 ≤ Wc + 1 →
      ∀ n, A.coeff n (X.F U) = E.FourierF Dv hu n
  avoid : Finset ℕ
  ops : GoodOperators (D.T₁ θ) avoid X.frob X.ρ X.Λ
  DF : ∀ U, DeterminantFourierData ops X.m (X.F U)
  hDF : ∀ U, (DF U).coeff = A.coeff
  hhecke : A.FormwiseHecke
  localData : LocalInput A
  unr : ∀ U : Finset ℕ, (∀ s ∈ U, (D.T₁ θ).Good s) → U.card + 1 ≤ Wc + 1 →
    ∃ Sx : Finset ℕ, ∀ q : ℕ, (D.T₁ θ).Good q → q ∉ U → q ∉ Sx →
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((q : ℤ) : Zbar) ∈ Q →
        ∀ σ ∈ Q.inertia GalQ, ∀ g : GalQ, ∀ U' ⊆ U,
          tV X.ρ (g * σ) (X.F U' : X.I → X.K) = tV X.ρ g (X.F U')
  hcont : ContinuousOperators X.ρ X.Λ
  hmfrak : IsOpen ((X.m • (⊤ : Submodule X.O X.Λ) : Submodule X.O X.Λ) : Set X.Λ)

namespace StageModel

variable {ℓ : ℕ} {W : WData ℓ} {D : LabelData W} {O : Type} [CommRing O]
  {T : Visibility.ThetaSide W.toRCData O} {Wc θ : ℕ} (P : StageModel W D T Wc θ)

attribute [instance] StageModel.czO StageModel.domO StageModel.czK StageModel.topK
  StageModel.trK

/-- The lift's coefficient at `n` is the image of the actual coefficient at `-h_* n` (PROVED). -/
theorem aθ_eq (n : ℕ) :
    P.E.aθ n = P.ι (Visibility.thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ)) := by
  unfold Lift.aθ
  rw [P.hH]
  have h' : ((P.S.m * n : ℕ) : ℤ) = -W.hstar * (n : ℤ) := by
    rw [Nat.cast_mul, P.hm]
  rw [← h']
  norm_cast

/-- **(O.7) on the intrinsic odd filter at the actual stage** (PROVED): on the stage support
from the coefficient congruence `T.coeff` of the theta side (mapped by `ι`), off it from
`extend`. -/
theorem comparison :
    O7Comparison P.S (fun n => D.oddAdmissible θ n) (W.aθ θ) := by
  refine ⟨fun n hn ha => ?_⟩
  by_cases hw : W.admissible θ n
  · refine ⟨P.ι (T.ζ θ n), ?_, ?_⟩
    · obtain ⟨k, hk⟩ := P.hζ n hn hw
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
    · have hc := T.coeff θ n hw
      have hc' := map_dvd P.ι hc
      rw [map_sub, map_mul, map_pow, map_ofNat, map_intCast] at hc'
      rw [← P.E.aθ_reduce, P.aθ_eq]
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      have e : P.ι (Visibility.thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ)) -
          P.ι (T.ζ θ n) * (W.aθ θ n : P.X.O) = -(P.ι (T.ζ θ n) * (W.aθ θ n : P.X.O) -
            P.ι (Visibility.thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ))) := by ring
      rw [e]
      exact (dvd_neg).mpr hc'
  · exact P.extend n hn ha hw

/-- The App F stage congruence `a_p ≡ p + 1 (mod 4)` at the good primes of the stage
(PROVED, `ap_mod_four_curve`). -/
theorem hap4 : ∀ p, P.S.Good p → P.S.ap p ≡ p + 1 [ZMOD 4] := by
  intro p hp
  rw [P.hap]
  exact GlueSweep.Odd.ap_mod_four_curve (ℓ : ℤ) (P.S.good_prime p hp) (P.hbad p hp)

/-- **The divisions at the stage** (PROVED, `divisions`), given the integer depth of the stage
truncation. -/
theorem divisions'
    (depth : IntegerDepth (W.Mθ θ) Wc 2 W.δo (fun n => D.oddAdmissible θ n) (W.aθ θ)) :
    Divisions P.E W.δo Wc 2 (fun n => D.oddAdmissible θ n) :=
  divisions P.E P.comparison depth le_rfl P.hap4 P.zero P.sieve P.off

/-- **The two ELLIOT inputs of the constituent model** (PROVED): the fresh reading and (O.12) at
coefficient one, from the finite-precision consumer on the same stage. -/
theorem inputs
    (depth : IntegerDepth (W.Mθ θ) Wc 2 W.δo (fun n => D.oddAdmissible θ n) (W.aθ θ)) :
    P.X.Inputs := by
  have Dv := P.divisions' depth
  exact inputs_at_precision P.A P.E Dv P.hgood le_rfl P.hap P.hmax (isTypeChar_T₁ D θ)
    P.hphase (P.hexp Dv) P.ops P.DF P.hDF P.hhecke
    (stageValuation P.E Dv P.comparison depth le_rfl
      (fun V hV _ => rodd_eq_intrinsic D (fun p hp => (hV p hp).1)))
    P.localData

/-- **Hypothesis (b) of the density form** (PROVED, `galNUnramified_of_trace`). -/
theorem unramified :
    letI := P.X.modMst
    GalNUnramified (D.T₁ θ) (stageChar D.m₁ (D.ℓ₀ θ)) P.X.tK P.X.FK (Wc + 1) := by
  let := P.X.modMst
  refine galNUnramified_of_trace (D.T₁ θ) (isTypeChar_T₁ D θ) fun U hU hUB => ?_
  obtain ⟨Sx, hSx⟩ := P.unr U hU hUB
  refine ⟨Sx, fun q hq hqU hqS Q hQ hqQ σ hσ g U' hU' => ?_⟩
  rw [GaloisConstituentModel.FK, GaloisConstituentModel.tK_mk, GaloisConstituentModel.tK_mk]
  congr 1
  exact Subtype.ext (hSx q hq hqU hqS Q hQ hqQ σ hσ g U' hU')

/-- **Hypothesis (a) of the density form** (PROVED, `consN_isOpen`, `galNOpen_of_consN_open`). -/
theorem isOpen :
    letI := P.X.modMst
    GalNOpen (D.T₁ θ) (stageChar D.m₁ (D.ℓ₀ θ)) P.X.tK P.X.FK (Wc + 1) :=
  galNOpen_of_consN_open P.X fun U _ =>
    consN_isOpen (openTypeKernel_stageChar D.m₁ (D.ℓ₀ θ)) P.hmfrak
      P.X.stable_t P.hcont U

/-- **The density model at the stage** (definition). -/
def densityModel
    (depth : IntegerDepth (W.Mθ θ) Wc 2 W.δo (fun n => D.oddAdmissible θ n) (W.aθ θ)) :
    GaloisDensityModel (D.T₁ θ) (Rodd W D θ) (apo ℓ) (Wc + 1) (stageChar D.m₁ (D.ℓ₀ θ)) :=
  P.X.toGaloisDensityModel (P.inputs depth) P.isOpen P.unramified

end StageModel

/-- **The odd density models from stage models** (PROVED). The stage truncation
`M_θ ≥ max(0, δ_o + Wc) + 2` holds eventually on the ultrafilter (`integerDepth_of_data`, from
the App F lower bound `hF5` and the attained minimum `hmin` on the intrinsic odd filter); on the
intersection with the stages carrying a `StageModel`, the density model is
`StageModel.densityModel`. -/
theorem oddDensityModels_of_stageModels {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
    {O : Type} [CommRing O] (T : Visibility.ThetaSide W.toRCData O)
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) (C : ℚ)
    (hF5 : ∀ j (n : ℤ), D.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min (W.Mθ j : ℚ) (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ (W.aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet W.stages W.Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ (W.aθ j n)) D.oddAdmissible) W.δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (W.stages : Filter ℕ), Nonempty (StageModel W D T Wc θ)) :
    OddDensityModels W D := by
  intro Wc
  filter_upwards [integerDepth_of_data (W := Wc) W.toRCData D.oddAdmissible hM C hF5 hmin
    le_rfl, hdata Wc] with θ hdepth ⟨P⟩
  exact ⟨P.densityModel hdepth⟩

end ZInQ.Manuscript.RC.OddDensity
