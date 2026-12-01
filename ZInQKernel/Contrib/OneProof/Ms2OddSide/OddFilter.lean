import ZInQKernel.Contrib.OneProof.Ms2OddSide.StageSource
import ZInQKernel.Contrib.OneProof.MsOddModel.ActualStage

/-!
# The intrinsic odd filter and the remaining stage-side fields `off` and `ext`

Manuscript `diophantine_zq.tex`, (3.8) (tex 2522–2536: "For admissible `D` with `(D/ℓ₀) ≠ 1`,
including `ℓ₀ ∣ D`, the local Schwartz support instead gives `a_{M_θ}(D) = 0`"), (O.7)
(tex 9104–9118: asserted for `D` a positive squarefree parameter in the fixed odd filter with
`(D/ℓ₀) = 1`), the support of the odd source (tex 9471–9489: "Later stationary prime-selection
tests may enrich the common label alphabet without resieving the intrinsic odd source") and the
total labels of the final seeds (tex 10588–10596).

The stage-side fields `off` (`MsOddModel.OffFilterVanish`) and `ext` (`MsOddModel.OddFilterCoeff`)
are statements about the theta side alone. For the theta side `Φ.theta` of a faithful input:

* `offFilterVanish_iff` (PROVED): `off` at stage `θ` is the vanishing of the actual coefficient
  `a_M(n)` at every squarefree index off the odd filter;
* `offFilterVanish_of_unitSieve` (PROVED): for a label data whose odd filter is
  `positivePrepared Sunit ∧ (·/ℓ₀) = 1` at the stage prime, `off` follows from `UnitSieveAt`: the
  indices failing the Legendre test vanish by the proved division-prime support, and what remains
  is the unit-squareclass factor at `Sunit` (statement `UnitSieveAt`);
* `unitSieveAt_sieved` (PROVED): the sieved stage of `Ms2OddSide.Sieve` satisfies the analogue of
  `UnitSieveAt`; the actual stage of the repository does not carry the factor, so for the actual
  stage `UnitSieveAt` is the manuscript's statement that the factor is in the Schwartz function
  (tex 8563–8566), not derivable from the repository's local weights;
* `oddFilterCoeff_iff` (PROVED): `ext` at stage `θ` is (O.7) at the extra indices of the odd
  filter, in terms of the actual coefficient: `a_M(n) ≡ ζ · a_θ(n)`. At those indices `a_θ` reads
  the genus selection at a parameter outside the prepared filter, which no field of the data
  constrains; the manuscript's (O.7) holds there with the Heegner datum of `D` itself.

Kinds: PROVED, and the two statements `UnitSieveAt`, `ExtraO7` isolated.
-/

noncomputable section

open Filter
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Manuscript.RC.Ms2OddSide

open ThetaBound MsOddModel

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- `mk x = 0` in `𝒪 / 2^M` iff `2^M ∣ x` (PROVED). -/
theorem mk_eq_zero_iff {O : Type*} [CommRing O] (M : ℕ) (x : O) :
    Ideal.Quotient.mk (Ideal.span {(2 : O) ^ M}) x = 0 ↔ (2 : O) ^ M ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- **The field `off` in terms of the actual coefficients** (PROVED). -/
theorem offFilterVanish_iff (D : AddressGenuine.LabelData (boundData s (StageKummer.level ℓ)))
    (θ : ℕ) :
    OffFilterVanish D Φ.theta θ ↔
      ∀ n : ℕ, Squarefree n → ¬ D.oddAdmissible θ n → Φ.stageCoeff θ n = 0 := by
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [ThetaSideFaithful.stageCoeff, mk_eq_zero_iff]
  rfl

/-- **The unit-squareclass factor at `Sunit` at the actual stage** (statement; the manuscript
builds it into the Schwartz function, tex 8563–8566, 9477–9479): at a squarefree index passing
the Legendre test at the stage prime but outside `positivePrepared Sunit`, the actual coefficient
vanishes. -/
def UnitSieveAt (Sunit : Finset ℕ) (θ : ℕ) : Prop :=
  ∀ n : ℕ, Squarefree n → legendreSym (Φ.stage θ).ell (n : ℤ) = 1 →
    ¬ positivePrepared Sunit (n : ℤ) → Φ.stageCoeff θ n = 0

/-- **`off` from the unit-squareclass factor** (PROVED): for a label data whose odd filter at
stage `θ` is `positivePrepared Sunit ∧ (·/ℓ₀) = 1`. -/
theorem offFilterVanish_of_unitSieve
    (D : AddressGenuine.LabelData (boundData s (StageKummer.level ℓ))) {Sunit : Finset ℕ}
    (θ : ℕ) (hD : ∀ d : ℤ, D.oddAdmissible θ d ↔
      positivePrepared Sunit d ∧ legendreSym (Φ.stage θ).ell d = 1)
    (hu : UnitSieveAt Φ Sunit θ) : OffFilterVanish D Φ.theta θ := by
  rw [offFilterVanish_iff]
  intro n hn ho
  rw [hD] at ho
  by_cases hleg : legendreSym (Φ.stage θ).ell (n : ℤ) = 1
  · exact hu n hn hleg fun hp => ho ⟨hp, hleg⟩
  · exact stageCoeff_eq_zero_of_legendre Φ θ n hleg

/-- **The sieved stage carries the factor** (PROVED): the analogue of `UnitSieveAt` for the
sieved coefficients. -/
theorem unitSieveAt_sieved {Sunit : Finset ℕ} (θ : ℕ) :
    ∀ n : ℕ, Squarefree n → ¬ positivePrepared Sunit (n : ℤ) → sievedCoeff Φ Sunit θ n = 0 := by
  intro n hn hp
  have h1 : ¬ PrepSieve Sunit W.S n := by
    rintro ⟨h1, -⟩
    refine hp ⟨?_, Int.squarefree_natCast.mpr hn, h1⟩
    exact_mod_cast Nat.pos_of_ne_zero (Squarefree.ne_zero hn)
  simp only [sievedCoeff, sieve, h1, ↓reduceIte]

/-- **(O.7) at the extra indices of the odd filter** (statement): at every squarefree index of
the odd filter outside the admissible rows, the actual coefficient is `ζ · a_θ(n)` modulo `2^M`
for a two-power root of unity `ζ`. This is the manuscript's (O.7) on the fixed odd filter
(tex 9104–9118), read at indices where `a_θ` is the genus selection outside the prepared
filter. -/
def ExtraO7 (D : AddressGenuine.LabelData (boundData s (StageKummer.level ℓ))) (θ : ℕ) : Prop :=
  ∀ n : ℕ, Squarefree n → D.oddAdmissible θ n → ¬ W.admissible θ n →
    ∃ ζ : Φ.Coeff, (∃ k : ℕ, ζ ^ (2 ^ k : ℕ) = 1) ∧
      Φ.stageCoeff θ n = Ideal.Quotient.mk (Ideal.span {(2 : Φ.Coeff) ^ W.Mθ θ})
        (ζ * ((boundData s (StageKummer.level ℓ)).aθ θ n : Φ.Coeff))

/-- **The field `ext` is (O.7) at the extra indices** (PROVED). -/
theorem oddFilterCoeff_iff (D : AddressGenuine.LabelData (boundData s (StageKummer.level ℓ)))
    (θ : ℕ) : OddFilterCoeff D Φ.theta θ ↔ ExtraO7 Φ D θ := by
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => exists_congr fun ζ => and_congr_right fun _ => ?_
  rw [ThetaSideFaithful.stageCoeff, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rfl

end ZInQ.Manuscript.RC.Ms2OddSide
