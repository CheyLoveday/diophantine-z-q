import ZInQKernel.Contrib.OneProof.ThetaSide.Faithful

/-!
# The stage cores (O.6) at the actual theta stage

`Odd.OddStageCore O M η Good adm ap a` is the recurrence-and-support package of one actual odd
stage (manuscript, Proposition `ex:app-theta-form`, (O.4)–(O.6), and the support statements of
Proposition `ex:app-coefficient-rules`). Its consumer `Wiring.oddStageSource_of_leaves` takes,
for every stage `θ`, a core of the coefficient function `a θ` together with the phase relation
`a θ D = ζ θ D · aθ θ D` in `𝒪/2^{M_θ}𝒪` at the squarefree admissible `D`.

This file builds both for the actual stage and the actual phase of `ThetaSideFaithful`:

* `stageCoeff Φ θ n = H_M(m n) mod 2^{M_θ}` with `m = -h_*`, read from the actual stage
  `Φ.theta.S θ = (O7Assemble.actualFamily …).visibility` (definition), and the phase
  `stagePhase Φ θ n = Φ.theta.ζ θ n`;
* `stage_phase`: the phase relation, from `ThetaSideFaithful.downstream_phase` (PROVED);
* `StageRecurrence Φ`: the inputs of the core that the repository does not construct, each a
  precisely stated field with its kind;
* `StageRecurrence.core`: `Odd.OddStageCore` at every stage (PROVED from the fields); the
  conditions `prime`, `odd`, `mul`, `one` are proved, the rest are the fields;
* `StageRecurrence.oddStageSource`: the conclusion of `Wiring.oddStageSource_of_leaves` for the
  actual stage, on the data with `aθ` bound after staging (PROVED from the consumer's other
  inputs).

## Kinds of the fields of `StageRecurrence`

Manuscript references are to `diophantine_zq.tex` (the source of `diophantine_zq.pdf`) at the
pinned manuscript commit.

* `eta`, `supp` (parameters), `two_mem`: the character `η = η_B χ_{h_*}` of (O.5) as a completely
  multiplicative function, and the actual coefficient support `S ∋ 2` (tex 8409–8428, 8975–8988,
  9471–9476). Data; kind MANUSCRIPT.
* `ap_mod`: `a_q ≡ q + 1 (mod 4)` at good primes, for the Hecke eigenvalues `Φ.ap` of the rows
  (tex 9585, 9593: every prime is split in `ℚ(E[2]) = ℚ`). Kind PRINTED (the injectivity of
  prime-to-`q` torsion under good reduction, Silverman, *The Arithmetic of Elliptic Curves*,
  Prop. VII.3.1, and the identification of the Hecke eigenvalue with the trace of Frobenius);
  not formalized here.
* `recur`: the all-index recurrence (O.6) at every good prime, with `ψ/η = χ_{-1}`
  (tex 9035–9093). Kind MANUSCRIPT-ONLY (Elliot's construction of the actual theta form;
  half-integral weight forms and the Weil representation are not in Mathlib).
* `zero`: `a_M(0) = 0` ("At zero the coefficients vanish by the local support", tex 9094).
  Kind MANUSCRIPT-ONLY.
* `support`: the coefficients vanish at indices not prime to `S` (tex 9471–9480). Kind
  MANUSCRIPT-ONLY.
* `support_adm`: a squarefree parameter outside the stage support has coefficient zero
  (tex 2530–2532, 8563–8566). Kind MANUSCRIPT-ONLY.
-/

noncomputable section

open Filter
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.ThetaBound

namespace ThetaSideFaithful

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- **The coefficient function of the actual stage** (definition):
`a_M(n) = H_M(m n) mod 2^{M_θ} 𝒪`, `m = -h_*`, for the actual stage `Φ.theta.S θ`. -/
def stageCoeff (θ n : ℕ) : Odd.StageRing Φ.Coeff (W.Mθ θ) :=
  Ideal.Quotient.mk (Ideal.span {(2 : Φ.Coeff) ^ W.Mθ θ})
    (thetaCoeff (Φ.theta.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ))

/-- The phase of the actual theta side at natural indices (definition). -/
def stagePhase (θ n : ℕ) : Φ.Coeff := Φ.theta.ζ θ (n : ℤ)

/-- **The phase relation at the actual stage** (PROVED, from `downstream_phase`): the `hphase`
premise of `Wiring.oddStageSource_of_leaves` for `stageCoeff` and `stagePhase`, on the data with
`aθ` bound after staging. -/
theorem stage_phase (θ : ℕ) (Dn : ℕ) (_ : Squarefree Dn)
    (hD : (boundData s (StageKummer.level ℓ)).admissible θ (Dn : ℤ)) :
    Φ.stageCoeff θ Dn = Ideal.Quotient.mk (Ideal.span {(2 : Φ.Coeff) ^ W.Mθ θ})
      (Φ.stagePhase θ Dn * ((boundData s (StageKummer.level ℓ)).aθ θ (Dn : ℤ) : Φ.Coeff)) :=
  Φ.downstream_phase θ Dn hD

/-- The good primes at the stage `θ`: the primes outside the coefficient support (definition). -/
def Good (supp : ℕ → Finset ℕ) (θ q : ℕ) : Prop := q.Prime ∧ q ∉ supp θ

/-- The character in `𝒪/2^{M_θ}𝒪` (definition). -/
def etaAt (eta : ℕ →* Φ.Coeff) (θ : ℕ) (n : ℕ) : Odd.StageRing Φ.Coeff (W.Mθ θ) :=
  Ideal.Quotient.mk (Ideal.span {(2 : Φ.Coeff) ^ W.Mθ θ}) (eta n)

/-- **The inputs of the stage cores (O.6) at the actual stage** that the repository does not
construct, for the character `eta` (`η = η_B χ_{h_*}` of (O.5), completely multiplicative) and
the coefficient supports `supp θ`. See the module docstring for the kind of each field. -/
structure StageRecurrence (eta : ℕ →* Φ.Coeff) (supp : ℕ → Finset ℕ) : Prop where
  /-- `2 ∈ S`. -/
  two_mem : ∀ θ, 2 ∈ supp θ
  /-- `a_q ≡ q + 1 (mod 4)` at every good prime (PRINTED). -/
  ap_mod : ∀ θ q, Good supp θ q → Φ.ap q ≡ q + 1 [ZMOD 4]
  /-- **(O.6)** at every good prime and every index (MANUSCRIPT-ONLY). -/
  recur : ∀ θ q (hq : Good supp θ q), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    @Odd.RecAt (Odd.StageRing Φ.Coeff (W.Mθ θ)) _ q ⟨hq.1⟩ (Φ.etaAt eta θ q) ε (Φ.ap q)
      (Φ.stageCoeff θ)
  /-- `a_M(0) = 0` (MANUSCRIPT-ONLY). -/
  zero : ∀ θ, Φ.stageCoeff θ 0 = 0
  /-- The coefficients vanish at indices not prime to `S` (MANUSCRIPT-ONLY). -/
  support : ∀ θ n q, q ∈ n.primeFactors → q ∈ supp θ → Φ.stageCoeff θ n = 0
  /-- A squarefree parameter outside the stage support has coefficient zero
  (MANUSCRIPT-ONLY). -/
  support_adm : ∀ θ (D : ℕ), Squarefree D → ¬ W.admissible θ (D : ℤ) → Φ.stageCoeff θ D = 0

namespace StageRecurrence

variable {Φ} {eta : ℕ →* Φ.Coeff} {supp : ℕ → Finset ℕ} (Rc : Φ.StageRecurrence eta supp)

include Rc in
theorem good_odd {θ q : ℕ} (hq : Good supp θ q) : Odd (q : ℤ) := by
  rcases hq.1.eq_two_or_odd' with h | h
  · exact absurd (h ▸ Rc.two_mem θ) hq.2
  · exact (Int.odd_coe_nat q).mpr h

include Rc in
/-- **The stage core (O.6) at the actual stage** (PROVED from the fields): `Odd.OddStageCore` for
the coefficient function of `Φ.theta.S θ`, with the good primes outside `S`, the character `η`
and the Hecke eigenvalues `Φ.ap`. -/
theorem core (θ : ℕ) :
    Odd.OddStageCore Φ.Coeff (W.Mθ θ) (Φ.etaAt eta θ) (Good supp θ) (fun n => W.admissible θ n)
      Φ.ap (Φ.stageCoeff θ) := by
  unfold Odd.OddStageCore
  exact
    { prime := fun q hq => hq.1
      odd := fun q hq => Rc.good_odd hq
      ap_mod := fun q hq => Rc.ap_mod θ q hq
      recur := fun q hq => Rc.recur θ q hq
      zero := Rc.zero θ
      support := fun n ⟨q, hqn, hng⟩ => by
        refine Rc.support θ n q hqn ?_
        by_contra hS
        exact hng ⟨Nat.prime_of_mem_primeFactors hqn, hS⟩
      support_adm := fun D hD hadm => Rc.support_adm θ D hD hadm
      mul := fun x y => by simp only [etaAt, map_mul]
      one := by simp only [etaAt, map_one] }

include Rc in
/-- **The valid odd stages at the actual stage** (PROVED from the consumer's inputs): the
conclusion of `Wiring.oddStageSource_of_leaves` for the coefficient function of the actual stage
`Φ.theta.S θ`, its phase, and the cores `core`, on the data with `aθ` bound after staging. The
inputs (F.3), (3.4), (3.5), (O.8), the prepared-filter glue and the attained minimum are those of
the consumer, at the bound data. -/
theorem oddStageSource {A : ℕ} {CE CR Cper Cdet : ℤ}
    (h33 : F3At (boundData s (StageKummer.level ℓ)) A CE)
    (h34 : Gz34CompAt (boundData s (StageKummer.level ℓ)) Cper)
    (h35 : Eq35At (boundData s (StageKummer.level ℓ)) A CR)
    (hvis : VisAt (boundData s (StageKummer.level ℓ)) Cdet)
    (hPrep : PreparedGlue (boundData s (StageKummer.level ℓ)))
    (hmin : OddMinimumTarget (boundData s (StageKummer.level ℓ)))
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) (WU R : ℕ) (hR : 2 ≤ R) :
    ∀ᶠ θ in (W.stages : Filter ℕ), Odd.OddStageSource Φ.Coeff WU R (W.Mθ θ)
      (boundData s (StageKummer.level ℓ)).δo (Φ.etaAt eta θ) (Good supp θ)
      (fun n => W.admissible θ n) Φ.ap (Φ.stageCoeff θ) :=
  oddStageSource_of_leaves (boundData s (StageKummer.level ℓ)) h33 h34 h35 hvis hPrep hmin hM
    Φ.Coeff (Φ.etaAt eta) (Good supp) Φ.ap Φ.stageCoeff Rc.core Φ.stagePhase Φ.stage_phase
    WU R hR

end StageRecurrence

end ThetaSideFaithful

end ZInQ.Manuscript.RC.ThetaBound
