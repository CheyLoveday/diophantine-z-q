import ZInQKernel.Contrib.OneProof.HRankTwist.LocalPrints
import ZInQKernel.Hypotheses.PoleManuscript

/-!
# hRank V1, Phase 1: the package interfaces (P-If)

Prop-valued statements of every package output of the Phase 1 split for the hRank twist route,
plus the curve `curveL` and the target `HRankV1Target`. Nothing here is proved; `Skeleton.lean`
proves `HRankV1Target` from the print rows R1–R5, R6S′ and R6a (`HRankTwist.Prints`,
`HRankTwist.LocalPrints`), the live-row abstractions and the package Props below, as the check
that the contract composes.

Package owners:

* P-E: `CurveLFacts`, `G1LocalGood` (Mathlib's `a_p` from the reduction mod `p`),
  `LFunctionEulerQ` (G2, the Euler-product structure of Mathlib's `L(E, s)`).
* P-Gal: `TateRepExists`, `FrobeniusExists`, `LocalFrobeniusExists`, `LocalInertiaMaps`,
  `UnramifiedLocal`, `SerreToTate`, `CompletionEmbedding` (each a separate transport).
* P-Tr: `GoodTraceOfSerre` (R6S′ `Serre1972Sec41Rem2` + R6a `TateThm2` + G1 ⇒
  `GoodTraceDictionary`).
* P-BN: `TraceConjOfIrreducible` (over a subfield `F` of `ℚ̄_ℓ`).
* P-Loc: `CondConjInvariant`, `UnramifiedCondZero`, `LocalTrivialCondZero`, `CyclotomicLocal`,
  `FiniteUnipotentTrivial`, `LocalMult` (split case only).
* P-Coef: `CoefOfPrimeAgreement`.
* P-Asm (hosted): `NewformOfBCDT` (from `BCDTThmAPrinted` and
  `NewformGlueG0.exists_newform_almost_all_prime_coeff`) and `CarayolAbstract` (from
  `carayolThmAFrob`, over `K'`).
* `NewformCoeffAlgebraic` (algebraic coefficients, needed for R4's `α_n`) is proved in
  `Skeleton.lean` from Tau Ceti's `Newform.isIntegral_qExpansion_coeff`; it is no longer an open
  input.

Conventions: `ℚ̄ = PkgI4.Qbar`, `G_ℚ = PkgI4.GQ`, `G_{ℚ_p} = PkgI4.GQp p` mapped to `G_ℚ` by
`PkgI4.decomp p`, `ℓ`-adic representations are `PkgI4.GaloisRep ℓ 2` (continuous, entries in
`ℚ̄_ℓ = PadicAlgCl ℓ`), the local conductor is `localCond` (R2's `m_p`: `codim ρ^{I_p} +
∫₀^∞ codim ρ^{I_p^u} du`, LadicCond's `codimInv` over `inertiaSet` and `upperAbs`), and the
coefficient of a newform is its `q`-expansion coefficient of period one.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open scoped WeierstrassCurve

/-! ## The curve and the target -/

/-- `E_l = ZInQ.Manuscript.curve (l : ℚ)`, the consumer's curve
`y² = x(x − l)(x + 3l) = x³ + 2l·x² − 3l²·x`, for a natural number `l`. -/
abbrev curveL (l : ℕ) : WeierstrassCurve ℚ := ZInQ.Manuscript.curve (l : ℚ)

/-- **The target.** For `l > 0` squarefree with `l ≡ 11 (mod 12)`, analytic rank one of `E_l`
(`AnalyticRankOne`: an entire function equal to `L(E_l, s)` on `Re s > 3/2`
with a simple zero at `s = 1`) gives a point of infinite order on `E_l(ℚ)`, the consumer's input.
Proved in `Skeleton.lean` from the rows and the packages. -/
def HRankV1Target : Prop :=
  ∀ l : ℕ, 0 < l → Squarefree l → l % 12 = 11 → AnalyticRankOne (curve (l : ℚ)) →
    ∃ P : (curve (l : ℚ)).toAffine.Point, ¬ IsOfFinAddOrder P

/-! ## P-E: the arithmetic of `E_l` -/

/-- **P-E.** The arithmetic of `E_l` for `l > 0` squarefree, `l ≡ 11 (mod 12)`, in exactly the
forms R2 (`DDTProp212a`) and R3 (`Serre1972Sec56a`) consume:
`Δ = 2⁸·3²·l⁶`, `c₄ = 2⁴·13·l²`, `Δ` a unit; and, given the (Prop-valued) elliptic instance,
`j = 2⁴·13³/3²`, integral coefficients, a minimal equation at every prime, good reduction at
`q ∤ 6l`, multiplicative reduction at 3, split there (the reduction mod 3 is `x²(x + 2l)`, node
tangents `y² = 2l·x² = x²` as `l ≡ 2 (mod 3)`), Mathlib's `a₃(E_l) = 1`, not semi-stable at
`q = 2` and at `q ∣ l` with Mathlib's `a_q(E_l) = 0` there, and `v_q(j) ≥ 0` for `q ≠ 3`.
Provable from the definitions (Mathlib's reduction classes, `WeierstrassCurve.LFunction`). -/
def CurveLFacts : Prop :=
  ∀ l : ℕ, 0 < l → Squarefree l → l % 12 = 11 →
    (curve (l : ℚ)).Δ = 2 ^ 8 * 3 ^ 2 * (l : ℚ) ^ 6 ∧
    (curve (l : ℚ)).c₄ = 2 ^ 4 * 13 * (l : ℚ) ^ 2 ∧
    IsUnit (curve (l : ℚ)).Δ ∧
    ∀ [(curve (l : ℚ)).IsElliptic],
      (curve (l : ℚ)).j = 2 ^ 4 * 13 ^ 3 / 3 ^ 2 ∧
      (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, (curve (l : ℚ)).a₁ = a₁ ∧ (curve (l : ℚ)).a₂ = a₂ ∧
        (curve (l : ℚ)).a₃ = a₃ ∧ (curve (l : ℚ)).a₄ = a₄ ∧ (curve (l : ℚ)).a₆ = a₆) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), ((curve (l : ℚ)).baseChange ℚ_[q]).IsMinimal ℤ_[q]) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), ¬ q ∣ 6 * l →
        ((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      (∀ _ : Fact (Nat.Prime 3),
        ((curve (l : ℚ)).baseChange ℚ_[3]).HasMultiplicativeReduction ℤ_[3]) ∧
      (∀ _ : Fact (Nat.Prime 3),
        ((curve (l : ℚ)).baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3]) ∧
      (curve (l : ℚ)).LFunction 3 = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), (q = 2 ∨ q ∣ l) →
        ¬ (((curve (l : ℚ)).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] ∨
          ((curve (l : ℚ)).baseChange ℚ_[q]).HasMultiplicativeReduction ℤ_[q])) ∧
      (∀ q : ℕ, q.Prime → (q = 2 ∨ q ∣ l) → (curve (l : ℚ)).LFunction q = 0) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime), q ≠ 3 → 0 ≤ padicValRat q (curve (l : ℚ)).j)

/-- **P-E (G1).** Mathlib's `a_p` from the reduction mod `p`: for `E/ℚ` with integral
coefficients `a₁, …, a₆` and good reduction of this (minimal) equation at `p`,
`E.LFunction p = p + 1 − |Ẽ_p(𝔽_p)|`, where `Ẽ_p` is the `WeierstrassCurve (ZMod p)` with
coefficients `aᵢ mod p` (the object of R6S). Mathlib computes `a_p` from a chosen minimal model
over the adic completion of `ℚ` at `p`; this is P-E's bridge. -/
def G1LocalGood : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (a₁ a₂ a₃ a₄ a₆ : ℤ),
    E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆ →
    ∀ (p : ℕ) [Fact p.Prime], (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] →
      E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod p)).toAffine.Point : ℤ)

open Classical in
/-- **P-E (G2).** The Euler-product structure of Mathlib's `L(E, s)` for `E/ℚ` with a minimal
equation at every prime: the coefficients are multiplicative and satisfy the prime-power
recursion `a_{p^{r+2}} = a_p·a_{p^{r+1}} − p·a_{p^r}` at good `p`, `a_{p^{r+2}} = a_p·a_{p^{r+1}}`
at bad `p`. (`open Classical` supplies the decidability of `HasGoodReduction` for the `if`.) -/
def LFunctionEulerQ : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
    E.LFunction.IsMultiplicative ∧
    ∀ (p : ℕ) [Fact p.Prime] (r : ℕ),
      E.LFunction (p ^ (r + 2)) = E.LFunction p * E.LFunction (p ^ (r + 1)) -
        (if (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] then (p : ℤ) else 0) *
          E.LFunction (p ^ r)

/-! ## The `ℓ`-adic representation of an elliptic curve (P-Gal) -/

open Classical in
/-- `ρ` is the `ℓ`-adic representation of `E` (Tau Ceti's `tateModuleGaloisRepresentation` on
`T_ℓ E` over `ℚ̄`) in some `ℤ_ℓ`-basis `b` of `T_ℓ E`, read in `ℚ̄_ℓ`. -/
def IsTateRep (E : WeierstrassCurve ℚ) (ℓ : ℕ) [Fact ℓ.Prime] (ρ : GaloisRep ℓ 2) : Prop :=
  ∃ b : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E⁄Qbar).toAffine.Point),
    ∀ σ : GQ, ρ.mat σ =
      (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ)).map
        (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))

/-- **P-Gal.** `ρ_{E,ℓ}` as a continuous `GaloisRep ℓ 2`: it exists (`T_ℓ E` is free of rank 2,
the action is continuous, `WeierstrassCurve.finrank_tateModule`,
`continuous_tateModuleGaloisRepresentation_apply`), and every such `ρ` restricts at every `p`
to a matrix form `ρ'` of R2's `IsTateMatrixRep` with entries in `ℚ_ℓ`; the entries of every
such `ρ` lie in `ℚ_ℓ` (they come from `ℤ_ℓ`). -/
def TateRepExists : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime],
    (∃ ρ : GaloisRep ℓ 2, IsTateRep E ℓ ρ) ∧
    (∀ ρ : GaloisRep ℓ 2, IsTateRep E ℓ ρ → ∀ (σ : GQ) (i j : Fin 2),
      ρ.mat σ i j ∈ (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))) ∧
    ∀ ρ : GaloisRep ℓ 2, IsTateRep E ℓ ρ → ∀ (p : ℕ) [Fact p.Prime],
      ∃ ρ' : GQp p →* GL (Fin 2) ℚ_[ℓ], IsTateMatrixRep E ℓ p ρ' ∧
        ∀ σ : GQp p, ((ρ.restrictLocal p σ : GL (Fin 2) (PadicAlgCl ℓ)) :
            Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
          ((ρ' σ : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).map
            (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))

/-- **P-Gal.** Every prime has an arithmetic Frobenius at some place of `ℚ̄` above it. -/
def FrobeniusExists : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p ∧ IsArithFrob σ v p

/-- **P-Gal (for P-Asm).** For a number field `K` and an embedding `ιL : K → ℚ̄_ℓ`, the
completion of `K` at the induced prime is, as a topological field over `K`, the closure of
`ιL(K)` in `ℚ̄_ℓ`: there is a continuous `K`-algebra embedding of the adic completion into `ℚ̄_ℓ`
extending `ιL` whose image is the topological closure of `ιL(K)`. Used to transport
`carayolThmAFrob` (stated over a completion `K_λ`) to `CarayolAbstract`. Not used by the
skeleton. -/
def CompletionEmbedding : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (ιL : K →+* PadicAlgCl ℓ),
    ∃ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
      (e : v.adicCompletion K →+* PadicAlgCl ℓ),
      Continuous e ∧ (∀ x : K, e (x : v.adicCompletion K) = ιL x) ∧
      Set.range e = closure (Set.range ιL)

/-- **P-Gal.** Every `G_{ℚ_p}` contains an arithmetic Frobenius (`IsLocalArithFrob`). -/
def LocalFrobeniusExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ σ : GQp p, IsLocalArithFrob p σ

/-- **P-Gal (core transport).** Local inertia maps into Mathlib's inertia: there is a place `v` of
`ℚ̄` above `p` such that `decomp p` sends every element of LadicCond's `inertiaSet` into the
inertia subgroup of `v` (the place induced by `ℚ̄ → ℚ̄_p`). -/
def LocalInertiaMaps : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ v : ValuationSubring Qbar, LiesOver v p ∧
    ∀ σ ∈ (inertiaSet : Set (GQp p)), ∃ τ ∈ v.inertiaSubgroup ℚ,
      ((τ : v.decompositionSubgroup ℚ) : Qbar ≃ₐ[ℚ] Qbar) = decomp p σ

/-- **P-Gal.** Unramified at `p` (Mathlib's inertia at every place of `ℚ̄` above `p` acts
trivially) gives triviality on LadicCond's local inertia: `decomp p` maps `inertiaSet` into the
inertia subgroup of the place of `ℚ̄` induced by `ℚ̄ → ℚ̄_p`. -/
def UnramifiedLocal : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ : GaloisRep ℓ 2) (p : ℕ) [Fact p.Prime], ρ.UnramifiedAt p →
    ∀ σ ∈ (inertiaSet : Set (GQp p)), ρ.restrictLocal p σ = 1

/-- **P-Gal.** R3 transported to `ρ_{E,ℓ}`: at an additive prime `p` with `j` integral and
`ℓ ≠ p`, every element of `ρ_{E,ℓ}(I_p)` (LadicCond's local inertia) has finite order (R3's
normal subgroup `N` of finite index acts trivially on every `E[ℓ^k]`, hence on `T_ℓ`; local
inertia lands in Mathlib's inertia by `LocalInertiaMaps`), and at every place `v` of `ℚ̄` above
`p` some element of Mathlib's inertia subgroup acts nontrivially (R3: `I_v/N` acts faithfully on
`E[ℓ^k]` for `ℓ^k ≥ 3`, and `T_ℓ → E[ℓ^k]` is onto). -/
def SerreToTate : Prop :=
  LocalInertiaMaps → Serre1972Sec56a →
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∃ a₁ a₂ a₃ a₄ a₆ : ℤ, E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆) →
    (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
    ∀ (p : ℕ) [Fact p.Prime],
      ¬ ((E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] ∨
        (E.baseChange ℚ_[p]).HasMultiplicativeReduction ℤ_[p]) →
      0 ≤ padicValRat p E.j →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∀ ρ : GaloisRep ℓ 2, IsTateRep E ℓ ρ →
        (∀ σ ∈ (inertiaSet : Set (GQp p)), IsOfFinOrder (ρ.restrictLocal p σ)) ∧
        ∀ v : ValuationSubring Qbar, LiesOver v p → ∃ τ ∈ v.inertiaSubgroup ℚ,
          ρ.toHom ((τ : v.decompositionSubgroup ℚ) : Qbar ≃ₐ[ℚ] Qbar) ≠ 1

/-! ## P-Tr: the trace dictionary at good primes -/

/-- The trace dictionary at good primes, in the shape the skeleton uses: for `E/ℚ` with integral
coefficients, a minimal equation at every prime, good reduction at `p` and `ℓ ≠ p`, `ρ_{E,ℓ}` is
unramified at `p` and its trace at every arithmetic Frobenius above `p` is Mathlib's
`a_p(E) = E.LFunction p`. -/
def GoodTraceDictionary : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (a₁ a₂ a₃ a₄ a₆ : ℤ),
    E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆ →
    (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
    ∀ (p : ℕ) [Fact p.Prime], (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∀ ρ : GaloisRep ℓ 2, IsTateRep E ℓ ρ →
      ρ.UnramifiedAt p ∧
        ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
          (ρ.mat σ).trace = ((E.LFunction p : ℤ) : PadicAlgCl ℓ)

/-- **P-Tr.** The adapter: R6S′ (`Serre1972Sec41Rem2`: unramified, and
`tr ρ_ℓ(Frob) = tr(σ_p | T_ℓ(Ẽ_p))` through `det(1 − Tρ_ℓ(Frob))`), R6a (`TateThm2`:
`Card Ẽ_p = 1 − tr(σ_p | T_ℓ(Ẽ_p)) + p`) and G1 (`E.LFunction p = p + 1 − Card Ẽ_p`) give the
trace dictionary. The adapter supplies `Ẽ_p`'s ellipticity (from good reduction), a Frobenius
automorphism `σ_p` of `𝔽̄_p` and a `ℤ_ℓ`-basis of `T_ℓ(Ẽ_p)`; `IsTateRep` moves the
`ℤ_ℓ`-matrix statements to `ρ.mat`. -/
def GoodTraceOfSerre : Prop :=
  Serre1972Sec41Rem2 → TateThm2 → G1LocalGood → GoodTraceDictionary

/-! ## Coefficient fields and P-BN: Chebotarev and Brauer–Nesbitt -/

/-- The entries of `ρ` lie in the subfield `F` of `ℚ̄_ℓ`. -/
def EntriesIn {ℓ : ℕ} [Fact ℓ.Prime] (F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ : GaloisRep ℓ 2) : Prop :=
  ∀ (σ : GQ) (i j : Fin 2), ρ.mat σ i j ∈ F

/-- `ρ` (with entries in `F`) is irreducible over `F`: no line of `F²` is stable under every
`ρ(σ)`; for `2 × 2` matrices with entries in `F` this is the absence of invariant
`F`-subspaces other than `0` and `F²`, the form of `carayolThmAFrob`'s irreducibility clause. -/
def IrreducibleOver {ℓ : ℕ} [Fact ℓ.Prime] (F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ : GaloisRep ℓ 2) : Prop :=
  ∀ w : Fin 2 → PadicAlgCl ℓ, w ≠ 0 → (∀ i, w i ∈ F) →
    ∃ σ : GQ, ∀ c : PadicAlgCl ℓ, (ρ.mat σ).mulVec w ≠ c • w

/-- R4's field `K' = ℚ_ℓ(K ∪ {ιL(α_n)})`, the `K`-algebra in `ℚ̄_ℓ` generated by the
coefficients (Darmon–Diamond–Taylor, p. 85). -/
abbrev Kprime {ℓ : ℕ} [Fact ℓ.Prime] (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α : ℕ → Qbar) : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
  IntermediateField.adjoin ℚ_[ℓ] ((K : Set (PadicAlgCl ℓ)) ∪ Set.range (fun n ↦ ιL (α n)))

/-- **P-BN.** Two continuous representations `G_ℚ → GL₂(F)`, `F` a subfield of `ℚ̄_ℓ`, both
unramified outside a finite set `S` with equal traces at every arithmetic Frobenius outside `S`,
the first irreducible over `F`, are conjugate in `GL₂(F)`. From the tree's Chebotarev
(`PkgI6.ChebotarevExists`, dense Frobenius) and Brauer–Nesbitt (`PkgI6.BrauerNesbittChar0`). -/
def TraceConjOfIrreducible : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (ρ₁ ρ₂ : GaloisRep ℓ 2)
    (S : Finset ℕ), EntriesIn F ρ₁ → EntriesIn F ρ₂ → IrreducibleOver F ρ₁ →
    (∀ p : ℕ, p.Prime → p ∉ S → ρ₁.UnramifiedAt p ∧ ρ₂.UnramifiedAt p ∧
      ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
        (ρ₁.mat σ).trace = (ρ₂.mat σ).trace) →
    ∃ h : GL (Fin 2) (PadicAlgCl ℓ),
      (∀ i j : Fin 2, (h : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j ∈ F ∧
        ((h⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j ∈ F) ∧
      ∀ σ : GQ, ρ₂.toHom σ = h * ρ₁.toHom σ * h⁻¹

/-! ## The live-row abstractions (P-Asm, hosted) -/

/-- The `n`-th coefficient of a newform (period-one `q`-expansion). -/
abbrev coeffN {M : ℕ} [NeZero M] (g : Newform M 2) (n : ℕ) : ℂ :=
  (qExpansion 1 g.toCuspForm).coeff n

/-- **P-Asm (hosted).** Modularity in newform form: for `E/ℚ` elliptic there is a newform `g` of
weight 2, some level `M`, trivial character, with `a_p(g) = a_p(E)` outside a finite set. From
`BCDTThmAPrinted` (the clean copy `HRankTwist.BCDT.BCDTThmAPrinted`) and the proved
`NewformGlueG0.exists_newform_almost_all_prime_coeff` (as in `exists_newform_lseries_eq` of pull
request 218, steps 1–2); the bridge uses modules outside this file's closure (the original
statement in `RC53Assist/BCDTPrint`, and `NewformGlueG0`), so the step is stated here and proved
on the hosted side. -/
def NewformOfBCDT : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S → coeffN g p = ((E.LFunction p : ℤ) : ℂ)

/-- The local conductor of R2: `codim ρ^{I_p} + ∫₀^∞ codim ρ^{I_p^u} du`. -/
def localCond {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (ρ : GQp p →* GL (Fin 2) k) : ℝ :=
  (codimInv ρ (inertiaSet : Set (GQp p)) : ℝ) +
    ∫ u in Set.Ioi (0 : ℝ), (codimInv ρ (upperAbs p u) : ℝ)

/-- The coefficients of a newform of weight 2 and trivial character are algebraic numbers.
Needed for R4's `α`. Proved in `Skeleton.lean` (`newformCoeffAlgebraic`) from Tau Ceti's
`HeckeRing.GL2.Newform.isIntegral_qExpansion_coeff` (algebraic integers, weight `≥ 2`). -/
def NewformCoeffAlgebraic : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2), g.χ = 1 → ∀ n : ℕ, IsAlgebraic ℚ (coeffN g n)

/-- `ρ` is a Carayol representation of `g` at `ℓ` over `K' = Kprime K ιL α`, in the shape of
`carayolThmAFrob` read in `ℚ̄_ℓ`: entries in `K'`, irreducible over `K'`, unramified at
`p ∤ Mℓ` with trace `ιL(α_p)` at every arithmetic Frobenius, and local conductor `v_p(M)` at
every `p ≠ ℓ`. (The row's determinant clause is not carried: nothing downstream reads it; the
character argument `_β` is kept so the signature is unchanged.) -/
def IsCarayolRep {M : ℕ} [NeZero M] (ℓ : ℕ) [Fact ℓ.Prime] (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ)
    (α _β : ℕ → Qbar) (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (ρ : GaloisRep ℓ 2) : Prop :=
  EntriesIn (Kprime K ιL α) ρ ∧ IrreducibleOver (Kprime K ιL α) ρ ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M * ℓ → ρ.UnramifiedAt p ∧
      ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
        (ρ.mat σ).trace = ιL (α p)) ∧
    ∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → localCond (ρ.restrictLocal p) = (M.factorization p : ℝ)

/-- **P-Asm (hosted).** `carayolThmAFrob`, read in `ℚ̄_ℓ`: for a newform `g` of weight 2, level
`M` and trivial character, embeddings `ιC`, `ιL`, algebraic `α_n` (`ιC(α_n) = a_n(g)`) and `β_n`
(`ιC(β_n) = χ(n)`, zero-extended), there is a Carayol representation over
`K' = Kprime ⊥ ιL α = ℚ_ℓ(ιL(α_n))`. At `K = ⊥`, `Kprime ⊥ ιL α` is the closure of `ιL(K_f)`, the
image of the completion `K_λ`, so the row's irreducibility over `K_λ` is `IrreducibleOver` there.
From the live row through `CompletionEmbedding` (`K_λ` is the closure of `ιL(K_f)`) and
LadicCond's conductor in the row's own form
(`codimInv (ρ.comp (decomp p)) inertiaSet + ∫ upperAbs = N.factorization p`); the hosted proof
must also supply the row's `[NumberField (DSCoeffExt.coeffField g)]` argument, P-Asm's bridge
from Tau Ceti's `numberField_CoefficientField` (`NumberField (TauCeti.CoefficientField g)`,
weight `≥ 2`). -/
def CarayolAbstract : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2) (ℓ : ℕ) [Fact ℓ.Prime] (ιC : Qbar →ₐ[ℚ] ℂ)
    (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α β : ℕ → Qbar),
    g.χ = 1 → (∀ n : ℕ, ιC (α n) = coeffN g n) → (∀ n : ℕ, ιC (β n) = g.dirichletLift n) →
      ∃ ρ : GaloisRep ℓ 2, IsCarayolRep (M := M) ℓ ιL α β ⊥ ρ

/-! ## P-Loc: local comparisons -/

/-- **P-Loc.** The local conductor is invariant under conjugation in `GL₂(ℚ̄_ℓ)`. -/
def CondConjInvariant : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ 2) (h : GL (Fin 2) (PadicAlgCl ℓ)),
    (∀ σ : GQ, ρ₂.toHom σ = h * ρ₁.toHom σ * h⁻¹) →
    ∀ (p : ℕ) [Fact p.Prime], localCond (ρ₂.restrictLocal p) = localCond (ρ₁.restrictLocal p)

/-- **P-Loc / P-Gal.** A representation unramified at `p ≠ ℓ` (inertia at every place of `ℚ̄`
above `p` acts trivially) has local conductor 0 at `p` (`decomp p` maps `inertiaSet` and
`upperAbs p u`, `u > 0`, into inertia at a place above `p`). -/
def UnramifiedCondZero : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ : GaloisRep ℓ 2) (p : ℕ) [Fact p.Prime], p ≠ ℓ →
    ρ.UnramifiedAt p → localCond (ρ.restrictLocal p) = 0

/-- **P-Loc.** A representation trivial on LadicCond's local inertia at `p` has local conductor 0
there (`upperAbs p u ⊆ inertiaSet` for `u > 0`). With `LocalInertiaMaps` it gives
`UnramifiedLocal` and `UnramifiedCondZero`. -/
def LocalTrivialCondZero : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ : GaloisRep ℓ 2) (p : ℕ) [Fact p.Prime],
    (∀ σ ∈ (inertiaSet : Set (GQp p)), ρ.restrictLocal p σ = 1) →
    localCond (ρ.restrictLocal p) = 0

/-- **P-Loc (`p`-adic).** The `ℓ`-adic cyclotomic character at `p ≠ ℓ`: (i) trivial on
inertia; (ii) `ε(σ) = p` at every local arithmetic Frobenius. (The `ℓ^k`-th roots of unity are
distinct modulo the maximal ideal of `ℚ̄_p`, as `X^{ℓ^k} − 1` is separable mod `p`; `σζ` is again
such a root, `≡ ζ`, resp. `≡ ζ^p`, modulo the maximal ideal.) -/
def CyclotomicLocal : Prop :=
  ∀ (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime], p ≠ ℓ →
    (∀ σ ∈ (inertiaSet : Set (GQp p)), epsLocal p ℓ σ = 1) ∧
    ∀ σ : GQp p, IsLocalArithFrob p σ → epsLocal p ℓ σ = p

/-- **P-Loc (algebra).** In characteristic 0, an element of finite order of `GL₂(F)` that is
conjugate to a unipotent upper-triangular matrix `(1 c; 0 1)` is trivial. -/
def FiniteUnipotentTrivial : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (u h : GL (Fin 2) F), IsOfFinOrder u →
    (∃ c : F, ((h * u * h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![1, c; 0, 1]) →
    u = 1

/-- **P-Loc.** Split multiplicative reduction at `p ≠ ℓ` (R2's case with `δ = 1`): the local
conductor of `ρ_{E,ℓ}` at `p` is 1, and if a representation `ρ` conjugate to `ρ_{E,ℓ}` has the
local form `(χε ∗; 0 χ)` of R4 (e) with `χ` unramified and `χ(Frob_p) = c`, then `c = 1`. From
R2 (shape `(ε ∗; 0 1)`, conductor 1), one local arithmetic Frobenius σ, `ε(σ) = p`
(`CyclotomicLocal` (ii)) and the comparison of the characteristic polynomials
`(X − p)(X − 1) = (X − pc)(X − c)` (`c = p` would force `p² = 1`); R2 is stated on the
`ℚ_ℓ`-forms of `TateRepExists`, and the base change of `localCond` from `ℚ_ℓ` to `ℚ̄_ℓ` is part of
the proof. -/
def LocalMult : Prop :=
  DDTProp212a → CyclotomicLocal → LocalFrobeniusExists → TateRepExists →
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime],
    (E.baseChange ℚ_[p]).HasSplitMultiplicativeReduction ℤ_[p] →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∀ ρE : GaloisRep ℓ 2, IsTateRep E ℓ ρE →
      localCond (ρE.restrictLocal p) = 1 ∧
      ∀ (ρ : GaloisRep ℓ 2) (h : GL (Fin 2) (PadicAlgCl ℓ)),
        (∀ σ : GQ, ρ.toHom σ = h * ρE.toHom σ * h⁻¹) →
        ∀ (c : PadicAlgCl ℓ) (χ : GQp p →* (PadicAlgCl ℓ)ˣ), Continuous χ →
          (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) →
          (∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = c) →
          (∃ g : GL (Fin 2) (PadicAlgCl ℓ), ∀ σ : GQp p, ∃ c' : PadicAlgCl ℓ,
            ((g * ρ.restrictLocal p σ * g⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) :
                Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
              !![(χ σ : PadicAlgCl ℓ) * algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (epsLocal p ℓ σ), c';
                0, (χ σ : PadicAlgCl ℓ)]) →
          c = 1

/-! ## P-Coef: coefficients from primes -/

/-- **P-Coef.** A newform `g` of weight 2, level `M` and trivial character with `a_p(g) = a_p(E)`
at every prime, for `E/ℚ` with a minimal equation at every prime whose bad primes are exactly the
primes dividing `M`, has `a_n(g) = a_n(E)` for every `n ≥ 1`. Proved (by package P-Coef) from
`LFunctionEulerQ`, the Euler structure of Mathlib's L-function (package P-E), together with R5.
The level/reduction hypothesis is needed: for `p ∤ M` with `E` bad at `p`,
`a_{p²}(g) = a_p² − p` but `a_{p²}(E) = a_p²`. -/
def CoefOfPrimeAgreement : Prop :=
  ALThm3 →
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2), g.χ = 1 →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q]) →
      (∀ (q : ℕ) (_ : Fact q.Prime), q ∣ M ↔ ¬ (E.baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) →
      (∀ p : ℕ, p.Prime → coeffN g p = ((E.LFunction p : ℤ) : ℂ)) →
      ∀ n : ℕ, 0 < n → coeffN g n = ((E.LFunction n : ℤ) : ℂ)

end ZInQ.Manuscript.PoleS12.HRankV1
