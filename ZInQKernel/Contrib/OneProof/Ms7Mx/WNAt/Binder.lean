import ZInQKernel.Contrib.OneProof.RC.EvenPlace.Producer
import ZInQKernel.Contrib.OneProof.RC.CompanionUnit.Provider

/-!
# Waldspurger's nonvanishing at the instances the restricted converse reads

Manuscript `diophantine_zq.tex`, Appendix E (tex 7792–8134), with Waldspurger, JMPA 60 (1981),
Prop. 18, and Elliot's local construction (tex 7837–7940).

The print `PrintsAnalytic.WaldspurgerNonvanishing` is universal: every elliptic `E/ℚ`, sign `σ`,
prime set `S₀ ∋ 2` containing the level primes, and positive squarefree `D₀` prime to `S₀` with
`ord_{s=1} L(E^{(σD₀)}, s) = 0`. In the restricted converse it is applied (by the two producers
`AppE.evenPhaseData_of_prints` and `EvenPlace.phaseData_with_order_of_prints`) only on three
chains, at:

* **(a) the companion selection** (`CompanionUnit.oldSource_of_negative_reference`):
  `E = E_ℓ`, `σ = −1`, `S₀ = levelPrimes ℓ`, and a reference `D₀` in the negative filter
  (`−D₀` a unit square at every level prime, squarefree, prime to the exclusions);
* **(b) the address density** (`AddressLeaf.genuineEvenSource_exact`): `E = E_ℓ^{(k)}` for the
  companion `k < 0`, `σ = +1`, `D₀ = 1`;
* **(c) the App F source family** (`EvenPlace.evenSource_with_order_of_prints`): `E = E_ℓ`,
  `σ = −1`, the support `S₀ = W.S`, and the reference `D₀` of each class.

Here:

* `WNAt E σ S₀ D₀` (definition, Prop): the print's statement at one `(E, σ, S₀, D₀)`;
* `WaldspurgerNonvanishingAt` (definition, Prop): the three clauses (a), (b), (c);
* **`waldspurgerNonvanishing_iff_forall_wnAt`** (PROVED): the print is `WNAt` at every
  instance; **`WaldspurgerNonvanishingAt.of_full`** (PROVED): the print gives the clauses;
* **`evenPhaseData_of_printsAt`**, **`phaseData_with_order_of_printsAt`** (PROVED): the two
  producers, by their proofs, from `WNAt` at their own instance.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC ZInQ.Manuscript.RC.PrintsAnalytic
  UpperHalfPlane
open ZInQ.Manuscript.RC.AppE
open ZInQ.Manuscript.RC.Even (S0Filter S0Filter.spec S0Filter.self CentralNormalization
  EvenPhaseData)
open ZInQ.Manuscript.RC.EvenPlace (PhaseOrigin)

/-- **Waldspurger's nonvanishing at one instance** `(E, σ, S₀, D₀)`: the statement of the print
`PrintsAnalytic.WaldspurgerNonvanishing` at that instance (its hypotheses and its conclusion
verbatim). Kind: definition (Prop). -/
def WNAt (E : WeierstrassCurve ℚ) (σ : ℤ) (S₀ : Finset ℕ) (D₀ : ℕ) : Prop :=
  E.IsElliptic → (σ = 1 ∨ σ = -1) → (∀ p ∈ S₀, Nat.Prime p) → 2 ∈ S₀ →
    (∀ (N : ℕ) (w : ℤ), RootNumberAt E N w → ∀ (p : ℕ), Nat.Prime p → p ∣ N → p ∈ S₀) →
    0 < D₀ → Squarefree D₀ → (∀ p ∈ S₀, ¬p ∣ D₀) →
    AnalyticRank (qtwist E ↑(σ * ↑D₀)) 0 →
    ∃ (N : ℕ), 4 ∣ N ∧ (∀ (p : ℕ), Nat.Prime p → p ∣ N → p ∈ S₀) ∧
      ∃ (ψ : DirichletCharacter ℂ N) (η : DirichletCharacter ℂ N),
        (∀ (n : ℕ), n.Coprime N → η ↑n = ψ ↑n * ↑(kronecker (-σ) n)) ∧
          (∃ (k : ℕ), ψ ^ 2 ^ k = 1) ∧
            ∃ (g : UpperHalfPlane → ℂ), IsInWaldspurgerEigenspace E N ψ η g ∧ hiwCoeff g D₀ ≠ 0

/-- **The print is `WNAt` at every instance** (PROVED; the binders reordered). -/
theorem waldspurgerNonvanishing_iff_forall_wnAt :
    WaldspurgerNonvanishing ↔ ∀ (E : WeierstrassCurve ℚ) (σ : ℤ) (S₀ : Finset ℕ) (D₀ : ℕ),
      WNAt E σ S₀ D₀ :=
  ⟨fun h E σ S₀ D₀ hE hσ hS h2 hc hD hsq hDS hA => h E hE σ hσ S₀ hS h2 hc D₀ hD hsq hDS hA,
    fun h E hE σ hσ S₀ hS h2 hc D₀ hD hsq hDS hA => h E σ S₀ D₀ hE hσ hS h2 hc hD hsq hDS hA⟩

/-- **The print at one instance** (PROVED). -/
theorem wnAt_of_full (hWN : WaldspurgerNonvanishing) (E : WeierstrassCurve ℚ) (σ : ℤ)
    (S₀ : Finset ℕ) (D₀ : ℕ) : WNAt E σ S₀ D₀ :=
  waldspurgerNonvanishing_iff_forall_wnAt.mp hWN E σ S₀ D₀

/-- **Waldspurger's nonvanishing at the instances the restricted converse reads** (definition,
Prop): (a) at `E_ℓ`, `σ = −1`, the level primes and a reference `D₀` of the negative filter;
(b) at the twist `E_ℓ^{(k)}`, `k < 0`, `σ = +1`, `D₀ = 1`; (c) at `E_ℓ`, `σ = −1`, any support and
`D₀`. -/
structure WaldspurgerNonvanishingAt : Prop where
  /-- (a) the companion selection: the reference `D₀` of the negative filter -/
  selection : ∀ ℓ : ℕ, 0 < ℓ → ∀ (Sold T : Finset ℕ) (hstar : ℤ) (D₀ : ℕ),
    CompanionUnit.NegativeFilter ℓ Sold T hstar (-(D₀ : ℤ)) →
      WNAt (Ecurve ℓ) (-1) (CompanionUnit.levelPrimes ℓ) D₀
  /-- (b) the address density: the twist by the companion `k < 0`, at `σ = +1`, `D₀ = 1` -/
  address : ∀ ℓ : ℕ, 0 < ℓ → ∀ k : ℤ, k < 0 → ∀ S : Finset ℕ,
    WNAt (qtwist (Ecurve ℓ) (k : ℚ)) 1 S 1
  /-- (c) the App F source family: `E_ℓ`, `σ = −1`, the support and the reference `D₀` -/
  source : ∀ ℓ : ℕ, 0 < ℓ → ∀ (S : Finset ℕ) (D₀ : ℕ), WNAt (Ecurve ℓ) (-1) S D₀

/-- **The print gives the three clauses** (PROVED). -/
theorem WaldspurgerNonvanishingAt.of_full (hWN : WaldspurgerNonvanishing) :
    WaldspurgerNonvanishingAt where
  selection _ _ _ _ _ D₀ _ := wnAt_of_full hWN _ _ _ D₀
  address _ _ _ _ _ := wnAt_of_full hWN _ _ _ _
  source _ _ _ D₀ := wnAt_of_full hWN _ _ _ D₀

/-- **`EvenPhaseData` from the prints, Waldspurger's input at the instance itself** (PROVED; the
proof of `AppE.evenPhaseData_of_prints`, with `WNAt E σ S₀ D₀` in place of the print). -/
theorem evenPhaseData_of_printsAt (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hTw : HalfIntegralTwist) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) {E : WeierstrassCurve ℚ} [hE : E.IsElliptic]
    (L : ZInQ.Manuscript.RC.Even.CentralNormalization E) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (S₀ : Finset ℕ) (hS₀ : ∀ p ∈ S₀, p.Prime) (h2 : 2 ∈ S₀)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt E N w → ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S₀)
    {D₀ : ℕ} (hD₀ : 0 < D₀) (hsq₀ : Squarefree D₀) (hD₀S : ∀ p ∈ S₀, ¬ p ∣ D₀)
    (hL₀ : L.Lstar (σ * D₀) ≠ 0) (hWN : WNAt E σ S₀ D₀) :
    ∃ P : ZInQ.Manuscript.RC.Even.EvenPhaseData E L σ S₀ D₀,
      P.retained = {D | S0Filter S₀ D₀ D} ∧ P.z = phase P.N P.η D₀ := by
  have hσD₀ := ZInQ.Manuscript.RC.Even.sigma_mul_ne_zero hσ hD₀
  have hA : AnalyticRank (qtwist E ((σ * D₀ : ℤ) : ℚ)) 0 :=
    (ZInQ.Manuscript.RC.GlueSweep.Even.lstar_ne_zero_iff_of_bcdt hB hH L hσD₀).mp hL₀
  obtain ⟨N, hN, hNS, ψ, η, hψη, ⟨k, hψk⟩, g, hg, ha₀⟩ :=
    hWN hE hσ hS₀ h2 hcond hD₀ hsq₀ hD₀S hA
  -- the level is positive: a finite `S₀` cannot contain every prime
  have hN0 : N ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (S₀.sup id + 1)
    have hpS := hNS p hp (dvd_zero p)
    have := Finset.le_sup (f := id) hpS
    simp only [id] at this
    omega
  have : NeZero N := ⟨hN0⟩
  have hcont := ZInQ.Manuscript.RC.GlueSweep.Even.twistContinuation_of_bcdt hB hH E
  have hF₀ := F_one_ne_zero_of_lstar L hσD₀ hL₀
  have hself := S0Filter.self h2 hD₀ hsq₀ hD₀S
  refine ⟨{ hS₀ := hS₀, hD₀S := hD₀S, N := N, hN := hN, hNS := hNS, ψ := ψ, η := η,
            hψη := hψη, g := g, hg := hg, ha₀ := ha₀,
            retained := {D | S0Filter S₀ D₀ D},
            retained_spec := fun D hD => S0Filter.spec hNS hD,
            filter_mem := fun D hD => hD,
            D₀_mem := hself,
            z := phase N η D₀,
            z_root := fun D hD => ?_,
            z_sq := fun D hD => ?_,
            rational := fun D hD => ?_ }, rfl, rfl⟩
  · obtain ⟨-, -, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact phase_root hN0 hN ψ η hσ hψη hψk hc₀ hc hcl
  · obtain ⟨-, -, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact phase_sq hN0 hN ψ η hσ hψη hc₀ hc hcl
  · obtain ⟨hD0, hsq, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact rational_of_ramsey hR hTw hW hE hcont hσ hF₀ hN ψ η hψη hg ha₀ hD₀ hsq₀ hc₀ hD0 hsq hc
      hcl

/-- **The phase record with the character orders, Waldspurger's input at the instance itself**
(PROVED; the proof of `EvenPlace.phaseData_with_order_of_prints`, with `WNAt E σ S₀ D₀` in place
of the print). -/
theorem phaseData_with_order_of_printsAt (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hTw : HalfIntegralTwist) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) {E : WeierstrassCurve ℚ} [hE : E.IsElliptic]
    (L : CentralNormalization E) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (S₀ : Finset ℕ) (hS₀ : ∀ p ∈ S₀, p.Prime) (h2 : 2 ∈ S₀)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt E N w → ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S₀)
    {D₀ : ℕ} (hD₀ : 0 < D₀) (hsq₀ : Squarefree D₀) (hD₀S : ∀ p ∈ S₀, ¬ p ∣ D₀)
    (hL₀ : L.Lstar (σ * D₀) ≠ 0) (hWN : WNAt E σ S₀ D₀) :
    ∃ P : EvenPhaseData E L σ S₀ D₀, PhaseOrigin P := by
  have hσD₀ := ZInQ.Manuscript.RC.Even.sigma_mul_ne_zero hσ hD₀
  have hA : AnalyticRank (qtwist E ((σ * D₀ : ℤ) : ℚ)) 0 :=
    (ZInQ.Manuscript.RC.GlueSweep.Even.lstar_ne_zero_iff_of_bcdt hB hH L hσD₀).mp hL₀
  obtain ⟨N, hN, hNS, ψ, η, hψη, ⟨k, hψk⟩, g, hg, ha₀⟩ :=
    hWN hE hσ hS₀ h2 hcond hD₀ hsq₀ hD₀S hA
  -- the level is positive: a finite `S₀` cannot contain every prime
  have hN0 : N ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (S₀.sup id + 1)
    have hpS := hNS p hp (dvd_zero p)
    have := Finset.le_sup (f := id) hpS
    simp only [id] at this
    omega
  have : NeZero N := ⟨hN0⟩
  have hcont := ZInQ.Manuscript.RC.GlueSweep.Even.twistContinuation_of_bcdt hB hH E
  have hF₀ := F_one_ne_zero_of_lstar L hσD₀ hL₀
  have hself := S0Filter.self h2 hD₀ hsq₀ hD₀S
  refine ⟨{ hS₀ := hS₀, hD₀S := hD₀S, N := N, hN := hN, hNS := hNS, ψ := ψ, η := η,
            hψη := hψη, g := g, hg := hg, ha₀ := ha₀,
            retained := {D | S0Filter S₀ D₀ D},
            retained_spec := fun D hD => S0Filter.spec hNS hD,
            filter_mem := fun D hD => hD,
            D₀_mem := hself,
            z := phase N η D₀,
            z_root := fun D hD => ?_,
            z_sq := fun D hD => ?_,
            rational := fun D hD => ?_ }, ⟨rfl, rfl, ⟨k, hψk⟩,
      ⟨k + 1, eta_pow_two_pow_eq_one hN ψ η hσ hψη hψk⟩⟩⟩
  · obtain ⟨-, -, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact phase_root hN0 hN ψ η hσ hψη hψk hc₀ hc hcl
  · obtain ⟨-, -, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact phase_sq hN0 hN ψ η hσ hψη hc₀ hc hcl
  · obtain ⟨hD0, hsq, hc, hcl⟩ := S0Filter.spec hNS hD
    obtain ⟨-, -, hc₀, -⟩ := S0Filter.spec hNS hself
    exact rational_of_ramsey hR hTw hW hE hcont hσ hF₀ hN ψ η hψη hg ha₀ hD₀ hsq₀ hc₀ hD0 hsq hc
      hcl

/-- **Fit**: at the print, the new producer is the old one (both have the same type; PROVED). -/
example (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hTw : HalfIntegralTwist) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) {E : WeierstrassCurve ℚ} [hE : E.IsElliptic]
    (L : ZInQ.Manuscript.RC.Even.CentralNormalization E) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (S₀ : Finset ℕ) (hS₀ : ∀ p ∈ S₀, p.Prime) (h2 : 2 ∈ S₀)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt E N w → ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S₀)
    {D₀ : ℕ} (hD₀ : 0 < D₀) (hsq₀ : Squarefree D₀) (hD₀S : ∀ p ∈ S₀, ¬ p ∣ D₀)
    (hL₀ : L.Lstar (σ * D₀) ≠ 0) :
    ∃ P : ZInQ.Manuscript.RC.Even.EvenPhaseData E L σ S₀ D₀,
      P.retained = {D | S0Filter S₀ D₀ D} ∧ P.z = phase P.N P.η D₀ :=
  evenPhaseData_of_printsAt hW hR hTw hB hH L hσ S₀ hS₀ h2 hcond hD₀ hsq₀ hD₀S hL₀
    (wnAt_of_full hWN E σ S₀ D₀)

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
