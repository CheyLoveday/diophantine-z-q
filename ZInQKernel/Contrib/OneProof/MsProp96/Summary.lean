import ZInQKernel.Contrib.OneProof.MsProp96.Main
import ZInQKernel.Contrib.OneProof.MsProp96.StartFinite

/-!
# Proposition 9.6 on the package: the residual statement concerns finitely many primes

Manuscript `diophantine_zq.tex`, tex 4934 ("Semicontinuity bounds that kernel by the central
dimension one") and tex 5157–5158 ("Whenever the dimension exceeds one, one or two switches give a
strict drop by two").

PROVED here:

* **`switchPrimes_finite`**: at every address with nonzero primitive coordinate, the height-one
  primes at which the actual start stage has fibre dimension different from one form a finite set;
* **`primRegularG_iff_finite_switchPrimes`**: `PrimRegularG pkg` holds iff, at every address, the
  primitive coordinate is regular at the primes of that finite set (different from `(2)`).

So the open content of Proposition 9.6 on the package is a regularity leaf: regularity of the
primitive coordinate at finitely many height-one primes per address.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsProp96

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.UniformSwitch
  ZInQ.Contrib.OneProof.GenuineSelmer

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The switch-needed primes of an address are finite** (tex 4934, 5157–5158). Kind: PROVED. -/
theorem switchPrimes_finite (pkg : GenuineSelmerPackage W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) (hne : (pkg.at_ hF x).uPrimG ≠ 0) :
    {P : Ideal Lambda | ∃ _ : P.IsPrime, ∃ hP : P.height = 1,
      (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1}.Finite :=
  finite_exceptional_actual (pkg.at_ hF x) hne

/-- **Proposition 9.6 on the package is the switching argument at finitely many primes**: the
package leaf holds iff at every address with nonzero coordinate there is a finite set of height-one
primes, containing every switch-needed prime, at whose members different from `(2)` the coordinate
is regular. Kind: PROVED. -/
theorem primRegularG_iff_finite_switchPrimes (pkg : GenuineSelmerPackage W) :
    PrimRegularG pkg ↔
      ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
        ∀ hne : (pkg.at_ hF x).uPrimG ≠ 0,
          ∃ E : Set (Ideal Lambda), E.Finite ∧
            (∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1),
              (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1 → P ∈ E) ∧
            ∀ P ∈ E, ∀ [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
              RegularAt P (pkg.at_ hF x).uPrimG := by
  rw [primRegularG_iff_switchPrimesRegular]
  constructor
  · intro h Co Ce F hF x hne
    refine ⟨_, switchPrimes_finite pkg hF x hne, fun P _ hP h1 => ⟨inferInstance, hP, h1⟩, ?_⟩
    rintro P ⟨_, hP, h1⟩ _ _ h2
    exact h Co Ce F hF x P hP h2 hne h1
  · intro h Co Ce F hF x P _ hP h2 hne h1
    obtain ⟨E, -, hE, hreg⟩ := h Co Ce F hF x hne
    exact hreg P (hE P hP h1) hP h2

end ZInQ.Contrib.OneProof.MsProp96
