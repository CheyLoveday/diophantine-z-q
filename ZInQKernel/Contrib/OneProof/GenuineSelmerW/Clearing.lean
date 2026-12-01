import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Pin
import ZInQKernel.Contrib.OneProof.GenuineSelmer.Clearing
import ZInQKernel.Contrib.OneProof.GenuineSelmerB.FrobDischarge

/-!
# The clearing leaf over the pinned package, with the Frobenius congruence proved

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5208–5645; the new places,
their signs and the congruence `Φ_v ≡ (1 + t)^{ε_v} I₂ (mod 2)` at tex 5239–5247, 5456–5463),
Lemma 8.10 (tex 4210–4224) and the field `K = ℚ(√k)` (tex 2720).

The clearing model `ClearingModelG` of the package wraps `ActualAt`, whose Frobenius blocks
`L : FrobeniusBlocks` (with the congruence `hΦ`) are free. Here the model wraps `ActualAtG` over
the package's coefficient datum `C`, the family's genuine moving character `Ψ` and the family's
ultrafilter `U`, so the Frobenius blocks are `FrobDatum.blocks`, with `Φ_v` the matrix of the
actual Frobenius on `𝕋 = Λ ⊗ T₂E(α)`, and the congruence is a theorem (`FrobDatum.hΦ`):

* `ClearingModelGW pkg hF dK hK cE tK` (definition): an `ActualAtG` over `pkg.C`, `Ψ`, `U`, with
  the pins `hS'` (the new places are the graph places of `Ψ`) and `hvq` (the scalars are the
  genuine `v_q`);
* `ClearingModelGW.hbelow`, `ClearingModelGW.mem_graphPlaces`, `ClearingModelGW.hΦ`,
  `ClearingModelGW.eta_eq`, `ClearingModelGW.evK_eta` (PROVED);
* `ClearingLeafGW pkg cE` (definition): the leaf with the constant `c_E` given (shared with the
  calibration leaf);
* **`ClearingLeafGW.toActualG`** (PROVED): for `k < 0` the leaf gives
  `ClearingInputsG3Q2ActualG D pkg.C Ψ U`, the field clause coming from the pin
  (`GenuineSelmerPackageK.field_facts`);
* **`ClearingLeafGW.toActual`**, **`ClearingLeafGW.toG3Q2`** (PROVED): hence
  `ClearingInputsG3Q2Actual` (`clearingInputsG3Q2Actual_of_G`) and the current leaf
  `ClearingInputsG3Q2`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open Matrix NumberField IsDedekindDomain ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK aug)
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces)
open ZInQ.Manuscript.RC.LambdaCoef (tlamBasis TLam)
open ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
  ZInQ.Contrib.OneProof.GenuineSelmerB

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The clearing model over the pinned package, with the genuine Frobenius data**
(tex 5208–5645, 4210–4224): an `ActualAtG` over the package's coefficient datum, the family's
genuine moving character and the family's ultrafilter, with the new places the graph places of
the character and the scalars `v_q` the genuine ones. Kind: definition (data). -/
structure ClearingModelGW (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  /-- the actual clearing data with the Frobenius fields built from a `FrobDatum` over the
  package's `C`, the family's `Ψ` and the family's `U` -/
  X : ActualAtG W.toRCData pkg.C dK hK cE tK F (pkg.fam Co Ce F hF).Ψ (pkg.fam Co Ce F hF).U
  /-- the enlarged support is the old support with the graph places (tex 5239–5247) -/
  hS' : X.S' = X.S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ
  /-- the scalars of the correction are the genuine `v_q ∈ 𝒪[G]` (Lemma 8.10, tex 4214–4220) -/
  hvq : X.vq = vqG ℓ F

namespace ClearingModelGW

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (M : ClearingModelGW pkg hF dK hK cE tK)

/-- **Every new place is `𝔭_{o(q)}` or `𝔭̄_{o(q)}` for the prime `q` below it** (the pin
`hbelow` of `ClearingModelG`), from the Frobenius datum (tex 5239–5247). Kind: PROVED. -/
theorem hbelow (v : NewPlaces pkg.C.K M.X.S M.X.S') :
    v.1 = (pkg.fam Co Ce F hF).Ψ.C.𝔭 ((pkg.fam Co Ce F hF).Ψ.o (M.X.M.below v)) ∨
      v.1 = (pkg.fam Co Ce F hF).Ψ.C.𝔭bar ((pkg.fam Co Ce F hF).Ψ.o (M.X.M.below v)) := by
  have h := M.X.fr.hpos v
  cases hp : M.X.fr.pos v
  · rw [hp] at h; exact Or.inr h
  · rw [hp] at h; exact Or.inl h

/-- **The new places are graph places** (tex 5239–5247). Kind: PROVED. -/
theorem mem_graphPlaces (v : NewPlaces pkg.C.K M.X.S M.X.S') :
    v.1 ∈ graphPlaces (pkg.fam Co Ce F hF).Ψ := by
  have h : v.1 ∈ M.X.S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ := by
    rw [← M.hS']; exact v.2.1
  rcases h with h | h
  · exact absurd h v.2.2
  · exact h

/-- **The Frobenius congruence of the leaf is a theorem** (tex 5239–5246): the Frobenius blocks of
the projected `ActualAt` are `FrobDatum.blocks`, whose `Φ_v` is the matrix of the actual
Frobenius `σ_v` on `𝕋`, and `Φ_v = (1 + t)^{ε_v} I₂ + 2E_v`. Kind: PROVED. -/
theorem hΦ (v : NewPlaces pkg.C.K M.X.S M.X.S') :
    M.X.toActualAt.L.Φ v =
      ((uLam ^ M.X.fr.ε v : Lamˣ) : Lam) • (1 : Matrix (Fin 2) (Fin 2) Lam) +
        (2 : Lam) • M.X.fr.blocks.E v :=
  M.X.fr.blocks.hΦ v

/-- **The leaf's correction is the universal correction** `η = etaG` (tex 4221–4224).
Kind: PROVED. -/
theorem eta_eq : etaOf F M.X.vq = etaG ℓ F := by
  rw [M.hvq, etaOf_vqG]

/-- The graph primes are odd (from the package's staged presentation at the address `0`).
Kind: PROVED. -/
theorem odd_of_mem (_M : ClearingModelGW pkg hF dK hK cE tK) (q : ℕ) (hq : q ∈ F.Q) :
    Odd q := by
  obtain ⟨hp, h2⟩ := (pkg.toGenuineSelmerPackage.at_ hF 0).P.hprime q hq
  exact hp.odd_of_ne_two h2

/-- **The value of the leaf's correction at `x` is `η_x`** (tex 4221–4231). Kind: PROVED. -/
theorem evK_eta (x : Addr F.b) :
    evK (sgnChar x) (etaOf F M.X.vq) = iotaO (etaF ℓ F x) := by
  rw [M.eta_eq]
  exact evK_etaG ℓ F M.odd_of_mem x

end ClearingModelGW

/-- **The clearing leaf over the pinned package** (tex 5208–5645): with the Tate-image constant
`c_E` given, constants `dK, hK, tK` and, at every final family, a clearing model with the genuine
Frobenius data. Kind: definition. -/
def ClearingLeafGW (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (ClearingModelGW pkg hF dK hK cE tK)

/-- **The leaf gives the clearing leaf over the package's `C`, `Ψ`, `U`** (tex 5208–5252, 2720):
the field clause from the pin. Kind: PROVED. -/
theorem ClearingLeafGW.toActualG {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafGW pkg cE) (hk : W.toRCData.kfin < 0) :
    ClearingInputsG3Q2ActualG W.toRCData pkg.C (fun Co Ce F hF => (pkg.fam Co Ce F hF).Ψ)
      (fun Co Ce F hF => (pkg.fam Co Ce F hF).U) := by
  obtain ⟨dK, hK, tK, hF⟩ := h
  obtain ⟨α, h2, hα, hsq⟩ := pkg.field_facts hk
  exact ⟨α, dK, hK, cE, tK, h2, hα, hsq, fun Co Ce F hFam => (hF Co Ce F hFam).map (·.X)⟩

/-- **The leaf gives `ClearingInputsG3Q2Actual`, with the congruence proved** (tex 5208–5252).
Kind: PROVED. -/
theorem ClearingLeafGW.toActual {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafGW pkg cE) (hk : W.toRCData.kfin < 0) :
    ClearingInputsG3Q2Actual W.toRCData :=
  clearingInputsG3Q2Actual_of_G (h.toActualG hk)

/-- **The leaf gives the current leaf** `ClearingInputsG3Q2` (tex 5208–5645). Kind: PROVED. -/
theorem ClearingLeafGW.toG3Q2 {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafGW pkg cE) (hk : W.toRCData.kfin < 0) : ClearingInputsG3Q2 W.toRCData :=
  clearingInputsG3Q2_of_actual (h.toActual hk)

end ZInQ.Contrib.OneProof.GenuineSelmerW
