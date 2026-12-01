import ZInQKernel.Contrib.OneProof.GenuineSelmer.Package
import ZInQKernel.Contrib.OneProof.GenuineSelmer.GroupRingCorrection

/-!
# The clearing leaf over the genuine Selmer package: field, new places, signs and `v_q`

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5208–5645; the new places and
their signs at tex 5239–5247, 5456–5458), and Lemma 8.10 (tex 4210–4224).

The actual clearing leaf (`ClearingLeaf.ActualAt`, `ClearingInputsG3Q2Actual`) takes its own
number field, its own enlarged support `S′`, the signs `ε_v` of the new places, and a free family
of scalars `v_q` (hence a free correction `η = etaOf F vq`). Over the package:

* `graphPlaces Ψ Q` (definition): the chosen primes `𝔭_{o(q)}` and their conjugates `𝔭̄_{o(q)}`
  of the family's moving character, `q ∈ Q`;
* `ClearingModelG pkg hF dK hK cE tK` (definition): an `ActualAt` over the package's field `C.K`
  with the pins
  - `hS'`: `S′ = S ∪ graphPlaces`;
  - `hbelow`: every new place is `𝔭_{o(q)}` or `𝔭̄_{o(q)}` for the prime `q` below it;
  - `hε`: the sign is `+1` at `𝔭_{o(q)}` and `−1` at `𝔭̄_{o(q)}` (the moving character's
    `orient_one` / `orientBar_neg`);
  - `hvq`: the scalars are the genuine `v_q ∈ 𝒪[G]` (`vqG`);
* `ClearingModelG.hconj_of_pins` (PROVED): the conjugation field of `ActualAt` follows from the
  pins `hbelow`, `hε`;
* `ClearingModelG.eta_eq`, `ClearingModelG.evK_eta` (PROVED): the leaf's correction is `η = etaG`,
  whose value at every address is `η_x = etaF`, the correction of the common-coordinate leaf;
* `ClearingModelG.lies_graph` (PROVED): the graph places lie over their primes;
* `ClearingLeafG pkg` (definition) and **`ClearingLeafG.toG3Q2`** (PROVED): the leaf on the package
  implies the current leaf `ClearingInputsG3Q2`.

What remains free in the model: the old support `S`, the family model `Identification3Q2` with its
Galois comparison fields, the Frobenius blocks beyond their signs, `z`, `λ`, `urel` with `hrel`
(the "same class" step), and the constants `dK, hK, cE, tK`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmer

open Matrix NumberField IsDedekindDomain ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK aug)
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces)
open ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.OneProof.ClearingLeaf

/-- **The graph places of a moving character over `Q`**: the chosen prime `𝔭_{o(q)}` and its
conjugate `𝔭̄_{o(q)}` for each `q ∈ Q` (tex 5239–5247). Kind: definition. -/
def graphPlaces {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}
    (Ψ : GenuineFamilyMovingCharacter K ℓ Q) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ q ∈ Q, v = Ψ.C.𝔭 (Ψ.o q) ∨ v = Ψ.C.𝔭bar (Ψ.o q)}

/-- **The graph places lie over their primes** (tex 5239–5247). Kind: PROVED. -/
theorem graphPlaces_lies {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}
    (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {q : ℕ} (hq : q ∈ Q) :
    (((q : ℤ)) : 𝓞 K) ∈ (Ψ.C.𝔭 (Ψ.o q)).asIdeal ∧
      (((q : ℤ)) : 𝓞 K) ∈ (Ψ.C.𝔭bar (Ψ.o q)).asIdeal := by
  have h1 := ringClassSetup_p_mem_𝔭 Ψ.C (Ψ.o q)
  have h2 := ringClassSetup_p_mem_𝔭bar Ψ.C (Ψ.o q)
  rw [Ψ.p_o q hq] at h1 h2
  exact ⟨h1, h2⟩

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The actual clearing model over the package** (tex 5208–5645, 4210–4224): the field is the
package's `C.K`, the new places are the graph places of the family's moving character with their
signs, and the scalars `v_q` are the genuine ones. Kind: definition (data). -/
structure ClearingModelG (pkg : GenuineSelmerPackage W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  /-- the actual clearing data over the package's field -/
  X : ActualAt W.toRCData pkg.C.K dK hK cE tK F
  /-- the enlarged support is the old support with the graph places (tex 5239–5247) -/
  hS' : X.S' = X.S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ
  /-- every new place is a graph place over the prime below it (tex 5239–5247) -/
  hbelow : ∀ v : NewPlaces pkg.C.K X.S X.S',
    v.1 = (pkg.fam Co Ce F hF).Ψ.C.𝔭 ((pkg.fam Co Ce F hF).Ψ.o (X.M.below v)) ∨
      v.1 = (pkg.fam Co Ce F hF).Ψ.C.𝔭bar ((pkg.fam Co Ce F hF).Ψ.o (X.M.below v))
  /-- the signs are those of the moving character: `+1` at `𝔭_{o(q)}`, `−1` at `𝔭̄_{o(q)}`
  (`orient_one`, `orientBar_neg`; tex 5456–5458) -/
  hε : ∀ v : NewPlaces pkg.C.K X.S X.S',
    (v.1 = (pkg.fam Co Ce F hF).Ψ.C.𝔭 ((pkg.fam Co Ce F hF).Ψ.o (X.M.below v)) →
      X.L.ε v = 1) ∧
    (v.1 = (pkg.fam Co Ce F hF).Ψ.C.𝔭bar ((pkg.fam Co Ce F hF).Ψ.o (X.M.below v)) →
      X.L.ε v = -1)
  /-- the scalars of the correction are the genuine `v_q ∈ 𝒪[G]` (Lemma 8.10, tex 4214–4220) -/
  hvq : X.vq = vqG ℓ F

namespace ClearingModelG

variable {pkg : GenuineSelmerPackage W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (M : ClearingModelG pkg hF dK hK cE tK)

/-- **The two new places over one prime carry opposite signs** (the field `hconj` of `ActualAt`),
from the pins alone (tex 5456–5458). Kind: PROVED. -/
theorem hconj_of_pins (v w : NewPlaces pkg.C.K M.X.S M.X.S')
    (hb : M.X.M.below v = M.X.M.below w) (hvw : v ≠ w) : M.X.L.ε w = -M.X.L.ε v := by
  have hne : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
  rcases M.hbelow v with hv | hv <;> rcases M.hbelow w with hw | hw
  · exact (hne (by rw [hv, hw, hb])).elim
  · rw [(M.hε v).1 hv, (M.hε w).2 hw]
  · rw [(M.hε v).2 hv, (M.hε w).1 hw]; norm_num
  · exact (hne (by rw [hv, hw, hb])).elim

/-- **The new places are graph places** (tex 5239–5247). Kind: PROVED. -/
theorem mem_graphPlaces (v : NewPlaces pkg.C.K M.X.S M.X.S') :
    v.1 ∈ graphPlaces (pkg.fam Co Ce F hF).Ψ := by
  have h : v.1 ∈ M.X.S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ := by
    rw [← M.hS']; exact v.2.1
  rcases h with h | h
  · exact absurd h v.2.2
  · exact h

/-- **The leaf's correction is the universal correction** `η = etaG` (tex 4221–4224).
Kind: PROVED. -/
theorem eta_eq : etaOf F M.X.vq = etaG ℓ F := by
  rw [M.hvq, etaOf_vqG]

/-- The graph primes are odd (from the package's staged presentation at any address).
Kind: PROVED. -/
theorem odd_of_mem (_M : ClearingModelG pkg hF dK hK cE tK) (q : ℕ) (hq : q ∈ F.Q) :
    Odd q := by
  obtain ⟨hp, h2⟩ := (pkg.at_ hF 0).P.hprime q hq
  exact hp.odd_of_ne_two h2

/-- **The value of the leaf's correction at `x` is `η_x`**, the correction that the
common-coordinate leaf reads (tex 4221–4231). Kind: PROVED. -/
theorem evK_eta (x : Addr F.b) :
    evK (sgnChar x) (etaOf F M.X.vq) = iotaO (etaF ℓ F x) := by
  rw [M.eta_eq]
  exact evK_etaG ℓ F M.odd_of_mem x

/-- **The leaf's scalars at `x` are the evaluated `v_q(x)`** (tex 4219–4220). Kind: PROVED. -/
theorem evK_vq (x : Addr F.b) {q : ℕ} (hq : q ∈ F.Q) :
    evK (sgnChar x) (M.X.vq q) = iotaO (vF ℓ F x q) := by
  rw [M.hvq]
  exact evK_vqG ℓ F (M.odd_of_mem q hq) x

end ClearingModelG

/-- **The clearing leaf on the package** (tex 5208–5645): constants `dK, hK, cE, tK` and, at every
final family, a clearing model over the package. Kind: definition. -/
def ClearingLeafG (pkg : GenuineSelmerPackage W) : Prop :=
  ∃ dK hK cE tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (ClearingModelG pkg hF dK hK cE tK)

/-- **The package leaf implies the current leaf** `ClearingInputsG3Q2` (tex 5208–5645): forget the
pins, as in `clearingInputsG3Q2_of_actual`. Kind: PROVED. -/
theorem ClearingLeafG.toG3Q2 {pkg : GenuineSelmerPackage W} (h : ClearingLeafG pkg) :
    ClearingInputsG3Q2 W.toRCData := by
  obtain ⟨dK, hK, cE, tK, hF⟩ := h
  refine ⟨pkg.C.K, inferInstance, inferInstance, dK, hK, cE, tK, fun Co Ce F hFam => ?_⟩
  obtain ⟨M⟩ := hF Co Ce F hFam
  exact ⟨M.X.S, M.X.S', M.X.hS, inferInstance, inferInstance, M.X.M, M.X.z, M.X.lam, M.X.hz,
    M.X.hlam, etaOf F M.X.vq, M.X.origCoordLink3⟩

/-- **The package leaf gives the current leaf with the genuine correction** (tex 5208–5645,
4221–4224): the correction in `ClearingInputsG3Q2` can be taken to be `etaG`. Kind: PROVED. -/
theorem ClearingLeafG.exists_etaG {pkg : GenuineSelmerPackage W} (h : ClearingLeafG pkg) :
    ∃ dK hK cE tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      ∃ M : ClearingModelG pkg hF dK hK cE tK,
        OrigCoordLink3 W.toRCData F M.X.M.toIdentification3 M.X.z M.X.lam M.X.hz M.X.hlam
          (etaG ℓ F) := by
  obtain ⟨dK, hK, cE, tK, hF⟩ := h
  refine ⟨dK, hK, cE, tK, fun Co Ce F hFam => ?_⟩
  obtain ⟨M⟩ := hF Co Ce F hFam
  exact ⟨M, M.eta_eq ▸ M.X.origCoordLink3⟩

end ZInQ.Contrib.OneProof.GenuineSelmer
