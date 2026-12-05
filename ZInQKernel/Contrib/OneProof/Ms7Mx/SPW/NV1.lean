import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StageIsotropy

/-!
# NV1: the stage objects of the start pin are inhabited at `s = 1`

Non-vacuity (integrator rule 7) for `SPF.StagePin` (SPF ed2, `StagePin.I : TruncIsotropyData`).

As typed before ed2 (untruncated `IsotropyData`), `StagePin N 1` was empty: at the places above
`2N` both conditions are Kummer conditions with `U⁰ = C⁰`, the local complex vanishes in degree
`−1`, and the target-degree-`0` identity forces `β = 0` on `G_v`-invariants; at `s = 1`
(`StageRing 1 = F₂`, both modules `E[2]` with full rational `2`-torsion for `E = curve ℓ`,
`β = e₂` nondegenerate) this fails. With Nekovář's `τ≥2` convention the isotropy field is
satisfiable at every stage, in particular at `s = 1`:

* `stageIsotropy_one` (definition): the isotropy field of `StagePin N 1`, from the counted
  `B.milneLocalDuality` alone;
* `stagePin_of_trace` (definition), `stagePin_one_nonempty_of_trace` (PROVED): `StagePin N s` is
  inhabited as soon as the cone of the truncated pair data carries a closed trace inducing an
  isomorphism on `H³` — the interface of lane a1-T (`stageTrace`, generic in the isotropy datum).
  With a1-T's trace (from the counted `hPT`, `hGD`) this is `Nonempty (StagePin N 1)`.

All statements are universal in the no-chain presentation `N`, so they hold at the headline's.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **The isotropy field of `StagePin N 1`** (`F₂`, `E[2]`, `β = e₂`), where the untruncated
type is empty. From the counted `B.milneLocalDuality`. Kind: definition. -/
def stageIsotropy_one (hML : MilneLocalDualityPrintLevelwiseSign) :
    TruncIsotropyData (StageRing 1) (GKS C.K (N.S₀ 1))
      (presGv C.K (N.S₀ 1) (N.S₀ 1) (placeE N 1)) (presLoc C.K (N.S₀ 1) (N.S₀ 1) (placeE N 1))
      (betaD N 1 1) (betaD_smul N 1 1) (betaD_continuous N 1 1) (presCondD N 1) (condsE N 1) :=
  stageIsotropy N hML 1

/-- **The stage objects from a trace**: the isotropy data `stageIsotropy` and a closed trace on
the cone of its pair data inducing an isomorphism on `H³`. Kind: definition. -/
def stagePin_of_trace (hML : MilneLocalDualityPrintLevelwiseSign) (s : ℕ)
    (tr : ↑((coneCx (pairD N s (stageIsotropy N hML s)).resE).X 3) →ₗ[StageRing s] StageRing s)
    (htr : ∀ y : ↑((coneCx (pairD N s (stageIsotropy N hML s)).resE).X 2),
      tr (((coneCx (pairD N s (stageIsotropy N hML s)).resE).d 2 3 rfl) y) = 0)
    (hiso : InducesIsoH3 tr) : StagePin N s :=
  ⟨stageIsotropy N hML s, tr, htr, hiso⟩

/-- **NV1, reduced to the stage trace**: `StagePin N 1` is inhabited given a closed trace on the
cone of the truncated pair data inducing `H³ ≅ StageRing 1` for every isotropy datum (lane a1-T's
`stageTrace`, from the counted `hPT`, `hGD`). PROVED. -/
theorem stagePin_one_nonempty_of_trace (hML : MilneLocalDualityPrintLevelwiseSign)
    (htrace : ∀ I : TruncIsotropyData (StageRing 1) (GKS C.K (N.S₀ 1))
      (presGv C.K (N.S₀ 1) (N.S₀ 1) (placeE N 1)) (presLoc C.K (N.S₀ 1) (N.S₀ 1) (placeE N 1))
      (betaD N 1 1) (betaD_smul N 1 1) (betaD_continuous N 1 1) (presCondD N 1) (condsE N 1),
      ∃ tr : ↑((coneCx (pairD N 1 I).resE).X 3) →ₗ[StageRing 1] StageRing 1,
        (∀ y : ↑((coneCx (pairD N 1 I).resE).X 2),
          tr (((coneCx (pairD N 1 I).resE).d 2 3 rfl) y) = 0) ∧ InducesIsoH3 tr) :
    Nonempty (StagePin N 1) :=
  (htrace (stageIsotropy_one N hML)).elim fun tr h => ⟨stagePin_of_trace N hML 1 tr h.1 h.2⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
