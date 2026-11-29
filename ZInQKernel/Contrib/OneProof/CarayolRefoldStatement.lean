import ZInQKernel.HDecomp.Conductor.LadicCond
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.Newform
import ZInQKernel.Contrib.G9.I4Layer
import ZInQKernel.Contrib.OneProof.DSCoeffExt

/-!
# The statement of `CarayolRefold.CarayolThmAFrob` (statement split)

This module holds only the statement of the board leaf `CarayolRefold.CarayolThmAFrob`, moved byte-for-byte from
`ZInQKernel.Contrib.OneProof.CarayolRefold` (which imports this module), so that consumers can import the
statement without the proofs in that file. No proofs, no `sorry`, no `axiom`.
-/

noncomputable section

namespace CarayolRefold

open PkgI4 LadicCond

section Leaf

open HeckeRing.GL2 NumberField IsDedekindDomain

/-- **Leaf, kind consequence (counted GLUE): a consequence of Darmon–Diamond–Taylor 1997
Thm 3.1, proved below from carirr-odd's transcription `CarayolDDT.CarayolDDT31`; DDT's proof
(p. 87 of the authors' 2007 revision, AI-read) attributes clause (d) to Carayol's Théorème (A)
without proving it. The `λ`-adic representation of a weight-2 newform, with its Frobenius
polynomial in the normalization the manuscript reads off Carayol 1986, Théorème (A).**

For a newform `f ∈ S₂(Γ₁(N), ψ)` (Tau Ceti's `Newform N 2`, `ψ = f.χ`) whose coefficient field
`K_f = ℚ(a_n) ⊆ ℂ` is a number field, a prime `ℓ` and a place `λ ∣ ℓ` of `K_f`, there is a continuous
`ρ = ρ_{f,λ} : G_ℚ → GL₂(K_{f,λ})` (Mathlib's `adicCompletion`) such that

* **irreducible**: no `ρ(G_ℚ)`-stable `K_{f,λ}`-subspace of `K_{f,λ}²` other than `0` and `K_{f,λ}²`
  (Ribet, LNM 601 (1977) Thm 2.3; DDT 1997 Thm 3.1(c) prints the stronger "absolutely irreducible";
  locators UNVERIFIED);
* **unramified at every `p ∤ Nℓ`, and arithmetic Frobenius has polynomial `X² − a_p X + p ψ(p)`**: trace
  `a_p(f)` and determinant `p ψ(p)` (the value `p ψ(p) ∈ ℂ` read in `K_f ⊆ ℂ`, quantified as every `b ∈ K_f`
  equal to it, and `ψ(p) = ψ(u)` for the unit `u = p mod N`). This is the manuscript's reading of Carayol's
  normalization (diophantine_zq.tex L9784-9796: reciprocity sends geometric Frobenius to a uniformizer,
  `ρ_f = σ(Π_f^∨)^∨`, "its good polynomial is `X² − a_q X + q χ(q)`" on arithmetic Frobenius); also
  Shimura 1971 Thm 7.14 / Deligne 1971 (Diamond–Shurman Thm 9.6.5) and DDT 3.1 (trace `a_p`, `det = ψ χ_ℓ`);
* **conductor** (DDT's form, as in `CarayolDDT.CarayolDDT31`): for every prime `p ≠ ℓ`,
  `codim V^{I_p} + ∫₀^∞ codim V^{G_p^u} du = v_p(N)`. Source: Carayol 1986, Théorème (A) (local–global
  compatibility at every `p ≠ ℓ`) with the conductor compatibility of the local Langlands correspondence and
  Casselman, Math. Ann. 201 (1973), Thm 1 (`a(π_{f,p}) = v_p(N)` for a newform); packaged as "the conductor
  of `ρ_{f,λ}` is the prime-to-`ℓ` part of `N`" in DDT 1997 Thm 3.1. Carayol's own statement (`σ_λ(π)|_{G_{ℚ_p}}`
  corresponds to `π_p` under local Langlands) has no Lean form: no local components `π_{f,p}`, no
  Weil–Deligne representations and no local Langlands correspondence exist in Lean (report §2).

Oddness is not a clause: it is proved from the Frobenius determinant (`odd_of_frobDet`). The leaf asserts one
representation and only listed properties of it, each implied by DDT 3.1 (`frob_of_DDT31`). -/
def CarayolThmAFrob : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
    (ℓ : ℕ) [Fact ℓ.Prime] (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))),
    (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈ lam.asIdeal →
    ∃ ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
      Continuous ρ ∧
      (∀ W : Submodule (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
          (Fin 2 → lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
        (∀ σ : GQ, ∀ v ∈ W, (ρ σ : Matrix (Fin 2) (Fin 2)
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).mulVec v ∈ W) →
        W = ⊥ ∨ W = ⊤) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N * ℓ →
        (∀ v : ValuationSubring Qbar, LiesOver v p →
          ∀ σ ∈ v.inertiaSubgroup ℚ, ρ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
        ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
          (ρ σ : Matrix (Fin 2) (Fin 2)
            (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).trace =
            algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
              (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
              ⟨coeff (f.toCuspForm : CF N 2) p, DSCoeffExt.coeff_mem_coeffField _ p⟩ ∧
          ∀ (u : (ZMod N)ˣ) (b : DSCoeffExt.coeffField (f.toCuspForm : CF N 2)),
            (u : ZMod N) = (p : ZMod N) → (b : ℂ) = (p : ℂ) * ((f.χ u : ℂˣ) : ℂ) →
            (ρ σ : Matrix (Fin 2) (Fin 2)
              (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).det =
              algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
                (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) b) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ →
        (codimInv (ρ.comp (decomp p)) inertiaSet : ℝ) +
          ∫ u in Set.Ioi (0 : ℝ), (codimInv (ρ.comp (decomp p)) (upperAbs p u) : ℝ) =
          (N.factorization p : ℝ)

end Leaf

end CarayolRefold
