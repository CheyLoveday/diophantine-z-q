import ZInQKernel.Contrib.OneProof.CarayolPrinted
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The even density models: printed leaves behind the remaining inputs

All statements below are UNREAD: their wording and page locators were not checked against the
printed text. They are not used as hypotheses of the assembly (`Assembly.lean`); they record the
printed theorems behind the remaining inputs of `EvenModelPackage`, which stay explicit fields.

* **Carayol 1986, Théorème A, pp. 409–411** (H. Carayol, *Sur les représentations `ℓ`-adiques
  associées aux formes modulaires de Hilbert*, Ann. Sci. ÉNS (4) 19 (1986) 409–468). The tree
  already carries the packaged form `CarayolPrinted.CarayolThmA` (trivial-character newforms;
  unramified outside `Nℓ`, Frobenius trace `a_p`, conductor). The constituent model uses two
  further clauses of the same theorem, stated here separately, for newforms with nebentypus
  (Tau Ceti's `HeckeRing.GL2.Newform N 2`, nebentypus `f.χ`):
  - `CarayolThmADeterminant`: at `p ∤ Nℓ`, `ρ` is unramified, `tr ρ(Frob_p) = a_p(f)` and
    `det ρ(Frob_p) = p χ(p)` (used for the diamond operators `d(g)`, tex 9762–9771, and the
    determinant packets, tex 10355–10379);
  - `CarayolThmARamifiedLine`: at `p ∥ N`, `p ≠ ℓ`, with ramified `p`-part of the nebentypus,
    the restriction of `ρ` to a decomposition group at `p` is the sum of two characters, the first
    unramified with Frobenius value `a_p(f)` (the ramified eigenline of tex 9799–9864, the field
    `newLine` of `O12.LocalBlocks`; local–global compatibility at `p` with the principal series
    `π(μ₁, μ₂)`, `μ₂` ramified). The identification of `a_p(f)` with the eigenvalue of the
    newvector under `U_p` is Casselman's Theorem 1 and its corollary.
* **Casselman 1973, Theorem 1, pp. 302–306** (W. Casselman, *On some results of Atkin and
  Lehner*, Math. Ann. 201 (1973) 301–314): `CasselmanThm1`, in the `K₁(pⁿ)` wording (the printed
  wording may use `K₀(pⁿ)` and the central character; the comparison is not checked).
* **Shimura 1973, Theorem 1.7** (G. Shimura, *On modular forms of half integral weight*, Ann. of
  Math. 97 (1973) 440–481). Not restated: Mathlib has no double-coset Hecke operators in
  half-integral weight. It enters the tree only as the coefficient formula `heckeT3` in the
  definition `IsInWaldspurgerEigenspace` (the field `hg` of the App E witness of the transported
  source); the consequence used here, the recurrence (E.12) of the sieved coefficients, is PROVED
  from that field (`evenCoeff_shell`, `evenCoeff_recAt`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.Leaves

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain Matrix

/-- **LEAF (Carayol 1986, Théorème A, pp. 409–411, at `F = ℚ`, weight 2, nebentypus case,
determinant clause; UNREAD).** For a weight-2 newform `f` of level `N` with nebentypus `χ` whose
coefficient field `K_f` is a number field, and a place `λ ∣ ℓ` of `K_f`, there is a continuous
`ρ : G_ℚ → GL₂(K_{f,λ})` such that at every prime `p ∤ Nℓ`: `ρ` is trivial on inertia at every
place above `p`, and at an arithmetic Frobenius `σ` the trace is `a_p(f)` and the determinant is
`p χ(p)` (an element of `K_f`). -/
def CarayolThmADeterminant : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))),
    (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈ lam.asIdeal →
    ∃ ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
      Continuous ρ ∧
      ∀ (p : ℕ), p.Prime → ∀ (hpN : p.Coprime N), ¬ p ∣ ℓ →
        (∀ v : ValuationSubring Qbar, LiesOver v p →
          ∀ σ ∈ v.inertiaSubgroup ℚ, ρ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
        ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
          (ρ σ : Matrix (Fin 2) (Fin 2)
            (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).trace =
            algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
              (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
              ⟨coeff (f.toCuspForm : CF N 2) p, DSCoeffExt.coeff_mem_coeffField _ p⟩ ∧
          ∃ c : DSCoeffExt.coeffField (f.toCuspForm : CF N 2),
            (c : ℂ) = (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) ∧
            (ρ σ : Matrix (Fin 2) (Fin 2)
              (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).det =
              algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
                (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) c

/-- **LEAF (Carayol 1986, Théorème A, pp. 409–411, local–global compatibility at `p ∣ N`, with
Casselman 1973, Theorem 1 and Corollary p. 306 for the eigenvalue; UNREAD).** For a weight-2
newform `f` of level `N` with nebentypus `χ`, a place `λ ∣ ℓ` of `K_f`, there is a continuous
`ρ : G_ℚ → GL₂(K_{f,λ})` such that at every prime `p ≠ ℓ` with `p ∥ N` and `χ` nontrivial on the
units congruent to one modulo `N/p` (ramified `p`-part), and every place `v` above `p`, the
restriction of `ρ` to the decomposition group of `v` is conjugate to a diagonal sum
`μ₁ ⊕ μ₂`, with `μ₁` trivial on inertia and `μ₁(σ) = a_p(f)` at every arithmetic Frobenius `σ`. -/
def CarayolThmARamifiedLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))),
    (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈ lam.asIdeal →
    ∃ ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
      Continuous ρ ∧
      ∀ (p : ℕ), p.Prime → p ≠ ℓ → p ∣ N → ¬ p ^ 2 ∣ N →
        (∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧ f.χ u ≠ 1) →
        ∀ v : ValuationSubring Qbar, LiesOver v p →
          ∃ (b : GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
            (μ₁ μ₂ : GQ → lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
            (∀ σ : v.decompositionSubgroup ℚ,
              (↑(b * ρ (σ : GQ) * b⁻¹) : Matrix (Fin 2) (Fin 2)
                (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) =
                diagonal ![μ₁ σ, μ₂ σ]) ∧
            (∀ σ ∈ v.inertiaSubgroup ℚ, μ₁ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
            ∀ σ : GQ, IsArithFrob σ v p →
              μ₁ σ = algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
                (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
                ⟨coeff (f.toCuspForm : CF N 2) p, DSCoeffExt.coeff_mem_coeffField _ p⟩

section Casselman

variable (p : ℕ) [Fact p.Prime]

/-- The matrix of an element of `GL₂(ℚ_p)`. -/
abbrev mat (g : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p] := g

/-- `K₁(pⁿ)`: integral entries, unit determinant, `c ≡ 0` and `d ≡ 1` modulo `pⁿ`. -/
def K1 (n : ℕ) : Set (GL (Fin 2) ℚ_[p]) :=
  {g | (∀ i j, ‖mat p g i j‖ ≤ 1) ∧ ‖(mat p g).det‖ = 1 ∧
    ‖mat p g 1 0‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ∧ ‖mat p g 1 1 - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ))}

/-- The principal congruence subgroup `K(pⁿ)`: `g ≡ 1` modulo `pⁿ`, unit determinant. -/
def Kprin (n : ℕ) : Set (GL (Fin 2) ℚ_[p]) :=
  {g | (∀ i j, ‖mat p g i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ∧
    ‖(mat p g).det‖ = 1}

variable {p}

/-- The vectors fixed by every element of a set. -/
def fixedVectors {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin 2) ℚ_[p]) V) (K : Set (GL (Fin 2) ℚ_[p])) :
    Submodule ℂ V :=
  ⨅ g ∈ K, LinearMap.ker (π g - 1)

/-- Irreducible, admissible (smooth, with finite-dimensional fixed spaces under the principal
congruence subgroups) and infinite-dimensional. -/
def IsIrredAdmissibleInf {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin 2) ℚ_[p]) V) : Prop :=
  (∀ v : V, ∃ n : ℕ, v ∈ fixedVectors π (Kprin p n)) ∧
    (∀ n : ℕ, FiniteDimensional ℂ (fixedVectors π (Kprin p n))) ∧
    (∀ U : Submodule ℂ V, (∀ g, ∀ v ∈ U, π g v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    ¬ FiniteDimensional ℂ V

/-- **LEAF (Casselman 1973, Theorem 1, pp. 302–306; UNREAD).** For an irreducible admissible
infinite-dimensional complex representation of `GL₂(ℚ_p)` there is `c` with no
`K₁(pⁿ)`-fixed vector for `n < c` and a space of `K₁(pⁿ)`-fixed vectors of dimension
`n - c + 1` for `n ≥ c`. -/
def CasselmanThm1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin 2) ℚ_[p]) V), IsIrredAdmissibleInf π →
    ∃ c : ℕ, (∀ n, n < c → fixedVectors π (K1 p n) = ⊥) ∧
      ∀ n, c ≤ n → Module.finrank ℂ (fixedVectors π (K1 p n)) = n - c + 1

end Casselman

end ZInQ.Manuscript.RC.EvenDensity.Leaves
