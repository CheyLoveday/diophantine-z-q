import ZInQKernel.Contrib.OneProof.RC.Wiring.EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_Even

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.EvenUpper3` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
/-- **The remaining inputs of (3.3b)** (Proposition `ex:sec7-even-upper`, tex 2295–2341, (3.3b) at
2333–2336; App G (F.1)–(F.2), 10079–10129):
* `unitSym`, `C₀`, (3.3a): the units of the normalized even symbol have `L_*(p) ≠ 0` and
  `v₂L_*(p) ≤ 2ω(p) + C₀` (ELLIOT; tex 2302–2310, (F.1) 10079–10087, App E `ex:app-even-phase`;
  owner RC11; (F.1) gives equality per prepared source, of which there are finitely many, so one
  `C₀` bounds them all);
* (3.2): lane RC11's `EvenScalar32` for its normalization of `L_*` (ELLIOT; Proposition
  `ex:sec7-even-scalar`, tex 1832–1844, display (3.2) at 1944–1946, App E (E.8); owner RC11), at an
  existential level `N₀` (see the module NOTE);
* the realized cubes: for every partitionable `d` with Selmer corank zero and every dimension, a
  binary family of parameters based at `d` whose nonzero addresses are units of the symbol (ELLIOT;
  tex 2311–2322, App G 10100–10129; owner batch 3 EvenUpper / RC2). -/
def EvenUpperRC11InputsNC {ℓ : ℕ} (W : WData ℓ) : Prop :=
  ∃ (unitSym : ℤ → Prop) (C₀ : ℤ) (N₀ : ℕ),
    (∀ p, unitSym p → p ≠ 0 ∧ W.Lstar p ≠ 0 ∧ padicValRat 2 (W.Lstar p) ≤ 2 * omega p + C₀) ∧
    (∀ L : Even.CentralNormalizationNC (Ecurve ℓ), L.Lstar = W.Lstar →
      Even.EvenScalar32NC (Ecurve ℓ) N₀ L) ∧
    (∀ d : ℤ, d ≠ 0 → W.Partitionable d → Z2Corank (selmerTwoPower (Etw ℓ d)) 0 →
      ∀ b : ℕ, ∃ fam : Even.BinaryFamily N₀, b ≤ fam.b ∧ fam.h 0 = d ∧
        ∀ x, x ≠ 0 → unitSym (fam.h x))

end ZInQ.Manuscript.RC.Wiring
