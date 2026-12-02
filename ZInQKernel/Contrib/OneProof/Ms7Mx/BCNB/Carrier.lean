import ZInQKernel.Contrib.CloudB3RC53.Prints
import ZInQKernel.Contrib.CloudB3RC53.Prints.CST
import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.CurveOdd
import ZInQKernel.Contrib.OneProof.RC.Wiring.Genus
import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Basic

/-!
# The carrier of the print rows without BCDT, and modularity at the odd twists

Manuscript (`diophantine_zq.tex`): the hRC rows consume modularity only at the quadratic twists
`curve c`, `c` odd, of `E₁ = curve 1` (the consumption sites and adapters of the `bcdt` row all
land there). Route C supplies it from one level-24 newform (`HRankV1.ES24`) by twisting
(`HRankV1.isModular_curve_of_odd`).

* **`PrintsNB`** (a structure of print rows): the print rows without `bcdt` — the three held print
  rows, cited by name only (`kolyvagin`, `dd`, `cst`), and the route C row `es24`.
* `PrintsNB.ofPrints` (PROVED): the old carrier with an `es24` gives the new one.
* **`OddModular`** (definition): modularity of `curve c` for every odd `c ≠ 0`;
  **`oddModular_of_es24`** and `PrintsNB.oddModular` (PROVED).
* `odd_of_adm` (PROVED): an admissible `ℓ` is odd.
* The wrappers `OddModular.ecurve`, `.adm`, `.etw`, `.qtwist`, `.qtwist₂` (PROVED): modularity of
  `Ecurve ℓ`, `Etw ℓ d`, `qtwist (Ecurve ℓ) d` and `qtwist (qtwist (Ecurve ℓ) k) d` at odd
  parameters.
* `OddTwistModular E` (definition): modularity of `qtwist E d` for every odd `d ≠ 0`;
  `OddTwistModular.twist`, `OddModular.oddTwist`, `OddModular.oddTwist₂` (PROVED).

Held material: the field types `KolyvaginThm1Printed`, `DokchitserThm18`, `CST.CSTThm11Split` and
the projections `Prints.kolyvagin`, `Prints.dd`, `Prints.cst` are named only (no body read).

Kinds: a structure of print rows, definitions (`OddModular`, `OddTwistModular`) and PROVED
theorems.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.BCNB

open ZInQ.Manuscript (curve)
open ZInQ.Manuscript.PoleS12 (IsModular)
open ZInQ.Contrib.CloudB3RC53 (Ecurve qtwist Adm)
open ZInQ.Manuscript.RC (Etw)

/-- **The print rows without `bcdt`**: the three remaining held print rows (cited by name) and the
route C row `ES24` (one level-24 newform). -/
structure PrintsNB where
  /-- the Kolyvagin print row -/
  kolyvagin : ZInQ.Contrib.CloudB3RC53.KolyvaginThm1Printed
  /-- the Dokchitser print row -/
  dd : ZInQ.Contrib.CloudB3RC53.DokchitserThm18
  /-- the CST print row -/
  cst : ZInQ.Contrib.CloudB3RC53.CST.CSTThm11Split
  /-- the route C row: one level-24 newform with the coefficients of `curve 1` -/
  es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24

/-- The old carrier with an `ES24` gives the new one (old ⇒ new builder). Kind: PROVED. -/
theorem PrintsNB.ofPrints (P : ZInQ.Contrib.CloudB3RC53.Prints)
    (es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24) : PrintsNB :=
  ⟨P.kolyvagin, P.dd, P.cst, es24⟩

/-- **Modularity at the odd quadratic twists of `curve 1`**: `curve c` is modular for every odd
`c ≠ 0`. Kind: definition. -/
def OddModular : Prop :=
  ∀ c : ℤ, c ≠ 0 → Odd c → IsModular (curve (c : ℚ))

/-- **Route C**: `ES24` gives modularity at every odd twist. Kind: PROVED. -/
theorem oddModular_of_es24 (h : ZInQ.Manuscript.PoleS12.HRankV1.ES24) : OddModular :=
  ZInQ.Manuscript.PoleS12.HRankV1.isModular_curve_of_odd h

/-- The modularity the new carrier provides. Kind: PROVED. -/
theorem PrintsNB.oddModular (P : PrintsNB) : OddModular :=
  oddModular_of_es24 P.es24

/-- An admissible `ℓ` (`ℓ % 12 = 11`) is odd. Kind: PROVED. -/
theorem odd_of_adm {ℓ : ℕ} (hadm : Adm ℓ) : Odd ℓ :=
  Nat.odd_iff.mpr (by have := hadm.2.2; omega)

namespace OddModular

/-- `Etw ℓ d` is modular for odd `ℓ` and odd `d ≠ 0`. Kind: PROVED. -/
theorem etw (hM : OddModular) {ℓ : ℕ} {d : ℤ} (hℓ : Odd ℓ) (hd : d ≠ 0) (hdo : Odd d) :
    IsModular (Etw ℓ d) := by
  rw [ZInQ.Manuscript.RC.Wiring.Etw_eq_curve]
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by
    have := hℓ.pos
    omega
  exact hM (d * ℓ) (mul_ne_zero hd hℓ0) (hdo.mul (by exact_mod_cast hℓ))

/-- `qtwist (Ecurve ℓ) d` is modular for odd `ℓ` and odd `d ≠ 0`. Kind: PROVED. -/
theorem qtwist (hM : OddModular) {ℓ : ℕ} {d : ℤ} (hℓ : Odd ℓ) (hd : d ≠ 0) (hdo : Odd d) :
    IsModular (ZInQ.Contrib.CloudB3RC53.qtwist (Ecurve ℓ) (d : ℚ)) :=
  hM.etw hℓ hd hdo

/-- `Ecurve ℓ` is modular for odd `ℓ`. Kind: PROVED. -/
theorem ecurve (hM : OddModular) {ℓ : ℕ} (hℓ : Odd ℓ) : IsModular (Ecurve ℓ) := by
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by
    have := hℓ.pos
    omega
  have h := hM ℓ hℓ0 (by exact_mod_cast hℓ)
  simpa [Ecurve] using h

/-- `Ecurve ℓ` is modular for admissible `ℓ` (`ℓ % 12 = 11`, so `ℓ` is odd). Kind: PROVED. -/
theorem adm (hM : OddModular) {ℓ : ℕ} (hadm : Adm ℓ) : IsModular (Ecurve ℓ) :=
  hM.ecurve (odd_of_adm hadm)

/-- `qtwist (qtwist (Ecurve ℓ) k) d` is modular for odd `ℓ`, `k ≠ 0`, `d ≠ 0`. Kind: PROVED. -/
theorem qtwist₂ (hM : OddModular) {ℓ : ℕ} {k d : ℤ} (hℓ : Odd ℓ) (hk : k ≠ 0) (hko : Odd k)
    (hd : d ≠ 0) (hdo : Odd d) :
    IsModular (ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.qtwist (Ecurve ℓ)
      (k : ℚ)) (d : ℚ)) := by
  rw [ZInQ.Manuscript.RC.Nonvanishing.qtwist_qtwist]
  have h := hM.qtwist hℓ (mul_ne_zero hd hk) (hdo.mul hko)
  simpa using h

end OddModular

/-- **Modularity at the odd twists of one curve**: `qtwist E d` is modular for every odd `d ≠ 0`.
Kind: definition. -/
def OddTwistModular (E : WeierstrassCurve ℚ) : Prop :=
  ∀ d : ℤ, d ≠ 0 → Odd d → IsModular (ZInQ.Contrib.CloudB3RC53.qtwist E (d : ℚ))

/-- Modularity at the odd twists is stable under an odd twist. Kind: PROVED. -/
theorem OddTwistModular.twist {E : WeierstrassCurve ℚ} (hE : OddTwistModular E) {k : ℤ}
    (hk : k ≠ 0) (hko : Odd k) : OddTwistModular (ZInQ.Contrib.CloudB3RC53.qtwist E (k : ℚ)) := by
  intro d hd hdo
  rw [ZInQ.Manuscript.RC.Nonvanishing.qtwist_qtwist]
  have h := hE (d * k) (mul_ne_zero hd hk) (hdo.mul hko)
  simpa using h

/-- `Ecurve ℓ`, `ℓ` odd, is modular at its odd twists. Kind: PROVED. -/
theorem OddModular.oddTwist (hM : OddModular) {ℓ : ℕ} (hℓ : Odd ℓ) : OddTwistModular (Ecurve ℓ) :=
  fun _ hd hdo => hM.qtwist hℓ hd hdo

/-- `qtwist (Ecurve ℓ) k`, `ℓ` and `k` odd, is modular at its odd twists. Kind: PROVED. -/
theorem OddModular.oddTwist₂ (hM : OddModular) {ℓ : ℕ} (hℓ : Odd ℓ) {k : ℤ} (hk : k ≠ 0)
    (hko : Odd k) : OddTwistModular (ZInQ.Contrib.CloudB3RC53.qtwist (Ecurve ℓ) (k : ℚ)) :=
  (hM.oddTwist hℓ).twist hk hko

end ZInQ.Contrib.OneProof.Ms7Mx.BCNB
