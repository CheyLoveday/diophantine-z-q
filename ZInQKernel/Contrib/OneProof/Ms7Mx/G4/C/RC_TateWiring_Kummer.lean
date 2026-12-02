import ZInQKernel.Contrib.OneProof.RC.TateWiring.Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.RC.TateWiring.Kummer`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.TateWiring

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Moving
open scoped WeierstrassCurve MatrixGroups

section Genuine

variable {E : WeierstrassCurve ℚ} {n : ℕ}
section Setting

variable [E.IsElliptic] (hS : ZInQ.Contrib.OneProof.Ms7Mx.G4.SerreAtCurve E) (hE : HasNoCM E) (hdetEq : DetTateTwoEqCyclotomic E)
/-- **Lane RC4's `MovingSetting` over the genuine Tate image, from `MovingData`**: the fields
`GF`, `GF_index`, `HL`, `HL_le`, `kum`, `kum_of_mem_HL`, `mem_HL_of_kum`, `KR` are the genuine
objects and PROVED facts of this file; `good` is the genuine `MovingData.good`, `ap r` the genuine
`a_r = E.LFunction r`; `cheb` is `MovingData.cheb` (from the PROVED Chebotarev step, the GLUE
`FrobeniusTrace E` and the GLUE field `frob_kummer`), converted to the matrix trace by
`tr_tateImage_ρG4`; the other fields are copied. -/
def MovingData.toMovingSettingG4 (hT : FrobeniusTrace E) (M : MovingData E n) :
    MovingSetting (tateImageG4 E hS hE hdetEq) n where
  s := M.s
  t := M.t
  act := M.act
  over2N := M.over2N
  act_not_over2N := M.act_not_over2N
  Cl := M.Cl
  cls := M.cls
  cls_gen := M.cls_gen
  m := M.m
  m_span := M.m_span
  GF := GFinf M.sqrtD
  GF_index := GFinf_index M.sqrtD_sq
  HL := M.kd.HLinf
  HL_le := M.kd.HLinf_le
  kum := M.kd.kum
  kum_of_mem_HL := M.kd.kum_of_mem_HL
  mem_HL_of_kum := M.kd.mem_HL_of_kum
  KR := M.kd.KR
  KR_val := M.KR_val
  kum_surj := M.kum_surj
  good := M.good
  ap r := E.LFunction r
  P := M.P
  Pl := M.Pl
  δ := M.δ
  π := M.π
  δ_inj := M.δ_inj
  exact := M.exact
  q := M.q
  qbar := M.qbar
  π_q := M.π_q
  qbar_eq := M.qbar_eq
  x := M.x
  rel := M.rel
  κ := M.κ
  κ_surj := M.κ_surj
  inertia := M.inertia
  inertia_eq := M.inertia_eq
  decomp := M.decomp
  decompBar := M.decompBar
  decomp_eq := M.decomp_eq
  decompBar_eq := M.decompBar_eq
  cheb σ B' S := by
    obtain ⟨r, v, h1, h2, h3, h4, h5, h6⟩ := M.cheb hT σ B' S
    refine ⟨r, v, h1, h2, h3, h4, ?_, h6⟩
    rw [tr_tateImage_ρG4 hS hE hdetEq σ.1]
    exact h5

/-- **Proposition `ex:arith-moving-character` over the genuine Tate image and Kummer layer**
(tex 3500–3702; PROVED from lane RC4's `moving_character`): with `c_E = 16 d + 21` for the Serre
level `d` of `tateImageG4`, and the genuine `a_r = E.LFunction r` (Lane RC27: the bounds of tex
3509–3512 and 3688–3693 are about the coefficient of `E`; hypotheses: `SerreThm3` (PRINT), non-CM,
`det ρ_T = χ_cyc`, the GLUE `FrobeniusTrace E` and the fields of `MovingData`). -/
theorem moving_character_genuineG4 (hT : FrobeniusTrace E) (M : MovingData E n) (B : ℕ)
    (S : Finset ℕ) :
    ∃ r : ℕ, r ∉ S ∧ r.Prime ∧ M.good r ∧ (2 : ℤ) ^ B ∣ (r : ℤ) - 1 ∧
      ∃ ξ : M.P r →+ ZMod (2 ^ n),
        (∀ y : ZMod (2 ^ n), ∃ z ∈ M.inertia r, ξ z = y) ∧
        (∀ j, M.over2N j → ∀ z ∈ M.decomp r j ⊔ M.decompBar r j, ξ z = 0) ∧
        (∀ j, M.act j → ξ (M.q r j) = 1 ∧ ξ (M.qbar r j) = -1) ∧
        ¬ (2 : ℤ) ^ (cE (tateImageG4 E hS hE hdetEq).d + 1) ∣ 2 + E.LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageG4 E hS hE hdetEq).d + 1) ∣ 2 - E.LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageG4 E hS hE hdetEq).d + 1) ∣ 1 + E.LFunction r + r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageG4 E hS hE hdetEq).d + 1) ∣ 1 - E.LFunction r + r ∧
        ∀ χ : ℤ, (χ = 1 ∨ χ = -1) →
          ¬ (2 : ℤ) ^ (cE (tateImageG4 E hS hE hdetEq).d + 1) ∣ E.LFunction r - 2 * χ :=
  moving_character (M.toMovingSettingG4 hS hE hdetEq hT) B S

end Setting

end Genuine

end ZInQ.Manuscript.RC.TateWiring
