import ZInQKernel.Contrib.OneProof.K16KatoE1EllFinal
import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharConductorFam
import ZInQKernel.Contrib.OneProof.RC.Even.K15AllIdentifications

/-!
# Theorem 5.3, App E for `E_ℓ`: the per-prime inputs (part 1: the character factorization)

`ell_hψ` (PROVED): the constituent character `χ_x = familyChar Qb fam x` factors as
`ψ ∘ κ_{|h_x|} · ψ₂ ∘ κ_8` through Kato's cyclotomic characters `katoCycD`. This is the
factorization hypothesis `hψ` of lane (b)'s `katoK16Ell_hE1`, from `familyChar_factors` with
`katoCycD_spec`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Assembled

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport

/-- **The conductor factorization in Kato's form** (PROVED). -/
theorem ell_hψ {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    haveI : NeZero (fam.h x).natAbs := ⟨Int.natAbs_ne_zero.mpr (fam.sqfree x).ne_zero⟩
    ∃ (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ),
      ∀ σ : Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ),
        familyChar ZInQ.Contrib.K16CoeffSheaf.Qb fam x σ =
          ψ (katoCycD (fam.h x).natAbs σ) * ψ₂ (katoCycD 8 σ) := by
  have : NeZero (fam.h x).natAbs := ⟨Int.natAbs_ne_zero.mpr (fam.sqfree x).ne_zero⟩
  obtain ⟨ψ, ψ₂, -, h⟩ := familyChar_factors ZInQ.Contrib.K16CoeffSheaf.Qb fam x
    (katoCycD (fam.h x).natAbs) (fun σ _ hζ => katoCycD_spec _ σ hζ)
    (katoCycD 8) (fun σ _ hζ => katoCycD_spec 8 σ hζ)
  exact ⟨ψ, ψ₂, h⟩

end ZInQ.Manuscript.RC.Even.Assembled
