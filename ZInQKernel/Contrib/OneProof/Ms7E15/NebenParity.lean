import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.Newform

/-!
# The nebentypus of an even-weight eigenform is even

The diamond operator `⟨-1⟩` is slashing by `-I ∈ Γ₀(N)`, which acts on weight `k` by `(-1)^k`.
For even `k` this is the identity, so a nonzero form of nebentypus `χ` satisfies
`f = χ(-1) • f`, forcing `χ(-1) = 1`.
-/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace ZInQ.Contrib.OneProof.Ms7E15

/-- On cusp forms of even weight, the diamond operator `⟨-1⟩` is the identity. -/
theorem diamondOpCusp_neg_one_of_even {N : ℕ} {k : ℤ} (hk : Even k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : diamondOpCusp k (-1) f = f := by
  have hg : (Gamma0Map N).toHomUnits ⟨-1, neg_one_mem_Gamma0 (N := N)⟩ = -1 := by
    ext
    simp [Gamma0Map]
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp k (-1) ⟨-1, neg_one_mem_Gamma0 (N := N)⟩ hg]
  change ⇑f ∣[k] mapGL ℝ (-1 : SL(2, ℤ)) = ⇑f
  rw [mapGL_neg_one, ModularForm.slash_neg_one, hk.neg_one_zpow, one_smul]

/-- The nebentypus of a good Hecke eigenform of even weight is even. -/
theorem eigenformAwayFromLevel_chi_neg_one_of_even {N : ℕ} [NeZero N] {k : ℤ} (hk : Even k)
    (f : HeckeRing.GL2.EigenformAwayFromLevel N k) : f.χ (-1) = 1 := by
  have h := diamondOpCusp_apply_of_mem_cuspFormCharSpace k f.χ (-1) f.mem_charSpace
  rw [diamondOpCusp_neg_one_of_even hk] at h
  have h1 : ((f.χ (-1) : ℂˣ) : ℂ) = 1 :=
    smul_left_injective ℂ f.ne_zero (h.symm.trans (one_smul ℂ f.toCuspForm).symm)
  exact Units.ext h1

/-- The nebentypus of a weight-two newform is even. -/
theorem newform_two_chi_neg_one {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) :
    f.χ (-1) = 1 :=
  eigenformAwayFromLevel_chi_neg_one_of_even even_two f.toEigenformAwayFromLevel

end ZInQ.Contrib.OneProof.Ms7E15
