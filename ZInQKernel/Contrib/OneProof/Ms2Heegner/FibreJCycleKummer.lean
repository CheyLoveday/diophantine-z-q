import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreJCycleUr

/-!
# The Kummer cycle `j_s(b₁)`: the Kummer condition at the places above `2N`

Manuscript `diophantine_zq.tex`, tex 2743–2760, 3413–3438 (the Kummer condition at the places above
`2N`), tex 3912–3916 (the fibre `t = 0`), with `h_x = 1`.

At a place `v` above `2N` the moving character is trivial on the decomposition group and, for
`h_x = 1`, so is `χ_h`: the character of `M_s` is `1` there. The image `P_v ∈ E(K̄_v)` of the
specified point `P ∈ E(K)` is fixed by `G_{K_v}`, so it comes from a point `P' ∈ B(K_v)` of the local
twist `B = E^{(1)}` (the twist identification is equivariant since `χ_h` is trivial). The local
Kummer cocycle of `P'`, carried into `M_s` by the Kummer coefficient map `ι_v`, and the restriction
of the global lift `σ ↦ 1 ⊗ (σ Q − Q)` are the Kummer cocycles of two division points of `P_v`; they
differ by the coboundary of `1 ⊗ t₀`, `t₀` the difference of the division points. Hence the
restriction lies in `span(ι_v ∘ κ_{P'}) + B¹`, the Kummer condition, exactly.

* **`exists_kummer_decomp`** (PROVED): the decomposition
  `1 ⊗ (σ Q − Q) = ι_v(κ_{P'}(σ)) + (σ (1 ⊗ t₀) − 1 ⊗ t₀)`.

Kinds: PROVED.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.KummerMaps
open Classical

attribute [local instance] ptSAction

section Decomp

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ) [NeZero i] (s : KS K S₀) {h : K}
  (hs : s ^ 2 = algebraMap K (KS K S₀) h) (hs0 : s ≠ 0) (α : GKS K S₀ →* (Acoef i)ˣ)
  (hFull : FullTorsion K S₀ W (2 ^ i)) (v : HeightOneSpectrum (𝓞 K))
  (Pt : W.toAffine.Point) (Q : PtS K S₀ W) (hQ : ((2 ^ i : ℕ) : ℤ) • Q = inclK W S₀ Pt)

/-- The image of a point of `E(K)` in `E(K̄_v)` is fixed by `G_{K_v}`. Kind: PROVED. -/
theorem smul_compPt_inclK (σ : Gloc K v) :
    σ • compPt (S := S₀) W v (inclK W S₀ Pt) = compPt (S := S₀) W v (inclK W S₀ Pt) := by
  rw [← compPt_smul, ← ptS_smul_def, smul_inclK]

include hQ in
/-- **The Kummer decomposition at a place where `χ_h` and the character of `M_i` are trivial**
(tex 3413–3438, 3912–3916). Kind: PROVED. -/
theorem exists_kummer_decomp [(localTwist W h v).IsElliptic] (hχ : ∀ σ : Gloc K v, quadChar s hs hs0 (locMap K S₀ v σ) = 1)
    (hα : ∀ σ : Gloc K v, α (locMap K S₀ v σ) = 1) :
    ∃ (P' : (localTwist W h v).toAffine.Point) (t₀ : TorsS K S₀ W ((2 ^ i : ℕ) : ℤ)),
      ∀ σ : Gloc K v,
        oneTmul (Acoef i) α (TorsS K S₀ W ((2 ^ i : ℕ) : ℤ))
            (kumQ hS W i Pt Q hQ (locMap K S v σ)) =
          kummerIotaBase W i s hs hs0 α hFull v
              (kummerFun (v.adicCompletion K) (localTwist W h v) (2 ^ i) P' σ) +
            (locMap K S₀ v σ • oneTmul (Acoef i) α (TorsS K S₀ W ((2 ^ i : ℕ) : ℤ)) t₀ -
              oneTmul (Acoef i) α (TorsS K S₀ W ((2 ^ i : ℕ) : ℤ)) t₀) := by
  set F := v.adicCompletion K
  set tw := twistPt (W.baseChange F) (algebraMap K F h) two_ne_zero (localSqrt_ne_zero s hs0 v)
    (localSqrt_sq s hs v) with htw
  set PE := compPt (S := S₀) W v (inclK W S₀ Pt) with hPE
  -- the twisted point is fixed
  have hsign : ∀ σ : Gloc K v, twistSign (localSqrt s v) σ = 1 := fun σ => by
    rw [twistSign_localSqrt s hs hs0 v σ, hχ σ]
  have hfix : ∀ σ : Gloc K v, σ • tw.symm PE = tw.symm PE := by
    intro σ
    apply tw.injective
    rw [htw, twistPt_smul, ← htw, tw.apply_symm_apply, hsign σ, Units.val_one, one_smul, hPE,
      smul_compPt_inclK]
  obtain ⟨P', hP'⟩ := exists_basePt_of_fixed hfix
  set Dv := divPt F (localTwist W h v) (2 ^ i) P' with hDv
  set QE := compPt (S := S₀) W v Q with hQE
  -- the difference of the two division points is torsion
  have hT : QE - tw Dv ∈ AddSubgroup.torsionBy (PtAlg F (W.baseChange F)) ((2 ^ i : ℕ) : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, ← map_nsmul, ← map_nsmul, hDv, nsmul_divPt,
      hP', tw.apply_symm_apply, ← natCast_zsmul, hQ, hPE, sub_self]
  set T : TorsAlg F (W.baseChange F) (2 ^ i) := ⟨QE - tw Dv, hT⟩ with hTdef
  set j := compTorsEquiv W (2 ^ i) hFull v with hj
  refine ⟨P', j.symm T, fun σ => ?_⟩
  have hu : α (locMap K S₀ v σ) = intUnitsTo (Acoef i) 1 := by rw [hα σ, map_one]
  rw [smul_oneTmul (Acoef i) α _ _ _ 1 hu, Units.val_one, one_smul, kummerIotaBase_apply,
    ← map_sub, ← map_add]
  congr 1
  apply j.injective
  rw [map_add, map_sub, hj, AddEquiv.apply_symm_apply, ← compTorsEquiv_symm_smul,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [AddSubgroup.coe_add, AddSubgroup.coe_sub, coe_smul_torsAlg, compTorsEquiv_apply, coe_compTors,
    coe_kumQ, coe_twistTors, coe_kummerFun, hTdef]
  change compPt (S := S₀) W v (inflMap K hS (locMap K S v σ) • Q - Q) =
    tw (σ • Dv - Dv) + (σ • (QE - tw Dv) - (QE - tw Dv))
  rw [map_sub, map_sub, locMap_compat, ptS_smul_def, compPt_smul, htw, twistPt_smul, ← htw,
    hsign σ, Units.val_one, one_smul, smul_sub, hQE]
  abel

end Decomp

end ZInQ.Contrib.OneProof.Ms2Heegner
