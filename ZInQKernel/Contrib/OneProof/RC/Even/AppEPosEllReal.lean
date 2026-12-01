import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllX2
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowerReal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTw

/-!
# Appendix E: the real splitting of the tower of `E_ℓ`, and its twisting characters

* `ellRealSplitX2 … hWP` (every field PROVED): the bundle `RealX2.RealSplit` of E9 X2 for the
  tower of `E_ℓ`. `ψ(c) = 1` and `κ_k(c) = 1` hold at complex conjugation. The bases come from
  `ellRealSplit_basis`, the ±-eigenbases compatible with the doubling transitions, relabelled by
  the sign `χ₀(c)`.
* `towChiX_ellTowerData` (PROVED): the twisting character `χ₀ · sgn_x ∘ ψ` of the tower of `E_ℓ` is
  the family character `ellChi`, that is `familyChar Qb fam x` on `G_S`.

The only input beyond those of the tower is `hWP`, the perfect Galois-equivariant pairings
`E[2^n] × E[2^n] → μ`. It is an instance of the existing L3 reading (Milne AV 16.1, with
bijectivity via JV 6.6, as for the six-term pairing data) and is used only at `n = 2`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.MilneII29Printed

attribute [local instance high] ZInQ.Contrib.GaloisPT.ksDecEq

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.zmodTwoAlgebra
  ZInQ.Manuscript.RC.Even.AppE.ellT.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.ellT.instModule
  ZInQ.Manuscript.RC.Even.AppE.ellT.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.ellT.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.ellT.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.ellT.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite

section Ell

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)

/-- **The twisting character of the tower of `E_ℓ` is the family character** (PROVED). -/
theorem towChiX_ellTowerData (x : Fin fam.b → ZMod 2) :
    towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x =
      ellChi fam (ker_resKS_le_familyChar_k16S fam hℓ) x := by
  ext τ
  obtain ⟨σ, rfl⟩ := surjective_resKS (k16S (ellFamilyM ℓ fam)) τ
  rw [towChiX_apply, ellChi_resKS, familyChar_eq fam (ker_resKS_le_familyChar_k16S fam hℓ) x σ]
  rfl

/-- The sign of complex conjugation under `χ₀`, as a unit. -/
theorem ellChi0_conj_cases :
    (ellTowerData ℓ fam hℓ hM W hW hgood).χ₀ (E7.conjE7 (k16S (ellFamilyM ℓ fam))) = 1 ∨
      (ellTowerData ℓ fam hℓ hM W hW hgood).χ₀ (E7.conjE7 (k16S (ellFamilyM ℓ fam))) = -1 :=
  Int.units_eq_one_or _

variable (hWP : ∀ n, 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)

/-- The ±-eigenbases of the levels, compatible with the transitions (chosen). -/
def ellPMBasis (k : ℕ) :
    Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (ellT (k16S (ellFamilyM ℓ fam)) ℓ k) :=
  Classical.choose (ellRealSplit_basis _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood hWP) k

theorem ellPMBasis_eig (k : ℕ) :
    E7.conjE7 (k16S (ellFamilyM ℓ fam)) • ellPMBasis ℓ fam hℓ hM W hW hgood hWP k 0 =
        ellPMBasis ℓ fam hℓ hM W hW hgood hWP k 0 ∧
      E7.conjE7 (k16S (ellFamilyM ℓ fam)) • ellPMBasis ℓ fam hℓ hM W hW hgood hWP k 1 =
        -ellPMBasis ℓ fam hℓ hM W hW hgood hWP k 1 :=
  (Classical.choose_spec (ellRealSplit_basis _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood hWP)).1 k

theorem ellPMBasis_compat (k : ℕ) (i : Fin 2) :
    ellTau _ ℓ k (ellPMBasis ℓ fam hℓ hM W hW hgood hWP (k + 1) i) =
      ellPMBasis ℓ fam hℓ hM W hW hgood hWP k i :=
  (Classical.choose_spec (ellRealSplit_basis _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood hWP)).2 k i

/-- The ±-eigenbases relabelled by the sign `χ₀(c)`: `0 ↦` the `χ₀(c)`-eigenvector. -/
def ellRealBasis (k : ℕ) :
    Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (ellT (k16S (ellFamilyM ℓ fam)) ℓ k) :=
  if (ellTowerData ℓ fam hℓ hM W hW hgood).χ₀ (E7.conjE7 (k16S (ellFamilyM ℓ fam))) = 1 then
    ellPMBasis ℓ fam hℓ hM W hW hgood hWP k
  else (ellPMBasis ℓ fam hℓ hM W hW hgood hWP k).reindex (Equiv.swap 0 1)

/-- The relabelled bases are `χ₀(c)`- and `−χ₀(c)`-eigenbases (PROVED). -/
theorem ellRealBasis_eig (k : ℕ) :
    E7.conjE7 (k16S (ellFamilyM ℓ fam)) • ellRealBasis ℓ fam hℓ hM W hW hgood hWP k 0 =
        (((ellTowerData ℓ fam hℓ hM W hW hgood).χ₀ (E7.conjE7 (k16S (ellFamilyM ℓ fam))) : ℤˣ) :
          ℤ) • ellRealBasis ℓ fam hℓ hM W hW hgood hWP k 0 ∧
      E7.conjE7 (k16S (ellFamilyM ℓ fam)) • ellRealBasis ℓ fam hℓ hM W hW hgood hWP k 1 =
        -((((ellTowerData ℓ fam hℓ hM W hW hgood).χ₀ (E7.conjE7 (k16S (ellFamilyM ℓ fam))) :
          ℤˣ) : ℤ) • ellRealBasis ℓ fam hℓ hM W hW hgood hWP k 1) := by
  have he := ellPMBasis_eig ℓ fam hℓ hM W hW hgood hWP k
  unfold ellRealBasis
  split_ifs with hc
  · simp only [hc, Units.val_one, one_smul]
    exact he
  · have hm := (ellChi0_conj_cases ℓ fam hℓ hM W hW hgood).resolve_left hc
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [hm, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_neg]
    exact ⟨he.2, he.1⟩

/-- The relabelled bases are compatible with the transitions (PROVED). -/
theorem ellRealBasis_compat (k : ℕ) (i : Fin 2) :
    ellTau _ ℓ k (ellRealBasis ℓ fam hℓ hM W hW hgood hWP (k + 1) i) =
      ellRealBasis ℓ fam hℓ hM W hW hgood hWP k i := by
  unfold ellRealBasis
  split_ifs with hc
  · exact ellPMBasis_compat ℓ fam hℓ hM W hW hgood hWP k i
  · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact ellPMBasis_compat ℓ fam hℓ hM W hW hgood hWP k _

/-- **The real splitting of the tower of `E_ℓ`** (every field PROVED). -/
def ellRealSplitX2 : RealX2.RealSplit (ellTowerData ℓ fam hℓ hM W hW hgood) where
  hψ := ellPsi_conj fam (ker_resKS_le_familyChar_k16S fam hℓ)
  hκ := ellKappa_conj (two_mem_ellS ℓ fam hℓ)
  basis := ellRealBasis ℓ fam hℓ hM W hW hgood hWP
  eig_pos k := (ellRealBasis_eig ℓ fam hℓ hM W hW hgood hWP k).1
  eig_neg k := (ellRealBasis_eig ℓ fam hℓ hM W hW hgood hWP k).2
  compat_pos k := ellRealBasis_compat ℓ fam hℓ hM W hW hgood hWP k 0
  compat_neg k := ellRealBasis_compat ℓ fam hℓ hM W hW hgood hWP k 1

end Ell

end ZInQ.Manuscript.RC.Even.AppE

end
