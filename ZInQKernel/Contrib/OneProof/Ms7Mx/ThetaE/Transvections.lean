import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.Detector
import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.TwistDown
import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.Bridge

/-!
# Transvections in the 2-adic image at `E_ℓ^{(D)}`, from the `SL₂` open image

`full_translationsA` reads, from the open image at `A = E_ℓ^{(D)}`, only that the elementary
automorphisms `1 + 2^n E_{ij}` (in the basis `tateBasis A`) are `ρ_A(g)` for some `g ∈ G_ℚ`. These
have determinant `1`, so the `SL₂` open image `G3b.SerreSL2At` (Appendix E's statement through the
bridge `serreSL2At_of_openImage2'`) supplies them at `E_{ℓD} = E_ℓ^{(D)}`.

* `transvection_mem_Γ`: `1 + 2^d E_{ij} ∈ Γ_d`;
* `transvections_of_serreSL2At`: the elementary automorphisms at `E_m`, `m` admissible;
* `transvections_twist`: the same at `E_ℓ^{(D)}`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.ThetaE

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Nonvanishing ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Stages ZInQ.Contrib.CloudB3RC53

/-- **`1 + 2^d E_{ij}` lies in `Γ_d`.** -/
theorem transvection_mem_Γ (d : ℕ) {i j : Fin 2} (hij : i ≠ j) :
    (⟨Matrix.transvection i j ((2 : ℤ_[2]) ^ d), Matrix.det_transvection_of_ne i j hij _⟩ :
      Matrix.SpecialLinearGroup (Fin 2) ℤ_[2]) ∈ ZInQ.Manuscript.RC.Moving.Γ d := by
  show Matrix.SpecialLinearGroup.map (PadicInt.toZModPow (p := 2) d) _ = 1
  have h0 : PadicInt.toZModPow (p := 2) d ((2 : ℤ_[2]) ^ d) = 0 := by
    rw [map_pow, map_ofNat]
    exact_mod_cast ZMod.natCast_self (2 ^ d)
  apply Subtype.ext
  show (Matrix.transvection i j ((2 : ℤ_[2]) ^ d)).map (PadicInt.toZModPow (p := 2) d) = 1
  ext a b
  simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply, map_add, Matrix.one_apply,
    Matrix.single_apply]
  split_ifs <;> simp_all

/-- **The elementary automorphisms at `E_m`** (`m` admissible, `E_m` without CM), from the `SL₂`
open image. -/
theorem transvections_of_serreSL2At (hSL : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) {m : ℕ}
    (hadm : Adm m) (hE : @HasNoCM (Ecurve m) (ZInQ.Contrib.OneProof.Ms7Mx.G3b.ecurve_isElliptic_of_adm hadm)) :
    letI := ZInQ.Contrib.OneProof.Ms7Mx.G3b.ecurve_isElliptic_of_adm hadm
    ∃ n : ℕ, ∀ (i j : Fin 2) (hij : i ≠ j), ∃ g : GalQ,
      tateRep (Ecurve m) 2 g = ↑(elementary (tateBasis (Ecurve m)) i j hij ((2 : ℤ_[2]) ^ n)) := by
  let := ZInQ.Contrib.OneProof.Ms7Mx.G3b.ecurve_isElliptic_of_adm hadm
  have hconv : TateWiring.DetTateTwoCyclotomicConverse (Ecurve m) := fun σ hσ => by
    rw [ZInQ.Contrib.CloudB3RC53.DetTateCyclotomic.detTateTwoEqCyclotomic (Ecurve m) σ,
      (TauCeti.cyclotomicCharacter_eq_one_iff 2).2 hσ, Units.val_one]
  obtain ⟨d, -, hd⟩ := hSL m hadm hE hconv
  refine ⟨d, fun i j hij => ?_⟩
  obtain ⟨σ, hσ⟩ := hd (transvection_mem_Γ d hij)
  refine ⟨σ, ?_⟩
  have hmat : TateWiring.tateMatrix (Ecurve m) σ = Matrix.transvection i j ((2 : ℤ_[2]) ^ d) := by
    rw [← TateWiring.coe_rhoSL (Ecurve m) hconv σ, hσ]
  have hrep : tateRep (Ecurve m) 2 σ = Matrix.toLin (tateBasis (Ecurve m)) (tateBasis (Ecurve m))
      (Matrix.transvection i j ((2 : ℤ_[2]) ^ d)) := by
    rw [← hmat, TateWiring.tateMatrix, Matrix.toLin_toMatrix]
  rw [hrep]
  refine (tateBasis (Ecurve m)).ext fun k => ?_
  rw [Matrix.toLin_self]
  change _ = elementary (tateBasis (Ecurve m)) i j hij ((2 : ℤ_[2]) ^ d) (tateBasis (Ecurve m) k)
  rw [elementary_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
  fin_cases i <;> fin_cases j <;> (try simp at hij) <;> fin_cases k <;>
    simp [Fin.sum_univ_two, Matrix.transvection, Matrix.one_apply, Matrix.single_apply, add_smul,
      add_comm]

/-- **The elementary automorphisms at `E_ℓ^{(D)}`**, from the `SL₂` open image at the admissible
`ℓ·|D|` (`ecurve_mul_eq_qtwist`). -/
theorem transvections_twist (hSL : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At)
    {ℓ : ℕ} (hadm : Adm ℓ) {D : ℤ} (hD : 0 < D) (hfund : IsFundamentalDiscriminant D)
    (hsplit : ∀ p ∈ S0 ℓ, SplitsIn D p) [(qtwist (Ecurve ℓ) (D : ℚ)).IsElliptic]
    (hA : HasNoCM (qtwist (Ecurve ℓ) (D : ℚ))) :
    ∃ n : ℕ, ∀ (i j : Fin 2) (hij : i ≠ j), ∃ g : GalQ,
      tateRep (qtwist (Ecurve ℓ) (D : ℚ)) 2 g =
        ↑(elementary (tateBasis (qtwist (Ecurve ℓ) (D : ℚ))) i j hij ((2 : ℤ_[2]) ^ n)) := by
  have hadm' := adm_mul_of_splits hadm hD hfund hsplit
  have heq := ecurve_mul_eq_qtwist ℓ hD
  have key : ∀ {E E' : WeierstrassCurve ℚ} [E.IsElliptic] [E'.IsElliptic], E = E' →
      (HasNoCM E → ∃ n : ℕ, ∀ (i j : Fin 2) (hij : i ≠ j), ∃ g : GalQ,
        tateRep E 2 g = ↑(elementary (tateBasis E) i j hij ((2 : ℤ_[2]) ^ n))) →
      HasNoCM E' → ∃ n : ℕ, ∀ (i j : Fin 2) (hij : i ≠ j), ∃ g : GalQ,
        tateRep E' 2 g = ↑(elementary (tateBasis E') i j hij ((2 : ℤ_[2]) ^ n)) := by
    intro E E' _ _ h hT hE'
    subst h
    exact hT hE'
  let := ZInQ.Contrib.OneProof.Ms7Mx.G3b.ecurve_isElliptic_of_adm hadm'
  exact key heq (transvections_of_serreSL2At hSL hadm') hA

end ZInQ.Manuscript.RC.ThetaE
