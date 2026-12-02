import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.K16Kato134IVV

/-!
# The 2-adic open-image row of Appendix E gives the narrowed `serre` binder

App E's row `K16Kato134IVV.SerreOpenImage2 (E_ℓ)` (at admissible `ℓ`): for a non-CM curve, some
`k` such that every `ℤ₂`-automorphism of the 2-adic Tate module congruent to the identity modulo
`2^k` comes from Galois. It gives `SerreSL2At` with `d = max k 2`: a matrix in `Γ_d` acts, in the
Tate basis, by an automorphism congruent to the identity modulo `2^k`, hence comes from some
`σ ∈ G_ℚ`, and `mem_range_rhoSL_iff` concludes.

The algebraic closure, the absolute Galois group, the non-CM predicate, the Tate module and the
Tate representation of the printed-arithmetic interface agree definitionally with those of the
row (`Qbar = katoGTOmega`, `GalQ = Gal(katoGTOmega/ℚ)`, `HasNoCM = EllNoCMQbar`,
`TateMod E 2 = ellTate E katoGTOmega`, `tateRep E 2 σ = ellTateRep E katoGTOmega σ`).

* `exists_eq_one_add_of_mem_Γ` (PROVED): a matrix in `Γ_d` is `1 + 2^d N` with `N` integral;
* `serreSL2At_of_openImage2` (PROVED): the bridge.

Kinds: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3b

open ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)

/-- **A matrix in `Γ_d` is `1 + 2^d N`** with `N` integral. PROVED. -/
theorem exists_eq_one_add_of_mem_Γ {d : ℕ} {M : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2]}
    (hM : M ∈ Moving.Γ d) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℤ_[2],
      (M : Matrix (Fin 2) (Fin 2) ℤ_[2]) = 1 + (2 : ℤ_[2]) ^ d • N := by
  have h1 : Matrix.SpecialLinearGroup.map (PadicInt.toZModPow (p := 2) d) M = 1 := hM
  have hij : ∀ i j, (M : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j ∈
      Ideal.span {((2 : ℕ) : ℤ_[2]) ^ d} := by
    intro i j
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
    have h2 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ d)) =>
      (A : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ d))) i j) h1
    have h3 : ((PadicInt.toZModPow (p := 2) d).mapMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ_[2])) i j =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ d))) i j := by rw [map_one]
    exact h2.trans h3.symm
  choose N hN using fun i j => Ideal.mem_span_singleton'.mp (hij i j)
  refine ⟨Matrix.of N, ?_⟩
  refine Matrix.ext fun i j => ?_
  have h := hN i j
  rw [Nat.cast_ofNat] at h
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_comm, h,
    add_sub_cancel]

/-- **The bridge from App E's 2-adic open-image row.** PROVED. -/
theorem serreSL2At_of_openImage2
    (hO : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ) (ecurve_isElliptic_of_adm hadm)) :
    SerreSL2At := by
  intro ℓ hadm hE hconv
  let := ecurve_isElliptic_of_adm hadm
  obtain ⟨k, hk⟩ := hO ℓ hadm hE
  refine ⟨max k 2, le_max_right _ _, fun M hM => ?_⟩
  obtain ⟨N, hN⟩ := exists_eq_one_add_of_mem_Γ hM
  let b := PrintsArith.tateBasis (Ecurve ℓ)
  let g : PrintsArith.TateMod (Ecurve ℓ) 2 ≃ₗ[ℤ_[2]] PrintsArith.TateMod (Ecurve ℓ) 2 :=
    LinearEquiv.ofLinearMap (Matrix.toLin b b (M : Matrix (Fin 2) (Fin 2) ℤ_[2]))
      (Matrix.toLin b b ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2]) :
        Matrix (Fin 2) (Fin 2) ℤ_[2]))
      (by rw [← Matrix.toLin_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.toLin_one])
  have hcong : ∀ t, ∃ u, g t = t + (2 : ℤ_[2]) ^ k • u := fun t => by
    refine ⟨(2 : ℤ_[2]) ^ (max k 2 - k) • Matrix.toLin b b N t, ?_⟩
    change Matrix.toLin b b (M : Matrix (Fin 2) (Fin 2) ℤ_[2]) t = _
    rw [hN, map_add, map_smul, Matrix.toLin_one, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_smul, ← pow_add, Nat.add_sub_cancel' (le_max_left k 2)]
  obtain ⟨σ, hσ⟩ := hk g hcong
  refine (TateWiring.mem_range_rhoSL_iff (Ecurve ℓ) hconv M).2 ⟨σ, ?_⟩
  change LinearMap.toMatrix b b (PrintsArith.tateRep (Ecurve ℓ) 2 σ) = _
  have hrep : PrintsArith.tateRep (Ecurve ℓ) 2 σ = Matrix.toLin b b (M : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
    congrArg LinearEquiv.toLinearMap hσ
  rw [hrep, LinearMap.toMatrix_toLin]

end ZInQ.Contrib.OneProof.Ms7Mx.G3b
