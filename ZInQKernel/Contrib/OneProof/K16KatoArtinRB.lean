import ZInQKernel.Contrib.OneProof.K16KatoArtinBasis
import ZInQKernel.Contrib.OneProof.KatoQbarBridge
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCharEmb
import ZInQKernel.Contrib.PAdicHodge.DeRhamChi

/-! # The Artin `B_dR`-scalar is `rB` of the controlled character embedding

For `m ≠ 0` and `s ∈ ℚ(ζ_m)`:

**`katoArtinB_one_tmul_eq_rB`**: `katoArtinB m (1 ⊗ s) = rB 2 (katoQbarEquiv (ctrlCharEmb m s))`
in `B_dR`, where the right side reads `ctrlCharEmb m s ∈ Ω` in `ℚ̄₂ ⊆ ℚ_2^alg` through
`katoQbarEquiv` and takes its image in `B_dR` by `rB` (the Hensel embedding of `ℚ₂(r)`).

* No Galois twist: `katoArtinEmb m = ctrlCharEmb m` (`katoArtinEmb_eq_ctrlCharEmb`), since both send
  `ζ_m` to `katoZetaRoot m`.
* The Hensel embeddings of nested finite subfields agree (`katoRB_embK_eq_of_le`), by uniqueness of
  `θ`-lifts of separable elements in `B_dR⁺` (`katoRB_lift_unique`).

All results are PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.PAdicHodge.ArtinDdR
  ZInQ.Manuscript.RC.Even.ExpStar Polynomial
open scoped TensorProduct

section Lift

/-- **Uniqueness of `θ`-lifts**: two `K`-algebra maps `f g : L → R` of a finite extension `L/K`
(`char K = 0`) with `θ ∘ f = θ ∘ g` agree, if every `y` with `θ y ≠ 0` is a unit of `R`. -/
theorem katoRB_lift_unique {K R Ω L : Type*} [Field K] [CommRing R] [Algebra K R] [Field Ω]
    [Algebra K Ω] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L] (θ : R →ₐ[K] Ω)
    (hunit : ∀ y, θ y ≠ 0 → IsUnit y) (f g : L →ₐ[K] R) (h : ∀ x, θ (f x) = θ (g x)) (x : L) :
    f x = g x := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hint).separable
  have hPa : ((minpoly K x).map (algebraMap K R)).eval (f x) = 0 := by
    rw [eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hPb : ((minpoly K x).map (algebraMap K R)).eval (g x) = 0 := by
    rw [eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨k, hk⟩ := binomExpansion ((minpoly K x).map (algebraMap K R)) (f x) (g x - f x)
  rw [add_sub_cancel, hPa, hPb, zero_add] at hk
  have hd : θ (((minpoly K x).map (algebraMap K R)).derivative.eval (f x)) ≠ 0 := by
    rw [derivative_map, eval_map, ← aeval_def, aeval_algHom_apply]
    exact (map_ne_zero_iff (θ.comp f) (θ.comp f).injective).2
      (hsep.aeval_derivative_ne_zero (minpoly.aeval K x))
  have hu : IsUnit (((minpoly K x).map (algebraMap K R)).derivative.eval (f x) +
      k * (g x - f x)) := by
    apply hunit
    rw [map_add, map_mul, map_sub, h x, sub_self, mul_zero, add_zero]
    exact hd
  have h0 : (((minpoly K x).map (algebraMap K R)).derivative.eval (f x) + k * (g x - f x)) *
      (g x - f x) = 0 := by
    linear_combination -hk
  exact (sub_eq_zero.1 (hu.mul_right_eq_zero.1 h0)).symm

/-- **The Hensel embeddings of nested finite subfields agree**: for `L' ≤ L`,
`embK 2 L' x = embK 2 L x`. -/
theorem katoRB_embK_eq_of_le {L L' : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] L] [FiniteDimensional ℚ_[2] L'] (hle : L' ≤ L) (x : L') :
    embK 2 L' x = embK 2 L (IntermediateField.inclusion hle x) := by
  let _ := ZInQ.Contrib.G9.algPlus 2
  let f : L' →ₐ[ℚ_[2]] BDeRhamPlus 𝓞_ℂ_[2] 2 :=
    { embPlus 2 L' with commutes' := embPlus_algebraMap 2 L' }
  let g₀ : L →ₐ[ℚ_[2]] BDeRhamPlus 𝓞_ℂ_[2] 2 :=
    { embPlus 2 L with commutes' := embPlus_algebraMap 2 L }
  have h := katoRB_lift_unique (ZInQ.Contrib.G9.thetaAlg 2)
    (ZInQ.Contrib.G9.isUnit_of_thetaAlg_ne_zero 2) f (g₀.comp (IntermediateField.inclusion hle))
    (fun y => by
      rw [ZInQ.Contrib.G9.thetaAlg_apply, ZInQ.Contrib.G9.thetaAlg_apply]
      exact (theta_embPlus 2 L' y).trans
        (theta_embPlus 2 L (IntermediateField.inclusion hle y)).symm) x
  change algebraMap _ (BdR 2) (embPlus 2 L' x) =
    algebraMap _ (BdR 2) (embPlus 2 L (IntermediateField.inclusion hle x))
  exact congrArg _ h

/-- `rB 2 r` is the Hensel embedding of any finite subfield containing `r`. -/
theorem katoRB_rB_eq_embK {L : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] L]
    {r : PadicAlgCl 2} (hr : r ∈ L) : rB 2 r = embK 2 L ⟨r, hr⟩ := by
  have := finiteDimensional_adjoin 2 r
  exact katoRB_embK_eq_of_le (IntermediateField.adjoin_simple_le_iff.2 hr)
    ⟨r, IntermediateField.mem_adjoin_simple_self ℚ_[2] r⟩

end Lift

section Main

/-- Transport of the index of `IsCyclotomicExtension.zeta`. -/
theorem katoRB_zeta_congr {n₁ n₂ : ℕ} (h : n₁ = n₂) [NeZero n₁] [NeZero n₂] (L : Type*)
    [CommRing L] [Algebra ℚ L] [IsCyclotomicExtension {n₁} ℚ L] [IsCyclotomicExtension {n₂} ℚ L] :
    IsCyclotomicExtension.zeta n₁ ℚ L = IsCyclotomicExtension.zeta n₂ ℚ L := by
  subst h
  rfl

/-- Transport of the index of `katoZetaRoot`. -/
theorem katoRB_zetaRoot_congr {D₁ D₂ : ℕ} (h : D₁ = D₂) [NeZero D₁] [NeZero D₂] :
    katoZetaRoot D₁ = katoZetaRoot D₂ := by
  subst h
  rfl

variable (m : ℕ) [NeZero m]

/-- `↑(Nat.toPNat' m) = m` for `m ≠ 0`. -/
theorem katoRB_coe_toPNat' : ((Nat.toPNat' m : ℕ+) : ℕ) = m := by
  simp [Nat.toPNat'_coe, Nat.pos_of_ne_zero (NeZero.ne m)]

/-- The two chosen generators of `ℚ(ζ_m)` agree: `katoArtinZeta m = cycZeta m`. -/
theorem katoArtinZeta_eq_cycZeta : katoArtinZeta m = cycZeta m := by
  have _i1 := katoArtin_isCyc m
  have _i2 : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have _i3 : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  exact katoRB_zeta_congr (katoRB_coe_toPNat' m) (CyclotomicField m ℚ)

/-- **No twist**: the embedding behind `katoArtinEps` is the controlled character embedding,
`katoArtinEmb m = ctrlCharEmb m` (both send `ζ_m` to `katoZetaRoot m`). -/
theorem katoArtinEmb_eq_ctrlCharEmb : katoArtinEmb m = ctrlCharEmb m := by
  have _i1 := katoArtin_isCyc m
  apply ((katoArtinZeta_spec m).powerBasis ℚ).algHom_ext
  rw [IsPrimitiveRoot.powerBasis_gen, katoArtinEmb_zeta, katoArtinZeta_eq_cycZeta,
    ctrlCharEmb_zeta]
  exact katoRB_zetaRoot_congr (katoRB_coe_toPNat' m)

/-- **The Artin scalar is `rB` of the controlled character embedding**:
`katoArtinB m (1 ⊗ s) = rB 2 (katoQbarEquiv (ctrlCharEmb m s))` in `B_dR`. -/
theorem katoArtinB_one_tmul_eq_rB (s : CyclotomicField m ℚ) :
    katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) =
      rB 2 ((katoQbarEquiv (ctrlCharEmb m s) : algebraicClosure ℚ (PadicAlgCl 2)) :
        PadicAlgCl 2) := by
  have _i := katoArtinL_finiteDimensional m
  rw [coe_katoQbarEquiv, ← katoArtinEmb_eq_ctrlCharEmb]
  change _ = rB 2 (katoArtinEps m s)
  rw [katoRB_rB_eq_embK (katoArtinEps_mem m s)]
  change katoArtinEmbK m (epsE ℚ_[2] (katoArtinL m) (CyclotomicField m ℚ) (katoArtinEpsL m)
    ((1 : ℚ_[2]) ⊗ₜ s)) = _
  rw [epsE_tmul, map_one, one_mul]
  rfl

end Main

end ZInQ.Manuscript.RC.KatoSupport
