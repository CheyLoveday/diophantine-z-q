import ZInQKernel.Contrib.OneProof.Ms7E16.Place
import ZInQKernel.Contrib.OneProof.Ms7E16.Lift
import ZInQKernel.Contrib.OneProof.Ms7E16.CycFinite
import ZInQKernel.Contrib.OneProof.Ms7E15.Satisfiability

/-!
# `CycInertiaSurj`: the inertia groups of the cyclotomic character

For `q ∥ N`, a place `v` of `ℚ̄` above `q`, and `u ∈ (ℤ/N)ˣ` with `u ≡ 1 (mod N/q)`, some `σ` in
the inertia group of `v` has `cycChar N σ = u` (the statement `Ms7E15.CycInertiaSurj`, verbatim).

Proof:

1. `K = ℚ(ζ_N) ⊆ ℚ̄`; `𝔭 = 𝔓 ∩ 𝓞_K` where `𝔓` is the prime of `\bar ℤ` below `v` (`Place`).
2. Finite level (`CycFinite.exists_inertia_pow`): the inertia group of `𝔭` in `Gal(K/ℚ)` is the
   kernel of `(ℤ/N)ˣ → (ℤ/(N/q))ˣ` (it has order `e = q − 1`, it lies in the kernel, and the
   kernel has order `q − 1`). So some `τ` in it has `τ ζ = ζ^u`.
3. `τ` lifts to `σ ∈ G_ℚ` acting trivially modulo `𝔓` on `\bar ℤ` (`Lift.exists_lift_inertia`,
   the profinite surjectivity of inertia).
4. Such a `σ` stabilizes `v` and acts trivially on its residue field (`Place.mem_decomp`,
   `Place.mem_inertia`), and `cycChar N σ = u` since `σ ζ = ζ^u` (`cycChar_eq_of_apply`).

`carayolDescentWt2 : CarayolDescentWt2` follows by `Ms7E15.carayolDescentWt2_of_cycInertiaSurj`.
-/

open NumberField

namespace ZInQ.Contrib.OneProof.Ms7E16

open ZInQ.Contrib.ChebFD.C10 (Qbar GQ Zbar toZbar toZbar_coe)
open ZInQ.Manuscript.RC.EvenDensity.BridgeB ZInQ.Contrib.OneProof.Ms7E14

/-- The mod-`N` cyclotomic character is determined by the action on one primitive root. -/
theorem cycChar_eq_of_apply {N : ℕ} [NeZero N] {ζ : Qbar} (hζ : IsPrimitiveRoot ζ N) (σ : GQ)
    (u : (ZMod N)ˣ) (h : σ ζ = ζ ^ (u : ZMod N).val) :
    ZInQ.Manuscript.RC.AddressGenuine.cycChar N σ = u := by
  unfold ZInQ.Manuscript.RC.AddressGenuine.cycChar
  rw [MonoidHom.comp_apply]
  refine Units.ext (modularCyclotomicCharacter.unique _ _ _ ?_).symm
  intro t ht
  have ht' : (t : Qbar) ^ N = 1 := by
    have := (mem_rootsOfUnity N t).1 ht
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one ht'
  change σ (t : Qbar) = (t : Qbar) ^ (u : ZMod N).val
  rw [← hi, map_pow, h, ← pow_mul, ← pow_mul, mul_comm]

/-- **`CycInertiaSurj`** (PROVED). -/
theorem cycInertiaSurj : ZInQ.Contrib.OneProof.Ms7E15.CycInertiaSurj := by
  intro N _ q hq hqN hq2 v hv u hu
  have hv' : (q : Qbar) ∈ v.nonunits := hv
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar N
  let K : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ {ζ}
  have : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have : NumberField K := ⟨⟩
  have : IsCyclotomicExtension {N} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N} ℚ K
  let ζK : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζK : IsPrimitiveRoot ζK N :=
    (IsPrimitiveRoot.map_iff_of_injective (algebraMap K Qbar).injective).1 hζ
  let p : Ideal (𝓞 K) := (placeIdeal v).comap (toZbar K)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hpq : (q : 𝓞 K) ∈ p := by
    change toZbar K q ∈ placeIdeal v
    rw [map_natCast, mem_placeIdeal]
    simpa using hv'
  obtain ⟨τ, hτI, hτζ⟩ := exists_inertia_pow hζK hq hqN hq2 p hpq u hu
  have hτ : ∀ (x : Zbar) (hx : (x : Qbar) ∈ K), ∃ y : Zbar,
      (y : Qbar) = ((τ ⟨x, hx⟩ : K) : Qbar) ∧ y - x ∈ placeIdeal v := by
    intro x hx
    have hxi : IsIntegral ℤ (⟨(x : Qbar), hx⟩ : K) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K Qbar) (algebraMap K Qbar).injective]
      exact x.2
    let x' : 𝓞 K := ⟨⟨(x : Qbar), hx⟩, hxi⟩
    refine ⟨toZbar K (τ • x'), rfl, ?_⟩
    have h2 : toZbar K (τ • x' - x') ∈ placeIdeal v := (Ideal.mem_inertia.1 hτI) x'
    have hx' : toZbar K x' = x := Subtype.ext rfl
    rwa [map_sub, hx'] at h2
  obtain ⟨σ, hσ, hres⟩ := exists_lift_inertia K (placeIdeal v) τ hτ
  have hD := mem_decomp hq hv' hσ
  refine ⟨⟨σ, hD⟩, mem_inertia hq hv' hσ hD, ?_⟩
  apply cycChar_eq_of_apply hζ
  have := AlgEquiv.restrictNormal_commutes σ K ζK
  rw [hres, hτζ] at this
  simpa using this.symm

/-- **Adapter: `CarayolDescentWt2` is a theorem** (PROVED), by composing E15's
`carayolDescentWt2_of_cycInertiaSurj` with `cycInertiaSurj`. -/
theorem carayolDescentWt2 : ZInQ.Contrib.OneProof.Ms7E14.CarayolDescentWt2 :=
  ZInQ.Contrib.OneProof.Ms7E15.carayolDescentWt2_of_cycInertiaSurj cycInertiaSurj

/-- **Adapter**: the leaf `CarayolThmAJointDet` is equivalent to Carayol's coefficient form
`CarayolThmAJointDetE` (PROVED). -/
theorem carayolThmAJointDet_iff_E : CarayolThmAJointDet ↔ CarayolThmAJointDetE :=
  ZInQ.Contrib.OneProof.Ms7E15.carayolThmAJointDet_iff_E cycInertiaSurj

end ZInQ.Contrib.OneProof.Ms7E16
