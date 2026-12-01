import ZInQKernel.Contrib.OneProof.GaloisInflationGQ
import ZInQKernel.Contrib.OneProof.UnramifiedKummerGood

/-! # Inflated classes satisfy the Selmer condition at every prime outside `S`

Let `S` be a finite set of primes containing `2`, `E/ℚ` an elliptic curve with an integral model
`W` whose discriminant is prime to every `p ∉ S`, `K_S ⊆ ℚ̄` the maximal subextension unramified
outside `S`, `G_S = Gal(K_S/ℚ)`, and
`inflGQ n : H¹(G_S, E[2ⁿ](K_S)) → H¹(G_ℚ, E[2ⁿ](ℚˢ))` the inflation along the restriction
`resGQ S : G_ℚ → G_S`, whose kernel is `N = Gal(ℚˢ/K_S)`.

1. **Inflated classes are unramified outside `S`** (`torsionRes_inflGQ_mem_unramified`).
   Let `p ∉ S` and `I_p ⊆ G_{ℚ_p}` the inertia subgroup. The image of `I_p` in `G_ℚ` (along the
   fixed embedding of separable closures at `p`) fixes `K_S`, i.e. lies in `N`: inertia at `p`
   fixes every finite Galois subextension unramified at `p` (`absoluteGaloisGroupMap_mem_NS`,
   from the unramified direction of the local–global link `inertiaFixesOfUnram`). An inflated
   cocycle `σ ↦ ι (c (σ|_{K_S}))` therefore vanishes on that image:
   `c (resGQ σ) = c (1) = 0`. So the restriction to `ℚ_p` of an inflated class restricts to zero
   on inertia, which is the definition of the unramified subgroup `H¹_ur(ℚ_p, E[2ⁿ])`. No
   hypothesis on `E` is needed for this step.
2. **The Kummer condition at `p ∉ S`** (`inflGQ_localCond_of_not_mem`). Since `2 ∈ S`, `p` is
   odd; `E/ℚ_p` has good reduction (the base change of `W` is an integral model whose
   discriminant is a `p`-adic unit). At an odd prime of good reduction the image of the local
   Kummer map `E(ℚ_p) → H¹(ℚ_p, E[2ⁿ])` is exactly `H¹_ur(ℚ_p, E[2ⁿ])`
   (`ShaBridge.range_kummerMap_eq_unramifiedTorsionCohomology_padic`, whose only literature
   input is Milne, *Arithmetic Duality Theorems*, I Lemma 3.3, in its printed form
   `MilneADT_I_3_3_printed p`). Hence the restriction of an inflated class to `ℚ_p` is a local
   Kummer class: the local Selmer condition at `p` holds.
3. **Only the primes of `S` matter** (`inflGQ_mem_selmerGroup_iff`). An inflated class lies in
   the Selmer group at the finite places, `E.selmerGroup embFin (2ⁿ)`, exactly when its
   restriction to `ℚ_p` is a local Kummer class for every `p ∈ S`.
-/

open WeierstrassCurve TauCeti TauCeti.ContCohomology ValuativeRel ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois

noncomputable section

namespace ZInQ.Contrib.GaloisPT

section InflatedGood

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ)

/-- **An inflated cocycle vanishes on the image of inertia at `p ∉ S`.** The image in `G_ℚ` of
an element `g` of the inertia group at `p` lies in `N = Gal(ℚˢ/K_S)`, so for the cocycle
`σ ↦ ι (c (σ|_{K_S}))` of an inflated class, `ι (c (resGQ σ)) = ι (c 1) = 0`, and its image in
the local coefficients `E[2ⁿ](ℚ_pˢ)` is `0` as well. -/
theorem inflGQ_cocycle_eq_zero_on_inertia {n : ℕ} (c : Z1 (GS S) (DiscMod.tauV (towerA S E n)))
    {p : Nat.Primes} (hp : (p : ℕ) ∉ S) {g : AbsoluteGaloisGroup (QpCompletion p)}
    (hg : g ∈ inertiaSep p) :
    torsCoeffMap S E n ((c : GS S → DiscMod.tauV (towerA S E n))
      (resGQ S (absoluteGaloisGroupMap (embFin p) g))) = 0 := by
  rw [show resGQ S (absoluteGaloisGroupMap (embFin p) g) = 1 from
    absoluteGaloisGroupMap_mem_NS S inertiaFixesOfUnram hp hg, map_one_of_mem_Z1 c.2, map_zero]

/-- **Inflated classes are unramified at every `p ∉ S`.** The restriction to `ℚ_p` (along the
fixed embedding `embFin p` of separable closures) of `inflGQ n y` lies in the unramified subgroup
`H¹_ur(ℚ_p, E[2ⁿ]) = ker (H¹(G_{ℚ_p}, E[2ⁿ]) → H¹(I_p, E[2ⁿ]))`: on a cocycle `c` of `G_S`, the
restricted cocycle `g ↦ ι_p (ι (c ((g|_{ℚˢ})|_{K_S})))` vanishes on inertia
(`inflGQ_cocycle_eq_zero_on_inertia`), so it is the coboundary of `0` there. -/
theorem torsionRes_inflGQ_mem_unramified {n : ℕ} (y : DiscMod.H1 (towerA S E n))
    {p : Nat.Primes} (hp : (p : ℕ) ∉ S) :
    E.torsionRes (embFin p) (2 ^ n) (inflGQ S E n y) ∈
      (E.baseChange (QpCompletion p)).unramifiedTorsionCohomology (2 ^ n) := by
  induction y using QuotientAddGroup.induction_on with
  | _ c =>
    rw [WeierstrassCurve.mem_unramifiedTorsionCohomology_iff, inflGQ_mk,
      WeierstrassCurve.torsionRes_eq_explicitMap1, explicitMap1_mk, explicitRes1_mk,
      H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨0, fun g => ?_⟩
    rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
    simp only [ContinuousMonoidHom.subgroupSubtype_apply, AddMonoidHom.id_apply, smul_zero,
      sub_zero]
    rw [inflGQ_cocycle_eq_zero_on_inertia S E c hp g.2, map_zero]

variable [E.IsElliptic] (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E)
  (h2 : 2 ∈ S) (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)

/-- `2ⁿ` is a unit of `ℚ`. -/
theorem isUnit_two_pow_rat (n : ℕ) : IsUnit ((2 ^ n : ℕ) : ℚ) := by
  rw [isUnit_iff_ne_zero]
  positivity

include hW h2 hgood in
open scoped Classical in
/-- **The local Selmer condition at a prime `p ∉ S` holds for inflated classes.** The restriction
to `ℚ_p` of `inflGQ n y` is unramified (`torsionRes_inflGQ_mem_unramified`). As `2 ∈ S`, `p` is
odd, and `E/ℚ_p` has good reduction (the integral model `W` has discriminant prime to `p`); at an
odd prime of good reduction the image of the local Kummer map is the unramified subgroup, given
Milne's Lemma 3.3 at `p` (`ShaBridge.range_kummerMap_eq_unramifiedTorsionCohomology_padic`). So
the restriction is a local Kummer class, in the form of the local conditions of
`mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap`. -/
theorem inflGQ_localCond_of_not_mem {n : ℕ} (y : DiscMod.H1 (towerA S E n)) {p : Nat.Primes}
    (hpr : MilneADT_I_3_3_printed (p : ℕ)) (hp : (p : ℕ) ∉ S) :
    E.torsionRes (embFin p) (2 ^ n) (inflGQ S E n y) ∈
      ((E.baseChange (QpCompletion p)).kummerMap (2 ^ n)
        (by simp)).range := by
  have := isIntegral_padic E W p hW
  have := isElliptic_integralModel_padic E W p hW (not_dvd_disc E W p hW hgood hp)
  have hp2 : (p : ℕ) ≠ 2 := fun h => hp (by rw [h]; exact h2)
  rw [ShaBridge.range_kummerMap_eq_unramifiedTorsionCohomology_padic (p : ℕ) hp2 hpr
    (E.baseChange (QpCompletion p)) n]
  exact torsionRes_inflGQ_mem_unramified S E y hp

include hW h2 hgood in
open scoped Classical in
/-- **Only the primes of `S` matter for inflated classes.** Given Milne's Lemma 3.3 at the primes
outside `S`, an inflated class `inflGQ n y` lies in the `2ⁿ`-Selmer group at the finite places,
`E.selmerGroup embFin (2ⁿ)`, if and only if its restriction to `ℚ_p` is a local Kummer class for
every `p ∈ S`: at the primes `p ∉ S` the local condition always holds
(`inflGQ_localCond_of_not_mem`). -/
theorem inflGQ_mem_selmerGroup_iff (hpr : ∀ p : Nat.Primes, (p : ℕ) ∉ S →
      MilneADT_I_3_3_printed (p : ℕ)) {n : ℕ} (y : DiscMod.H1 (towerA S E n)) :
    inflGQ S E n y ∈ E.selmerGroup embFin (2 ^ n) ↔
      ∀ p : Nat.Primes, (p : ℕ) ∈ S → E.torsionRes (embFin p) (2 ^ n) (inflGQ S E n y) ∈
        ((E.baseChange (QpCompletion p)).kummerMap (2 ^ n)
          (by simp)).range := by
  rw [WeierstrassCurve.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap E embFin
    (isUnit_two_pow_rat n)]
  refine ⟨fun h p _ => h p, fun h p => ?_⟩
  by_cases hp : (p : ℕ) ∈ S
  · exact h p hp
  · exact inflGQ_localCond_of_not_mem S E W hW h2 hgood y (hpr p hp) hp

end InflatedGood

end ZInQ.Contrib.GaloisPT
