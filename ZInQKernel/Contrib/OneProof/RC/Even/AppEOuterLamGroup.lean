import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterModel

/-!
# Theorem 5.3, Lane RC11-even: the outer and inner base changes of `Λ[G]`

The positive complex `C⁺` lives over `Λ[G]`, `Λ = ℤ₂[[t]]`, `G = 𝔽₂^{nb}`. Its integral model (E.3) is
taken over `𝒪₀[G]`, `𝒪₀ = Λ_{(2)}`, and its local models (E.4a) over `A_𝔭` at the height-one primes
`𝔭` of `A`. Since `2` is a unit in `A`, there is no ring map `𝒪₀[G] → A_𝔭` over `Λ → A_𝔭`. An
element of `𝔭 ∩ Λ` outside `(2)` is a unit in `𝒪₀` but not in `A_𝔭`. The common source is `Λ[G]`:
* `lamGroupToOuter : Λ[G] → 𝒪₀[G]` maps coefficients along `Λ → 𝒪₀`;
* `lamGroupToAtPrime x 𝔭 : Λ[G] → A_𝔭` is character evaluation at `x`, followed by `Λ → A → A_𝔭`.

PROVED:
* `baseChangeHom_lamGroupToOuter`, `lamGroupToAtPrime_comp_eq` — the two base changes agree in
  `Frac A`: for any `ψ : A_𝔭 → Frac A` over `A`, `κ ∘ χ_x ∘ lamGroupToOuter = ψ ∘ lamGroupToAtPrime x 𝔭`
  (pointwise, and as an equality of ring maps);
* `EvenOuterModel.φ_lamGroup_smul` — the base change `φ x` of the outer model is semilinear
  over `Λ[G]` through the inner ring.
-/

namespace ZInQ.Manuscript.RC.Even.Outer

open PowerSeries ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] Nat.fact_prime_two

/-- The group ring `Λ[G]` of `G = 𝔽₂^{nb}` over `Λ = ℤ₂[[t]]`. -/
abbrev LamGroupRing (nb : ℕ) : Type := AddMonoidAlgebra (PowerSeries ℤ_[2]) (Fin nb → ZMod 2)

/-- Character evaluation on a single group element (PROVED). -/
theorem charEvalB_single {nb : ℕ} {𝒪 : Type} [CommRing 𝒪] (x g : Fin nb → ZMod 2) (r : 𝒪) :
    charEvalB 𝒪 x (AddMonoidAlgebra.single g r) = r * ((chi x g : ℤ) : 𝒪) := by
  rw [charEvalB, AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

section Maps

attribute [local instance] isPrime_span_two_lam

/-- **`Λ[G] → 𝒪₀[G]`**, coefficientwise along `Λ → 𝒪₀ = Λ_{(2)}`. -/
noncomputable def lamGroupToOuter (nb : ℕ) : LamGroupRing nb →+* LamTwoGroupRing nb :=
  (AddMonoidAlgebra.lift (PowerSeries ℤ_[2]) (LamTwoGroupRing nb) (Fin nb → ZMod 2)
    (AddMonoidAlgebra.of LamTwo (Fin nb → ZMod 2))).toRingHom

theorem lamGroupToOuter_single {nb : ℕ} (g : Fin nb → ZMod 2) (r : PowerSeries ℤ_[2]) :
    lamGroupToOuter nb (AddMonoidAlgebra.single g r) =
      AddMonoidAlgebra.single g (algebraMap (PowerSeries ℤ_[2]) LamTwo r) := by
  rw [lamGroupToOuter, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single,
    AddMonoidAlgebra.of_apply, AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
  rfl

/-- **`Λ[G] → A_𝔭`**: character evaluation at `x`, then `Λ → A → A_𝔭`. -/
noncomputable def lamGroupToAtPrime (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {nb : ℕ} (x : Fin nb → ZMod 2) (𝔭 : Ideal A)
    [𝔭.IsPrime] : LamGroupRing nb →+* Localization.AtPrime 𝔭 :=
  (algebraMap A (Localization.AtPrime 𝔭)).comp
    ((coeLam.codRestrict A hΛ).comp (charEvalB (PowerSeries ℤ_[2]) x).toRingHom)

/-- **The outer and inner base changes agree in `Frac A`** (PROVED): for every ring map
`ψ : A_𝔭 → Frac A` over `A`, `κ(χ_x(λ_𝒪₀)) = ψ(λ_{A_𝔭})` for all `λ ∈ Λ[G]`. -/
theorem baseChangeHom_lamGroupToOuter (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {nb : ℕ} (x : Fin nb → ZMod 2) (𝔭 : Ideal A)
    [𝔭.IsPrime] (ψ : Localization.AtPrime 𝔭 →+* FractionRing A)
    (hψ : ∀ a : A, ψ (algebraMap A (Localization.AtPrime 𝔭) a) = algebraMap A (FractionRing A) a)
    (l : LamGroupRing nb) :
    baseChangeHom A hΛ x (lamGroupToOuter nb l) = ψ (lamGroupToAtPrime A hΛ x 𝔭 l) := by
  induction l using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | single g r =>
    rw [lamGroupToOuter_single, baseChangeHom_apply, charEvalB_single, map_mul, map_intCast,
      lamTwoMap, IsLocalization.lift_eq, lamToFrac_apply, lamGroupToAtPrime, RingHom.comp_apply,
      hψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, charEvalB_single, map_mul,
      map_intCast, map_mul, map_intCast]
    rfl

/-- **The agreement as an equality of ring maps `Λ[G] → Frac A`** (PROVED):
`ψ ∘ lamGroupToAtPrime x 𝔭 = κ ∘ χ_x ∘ lamGroupToOuter`. -/
theorem lamGroupToAtPrime_comp_eq (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {nb : ℕ} (x : Fin nb → ZMod 2) (𝔭 : Ideal A)
    [𝔭.IsPrime] (ψ : Localization.AtPrime 𝔭 →+* FractionRing A)
    (hψ : ∀ a : A, ψ (algebraMap A (Localization.AtPrime 𝔭) a) = algebraMap A (FractionRing A) a) :
    ψ.comp (lamGroupToAtPrime A hΛ x 𝔭) = (baseChangeHom A hΛ x).comp (lamGroupToOuter nb) :=
  RingHom.ext fun l => (baseChangeHom_lamGroupToOuter A hΛ x 𝔭 ψ hψ l).symm

/-- **The outer base change is semilinear over `Λ[G]` through the inner ring** (PROVED):
`φ x (λ • y) = ψ(λ_{A_𝔭}) • φ x y`. Comparing the outer model with a local model at `𝔭`, both
coming from `Λ[G]`, goes through this identity. -/
theorem EvenOuterModel.φ_lamGroup_smul {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ}
    {M : EvenWedgeModel A nb cE} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
    (O : EvenOuterModel M hΛ) (x : Fin nb → ZMod 2) (𝔭 : Ideal A) [𝔭.IsPrime]
    (ψ : Localization.AtPrime 𝔭 →+* FractionRing A)
    (hψ : ∀ a : A, ψ (algebraMap A (Localization.AtPrime 𝔭) a) = algebraMap A (FractionRing A) a)
    (l : LamGroupRing nb) (y : O.H) :
    O.φ x (lamGroupToOuter nb l • y) = ψ (lamGroupToAtPrime A hΛ x 𝔭 l) • O.φ x y := by
  rw [LinearMap.map_smulₛₗ, baseChangeHom_lamGroupToOuter A hΛ x 𝔭 ψ hψ l]

end Maps

end ZInQ.Manuscript.RC.Even.Outer
