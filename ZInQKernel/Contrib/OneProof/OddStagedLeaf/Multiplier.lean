import ZInQKernel.Contrib.OneProof.RC.Stages.ExactGenus
import ZInQKernel.Contrib.OneProof.RC.Wiring.StageWitness

/-!
# The multiplier `L₀ · 4B` kills the torsion of every native lattice

`MultiplierKillsNativeTorsion` (tex 8261–8263, 8274–8297, 9423) asks that `L` kill every torsion
point of the `χ`-eigen subgroup of `E(H₁)` for every genus datum. Elliot's argument: such a point is
fixed by the kernel of `χ` (through the Artin isomorphism), hence descends to the fixed field `F`
of that kernel; `χ` is quadratic, so `[F : K] ≤ 2` and `[F : ℚ] ≤ 4`; the two-prime bound
`uniform_two_prime_bound` kills torsion over every number field of degree at most four.

The descent goes through the fixed field of `ker χ` directly, not through a genus square root, so
it covers every datum, including even discriminants.
-/

noncomputable section

open scoped WeierstrassCurve
open WeierstrassCurve NumberField IntermediateField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
  TauCeti.ClassFieldTheory ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
  ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Stages

namespace ZInQ.Manuscript.RC.OddStagedLeaf

section FieldLevel

variable {K : Type} [Field K] [NumberField K] {c : ℕ} [NeZero c]

/-- The kernel of `χ` read on the Galois group through the Artin isomorphism. -/
def chiKernel (χ : Pic (conductorOrder K c) →* ℂˣ) :
    Subgroup (ringClassField (conductorOrder K c) ≃ₐ[K] ringClassField (conductorOrder K c)) :=
  (χ.comp (ringClassArtinEquiv (conductorOrder K c)).symm.toMonoidHom).ker

/-- The fixed field of the kernel. -/
def kerField (χ : Pic (conductorOrder K c) →* ℂˣ) :
    IntermediateField K (ringClassField (conductorOrder K c)) :=
  fixedField (F := K) (E := ringClassField (conductorOrder K c)) (chiKernel χ)

/-- The automorphisms fixing the fixed field form the kernel. -/
theorem kerField_fixingSubgroup (χ : Pic (conductorOrder K c) →* ℂˣ) :
    (kerField χ).fixingSubgroup = chiKernel χ :=
  fixingSubgroup_fixedField (F := K) (E := ringClassField (conductorOrder K c)) (chiKernel χ)

/-- A unit of `ℂ` whose square is one is `±1`. -/
theorem units_eq_one_or_neg_one {u : ℂˣ} (hu : u * u = 1) : u = 1 ∨ u = -1 := by
  have h := congrArg Units.val hu
  rw [Units.val_mul, Units.val_one] at h
  rcases mul_self_eq_one_iff.mp h with h1 | h1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by simpa using h1))

/-- **The kernel of a quadratic character has index at most two.** -/
theorem chiKernel_index_le_two {χ : Pic (conductorOrder K c) →* ℂˣ}
    (hχ : ∀ t, χ t * χ t = 1) : (chiKernel χ).index ≤ 2 := by
  let f := χ.comp (ringClassArtinEquiv (conductorOrder K c)).symm.toMonoidHom
  rw [chiKernel, Subgroup.index_ker]
  have hsub : Set.range f ⊆ ({1, -1} : Set ℂˣ) := by
    rintro _ ⟨g, rfl⟩
    rcases units_eq_one_or_neg_one (hχ _) with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc Nat.card (Set.range f) = (Set.range f).ncard := (Nat.card_coe_set_eq _)
    _ ≤ ({1, -1} : Set ℂˣ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 2 := by
      refine (Set.ncard_insert_le _ _).trans ?_
      rw [Set.ncard_singleton]

/-- **The fixed field of the kernel has degree at most four over `ℚ`.** -/
theorem finrank_fixedField_chiKernel_le_four (hK : Module.finrank ℚ K = 2)
    {χ : Pic (conductorOrder K c) →* ℂˣ} (hχ : ∀ t, χ t * χ t = 1) :
    Module.finrank ℚ (kerField χ) ≤ 4 := by
  let F := kerField χ
  have hF : Module.finrank K F ≤ 2 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index (ringClassField (conductorOrder K c)) F,
      kerField_fixingSubgroup]
    exact chiKernel_index_le_two hχ
  rw [← Module.finrank_mul_finrank ℚ K F, hK]
  omega

/-- **A native eigenpoint fixed by the kernel descends to its fixed field.** Every automorphism
fixing the fixed field lies in the kernel, so it reads the trivial value of the character and
fixes both coordinates. -/
theorem eigenPoint_descends_fixedField (E : WeierstrassCurve ℚ)
    {_ : DecidableEq (ringClassField (conductorOrder K c))}
    {χ : Pic (conductorOrder K c) →* ℂˣ} [DecidableEq (kerField χ)]
    {P : (E⁄(ringClassField (conductorOrder K c))).toAffine.Point}
    (hP : P ∈ eigenLattice E χ) :
    ∃ R : (E⁄(kerField χ)).toAffine.Point,
      Affine.Point.baseChange (W' := E) (kerField χ)
        (ringClassField (conductorOrder K c)) R = P := by
  let F := kerField χ
  let H := ringClassField (conductorOrder K c)
  have hfix (g : H ≃ₐ[F] H) : galPt E (g.restrictScalars K) P = P := by
    have hmem : g.restrictScalars K ∈ chiKernel χ :=
      (kerField_fixingSubgroup χ).le
        ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => g.commutes ⟨x, hx⟩)
    have hz : chiSign χ ((ringClassArtinEquiv (conductorOrder K c)).symm
        (g.restrictScalars K)) = 1 := by
      have h1 : χ ((ringClassArtinEquiv (conductorOrder K c)).symm (g.restrictScalars K)) = 1 :=
        hmem
      unfold chiSign
      rw [h1]
      simp
    exact (hP (g.restrictScalars K)).trans (by rw [hz, one_zsmul])
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hxy =>
    have hcoord (g : H ≃ₐ[F] H) : g x = x ∧ g y = y := by
      have h := hfix g
      unfold galPt at h
      rw [Affine.Point.map_some] at h
      exact Affine.Point.some.inj h
    obtain ⟨x₀, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) x).mpr
      fun g => (hcoord g).1
    obtain ⟨y₀, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) y).mpr
      fun g => (hcoord g).2
    exact ⟨.some x₀ y₀ ((Affine.baseChange_nonsingular E
      (f := Algebra.ofId F H) (algebraMap F H).injective x₀ y₀).mp hxy),
      Affine.Point.map_some _ _⟩

/-- **The two-prime product kills the torsion of the native lattice of a quadratic character**
(PROVED, for every imaginary quadratic base and every conductor). -/
theorem nativeTorsionKilled_twoPrime (C : WeierstrassCurve ℤ) {p q : ℕ} [Fact p.Prime]
    [Fact q.Prime] (hpq : p ≠ q) (hp : ¬ (p : ℤ) ∣ C.Δ) (hq : ¬ (q : ℤ) ∣ C.Δ)
    (hK : Module.finrank ℚ K = 2) {χ : Pic (conductorOrder K c) →* ℂˣ}
    (hχ : ∀ t, χ t * χ t = 1) :
    Visibility.NativeTorsionKilledAt (C⁄ℚ) χ
      (reductionBound (finiteCount C p) * reductionBound (finiteCount C q)) := by
  let _ := Classical.decEq (ringClassField (conductorOrder K c))
  intro P hP hPtor
  let _ := Classical.decEq (kerField χ)
  have hF : Module.finrank ℚ (kerField χ) ≤ 4 := finrank_fixedField_chiKernel_le_four hK hχ
  obtain ⟨R, hR⟩ := eigenPoint_descends_fixedField (C⁄ℚ) hP
  let j := Affine.Point.baseChange (W' := (C⁄ℚ)) (kerField χ) (ringClassField (conductorOrder K c))
  have hj : Function.Injective j := Affine.Point.map_injective _
  change j R = P at hR
  have htor : IsOfFinAddOrder R := by
    obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hPtor
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hj ?_⟩
    rwa [map_nsmul, map_zero, hR]
  have hmodel : (C⁄ℚ)⁄(kerField χ) = C.map (Int.castRingHom (kerField χ)) := by
    change (C.map (algebraMap ℤ ℚ)).map (algebraMap ℚ (kerField χ)) = _
    rw [WeierstrassCurve.map_map]
    congr 1
    ext m
    simp
  suffices hb : ∀ X : ((C⁄ℚ)⁄(kerField χ)).toAffine.Point, IsOfFinAddOrder X →
      (reductionBound (finiteCount C p) * reductionBound (finiteCount C q)) • X = 0 by
    rw [← hR, ← map_nsmul, hb R htor, map_zero]
  rw [hmodel]
  exact fun _ ht => uniform_two_prime_bound C hpq hp hq hF ht

/-- A multiple of a killing multiplier kills. -/
theorem nativeTorsionKilledAt_mul {E : WeierstrassCurve ℚ} {χ : Pic (conductorOrder K c) →* ℂˣ}
    {B : ℕ} (h : Visibility.NativeTorsionKilledAt E χ B) (m : ℕ) :
    Visibility.NativeTorsionKilledAt E χ (m * B) := by
  let _ := Classical.decEq (ringClassField (conductorOrder K c))
  intro t ht htor
  rw [mul_nsmul', h t ht htor]
  exact nsmul_zero m

end FieldLevel

/-- **`MultiplierKillsNativeTorsion` at `L₀ · 4B`** (PROVED for every genus datum, including even
discriminants): `B` the product of the eight point counts at two distinct good primes of an
integral model and `L₀ > 0`. -/
theorem multiplierKillsNativeTorsion_twoPrime (C : WeierstrassCurve ℤ) {E : WeierstrassCurve ℚ}
    (hE : C⁄ℚ = E)
    (f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel E) : Subgroup (GL (Fin 2) ℝ)) 2)
    (Lat : PeriodPair) (κ : ℂ) (hstar : ℤ) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp : ¬ (p : ℤ) ∣ C.Δ) (hq : ¬ (q : ℤ) ∣ C.Δ) (L₀ : ℕ) (hL₀ : 0 < L₀) :
    Visibility.MultiplierKillsNativeTorsion E f Lat κ hstar
      (L₀ * (4 * (reductionBound (finiteCount C p) * reductionBound (finiteCount C q)))) := by
  subst hE
  have hB : 0 < reductionBound (finiteCount C p) * reductionBound (finiteCount C q) :=
    Nat.mul_pos (Finset.prod_pos fun _ _ => finiteCount_pos C p _)
      (Finset.prod_pos fun _ _ => finiteCount_pos C q _)
  refine ⟨by positivity, fun Dd dat => ?_⟩
  let _ := dat.field
  let _ := dat.nf
  let _ := dat.nz
  rw [← mul_assoc]
  exact nativeTorsionKilledAt_mul
    (nativeTorsionKilled_twoPrime C hpq hp hq dat.finrank_two dat.quad.1) _

/-- **`MultiplierKillsNativeTorsion` for `E_ℓ` at `L₀ · 4B`** (PROVED), with the multiplier of
`exists_exactWitnessOn_Ecurve`. -/
theorem multiplierKillsNativeTorsion_Ecurve {ℓ : ℕ}
    (f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
      Subgroup (GL (Fin 2) ℝ)) 2)
    (Lat : PeriodPair) (κ : ℂ) (hstar : ℤ) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp : ¬ (p : ℤ) ∣ (ZInQ.Manuscript.RC.Wiring.EcurveZ ℓ).Δ)
    (hq : ¬ (q : ℤ) ∣ (ZInQ.Manuscript.RC.Wiring.EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀) :
    Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) f Lat κ hstar
      (L₀ * (4 * (reductionBound (finiteCount (ZInQ.Manuscript.RC.Wiring.EcurveZ ℓ) p) *
        reductionBound (finiteCount (ZInQ.Manuscript.RC.Wiring.EcurveZ ℓ) q)))) :=
  multiplierKillsNativeTorsion_twoPrime _ (ZInQ.Manuscript.RC.Wiring.EcurveZ_baseChange ℓ) f Lat
    κ hstar hpq hp hq L₀ hL₀

end ZInQ.Manuscript.RC.OddStagedLeaf
