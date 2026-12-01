import ZInQKernel.Contrib.OneProof.MsAppELengths.PosDegreeZero
import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralCalibration

/-!
# Finiteness of the central real cohomology `H^q(ℝ, T)`, `q = 1, 2`

Manuscript App. E, proof of Proposition `ex:app-central-calibration` (tex 7614–7779): the lengths
`r₁ = ℓ H¹(ℝ, T)` and `r₂ = ℓ H²(ℝ, T)` enter (E.6)–(E.8) as finite integers (tex 7714–7715,
7767–7768). Here `H^q(ℝ, T) = lim_i H^q(G_ℝ, M_{2,i})` (`HReal`), `M_{2,i} ≅ E(ℚ_S)[2^i](χ_h)`.

* `card_H1_le`, `card_H2_le` — for `G_ℝ = {1, c}` and a finite `G_ℝ`-module `A`,
  `|H¹(G_ℝ, A)| ≤ |A[2]|` and `|H²(G_ℝ, A)| ≤ |A[2]|`: `f ↦ f(c)` embeds `H¹` into
  `ker(1 + c)/(c − 1)A`, and `f ↦ f(1,1) + f(c,c)` embeds `H²` into `A^c/(1 + c)A`; both are
  quotients `K/L` with `2K ⊆ L`, and `|K/2K| = |K[2]| ≤ |A[2]|`. Explicit cocycles; PROVED.
* `card_tors2_CM_le` — `|M_{2,i}[2]| ≤ 4` under full two-torsion (`E(ℚ_S)[2]` has order 4).
* `finite_card_le_of_compat` — an inverse limit of finite groups of order `≤ n` is finite of
  order `≤ n`. PROVED.
* Headlines: `rR_one_ne_top`, `rR_two_ne_top` (and `rR_one_le_two`, `rR_two_le_two`).

Kinds: definitions and PROVED. No printed leaf is used.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open CategoryTheory ZInQ.Manuscript.AppEK1 Module NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.CoefModules

/-- The `2`-torsion subgroup `X[2]`. -/
abbrev tors2 (X : Type) [AddCommGroup X] : AddSubgroup X := (zsmulAddGroupHom (α := X) 2).ker

theorem mem_tors2 {X : Type} [AddCommGroup X] (x : X) : x ∈ tors2 X ↔ (2 : ℤ) • x = 0 :=
  Iff.rfl

/-- `|K/L| ≤ |K[2]|` when `2K ⊆ L`. -/
theorem card_quot_le_two_tors (K : Type) [AddCommGroup K] [Finite K] (L : AddSubgroup K)
    (hL : ∀ k : K, (2 : ℤ) • k ∈ L) :
    Nat.card (K ⧸ L) ≤ Nat.card (tors2 K) := by
  set φ := zsmulAddGroupHom (α := K) 2
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have h3 : Nat.card (K ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have h4 : Nat.card φ.range ≤ Nat.card L := by
    apply AddSubgroup.card_le_of_le
    rintro _ ⟨k, rfl⟩
    exact hL k
  have hpos : 0 < Nat.card L := Nat.card_pos
  rw [h3] at h2
  have : Nat.card (K ⧸ L) * Nat.card L ≤ Nat.card φ.ker * Nat.card L := by
    rw [← h1, h2, mul_comm]
    exact Nat.mul_le_mul_left _ h4
  exact Nat.le_of_mul_le_mul_right this hpos

/-- `|K[2]| ≤ |X[2]|` for a subgroup `K ≤ X`. -/
theorem card_tors2_sub_le {X : Type} [AddCommGroup X] [Finite X] (K : AddSubgroup X) :
    Nat.card (tors2 K) ≤ Nat.card (tors2 X) := by
  refine Nat.card_le_card_of_injective (fun k => ⟨k.1.1, ?_⟩) ?_
  · have h := k.2
    rw [mem_tors2] at h ⊢
    exact congrArg Subtype.val h
  · intro a b h
    exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))

/-- `|K/L| ≤ |X[2]|` for subgroups `L ≤ K ≤ X` with `2K ⊆ L` (as subgroups of `X`). -/
theorem card_quot_le_tors2 {X : Type} [AddCommGroup X] [Finite X] (K L : AddSubgroup X)
    (hL : ∀ k ∈ K, (2 : ℤ) • k ∈ L) :
    Nat.card (K ⧸ L.addSubgroupOf K) ≤ Nat.card (tors2 X) :=
  (card_quot_le_two_tors K _ fun k => by
    rw [AddSubgroup.mem_addSubgroupOf]
    exact hL k.1 k.2).trans (card_tors2_sub_le K)

/-! ### Cohomology of `G_ℝ = {1, c}` with finite coefficients -/

section Cyclic

open groupCohomology

variable (A : Rep.{0} ℤ GR)

/-- `ker(1 + c) ≤ A`. -/
def KOne : AddSubgroup A :=
  ((A.ρ complexConjR).toAddMonoidHom + AddMonoidHom.id A).ker

/-- `(c − 1)A ≤ A`. -/
def LOne : AddSubgroup A :=
  ((A.ρ complexConjR).toAddMonoidHom - AddMonoidHom.id A).range

theorem mem_KOne (a : A) : a ∈ KOne A ↔ A.ρ complexConjR a + a = 0 := Iff.rfl

theorem two_smul_mem_LOne (a : A) (ha : a ∈ KOne A) : (2 : ℤ) • a ∈ LOne A := by
  refine ⟨-a, ?_⟩
  have h : A.ρ complexConjR a = -a := eq_neg_of_add_eq_zero_left ha
  change A.ρ complexConjR (-a) - -a = (2 : ℤ) • a
  rw [map_neg, h, two_zsmul]
  abel

theorem cocycle₁_c_mem (f : cocycles₁ A) : f complexConjR ∈ KOne A := by
  have hcoc := (mem_cocycles₁_iff (A := A) f.1).1 f.2
  have hc := hcoc complexConjR complexConjR
  have h1 : f.1 1 = 0 := cocycles₁_map_one f
  rw [complexConjR_mul_self, h1] at hc
  exact hc.symm

/-- `f ↦ f(c)`, a `1`-cocycle to `ker(1 + c)`. -/
def phiOne (f : cocycles₁ A) : KOne A := ⟨f complexConjR, cocycle₁_c_mem A f⟩

theorem H1π_surjective : Function.Surjective (H1π A).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- `H¹(G_ℝ, A) → ker(1 + c)/(c − 1)A`. -/
def psiOne (h : H1 A) : KOne A ⧸ (LOne A).addSubgroupOf (KOne A) :=
  QuotientAddGroup.mk (phiOne A (Function.surjInv (H1π_surjective A) h))

theorem psiOne_injective : Function.Injective (psiOne A) := by
  intro h h' hh
  set f := Function.surjInv (H1π_surjective A) h
  set f' := Function.surjInv (H1π_surjective A) h'
  have ef : (H1π A).hom f = h := Function.surjInv_eq _ h
  have ef' : (H1π A).hom f' = h' := Function.surjInv_eq _ h'
  rw [← ef, ← ef', H1π_eq_iff]
  have hq := QuotientAddGroup.eq.1 hh
  rw [AddSubgroup.mem_addSubgroupOf] at hq
  obtain ⟨m, hm⟩ := hq
  have hm' : A.ρ complexConjR m - m = -f complexConjR + f' complexConjR := hm
  refine ⟨-m, funext fun g => ?_⟩
  rw [d₀₁_hom_apply]
  rcases eq_one_or_complexConjR g with rfl | rfl
  · rw [map_one, Module.End.one_apply, sub_self, Pi.sub_apply, cocycles₁_map_one,
      cocycles₁_map_one, sub_self]
  · rw [Pi.sub_apply, map_neg]
    have : -(A.ρ complexConjR) m - -m = -(A.ρ complexConjR m - m) := by abel
    rw [this, hm']
    abel

/-- **`|H¹(G_ℝ, A)| ≤ |A[2]|`** for a finite `A`. PROVED. -/
theorem card_H1_le [Finite A] : Nat.card (H1 A) ≤ Nat.card (tors2 A) :=
  (Nat.card_le_card_of_injective _ (psiOne_injective A)).trans
    (card_quot_le_tors2 (KOne A) (LOne A) (two_smul_mem_LOne A))

theorem finite_H1 [Finite A] : Finite (H1 A) :=
  Finite.of_injective _ (psiOne_injective A)

/-- `A^c = ker(c − 1) ≤ A`. -/
def KTwo : AddSubgroup A :=
  ((A.ρ complexConjR).toAddMonoidHom - AddMonoidHom.id A).ker

/-- `(1 + c)A ≤ A`. -/
def LTwo : AddSubgroup A :=
  ((A.ρ complexConjR).toAddMonoidHom + AddMonoidHom.id A).range

theorem two_smul_mem_LTwo (a : A) (ha : a ∈ KTwo A) : (2 : ℤ) • a ∈ LTwo A := by
  refine ⟨a, ?_⟩
  have h : A.ρ complexConjR a = a := sub_eq_zero.1 ha
  change A.ρ complexConjR a + a = (2 : ℤ) • a
  rw [h, two_zsmul]

theorem cocycle₂_mem (f : cocycles₂ A) :
    f (1, 1) + f (complexConjR, complexConjR) ∈ KTwo A := by
  have hcoc := (mem_cocycles₂_iff (A := A) f.1).1 f.2 complexConjR complexConjR complexConjR
  rw [complexConjR_mul_self] at hcoc
  have h1 : f.1 (1, complexConjR) = f (1, 1) := cocycles₂_map_one_fst f _
  have h2 : f.1 (complexConjR, 1) = A.ρ complexConjR (f (1, 1)) := cocycles₂_map_one_snd f _
  rw [h1, h2] at hcoc
  change A.ρ complexConjR (f (1, 1) + f (complexConjR, complexConjR)) -
    (f (1, 1) + f (complexConjR, complexConjR)) = 0
  rw [map_add, sub_eq_zero]
  change f (1, 1) + f (complexConjR, complexConjR) =
    A.ρ complexConjR (f (complexConjR, complexConjR)) + A.ρ complexConjR (f (1, 1)) at hcoc
  rw [hcoc, add_comm]

/-- `f ↦ f(1,1) + f(c,c)`, a `2`-cocycle to `A^c`. -/
def phiTwo (f : cocycles₂ A) : KTwo A :=
  ⟨f (1, 1) + f (complexConjR, complexConjR), cocycle₂_mem A f⟩

theorem H2π_surjective : Function.Surjective (H2π A).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- `H²(G_ℝ, A) → A^c/(1 + c)A`. -/
def psiTwo (h : H2 A) : KTwo A ⧸ (LTwo A).addSubgroupOf (KTwo A) :=
  QuotientAddGroup.mk (phiTwo A (Function.surjInv (H2π_surjective A) h))

open scoped Classical in
theorem psiTwo_injective : Function.Injective (psiTwo A) := by
  intro h h' hh
  set f := Function.surjInv (H2π_surjective A) h
  set f' := Function.surjInv (H2π_surjective A) h'
  have ef : (H2π A).hom f = h := Function.surjInv_eq _ h
  have ef' : (H2π A).hom f' = h' := Function.surjInv_eq _ h'
  rw [← ef, ← ef', H2π_eq_iff]
  have hq := QuotientAddGroup.eq.1 hh
  rw [AddSubgroup.mem_addSubgroupOf] at hq
  obtain ⟨m, hm⟩ := hq
  have hm' : A.ρ complexConjR m + m =
      -(f (1, 1) + f (complexConjR, complexConjR)) +
        (f' (1, 1) + f' (complexConjR, complexConjR)) := hm
  set α : A := f (1, 1) - f' (1, 1)
  have hf1 : ∀ g, f (1, g) = f (1, 1) := cocycles₂_map_one_fst f
  have hf1' : ∀ g, f' (1, g) = f' (1, 1) := cocycles₂_map_one_fst f'
  have hf2 : ∀ g, f (g, 1) = A.ρ g (f (1, 1)) := cocycles₂_map_one_snd f
  have hf2' : ∀ g, f' (g, 1) = A.ρ g (f' (1, 1)) := cocycles₂_map_one_snd f'
  refine ⟨fun g => if g = 1 then α else -m, funext fun p => ?_⟩
  obtain ⟨g, k⟩ := p
  rw [d₁₂_hom_apply, Pi.sub_apply]
  rcases eq_one_or_complexConjR g with rfl | rfl <;>
    rcases eq_one_or_complexConjR k with rfl | rfl
  · simp only [mul_one, ↓reduceIte, map_one, Module.End.one_apply]
    change α - α + α = f.1 (1, 1) - f'.1 (1, 1)
    simp [α]
  · simp only [one_mul, ↓reduceIte, map_one, Module.End.one_apply, complexConjR_ne_one]
    rw [hf1, hf1']
    change -m - -m + α = _
    simp [α]
  · simp only [mul_one, ↓reduceIte, complexConjR_ne_one]
    rw [hf2, hf2']
    change A.ρ complexConjR α - -m + -m = _
    simp [α, map_sub]
  · simp only [complexConjR_mul_self, ↓reduceIte, complexConjR_ne_one]
    change A.ρ complexConjR (-m) - α + -m = f.1 (complexConjR, complexConjR) -
      f'.1 (complexConjR, complexConjR)
    have : A.ρ complexConjR (-m) - α + -m = -(A.ρ complexConjR m + m) - α := by
      rw [map_neg]; abel
    rw [this, hm']
    change -(-(f.1 (1, 1) + f.1 (complexConjR, complexConjR)) +
        (f'.1 (1, 1) + f'.1 (complexConjR, complexConjR))) - (f.1 (1, 1) - f'.1 (1, 1)) = _
    abel

/-- **`|H²(G_ℝ, A)| ≤ |A[2]|`** for a finite `A`. PROVED. -/
theorem card_H2_le [Finite A] : Nat.card (H2 A) ≤ Nat.card (tors2 A) :=
  (Nat.card_le_card_of_injective _ (psiTwo_injective A)).trans
    (card_quot_le_tors2 (KTwo A) (LTwo A) (two_smul_mem_LTwo A))

theorem finite_H2 [Finite A] : Finite (H2 A) :=
  Finite.of_injective _ (psiTwo_injective A)

end Cyclic

/-! ### Inverse limits of uniformly bounded finite groups -/

section BoundedLimit

variable {X : ℕ → Type} (p : ∀ i, X (i + 1) → X i) {C : Type} (ev : C → ∀ i, X i)

theorem compat_eq_of_eq (hc : ∀ c i, p i (ev c (i + 1)) = ev c i) (c d : C) (i : ℕ) :
    ∀ k, ev c (i + k) = ev d (i + k) → ev c i = ev d i := by
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro h
    apply ih
    rw [← add_assoc] at h
    have := congrArg (p (i + k)) h
    rwa [hc, hc] at this

/-- Every finite set of compatible families injects into one level. -/
theorem card_finset_le (hinj : Function.Injective ev) (hc : ∀ c i, p i (ev c (i + 1)) = ev c i)
    (n : ℕ) (hX : ∀ i, Finite (X i) ∧ Nat.card (X i) ≤ n) (F : Finset C) : F.card ≤ n := by
  classical
  have hdiff : ∀ a b : C, a ≠ b → ∃ i, ev a i ≠ ev b i := fun a b hab => by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hab (hinj (funext h))
  let idx : C × C → ℕ := fun ab => if h : ab.1 = ab.2 then 0 else (hdiff ab.1 ab.2 h).choose
  let j := (F ×ˢ F).sup idx
  have hj : ∀ a ∈ F, ∀ b ∈ F, ev a j = ev b j → a = b := by
    intro a ha b hb hab
    by_contra hne
    have hle : idx (a, b) ≤ j := Finset.le_sup (f := idx) (Finset.mem_product.2 ⟨ha, hb⟩)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have h := compat_eq_of_eq p ev hc a b (idx (a, b)) k (hk ▸ hab)
    have hspec := (hdiff a b hne).choose_spec
    have hidx : idx (a, b) = (hdiff a b hne).choose := by simp [idx, hne]
    rw [hidx] at h
    exact hspec h
  have := (hX j).1
  have hinjF : Function.Injective (fun a : F => ev a.1 j) := fun a b h =>
    Subtype.ext (hj a.1 a.2 b.1 b.2 h)
  have := Nat.card_le_card_of_injective _ hinjF
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  exact this.trans (hX j).2

/-- **An inverse limit of finite groups of order `≤ n` is finite of order `≤ n`.** PROVED. -/
theorem finite_card_le_of_compat (hinj : Function.Injective ev)
    (hc : ∀ c i, p i (ev c (i + 1)) = ev c i) (n : ℕ)
    (hX : ∀ i, Finite (X i) ∧ Nat.card (X i) ≤ n) : Finite C ∧ Nat.card C ≤ n := by
  have hF := card_finset_le p ev hinj hc n hX
  have hfin : Finite C := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq C (n + 1)
    have := hF s
    omega
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact hF _

end BoundedLimit

/-! ### The central real cohomology `H^q(ℝ, T)`, `q = 1, 2` -/

section Central

open groupCohomology

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- The real coefficient representation `M_{2,i}` of `G_ℝ` (acting through `realLocMap`). -/
abbrev realRep (i : ℕ) : Rep.{0} ℤ GR :=
  rep ℤ GR (ResMod (realLocMap (familyPlaces fam)) (posCM E fam hN x i))

/-- **`|M_{2,i}[2]| ≤ 4`**: the `2`-torsion of the central module injects into `E(ℚ_S)[2]`, of
order `4` under full two-torsion. PROVED. -/
theorem card_tors2_CM_le [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] (i : ℕ) :
    Nat.card (tors2 (posCM E fam hN x i)) ≤ 4 := by
  have hfin : Finite (Lev ℚ (familyPlaces fam) E 1) :=
    (E.baseChange (KS ℚ (familyPlaces fam))).finite_torsionBy (by positivity)
  have hcard : Nat.card (Lev ℚ (familyPlaces fam) E 1) = 4 :=
    HasFullTwoTorsion.full (K := ℚ) (S := familyPlaces fam) (W := E) 1
  have hmem : ∀ m : tors2 (posCM E fam hN x i), cpt E fam hN x i m.1 ∈
      AddSubgroup.torsionBy (E.baseChange (KS ℚ (familyPlaces fam))).toAffine.Point
        ((2 ^ 1 : ℕ) : ℤ) := by
    intro m
    have h2 : (2 : ℕ) • m.1 = 0 := by
      have := (mem_tors2 m.1).1 m.2
      rwa [two_zsmul, ← two_nsmul] at this
    have h3 := congrArg (cpt E fam hN x i) h2
    rw [cpt_nsmul, cpt_zero] at h3
    refine (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 ?_
    simpa [two_zsmul, two_nsmul] using h3
  rw [← hcard]
  refine Nat.card_le_card_of_injective (fun m => ⟨cpt E fam hN x i m.1, hmem m⟩) ?_
  intro a b h
  exact Subtype.ext (cpt_injective E fam hN x i (by simpa using congrArg Subtype.val h))

/-- The finite-level real cohomology `H^q(G_ℝ, M_{2,i})` as group cohomology. -/
def realCentralIso (q i : ℕ) :
    ((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).H q 0 i ≃
      groupCohomology (realRep E fam hN x i) q :=
  (contCohomologyIsoOfDiscrete (k := ℤ) (G := GR)
    (M := ResMod (realLocMap (familyPlaces fam)) (posCM E fam hN x i)) q).toLinearEquiv.toEquiv

instance finite_realRep [E.IsElliptic] (i : ℕ) : Finite (realRep E fam hN x i) :=
  inferInstanceAs (Finite (posCM E fam hN x i))

/-- **`H¹(G_ℝ, M_{2,i})` is finite of order `≤ 4`.** PROVED. -/
theorem realH_one_finite_card [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] (i : ℕ) :
    Finite (((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).H 1 0 i) ∧
      Nat.card (((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).H 1 0 i) ≤ 4 := by
  have hf := finite_H1 (realRep E fam hN x i)
  refine ⟨Finite.of_equiv _ (realCentralIso E fam hN x 1 i).symm, ?_⟩
  rw [Nat.card_congr (realCentralIso E fam hN x 1 i)]
  exact (card_H1_le (realRep E fam hN x i)).trans (card_tors2_CM_le E fam hN x i)

/-- **`H²(G_ℝ, M_{2,i})` is finite of order `≤ 4`.** PROVED. -/
theorem realH_two_finite_card [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] (i : ℕ) :
    Finite (((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).H 2 0 i) ∧
      Nat.card (((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).H 2 0 i) ≤ 4 := by
  have hf := finite_H2 (realRep E fam hN x i)
  refine ⟨Finite.of_equiv _ (realCentralIso E fam hN x 2 i).symm, ?_⟩
  rw [Nat.card_congr (realCentralIso E fam hN x 2 i)]
  exact (card_H2_le (realRep E fam hN x i)).trans (card_tors2_CM_le E fam hN x i)

/-- **`H¹(ℝ, T)` is finite of order `≤ 4`.** PROVED. -/
theorem hReal_one_finite_card [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] :
    Finite (HReal E fam hN x 1) ∧ Nat.card (HReal E fam hN x 1) ≤ 4 :=
  finite_card_le_of_compat (fun i => ((primTower E fam hN x).restrict
      (realLocMap (familyPlaces fam))).precH 1 0 i)
    (fun c : HReal E fam hN x 1 => c.1) Subtype.val_injective (fun c i => c.2 i) 4
    (realH_one_finite_card E fam hN x)

/-- **`H²(ℝ, T)` is finite of order `≤ 4`.** PROVED. -/
theorem hReal_two_finite_card [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] :
    Finite (HReal E fam hN x 2) ∧ Nat.card (HReal E fam hN x 2) ≤ 4 :=
  finite_card_le_of_compat (fun i => ((primTower E fam hN x).restrict
      (realLocMap (familyPlaces fam))).precH 2 0 i)
    (fun c : HReal E fam hN x 2 => c.1) Subtype.val_injective (fun c i => c.2 i) 4
    (realH_two_finite_card E fam hN x)

/-- **`r₁ = ℓ H¹(ℝ, T)` is finite.** PROVED. -/
theorem rR_one_ne_top [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] :
    rR E fam hN x 1 ≠ ⊤ := by
  have := (hReal_one_finite_card E fam hN x).1
  exact length_ne_top_of_finite _

/-- **`r₂ = ℓ H²(ℝ, T)` is finite.** PROVED. -/
theorem rR_two_ne_top [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] :
    rR E fam hN x 2 ≠ ⊤ := by
  have := (hReal_two_finite_card E fam hN x).1
  exact length_ne_top_of_finite _

theorem length_le_two_of_card_le_four (A : Type) [AddCommGroup A] [Finite A]
    (h : Nat.card A ≤ 4) : length ℤ A ≤ 2 := by
  rw [length_eq_primeFactors]
  have hpos : 0 < Nat.card A := Nat.card_pos
  have : (Nat.card A).primeFactorsList.length ≤ 2 := by
    interval_cases (Nat.card A) <;> norm_num [Nat.primeFactorsList]
  exact_mod_cast this

/-- **`r₁ ≤ 2`.** PROVED. -/
theorem rR_one_le_two [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] :
    rR E fam hN x 1 ≤ 2 := by
  have h := hReal_one_finite_card E fam hN x
  have := h.1
  exact length_le_two_of_card_le_four _ h.2

/-- **`r₂ ≤ 2`.** PROVED. -/
theorem rR_two_le_two [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] :
    rR E fam hN x 2 ≤ 2 := by
  have h := hReal_two_finite_card E fam hN x
  have := h.1
  exact length_le_two_of_card_le_four _ h.2

end Central

end ZInQ.Manuscript.MsAppELengths
