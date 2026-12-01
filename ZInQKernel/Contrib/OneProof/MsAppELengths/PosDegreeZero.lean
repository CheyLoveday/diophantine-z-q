import ZInQKernel.Contrib.OneProof.MsAppELengths.PosConeLimit

/-!
# Degree zero: `H⁰(G, N)` as invariants, and `H⁰(ℚ_S, T) = 0`, `H⁰(ℝ, T)` torsion free

Manuscript App. E, tex 7734–7741: in the positive-cone sequence `0 → T⁺ → P → K → 0`
(`T⁺ = H⁰(ℝ, T)`), the map `T⁺ → P` is injective because `H⁰(ℚ, T) = 0`, and `T⁺` is torsion
free, so its image meets `P_tors` trivially. This file proves both facts on the genuine
objects:

* `ev0 : H⁰(G, N) → N`, evaluation of a `0`-cocycle; injective, natural, with values in the
  invariants (`ev0_injective`, `ev0_natural`, `smul_ev0`); PROVED;
* `compatible_two_pow_eq_zero` — a family `Q_i = 2 Q_{i+1}` of `2^i`-torsion points killed by a
  fixed `a ≠ 0` vanishes; PROVED;
* `hGlob_zero_eq_zero` — `H⁰(ℚ_S, T) = 0`, from the finiteness of `E^h(ℚ)[2^∞]`; PROVED;
* `hReal_zero_torsionFree` — `H⁰(ℝ, T)` is torsion free; PROVED.

Kinds: definitions and PROVED.
-/

open CategoryTheory Limits HomologicalComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.CoefModules
open NumberField IsDedekindDomain Module

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

section Eval

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Type) [AddCommGroup N] [DistribMulAction G N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousAdd N] [ContinuousSMul G N]

/-- Evaluation of a continuous `0`-cochain. -/
def evX0 : (contCochains ℤ G N).X 0 →ₗ[ℤ] N where
  toFun c := (show contCochain ℤ G N 0 from c).1 (isEmptyElim : Fin 0 → G)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evX0_injective : Function.Injective (evX0 (G := G) N) := by
  intro c d h
  apply Subtype.ext
  funext y
  have hy : y = (isEmptyElim : Fin 0 → G) := Subsingleton.elim _ _
  subst hy
  exact h

/-- The isomorphism `Z⁰ ≅ H⁰` (no incoming differential in degree `0`). -/
abbrev iso0 : (contCochains ℤ G N).cycles 0 ≅ (contCochains ℤ G N).homology 0 :=
  (contCochains ℤ G N).isoHomologyπ 0 0 (by simp) (by simp)

/-- **`ev0 : H⁰(G, N) → N`**, the value of the unique representing `0`-cocycle. -/
def ev0 : (contCochains ℤ G N).homology 0 →ₗ[ℤ] N :=
  (evX0 N).comp (((contCochains ℤ G N).iCycles 0).hom.comp (iso0 N).inv.hom)

theorem ev0_injective : Function.Injective (ev0 (G := G) N) := by
  refine (evX0_injective N).comp ?_
  refine ((ModuleCat.mono_iff_injective ((contCochains ℤ G N).iCycles 0)).1 inferInstance).comp ?_
  exact iso_hom_injective (iso0 N).symm

theorem ev0_π (c : (contCochains ℤ G N).cycles 0) :
    ev0 N (((contCochains ℤ G N).homologyπ 0).hom c) =
      evX0 N (((contCochains ℤ G N).iCycles 0).hom c) := by
  change evX0 N (((contCochains ℤ G N).iCycles 0).hom ((iso0 N).inv.hom ((iso0 N).hom.hom c))) = _
  rw [iso_hom_inv_apply]

theorem ev0_natural {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {N' : Type} [AddCommGroup N'] [DistribMulAction H N'] [TopologicalSpace N'] [DiscreteTopology N']
    [ContinuousAdd N'] [ContinuousSMul H N'] (φ : H →ₜ* G) (f : N →ₗ[ℤ] N')
    (hf : ∀ (h : H) (m : N), f (φ h • m) = h • f m) (y : (contCochains ℤ G N).homology 0) :
    ev0 N' ((homologyMap (contCochainsMap φ f continuous_of_discreteTopology hf) 0).hom y) =
      f (ev0 N y) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((contCochains ℤ G N).homologyπ 0)).1
    inferInstance y
  rw [homologyMap_π_apply, ev0_π, ev0_π, iCycles_cyclesMap_apply]
  have key : ∀ (y : Fin 0 → G) (w : contCochain ℤ G N 0), w.1 y = w.1 isEmptyElim :=
    fun y w => congrArg w.1 (Subsingleton.elim _ _)
  exact congrArg f (key _ _)

theorem smul_ev0 (g : G) (y : (contCochains ℤ G N).homology 0) : g • ev0 N y = ev0 N y := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((contCochains ℤ G N).homologyπ 0)).1
    inferInstance y
  rw [ev0_π]
  set z := ((contCochains ℤ G N).iCycles 0).hom c
  have hz : ((contCochains ℤ G N).d 0 1).hom z = 0 := by
    change ((contCochains ℤ G N).iCycles 0 ≫ (contCochains ℤ G N).d 0 1).hom c = 0
    rw [iCycles_d]; rfl
  have h1 := congrArg (fun w => (show contCochain ℤ G N 1 from w).1 (fun _ : Fin 1 => g)) hz
  change (inhomogeneousCochains.d (rep ℤ G N) 0).hom
    (show contCochain ℤ G N 0 from z).1 (fun _ : Fin 1 => g) = 0 at h1
  rw [inhomogeneousCochains.d_hom_apply] at h1
  have key : ∀ y : Fin 0 → G, (show contCochain ℤ G N 0 from z).1 y = evX0 N z :=
    fun y => congrArg _ (Subsingleton.elim _ _)
  rw [Fin.sum_univ_one, key, key] at h1
  have hρ : ((rep ℤ G N).ρ g) (evX0 N z) = g • evX0 N z := rfl
  rw [hρ] at h1
  simp only [Fin.val_zero, zero_add, pow_one] at h1
  have h1' : g • evX0 N z + (-1 : ℤ) • evX0 N z = 0 := h1
  rw [neg_one_smul ℤ] at h1'
  have h2 : g • evX0 N z - evX0 N z = 0 := (sub_eq_add_neg _ _).trans h1'
  exact sub_eq_zero.mp h2

end Eval

/-! ### Compatible families of `2`-power torsion points -/

theorem compatible_two_pow_eq_zero {A : Type*} [AddCommGroup A] (Q : ℕ → A)
    (hQ : ∀ i, Q i = (2 : ℕ) • Q (i + 1)) (htors : ∀ i, (2 ^ i : ℕ) • Q i = 0)
    {a : ℕ} (ha : a ≠ 0) (hka : ∀ i, a • Q i = 0) (i : ℕ) : Q i = 0 := by
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hpow : ∀ j, Q i = (2 ^ j : ℕ) • Q (i + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [ih, hQ (i + j), smul_smul, ← pow_succ, add_assoc]
  have h1 : u • Q i = 0 := by
    rw [hpow k, smul_smul, mul_comm, hka]
  have hd : addOrderOf (Q i) ∣ Nat.gcd u (2 ^ i) :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero (htors i))
  have hcop : Nat.Coprime u (2 ^ i) := (Nat.coprime_two_right.2 hu).pow_right i
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
  have := addOrderOf_nsmul_eq_zero (Q i)
  rwa [hd, one_smul] at this

/-! ### The central degree-zero groups -/

section Central

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- The point of `E(ℚ_S)` underlying an element of the central module. -/
def cpt (i : ℕ) (m : posCM E fam hN x i) :
    (E.baseChange (KS ℚ (familyPlaces fam))).toAffine.Point :=
  ((centralCollapse E fam hN x i m : Lev ℚ (familyPlaces fam) E i) :
    (E.baseChange (KS ℚ (familyPlaces fam))).toAffine.Point)

theorem cpt_prec (i : ℕ) (m : posCM E fam hN x (i + 1)) :
    cpt E fam hN x i ((primTower E fam hN x).prec 0 i m) = (2 : ℕ) • cpt E fam hN x (i + 1) m := by
  have := centralCollapse_precMap E fam hN x i m
  exact (congrArg Subtype.val this).trans rfl

theorem cpt_two_pow (i : ℕ) (m : posCM E fam hN x i) : (2 ^ i : ℕ) • cpt E fam hN x i m = 0 := by
  have := (Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 (centralCollapse E fam hN x i m).2
  unfold cpt
  exact_mod_cast this

theorem cpt_injective (i : ℕ) : Function.Injective (cpt E fam hN x i) := fun _ _ h =>
  (centralCollapse E fam hN x i).injective (Subtype.ext h)

theorem cpt_nsmul (i n : ℕ) (m : posCM E fam hN x i) :
    cpt E fam hN x i (n • m) = n • cpt E fam hN x i m := by
  exact (congrArg Subtype.val (map_nsmul (centralCollapse E fam hN x i) n
    (show PrimMod E fam hN x 0 i from m))).trans rfl

theorem cpt_zero (i : ℕ) : cpt E fam hN x i 0 = 0 :=
  congrArg Subtype.val (map_zero (centralCollapse E fam hN x i))

/-- **`H⁰(ℝ, T)` is torsion free.** PROVED. -/
theorem hReal_zero_torsionFree (y : HReal E fam hN x 0) (n : ℕ) (hn : n ≠ 0)
    (hy : n • y = 0) : y = 0 := by
  let m : ∀ j, posCM E fam hN x j := fun j =>
    ev0 (G := GR) (((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).M 0 j) (y.1 j)
  have hm : ∀ j, m j = (primTower E fam hN x).prec 0 j (m (j + 1)) := fun j => by
    have := ev0_natural (G := GR) (H := GR)
      (((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).M 0 (j + 1))
      (N' := ((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).M 0 j)
      (ContinuousMonoidHom.id GR)
      (((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).prec 0 j)
      (fun g a =>
        ((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).prec_smul 0 j g a)
      (y.1 (j + 1))
    exact (congrArg _ (y.2 j).symm).trans this
  have hQ : ∀ j, cpt E fam hN x j (m j) = (2 : ℕ) • cpt E fam hN x (j + 1) (m (j + 1)) :=
    fun j => by rw [hm j, cpt_prec]
  have hka : ∀ j, n • cpt E fam hN x j (m j) = 0 := fun j => by
    rw [← cpt_nsmul]
    have : n • m j = 0 := by
      have h0 := congrArg (fun w : HReal E fam hN x 0 => ev0 (G := GR)
        (((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).M 0 j) (w.1 j)) hy
      change ev0 (G := GR) _ (n • y.1 j) = ev0 (G := GR) _ 0 at h0
      rw [map_nsmul, map_zero] at h0
      exact h0
    rw [this, cpt_zero]
  refine Subtype.ext (funext fun i => ?_)
  have hQi := compatible_two_pow_eq_zero (fun j => cpt E fam hN x j (m j)) hQ
    (fun j => cpt_two_pow E fam hN x j (m j)) hn hka i
  have hmi : m i = 0 := cpt_injective E fam hN x i (hQi.trans (cpt_zero E fam hN x i).symm)
  exact ev0_injective (G := GR)
    (((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))).M 0 i)
    (hmi.trans (map_zero _).symm)

theorem cpt_mem_H0D (i : ℕ) (m : posCM E fam hN x i)
    (hm : ∀ σ : GKS ℚ (familyPlaces fam), σ • m = m) : cpt E fam hN x i m ∈ H0D E fam hN x := by
  refine ⟨?_, ?_⟩
  · exact ⟨i, cpt_two_pow E fam hN x i m⟩
  · refine AddSubgroup.mem_iInf.2 fun σ => ?_
    change twAct E fam hN x σ (cpt E fam hN x i m) = cpt E fam hN x i m
    have h := centralCollapse_smul E fam hN x i σ (show PrimMod E fam hN x 0 i from m)
    rw [show (σ • (show PrimMod E fam hN x 0 i from m)) = m from hm σ] at h
    have h' := congrArg Subtype.val h
    exact h'.symm

/-- **`H⁰(ℚ_S, T) = 0`**: a compatible family of global invariants of the central modules is
zero, `E^h(ℚ)[2^∞]` being finite (it injects into `E^h(ℚ₂)[2^∞]`). PROVED. -/
theorem hGlob_zero_eq_zero [Finite (H0Dloc E fam hN x placeTwo)] (z : HGlob E fam hN x 0) :
    z = 0 := by
  let m : ∀ j, posCM E fam hN x j := fun j =>
    ev0 (G := GKS ℚ (familyPlaces fam)) ((primTower E fam hN x).M 0 j) (z.1 j)
  have hm : ∀ j, m j = (primTower E fam hN x).prec 0 j (m (j + 1)) := fun j => by
    have := ev0_natural (G := GKS ℚ (familyPlaces fam)) (H := GKS ℚ (familyPlaces fam))
      ((primTower E fam hN x).M 0 (j + 1))
      (N' := (primTower E fam hN x).M 0 j) (ContinuousMonoidHom.id _)
      ((primTower E fam hN x).prec 0 j)
      (fun g a => (primTower E fam hN x).prec_smul 0 j g a) (z.1 (j + 1))
    exact (congrArg _ (z.2 j).symm).trans this
  have hQ : ∀ j, cpt E fam hN x j (m j) = (2 : ℕ) • cpt E fam hN x (j + 1) (m (j + 1)) :=
    fun j => by rw [hm j, cpt_prec]
  have hmem : ∀ j, cpt E fam hN x j (m j) ∈ H0D E fam hN x := fun j =>
    cpt_mem_H0D E fam hN x j (m j)
      (fun σ => smul_ev0 (G := GKS ℚ (familyPlaces fam)) ((primTower E fam hN x).M 0 j) σ (z.1 j))
  have hka : ∀ j, Nat.card (H0D E fam hN x) • cpt E fam hN x j (m j) = 0 := fun j => by
    have := card_nsmul_eq_zero' (G := H0D E fam hN x) (x := ⟨_, hmem j⟩)
    exact congrArg Subtype.val this
  refine Subtype.ext (funext fun i => ?_)
  have hQi := compatible_two_pow_eq_zero (fun j => cpt E fam hN x j (m j)) hQ
    (fun j => cpt_two_pow E fam hN x j (m j)) Nat.card_pos.ne' hka i
  have hmi : m i = 0 := cpt_injective E fam hN x i (hQi.trans (cpt_zero E fam hN x i).symm)
  exact ev0_injective (G := GKS ℚ (familyPlaces fam)) ((primTower E fam hN x).M 0 i)
    (hmi.trans (map_zero _).symm)

end Central

end ZInQ.Manuscript.MsAppELengths
