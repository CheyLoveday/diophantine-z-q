import ZInQKernel.Contrib.OneProof.GaloisConcreteGS
import ZInQKernel.Contrib.OneProof.GaloisCentralAssembly
import ZInQKernel.Contrib.OneProof.FiniteGroupCohFinite
import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsFinite

/-! # Limit-level facts for the concrete tower `E[2ⁿ](K_S)` over `G_S`

Let `D = gsDataS S invv invR` (the Poitou–Tate data over `G_S = Gal(K_S/ℚ)`) and
`T = gsTowerS S E invv invR` (the tower `A n = E[2ⁿ](K_S)`, transition maps `P ↦ 2P`).
This file supplies the following fields of `GSTower.LimitFacts` and the bounds feeding them.

1. **`finiteCohReal_S`** — `D.FiniteCohReal`: the real decomposition group `HrealS S` is finite
   and discrete, so its cohomology with finite coefficients is finite (`ext_finite`).
2. **Real place.** Every `2`-torsion element of `E[2ⁿ](K_S)` lies in `E[2](K_S)`, which has
   `4` elements under the hypotheses of Milne's Proposition 8.1 (`natCard_twoTors_le`). With
   `#HrealS S = 2` (for `2 ∈ S`) and `finite_sysHR_succ` this gives **`finHR_S`**
   (`lim_n H¹(G_ℝ, A n)` finite) and **`finR_S`** (`lim_n H²(G_ℝ, A n)` finite).
3. **`torsFree_S`** — `lim_n H⁰(G_ℝ, A n)` has no `ℤ₂`-torsion: the inclusions
   `ι n : A n ⟶ A (n+1)` induce injective maps on `H⁰ = Ext⁰` (pullback preserves monomorphisms,
   and postcomposition with a monomorphism is injective on `Ext⁰`), and `u n ≫ ι n = 2`
   (`towerU_comp_towerI_add`), so `FinSys.torsion_eq_bot_of_two` applies.
4. **Local bound.** For a finite place `v = p ∈ S`, a point `P ∈ E(K_S)` fixed by the
   decomposition group `G_p` has coordinates whose images in `Ω_p = ℚ̄_p` (under the embedding
   `qbarEmb`) are fixed by `G_p` (`qbarEmb_locMapGen`), hence lie in `ℚ_p`
   (`InfiniteGalois.mem_range_algebraMap_iff_fixed`). This gives an injection
   `E[2ⁿ](K_S)^{G_p} ↪ E(ℚ_p)[2^∞]` (`locPt`, `locPt_injective`), and the target is finite by
   Milne ADT I Lemma 3.3 (`appEBd_localPrimary_finite`). Through a Weil pairing
   `e : A ≃ Hom(A, μ)` (equivariant), an equivariant map `φ : A → μ` corresponds to the point
   `e⁻¹ φ`, which is fixed by `G_p` (`homToFixed`); hence
   `#Hom_{G_p}(A n, μ) ≤ #E(ℚ_p)[2^∞]` uniformly in `n` (**`homLoc_card_bound`**), and with
   local duality in degree two `finite_sysHv_two` gives **`finLoc_S`**.
5. **Global bound** (**`H0_card_bound`**): `H⁰(G_S, A k) = Hom(ℤ, A k) ≃ A_k^{G_S}`, and the
   `G_S`-invariants are in particular fixed by the decomposition group at `2`, so
   `#H⁰(G_S, A k) ≤ #E(ℚ_2)[2^∞]` for every `k`.
-/

open CategoryTheory WeierstrassCurve ZInQ.Manuscript.RC.Even ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent Abelian

noncomputable section

namespace ZInQ.Contrib.GaloisPT

variable (S : Finset ℕ)
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)

/-! ## 1. Finite cohomology at the real place -/

/-- **`H^q(G_ℝ, A)` is finite for finite `A`**: the real decomposition group `HrealS S` is a
finite discrete group, so `Ext^q(ℤ, A)` is finite by dimension shifting (`ext_finite`). -/
theorem finiteCohReal_S : (gsDataS S invv invR).FiniteCohReal := by
  intro A hA q
  exact ext_finite (H := HrealS S) q _ hA.1

/-! ## 3. A limit of `H⁰(G_ℝ, −)` along doubling is torsion free -/

/-- **Torsion-freeness of `lim_n H⁰(G_ℝ, A n)`** for an abstract tower: if there are morphisms
`ι n : A n ⟶ A (n+1)` whose pullbacks to `G_ℝ` are monomorphisms and `u n ≫ ι n = 2`, then
the maps `ι n` induce injections on `H⁰ = Ext⁰` (postcomposition with a monomorphism) with
`ι n ∘ t n = 2`, and `FinSys.torsion_eq_bot_of_two` applies. -/
theorem GSTower.torsFree_of_double {D : GSData} (T : GSTower D) (h3 : D.FiniteCohReal)
    (ι : ∀ n, T.A n ⟶ T.A (n + 1)) (hι : ∀ n, Mono ((pullbackDisc D.φR).map (ι n)))
    (h : ∀ n, T.u n ≫ ι n = 𝟙 (T.A (n + 1)) + 𝟙 (T.A (n + 1))) :
    Submodule.torsion ℤ_[2] (T.sysHR 0 h3).L = ⊥ := by
  have key : ∀ n (y : Ext.{0} (trivialZDisc D.GR) ((pullbackDisc D.φR).obj (T.A (n + 1))) 0),
      extMap (trivialZDisc D.GR) 0 ((pullbackDisc D.φR).map (ι n))
        (extMap (trivialZDisc D.GR) 0 ((pullbackDisc D.φR).map (T.u n)) y) = 2 • y := by
    intro n y
    rw [← extMap_comp, ← Functor.map_comp, h, Functor.map_add, CategoryTheory.Functor.map_id,
      extMap_apply,
      Ext.mk₀_add, Ext.comp_add, Ext.comp_mk₀_id, two_nsmul]
  refine FinSys.torsion_eq_bot_of_two _
    (fun n => extMap (trivialZDisc D.GR) 0 ((pullbackDisc D.φR).map (ι n)))
    (fun n => ?_) (fun n y => key n y)
  have := hι n
  exact Ext.postcomp_mk₀_injective_of_mono _ _

/-! ## 2. The real place: bounded `2`-torsion -/

section Tower

attribute [local instance] ksDecEq

variable (E : WeierstrassCurve ℚ)

/-- **The `2`-torsion of `E[2ⁿ](K_S)` has at most four elements**: it is contained in
`E[2](K_S)`, of order `4` under the hypotheses of Milne's Proposition 8.1. -/
theorem natCard_twoTors_le [E.IsElliptic] (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ) :
    Nat.card {a : (towerA S E n).obj.V // 2 • a = 0} ≤ 4 := by
  let f : {a : (towerA S E n).obj.V // 2 • a = 0} → ellTorsion E (KS S) 1 := fun a =>
    ⟨((show ellTorsion E (KS S) n from a.1) : ellPoints E (KS S)), by
      have h0 : (2 : ℕ) • ((show ellTorsion E (KS S) n from a.1) : ellPoints E (KS S)) = 0 :=
        congrArg Subtype.val a.2
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul, pow_one]
      exact h0⟩
  have hf : Function.Injective f := fun a b hab => by
    have h1 : ((show ellTorsion E (KS S) n from a.1) : ellPoints E (KS S)) =
        ((show ellTorsion E (KS S) n from b.1) : ellPoints E (KS S)) :=
      congrArg (fun z : ellTorsion E (KS S) 1 => (z : ellPoints E (KS S))) hab
    have h2 : (show ellTorsion E (KS S) n from a.1) = (show ellTorsion E (KS S) n from b.1) :=
      Subtype.ext h1
    exact Subtype.ext h2
  calc Nat.card {a : (towerA S E n).obj.V // 2 • a = 0}
      ≤ Nat.card (ellTorsion E (KS S) 1) := Nat.card_le_card_of_injective f hf
    _ = 4 := by
      have := natCard_towerA S E hM W hW h2 hgood 1
      rw [pow_one] at this
      exact this

/-- **`lim_n H¹(G_ℝ, E[2ⁿ](K_S))` is finite.** -/
theorem finHR_S [E.IsElliptic] (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (h3 : (gsDataS S invv invR).FiniteCohReal) :
    Finite ((gsTowerS S E invv invR).sysHR 1 h3).L := by
  have : DiscreteTopology (gsDataS S invv invR).GR := hrealS_discreteTopology S
  have hR : Nat.card (gsDataS S invv invR).GR = 2 := natCard_hrealS S h2
  have hB : ∃ B : ℕ, ∀ n, Nat.card {a : ((gsTowerS S E invv invR).A n).obj.V // 2 • a = 0} ≤ B :=
    ⟨4, natCard_twoTors_le S E hM W hW h2 hgood⟩
  exact GSTower.finite_sysHR_succ _ h3 hR hB 0

/-- **`lim_n H²(G_ℝ, E[2ⁿ](K_S))` is finite.** -/
theorem finR_S [E.IsElliptic] (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (h3 : (gsDataS S invv invR).FiniteCohReal) :
    Finite ((gsTowerS S E invv invR).sysHR 2 h3).L := by
  have : DiscreteTopology (gsDataS S invv invR).GR := hrealS_discreteTopology S
  have hR : Nat.card (gsDataS S invv invR).GR = 2 := natCard_hrealS S h2
  have hB : ∃ B : ℕ, ∀ n, Nat.card {a : ((gsTowerS S E invv invR).A n).obj.V // 2 • a = 0} ≤ B :=
    ⟨4, natCard_twoTors_le S E hM W hW h2 hgood⟩
  exact GSTower.finite_sysHR_succ _ h3 hR hB 1

/-! ## 3'. Doubling on the concrete tower -/

/-- **`u n ≫ ι n = 2`**: doubling followed by the inclusion is multiplication by `2` on
`E[2ⁿ⁺¹](K_S)`. -/
theorem towerU_comp_towerI_add (n : ℕ) :
    towerU S E n ≫ towerI S E n = 𝟙 (towerA S E (n + 1)) + 𝟙 (towerA S E (n + 1)) := by
  refine tower_hom_ext S E fun P => ?_
  change (2 : ℤ) • (P : ellPoints E (KS S)) =
    ((P + P : ellTorsion E (KS S) (n + 1)) : ellPoints E (KS S))
  rw [two_zsmul]
  rfl

/-- **`lim_n H⁰(G_ℝ, E[2ⁿ](K_S))` has no `ℤ₂`-torsion.** -/
theorem torsFree_S [E.IsElliptic] (h3 : (gsDataS S invv invR).FiniteCohReal) :
    Submodule.torsion ℤ_[2] ((gsTowerS S E invv invR).sysHR 0 h3).L = ⊥ :=
  GSTower.torsFree_of_double _ h3 (fun n => towerI S E n)
    (fun n => discMod_mono_of_injective _ (towerInclLe_injective S E (Nat.le_succ n)))
    (fun n => towerU_comp_towerI_add S E n)

/-! ## 4. Points fixed by a decomposition group -/

section Local

variable (p : ℕ) [Fact p.Prime]

/-- The `ℚ`-embedding `K_S → Ω_p = ℚ̄_p`: inclusion into `ℚ̄` followed by `qbarEmb`. -/
def ksToOmega : KS S →ₐ[ℚ] Ωp p := (qbarEmb (Ωp p)).comp (KS S).val

/-- `ℚ_p → Ω_p` as a `ℚ`-algebra map. -/
def qpToOmega : ℚ_[p] →ₐ[ℚ] Ωp p :=
  { toRingHom := algebraMap ℚ_[p] (Ωp p)
    commutes' := fun q => by
      change algebraMap ℚ_[p] (Ωp p) (algebraMap ℚ ℚ_[p] q) = algebraMap ℚ (Ωp p) q
      rw [eq_ratCast (algebraMap ℚ ℚ_[p]), map_ratCast, eq_ratCast] }

/-- `G_p`-equivariance of `K_S → Ω_p`: `ι (σ' x) = σ (ι x)` for the image `σ'` of `σ ∈ G_p`. -/
lemma ksToOmega_locMap (g : Gp p) (x : KS S) :
    ksToOmega S p (locMap S p g x) = g (ksToOmega S p x) :=
  qbarEmb_locMapGen ℚ_[p] (Ωp p) S g x

open Classical in
/-- **A point of `E(K_S)` fixed by `G_p` is defined over `ℚ_p`**: its image in `E(Ω_p)` comes
from `E(ℚ_p)`. -/
theorem exists_local_point (P : ellPoints E (KS S)) (hP : ∀ g : Gp p, locMap S p g • P = P) :
    ∃ c : (Affine.baseChange E ℚ_[p]).Point,
      Affine.Point.map (W' := E) (qpToOmega p) c = Affine.Point.map (W' := E) (ksToOmega S p) P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, by rw [map_zero]; rfl⟩
  · have hfix : ∀ g : Gp p, locMap S p g x = x ∧ locMap S p g y = y := fun g => by
      obtain ⟨h', hσ⟩ := ell_smul_some E (KS S) (locMap S p g) h
      have := (hσ.symm.trans (hP g))
      simp only [Affine.Point.some.injEq] at this
      exact this
    have hX : ∀ g : Gp p, g (ksToOmega S p x) = ksToOmega S p x := fun g => by
      rw [← ksToOmega_locMap, (hfix g).1]
    have hY : ∀ g : Gp p, g (ksToOmega S p y) = ksToOmega S p y := fun g => by
      rw [← ksToOmega_locMap, (hfix g).2]
    obtain ⟨cX, hcX⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) _).mpr hX
    obtain ⟨cY, hcY⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) _).mpr hY
    have hns := (E.toAffine.baseChange_nonsingular (f := ksToOmega S p)
      (ksToOmega S p).toRingHom.injective x y).mpr h
    have hcX' : qpToOmega p cX = ksToOmega S p x := hcX
    have hcY' : qpToOmega p cY = ksToOmega S p y := hcY
    rw [← hcX', ← hcY'] at hns
    have hns' := (E.toAffine.baseChange_nonsingular (f := qpToOmega p)
      (qpToOmega p).toRingHom.injective cX cY).mp hns
    refine ⟨Affine.Point.some cX cY hns', ?_⟩
    rw [Affine.Point.map_some, Affine.Point.map_some]
    simp only [Affine.Point.some.injEq]
    exact ⟨hcX', hcY'⟩

/-- The points of `E[2ⁿ](K_S)` fixed by the decomposition group `G_p`. -/
abbrev FixedPts (n : ℕ) : Type :=
  {a : ellTorsion E (KS S) n // ∀ g : Gp p, ksGalTors S E n (locMap S p g) a = a}

open Classical in
/-- **The local point** in `E(ℚ_p)` of a `G_p`-fixed point of `E[2ⁿ](K_S)`. -/
def locPt {n : ℕ} (a : FixedPts S E p n) : (Affine.baseChange E ℚ_[p]).Point :=
  (exists_local_point S E p (a.1 : ellPoints E (KS S))
    (fun g => congrArg Subtype.val (a.2 g))).choose

open Classical in
lemma locPt_spec {n : ℕ} (a : FixedPts S E p n) :
    Affine.Point.map (W' := E) (qpToOmega p) (locPt S E p a) =
      Affine.Point.map (W' := E) (ksToOmega S p) (a.1 : ellPoints E (KS S)) :=
  (exists_local_point S E p (a.1 : ellPoints E (KS S))
    (fun g => congrArg Subtype.val (a.2 g))).choose_spec

open Classical in
/-- The local point of a `2ⁿ`-torsion point lies in the `2`-primary part of `E(ℚ_p)`. -/
lemma locPt_mem {n : ℕ} (a : FixedPts S E p n) :
    locPt S E p a ∈ AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[p]).Point 2 := by
  refine AddCommGroup.mem_primaryComponent.mpr ⟨n, ?_⟩
  apply Affine.Point.map_injective (W' := E) (f := qpToOmega p)
  rw [map_nsmul, locPt_spec, ← map_nsmul, map_zero]
  have h0 := (Submodule.mem_torsionBy_iff _ _).mp (a.1 : ellTorsion E (KS S) n).2
  rw [natCast_zsmul] at h0
  rw [h0, map_zero]

open Classical in
/-- **`E[2ⁿ](K_S)^{G_p} ↪ E(ℚ_p)[2^∞]`.** -/
def locPrim {n : ℕ} (a : FixedPts S E p n) :
    AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[p]).Point 2 :=
  ⟨locPt S E p a, locPt_mem S E p a⟩

open Classical in
theorem locPrim_injective (n : ℕ) : Function.Injective (locPrim S E p (n := n)) := by
  intro a b hab
  have h := congrArg (fun z => Affine.Point.map (W' := E) (qpToOmega p) (z.1)) hab
  simp only [locPrim, locPt_spec] at h
  exact Subtype.ext (Subtype.ext (Affine.Point.map_injective _ h))

open Classical in
/-- **`#E[2ⁿ](K_S)^{G_p} ≤ #E(ℚ_p)[2^∞]`**, the latter finite by Milne ADT I Lemma 3.3. -/
theorem natCard_fixedPts_le [E.IsElliptic] (hM : MilneADT_I_3_3 p) (n : ℕ) :
    Nat.card (FixedPts S E p n) ≤
      Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[p]).Point 2) := by
  have := appEBd_localPrimary_finite E E.isUnit_Δ.ne_zero p hM
  exact Nat.card_le_card_of_injective _ (locPrim_injective S E p n)

end Local

/-! ## 4'. Equivariant maps to `μ` through the Weil pairing -/

/-- **An equivariant map `φ : A n → μ` gives a `G_p`-fixed point** `e⁻¹ φ` through a Weil
pairing `e : A n ≃ Hom(A n, μ)`. For `σ` the image of `g ∈ G_p`,
`e(σ x)(y) = σ e(x)(σ⁻¹ y) = σ φ(σ⁻¹ y) = φ(y) = e(x)(y)`, so `σ x = x` by injectivity of `e`. -/
theorem homToFixed_spec (v : placesS S) (n : ℕ)
    (e : (towerA S E n).obj.V →+ ((towerA S E n).obj.V →+ (μS S).obj.V))
    (hbij : Function.Bijective e)
    (hequiv : ∀ (g : GS S) (x y : (towerA S E n).obj.V),
      e (((towerA S E n).obj.ρ g).asHom.hom x) (((towerA S E n).obj.ρ g).asHom.hom y) =
        ((μS S).obj.ρ g).asHom.hom (e x y))
    (φ : (pullbackDisc (φvS S v)).obj (towerA S E n) ⟶ (pullbackDisc (φvS S v)).obj (μS S))
    (g : GvS S v) :
    ksGalTors S E n (locMap S v.1 g) ((Equiv.ofBijective e hbij).symm φ.hom.hom.hom) =
      (Equiv.ofBijective e hbij).symm φ.hom.hom.hom := by
  set x := (Equiv.ofBijective e hbij).symm φ.hom.hom.hom with hx
  have hex : e x = φ.hom.hom.hom := (Equiv.ofBijective e hbij).apply_symm_apply _
  set σ : GS S := locMap S v.1 g
  apply hbij.1
  ext y
  have hy : y = ((towerA S E n).obj.ρ σ).asHom.hom (((towerA S E n).obj.ρ σ⁻¹).asHom.hom y) := by
    rw [← rho_mul_apply, mul_inv_cancel, rho_one_apply]
  change e (((towerA S E n).obj.ρ σ).asHom.hom x) y = e x y
  conv_lhs => rw [hy]
  rw [hequiv, hex]
  have hφ := hom_ρ_apply φ.hom g (((towerA S E n).obj.ρ σ⁻¹).asHom.hom y)
  change φ.hom.hom.hom (((towerA S E n).obj.ρ σ).asHom.hom
      (((towerA S E n).obj.ρ σ⁻¹).asHom.hom y)) =
    ((μS S).obj.ρ σ).asHom.hom (φ.hom.hom.hom (((towerA S E n).obj.ρ σ⁻¹).asHom.hom y)) at hφ
  exact hφ.symm.trans (congrArg (fun z : (towerA S E n).obj.V => φ.hom.hom.hom z) hy.symm)

/-- The map `Hom_{G_p}(A n, μ) → E[2ⁿ](K_S)^{G_p}`, `φ ↦ e⁻¹ φ`. -/
def homToFixed (v : placesS S) (n : ℕ)
    (e : (towerA S E n).obj.V →+ ((towerA S E n).obj.V →+ (μS S).obj.V))
    (hbij : Function.Bijective e)
    (hequiv : ∀ (g : GS S) (x y : (towerA S E n).obj.V),
      e (((towerA S E n).obj.ρ g).asHom.hom x) (((towerA S E n).obj.ρ g).asHom.hom y) =
        ((μS S).obj.ρ g).asHom.hom (e x y))
    (φ : (pullbackDisc (φvS S v)).obj (towerA S E n) ⟶ (pullbackDisc (φvS S v)).obj (μS S)) :
    FixedPts S E v.1 n :=
  ⟨(Equiv.ofBijective e hbij).symm φ.hom.hom.hom, homToFixed_spec S E v n e hbij hequiv φ⟩

theorem homToFixed_injective (v : placesS S) (n : ℕ)
    (e : (towerA S E n).obj.V →+ ((towerA S E n).obj.V →+ (μS S).obj.V))
    (hbij : Function.Bijective e)
    (hequiv : ∀ (g : GS S) (x y : (towerA S E n).obj.V),
      e (((towerA S E n).obj.ρ g).asHom.hom x) (((towerA S E n).obj.ρ g).asHom.hom y) =
        ((μS S).obj.ρ g).asHom.hom (e x y)) :
    Function.Injective (homToFixed S E v n e hbij hequiv) := by
  intro φ ψ h
  have h0 : (homToFixed S E v n e hbij hequiv φ).1 = (homToFixed S E v n e hbij hequiv ψ).1 :=
    congrArg Subtype.val h
  have h1 := (Equiv.ofBijective e hbij).symm.injective h0
  apply DiscMod.hom_ext
  intro a
  exact DFunLike.congr_fun h1 a

/-- **Uniform local bound**: `#Hom_{G_v}(E[2ⁿ](K_S), μ) ≤ #E(ℚ_v)[2^∞]` for all `n`, given
Weil pairings on the tower and Milne ADT I Lemma 3.3 at `v`. -/
theorem homLoc_card_bound [E.IsElliptic] (hW : ∀ n, WeilPairing (towerA S E n) (μS S))
    (hM3 : ∀ v : placesS S, MilneADT_I_3_3 v.1) (v : placesS S) :
    ∃ B : ℕ, ∀ n, Nat.card ((pullbackDisc (φvS S v)).obj (towerA S E n) ⟶
      (pullbackDisc (φvS S v)).obj (μS S)) ≤ B := by
  classical
  have := appEBd_localPrimary_finite E E.isUnit_Δ.ne_zero v.1 (hM3 v)
  refine ⟨Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[v.1]).Point 2),
    fun n => ?_⟩
  obtain ⟨e, hbij, hequiv⟩ := hW n
  have : Finite (FixedPts S E v.1 n) :=
    Finite.of_injective _ (locPrim_injective S E v.1 n)
  exact (Nat.card_le_card_of_injective _ (homToFixed_injective S E v n e hbij hequiv)).trans
    (natCard_fixedPts_le S E v.1 (hM3 v) n)

/-- **`lim_n ∏_v H²(G_v, E[2ⁿ](K_S))` is finite**, given local duality in degree two at every
finite place, Weil pairings on the tower and Milne ADT I Lemma 3.3 at every finite place. -/
theorem finLoc_S [E.IsElliptic] (hloc : (gsDataS S invv invR).FiniteCohLocal)
    (hLD : ∀ v, (gsDataS S invv invR).LocalDualityH2 v)
    (hW : ∀ n, WeilPairing (towerA S E n) (μS S))
    (hM3 : ∀ v : placesS S, MilneADT_I_3_3 v.1) :
    Finite ((gsTowerS S E invv invR).sysHv 2 hloc).L :=
  GSTower.finite_sysHv_two _ hloc (μS_fin S) hLD (homLoc_card_bound S E hW hM3)

/-! ## 5. The global bound on `H⁰` -/

/-- **`#H⁰(G_S, E[2ᵏ](K_S)) ≤ #E(ℚ₂)[2^∞]` for all `k`**: `H⁰ = Hom(ℤ, A k) ≃ A_k^{G_S}`, and a
`G_S`-invariant point is fixed by the decomposition group at `2`. -/
theorem H0_card_bound [E.IsElliptic] (h2 : 2 ∈ S) (hM3 : ∀ v : placesS S, MilneADT_I_3_3 v.1) :
    ∃ B : ℕ, ∀ k, Nat.card ((gsDataS S invv invR).H 0 ((gsTowerS S E invv invR).A k)) ≤ B := by
  classical
  let v₀ : placesS S := ⟨2, h2, Nat.prime_two⟩
  have := appEBd_localPrimary_finite E E.isUnit_Δ.ne_zero v₀.1 (hM3 v₀)
  refine ⟨Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[v₀.1]).Point 2),
    fun k => ?_⟩
  let e₀ : Ext.{0} (trivialZDisc (GS S)) (towerA S E k) 0 ≃ (trivialZDisc (GS S) ⟶ towerA S E k) :=
    Ext.homEquiv₀
  let e₁ := homTrivialEquivInvariants (G := GS S) (show DiscreteGMod (GS S) from towerA S E k)
  let f : Ext.{0} (trivialZDisc (GS S)) (towerA S E k) 0 → FixedPts S E v₀.1 k := fun x =>
    ⟨(e₁ (e₀ x)).1, fun g => (e₁ (e₀ x)).2 (locMap S v₀.1 g) (Subgroup.mem_top _)⟩
  have hf : Function.Injective f := fun x y h =>
    e₀.injective (e₁.injective (Subtype.ext
      (congrArg (fun z : FixedPts S E v₀.1 k => (z.1 : ellTorsion E (KS S) k)) h)))
  have : Finite (FixedPts S E v₀.1 k) :=
    Finite.of_injective _ (locPrim_injective S E v₀.1 k)
  exact (Nat.card_le_card_of_injective f hf).trans (natCard_fixedPts_le S E v₀.1 (hM3 v₀) k)

end Tower

end ZInQ.Contrib.GaloisPT
