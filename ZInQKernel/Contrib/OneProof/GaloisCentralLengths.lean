import ZInQKernel.Contrib.OneProof.GaloisCentralConcrete

/-! # The lengths `G`, `g`, `r₁` of the central length input for `E/ℚ`

Let `C = centralLengthE …` be the held-free central length input for an elliptic curve `E/ℚ`
over `G_S = Gal(K_S/ℚ)`, with the tower `A_n = E[2ⁿ](K_S)` (transitions `P ↦ 2P`), under the
hypotheses of `centralLengthE`. Its naturals are lengths of limits: `G` of
`lim_n ∏_v H²(G_v, A_n)`, `g` of the torsion of `lim_n H¹(G_S, A_n)`, `r₁` of
`lim_n H¹(G_ℝ, A_n)` (`centralLengthE_G`, `centralLengthE_g`, `centralLengthE_r₁`).

* **`centralLengthE_G_eq`** (and `centralLengthE_G_eq_sum_S` when every element of `S` is
  prime): `G = Σ_{v = p ∈ S prime} g_p` with `g_p = log₂ #E(ℚ_p)[2^∞]`
  (`appEBdLocalTorsLen`), given `cd₂ G_v ≤ 2` at every finite place (`TopDegreeVanishing`,
  NSW (7.1.8)(i)). Route, at a finite place `v = p`:
  (a) `0 → A_1 → A_{n+1} → A_n → 0` is short exact, pullback to `G_v` is exact, and
      `H³(G_v, A_1) = 0`, so the transitions `H²(G_v, A_{n+1}) → H²(G_v, A_n)` are surjective;
  (b) `#H²(G_v, A_n) = #Hom_{G_v}(A_n, μ)` (local duality in degree two, a finite group and its
      dual have the same order) `= #A_n^{G_v}` (the Weil pairing matches equivariant maps
      with invariants) `= #E(ℚ_p)[2^∞]` for `n ≥ #E(ℚ_p)[2^∞]` (`E[2ⁿ](K_S) → E[2ⁿ](Ω_p)` is a
      bijection of sets of `4ⁿ` elements, and a point of `E(Ω_p)` defined over `ℚ_p` is fixed
      by `G_p`);
  (c), (d) the product system has surjective transitions and eventually constant order
      `∏_v #E(ℚ_v)[2^∞]`, so its limit has this order, and the length is `log₂` of the order.
  No naturality of local duality is used: only cardinalities.
* **`centralLengthE_g_eq`**: `g = log₂ #E(ℚ)[2^∞]`. The torsion of `lim_n H¹(G_S, A_n)` has the
  order of `H⁰(G_S, A_n)` for large `n` (`torsion_finite_card`), `H⁰(G_S, A_n) = A_n^{G_S}`, and
  a point of `E(K_S)` fixed by `G_S` is rational (the fixed field of `Gal(K_S/ℚ)` is `ℚ`), so
  `A_n^{G_S} ≃ E(ℚ)[2^∞]` for `n ≥ #E(ℚ)[2^∞]` (finite: it embeds into `E(ℚ₂)[2^∞]`).
* **`centralLengthE_r₁_le`**: `r₁ ≤ 2`, since `#H¹(G_ℝ, A_n) ≤ #A_n[2] ≤ 4` and a limit of
  groups of order at most `4` has at most `4` elements.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even WeierstrassCurve

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

variable (S : Finset ℕ)
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
  (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
  (hM3 : ∀ v : placesS S, MilneADT_I_3_3 v.1)
  (hWP : ∀ n, WeilPairing (towerA S E n) (μS S))
  (h1 : (gsDataS S invv invR).FiniteCohGS) (hloc : (gsDataS S invv invR).FiniteCohLocal)
  (hPT : (gsDataS S invv invR).PoitouTate410b)
  (hLD : ∀ v, (gsDataS S invv invR).LocalDualityH2 v)
  (e : ∀ n, (gsDataS S invv invR).Sha 2 ((gsTowerS S E invv invR).A n) ≃+
    ((gsDataS S invv invR).Sha 1 (dualTwo ((gsTowerS S E invv invR).A n)
      ((gsTowerS S E invv invR).hA n).1 (gsDataS S invv invR).μ) →+ Λ₂))
  (he : (gsDataS S invv invR).ShaPairingNatural (gsTowerS S E invv invR).A
    (gsTowerS S E invv invR).hA (gsTowerS S E invv invR).u e)
  (LC : (gsTowerS S E invv invR).LocalConds)
  (fin₂ : Finite ((gsTowerS S E invv invR).sysSd h1 (μS_fin S) LC).L)

/-! ## The three lengths as lengths of limits -/

/-- `G` is the length of `lim_n ∏_v H²(G_v, A_n)`. -/
theorem centralLengthE_G :
    (centralLengthE S invv invR E hM W hW h2 hgood hM3 hWP h1 hloc hPT hLD e he LC fin₂).G =
      flen ((gsTowerS S E invv invR).sysHv 2 hloc).L := rfl

/-- `g` is the length of the torsion of `lim_n H¹(G_S, A_n)`. -/
theorem centralLengthE_g :
    (centralLengthE S invv invR E hM W hW h2 hgood hM3 hWP h1 hloc hPT hLD e he LC fin₂).g =
      flen (Submodule.torsion ℤ_[2] ((gsTowerS S E invv invR).sysH 1 h1).L) := rfl

/-- `r₁` is the length of `lim_n H¹(G_ℝ, A_n)`. -/
theorem centralLengthE_r₁ :
    (centralLengthE S invv invR E hM W hW h2 hgood hM3 hWP h1 hloc hPT hLD e he LC fin₂).r₁ =
      flen ((gsTowerS S E invv invR).sysHR 1 (finiteCohReal_S S invv invR)).L := rfl

/-! ## `r₁ ≤ 2` -/

include hM W hW h2 hgood in
/-- **`#lim_n H¹(G_ℝ, A_n) ≤ 4`**: each level has `#H¹(G_ℝ, A_n) ≤ #A_n[2] ≤ 4`, since `G_ℝ`
has order two and `A_n[2] ⊆ E[2](K_S)`; a limit of finite groups of order at most `4` has at
most `4` elements. -/
theorem natCard_limHR1_le :
    Nat.card ((gsTowerS S E invv invR).sysHR 1 (finiteCohReal_S S invv invR)).L ≤ 4 := by
  have : DiscreteTopology (gsDataS S invv invR).GR := hrealS_discreteTopology S
  have hR : Nat.card (gsDataS S invv invR).GR = 2 := natCard_hrealS S h2
  refine invLim_natCard_le ((gsTowerS S E invv invR).sysHR 1 (finiteCohReal_S S invv invR)).fin
    (fun n => ?_)
  exact (ext_succ_card_le_two_torsion hR 0
    ((pullbackDisc (gsDataS S invv invR).φR).obj ((gsTowerS S E invv invR).A n))
    ((gsTowerS S E invv invR).hA n).1).trans (natCard_twoTors_le S E hM W hW h2 hgood n)

include hM W hW h2 hgood in
/-- **`r₁ ≤ 2`**: `r₁` is the length of the finite `ℤ₂`-module `lim_n H¹(G_ℝ, A_n)`, which is
`log₂` of its order, and the order is at most `4`. -/
theorem centralLengthE_r₁_le :
    (centralLengthE S invv invR E hM W hW h2 hgood hM3 hWP h1 hloc hPT hLD e he LC fin₂).r₁ ≤
      2 := by
  rw [centralLengthE_r₁]
  have := finHR_S S invv invR E hM W hW h2 hgood (finiteCohReal_S S invv invR)
  rw [flen_eq_log]
  calc Nat.log 2 (Nat.card ((gsTowerS S E invv invR).sysHR 1 (finiteCohReal_S S invv invR)).L)
      ≤ Nat.log 2 (2 ^ 2) :=
        Nat.log_mono_right ((natCard_limHR1_le S invv invR E hM W hW h2 hgood).trans
          (by norm_num))
    _ = 2 := Nat.log_pow (by norm_num) 2

/-! ## `g = log₂ #E(ℚ)[2^∞]` -/

/-- A finite group of `2`-primary elements is killed by `2 ^ #G`: the order of an element is a
power `2 ^ j` dividing `#G`, so `j < 2 ^ j ≤ #G`. -/
lemma primary_nsmul_card_eq_zero {G : Type} [AddCommGroup G]
    [Finite (AddCommGroup.primaryComponent G 2)] {c : G}
    (hc : c ∈ AddCommGroup.primaryComponent G 2) :
    (2 ^ Nat.card (AddCommGroup.primaryComponent G 2) : ℕ) • c = 0 := by
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hc
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero hk)
  have hdvd : 2 ^ j ∣ Nat.card (AddCommGroup.primaryComponent G 2) := by
    have h := addOrderOf_dvd_natCard (⟨c, hc⟩ : AddCommGroup.primaryComponent G 2)
    rw [← AddSubgroup.addOrderOf_coe] at h
    rw [← hj]
    exact h
  have hle : j ≤ Nat.card (AddCommGroup.primaryComponent G 2) :=
    (Nat.lt_two_pow_self.trans_le (Nat.le_of_dvd Nat.card_pos hdvd)).le
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add, mul_nsmul, ← hj, addOrderOf_nsmul_eq_zero, nsmul_zero]

section Global

attribute [local instance] ksDecEq

/-- The embedding `ℚ → K_S`. -/
def ratToKS : ℚ →ₐ[ℚ] KS S := Algebra.ofId ℚ (KS S)

omit [E.IsElliptic] in
/-- **A point of `E(K_S)` fixed by `G_S` is rational**: its coordinates are fixed by
`Gal(K_S/ℚ)`, hence lie in `ℚ` (`K_S/ℚ` is Galois). -/
theorem exists_rat_point (P : ellPoints E (KS S)) (hP : ∀ σ : GS S, σ • P = P) :
    ∃ c : (Affine.baseChange E ℚ).Point, Affine.Point.map (W' := E) (ratToKS S) c = P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · have hfix : ∀ σ : GS S, σ x = x ∧ σ y = y := fun σ => by
      obtain ⟨h', hσ⟩ := ell_smul_some E (KS S) σ h
      have := hσ.symm.trans (hP σ)
      simp only [Affine.Point.some.injEq] at this
      exact this
    obtain ⟨cX, hcX⟩ :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr fun σ => (hfix σ).1
    obtain ⟨cY, hcY⟩ :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) y).mpr fun σ => (hfix σ).2
    have hcX' : ratToKS S cX = x := hcX
    have hcY' : ratToKS S cY = y := hcY
    have hns := h
    rw [← hcX', ← hcY'] at hns
    have hns' := (E.toAffine.baseChange_nonsingular (f := ratToKS S)
      (ratToKS S).toRingHom.injective cX cY).mp hns
    refine ⟨Affine.Point.some cX cY hns', ?_⟩
    rw [Affine.Point.map_some]
    simp only [Affine.Point.some.injEq]
    exact ⟨hcX', hcY'⟩

omit [E.IsElliptic] in
/-- A rational point is fixed by `G_S`. -/
lemma smul_map_ratToKS (σ : GS S) (c : (Affine.baseChange E ℚ).Point) :
    σ • Affine.Point.map (W' := E) (ratToKS S) c = Affine.Point.map (W' := E) (ratToKS S) c := by
  change Affine.Point.map (W' := E) σ.toAlgHom (Affine.Point.map (W' := E) (ratToKS S) c) = _
  rw [Affine.Point.map_map]
  exact congrArg (fun f => Affine.Point.map (W' := E) f c) (Subsingleton.elim _ _)

/-- The points of `E[2ⁿ](K_S)` fixed by `G_S`. -/
abbrev GFix (n : ℕ) : Type :=
  {a : ellTorsion E (KS S) n // ∀ σ : GS S, ksGalTors S E n σ a = a}

/-- **`#H⁰(G_S, A_n) = #A_n^{G_S}`**: `H⁰ = Ext⁰(ℤ, A_n) = Hom(ℤ, A_n) = A_n^{G_S}`. -/
theorem natCard_H0_eq_GFix (n : ℕ) :
    Nat.card ((gsDataS S invv invR).H 0 ((gsTowerS S E invv invR).A n)) =
      Nat.card (GFix S E n) := by
  let e₀ : Ext.{0} (trivialZDisc (GS S)) (towerA S E n) 0 ≃
      (trivialZDisc (GS S) ⟶ towerA S E n) := Ext.homEquiv₀
  let e₁ := homTrivialEquivInvariants (G := GS S) (show DiscreteGMod (GS S) from towerA S E n)
  let e₂ : ↥(invariants (towerA S E n).obj ⊤) ≃ GFix S E n :=
    { toFun := fun a => ⟨a.1, fun σ => a.2 σ (Subgroup.mem_top σ)⟩
      invFun := fun a => ⟨a.1, fun σ _ => a.2 σ⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr (e₀.trans (e₁.toEquiv.trans e₂))

open Classical in
/-- `E(ℚ)[2^∞]` is finite: it embeds into `E(ℚ₂)[2^∞]`, finite by Milne ADT I Lemma 3.3. -/
theorem ratPrimary_finite (hM2 : MilneADT_I_3_3 2) :
    Finite (AddCommGroup.primaryComponent (Affine.baseChange E ℚ).Point 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := appEBd_localPrimary_finite E E.isUnit_Δ.ne_zero 2 hM2
  let f : AddCommGroup.primaryComponent (Affine.baseChange E ℚ).Point 2 →
      AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[2]).Point 2 := fun c =>
    ⟨Affine.Point.map (W' := E) (Algebra.ofId ℚ ℚ_[2]) c, by
      obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp c.2
      exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
  refine Finite.of_injective f fun a b hab => Subtype.ext ?_
  have h : Affine.Point.map (W' := E) (Algebra.ofId ℚ ℚ_[2]) (a : (Affine.baseChange E ℚ).Point) =
      Affine.Point.map (W' := E) (Algebra.ofId ℚ ℚ_[2]) (b : (Affine.baseChange E ℚ).Point) :=
    congrArg Subtype.val hab
  exact Affine.Point.map_injective _ h

omit [E.IsElliptic] in
/-- **`E[2ⁿ](K_S)^{G_S} ≃ E(ℚ)[2^∞]` for `n ≥ #E(ℚ)[2^∞]`**: a rational `2`-primary point is
killed by `2ⁿ` and fixed by `G_S`; conversely a `G_S`-fixed point is rational
(`exists_rat_point`). -/
theorem natCard_GFix_eq [Finite (AddCommGroup.primaryComponent (Affine.baseChange E ℚ).Point 2)]
    (n : ℕ) (hn : Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ).Point 2) ≤ n) :
    Nat.card (GFix S E n) =
      Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ).Point 2) := by
  symm
  have hkill : ∀ c : AddCommGroup.primaryComponent (Affine.baseChange E ℚ).Point 2,
      (2 ^ n : ℕ) • (c : (Affine.baseChange E ℚ).Point) = 0 := fun c => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    rw [hd, pow_add, mul_nsmul, primary_nsmul_card_eq_zero c.2, nsmul_zero]
  let f : AddCommGroup.primaryComponent (Affine.baseChange E ℚ).Point 2 → GFix S E n := fun c =>
    ⟨⟨Affine.Point.map (W' := E) (ratToKS S) c, by
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← map_nsmul, hkill c, map_zero]⟩,
      fun σ => Subtype.ext (smul_map_ratToKS S E σ c)⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun a b hab => ?_, fun a => ?_⟩)
  · have h := congrArg (fun z : GFix S E n => ((z.1 : ellTorsion E (KS S) n) :
      ellPoints E (KS S))) hab
    exact Subtype.ext (Affine.Point.map_injective _ h)
  · obtain ⟨c, hc⟩ := exists_rat_point S E ((a.1 : ellTorsion E (KS S) n) : ellPoints E (KS S))
      (fun σ => congrArg Subtype.val (a.2 σ))
    have hmem : c ∈ AddCommGroup.primaryComponent (Affine.baseChange E ℚ).Point 2 := by
      refine AddCommGroup.mem_primaryComponent.mpr ⟨n, ?_⟩
      apply Affine.Point.map_injective (W' := E) (ratToKS S)
      rw [map_nsmul, hc, map_zero]
      have h0 := (Submodule.mem_torsionBy_iff _ _).mp (a.1 : ellTorsion E (KS S) n).2
      rw [natCast_zsmul] at h0
      exact h0
    exact ⟨⟨c, hmem⟩, Subtype.ext (Subtype.ext hc)⟩

end Global

include hM W hW h2 hgood hM3 in
/-- **`g = log₂ #E(ℚ)[2^∞]`.** The torsion of `M = lim_n H¹(G_S, A_n)` has the order of
`H⁰(G_S, A_n)` for large `n` (`torsion_finite_card`, the Bockstein argument), and
`#H⁰(G_S, A_n) = #A_n^{G_S} = #E(ℚ)[2^∞]` for `n ≥ #E(ℚ)[2^∞]`; the length of a finite
`ℤ₂`-module is `log₂` of its order. -/
theorem centralLengthE_g_eq :
    (centralLengthE S invv invR E hM W hW h2 hgood hM3 hWP h1 hloc hPT hLD e he LC fin₂).g =
      Nat.log 2 (Nat.card (AddCommGroup.primaryComponent E.toAffine.Point 2)) := by
  rw [centralLengthE_g]
  obtain ⟨B, hB⟩ := H0_card_bound S invv invR E h2 hM3
  obtain ⟨hfin, N, hN⟩ :=
    (towerIncl_S S E invv invR hM W hW h2 hgood).torsion_finite_card h1 hB
  have := ratPrimary_finite E (hM3 ⟨2, h2, Nat.prime_two⟩)
  set c := Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ).Point 2)
  have key := hN (max N c) (le_max_left _ _)
  rw [natCard_H0_eq_GFix S invv invR E, natCard_GFix_eq S E (max N c) (le_max_right _ _)] at key
  rw [flen_eq_log, key]
  rfl

/-! ## `G = Σ_v g_v` -/

section Local

attribute [local instance] ksDecEq

/-! ### Step (a): the transitions of `n ↦ ∏_v H²(G_v, A_n)` are surjective -/

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

omit [E.IsElliptic] in
/-- `H³(G_v, B) = 0` for finite `B` of `2`-power order, as `Ext³`, from `cd₂ G_v ≤ 2`
(`TopDegreeVanishing`, NSW (7.1.8)(i)) through `Ext ≃ groupCoh`. -/
lemma ext_three_eq_zero (v : placesS S) (hTop : TopDegreeVanishing (GvS S v))
    (B : DiscMod (GvS S v)) (hB : IsFinTwo B) (x : Ext.{0} (trivialZDisc (GvS S v)) B 3) :
    x = 0 := by
  have := AddCommGrpCat.subsingleton_of_isZero (hTop B hB)
  exact (groupCohExtEquiv (GvS S v) B 3).injective (Subsingleton.elim _ _)

omit [E.IsElliptic] [HasDerivedCategory.{w} AddCommGrpCat.{0}] in
/-- For a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of discrete `G`-modules and
`φ : H → G` with `H³(H, X₁) = 0`, the map `H²(H, X₂) → H²(H, X₃)` is surjective (pullback along
`φ` is exact, and the long exact `Ext`-sequence). -/
lemma extTwo_surjective_of_shortExact {H G : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [HasExt.{0} (DiscMod H)] (φ : H →ₜ* G) {T : ShortComplex (DiscMod G)} (hT : T.ShortExact)
    (h3 : ∀ x : Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj T.X₁) 3, x = 0) :
    Function.Surjective (extMap (trivialZDisc H) 2 ((pullbackDisc φ).map T.g)) := by
  intro y
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ (trivialZDisc H) (hT.map_of_exact (pullbackDisc φ))
    (x₃ := y) (rfl : 2 + 1 = 3) (h3 _)
  exact ⟨x, (extMap_apply _ _ _ _).trans hx⟩

include hM W hW h2 hgood in
/-- **Surjectivity of `H²(G_v, A_{n+1}) → H²(G_v, A_n)`.** The sequence
`0 → A_1 → A_{n+1} →(2) A_n → 0` is short exact (`towerIncl_S`), stays short exact after pullback
to `G_v`, and the long exact `Ext`-sequence gives
`H²(G_v, A_{n+1}) → H²(G_v, A_n) → H³(G_v, A_1) = 0`. -/
theorem extTwo_transition_surjective (v : placesS S) (hTop : TopDegreeVanishing (GvS S v))
    (n : ℕ) :
    Function.Surjective (extMap (trivialZDisc (GvS S v)) 2
      ((pullbackDisc (φvS S v)).map ((gsTowerS S E invv invR).u n))) := by
  let I := towerIncl_S S E invv invR hM W hW h2 hgood
  have hpr : (gsTowerS S E invv invR).pr 1 n = (gsTowerS S E invv invR).u n := by
    change (gsTowerS S E invv invR).down n (Nat.le_add_right n 1) = _
    rw [(gsTowerS S E invv invR).down_succ (le_refl n), (gsTowerS S E invv invR).down_self,
      Category.comp_id]
  have h3 := ext_three_eq_zero S v hTop
    ((pullbackDisc (φvS S v)).obj ((gsTowerS S E invv invR).A 1)) (towerA_isFinTwo S E 1)
  have hs := extTwo_surjective_of_shortExact (φvS S v) (I.shortExact 1 n) h3
  exact hpr ▸ hs

include hM W hW h2 hgood in
/-- The transitions of the system `n ↦ ∏_v H²(G_v, A_n)` are surjective. -/
theorem sysHv_two_t_surjective (hTop : ∀ v : placesS S, TopDegreeVanishing (GvS S v)) (n : ℕ) :
    Function.Surjective (((gsTowerS S E invv invR).sysHv 2 hloc).t n) := by
  intro y
  choose x hx using fun v : placesS S =>
    extTwo_transition_surjective S invv invR E hM W hW h2 hgood v (hTop v) n (y v)
  exact ⟨x, funext hx⟩

omit [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-! ### Step (b): `#H²(G_v, A_n) = #A_n^{G_v} = #E(ℚ_p)[2^∞]` for large `n` -/

omit [E.IsElliptic] in
/-- **Every `G_v`-fixed point gives an equivariant map to `μ`**: `x ↦ e(x, −)`; together with
`homToFixed_injective`, `homToFixed` is a bijection `Hom_{G_v}(A_n, μ) ≃ A_n^{G_v}`. -/
theorem homToFixed_surjective (v : placesS S) (n : ℕ)
    (e : (towerA S E n).obj.V →+ ((towerA S E n).obj.V →+ (μS S).obj.V))
    (hbij : Function.Bijective e)
    (hequiv : ∀ (g : GS S) (x y : (towerA S E n).obj.V),
      e (((towerA S E n).obj.ρ g).asHom.hom x) (((towerA S E n).obj.ρ g).asHom.hom y) =
        ((μS S).obj.ρ g).asHom.hom (e x y)) :
    Function.Surjective (homToFixed S E v n e hbij hequiv) := by
  intro a
  let φ : (pullbackDisc (φvS S v)).obj (towerA S E n) ⟶ (pullbackDisc (φvS S v)).obj (μS S) :=
    DiscMod.homMk
      { hom := AddCommGrpCat.ofHom (e a.1)
        comm := fun g => by
          ext y
          change e a.1 (((towerA S E n).obj.ρ (φvS S v g)).asHom.hom y) =
            ((μS S).obj.ρ (φvS S v g)).asHom.hom (e a.1 y)
          rw [← hequiv (φvS S v g) a.1 y]
          have ha : ((towerA S E n).obj.ρ (φvS S v g)).asHom.hom a.1 = a.1 := a.2 g
          rw [ha] }
  refine ⟨φ, Subtype.ext ?_⟩
  exact (Equiv.ofBijective e hbij).symm_apply_apply a.1

/-- **Local duality and cardinalities**: `#H²(G_v, A_n) = #Hom_{G_v}(A_n, μ)` for a tower of
finite `2`-primary modules, since local duality (`LocalDualityH2`) identifies `H²(G_v, A_n)` with
the dual of the finite group `Hom_{G_v}(A_n, μ)` of `2`-power exponent, which has the same
order. -/
theorem GSTower.natCard_Hv_two_eq_hom {D : GSData} (T : GSTower D)
    (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0}) (v : D.ι)
    (hLDv : D.LocalDualityH2 v) (n : ℕ) :
    Nat.card (D.Hv v 2 (T.A n)) =
      Nat.card ((pullbackDisc (D.φv v)).obj (T.A n) ⟶ (pullbackDisc (D.φv v)).obj D.μ) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (hLDv (T.A n) (T.hA n)))]
  have := T.homLoc_finite μfin v n
  rw [natCard_dual_of_two_pow_nsmul_eq_zero (T.k n) (T.homLoc_kill v n)]

include hLD hWP in
/-- **`#H²(G_v, A_n) = #A_n^{G_v}`**: local duality (`GSTower.natCard_Hv_two_eq_hom`) and the
Weil pairing, which identifies `Hom_{G_v}(A_n, μ)` with `A_n^{G_v}` (`homToFixed`). -/
theorem natCard_Hv_two (v : placesS S) (n : ℕ) :
    Nat.card ((gsDataS S invv invR).Hv v 2 ((gsTowerS S E invv invR).A n)) =
      Nat.card (FixedPts S E v.1 n) := by
  rw [(gsTowerS S E invv invR).natCard_Hv_two_eq_hom (μS_fin S) v (hLD v) n]
  obtain ⟨e, hbij, hequiv⟩ := hWP n
  exact Nat.card_congr (Equiv.ofBijective (homToFixed S E v n e hbij hequiv)
    ⟨homToFixed_injective S E v n e hbij hequiv, homToFixed_surjective S E v n e hbij hequiv⟩)

variable (p : ℕ) [Fact p.Prime]

open Classical in
include hM W hW h2 hgood in
/-- **`E[2ⁿ](K_S) ≃ E[2ⁿ](Ω_p)`**: the embedding `K_S → Ω_p` is injective on points, and both
sides have `4ⁿ` elements (all `2ⁿ`-torsion of `E(ℚ̄)` is defined over `K_S`; `Ω_p` is
algebraically closed of characteristic `0`). -/
theorem ksToOmega_tors_bijective (n : ℕ) :
    Function.Bijective (fun P : ellTorsion E (KS S) n =>
      (⟨Affine.Point.map (W' := E) (ksToOmega S p) (P : ellPoints E (KS S)), by
        rw [Submodule.mem_torsionBy_iff, ← map_zsmul,
          (Submodule.mem_torsionBy_iff _ _).mp P.2, map_zero]⟩ : ellTorsion E (Ωp p) n)) := by
  have hinj : Function.Injective (fun P : ellTorsion E (KS S) n =>
      (⟨Affine.Point.map (W' := E) (ksToOmega S p) (P : ellPoints E (KS S)), by
        rw [Submodule.mem_torsionBy_iff, ← map_zsmul,
          (Submodule.mem_torsionBy_iff _ _).mp P.2, map_zero]⟩ : ellTorsion E (Ωp p) n)) :=
    fun P Q h => Subtype.ext (Affine.Point.map_injective _ (congrArg Subtype.val h))
  obtain ⟨eΩ⟩ := WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
    (K := Ωp p) E (n := 2 ^ n) (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero))
  have hΩ : Nat.card (ellTorsion E (Ωp p) n) = 4 ^ n := by
    rw [← Nat.card_congr eΩ.toEquiv, Nat.card_prod, Nat.card_zmod, ← mul_pow]
    norm_num
  have hK : Nat.card (ellTorsion E (KS S) n) = 4 ^ n := natCard_towerA S E hM W hW h2 hgood n
  have : Finite (ellTorsion E (Ωp p) n) := Nat.finite_of_card_ne_zero (by rw [hΩ]; positivity)
  refine hinj.bijective_of_nat_card_le ?_
  rw [hΩ, hK]

open Classical in
omit [E.IsElliptic] in
/-- **A point of `E(K_S)` whose image in `E(Ω_p)` is defined over `ℚ_p` is fixed by `G_p`**:
for `σ ∈ G_p` with image `σ'` in `G_S`, `ι(σ' x) = σ(ι x) = ι x` on coordinates, and the
embedding `ι : K_S → Ω_p` is injective. -/
theorem fixed_of_map_eq (P : ellPoints E (KS S)) (c : (Affine.baseChange E ℚ_[p]).Point)
    (hP : Affine.Point.map (W' := E) (ksToOmega S p) P = Affine.Point.map (W' := E) (qpToOmega p) c)
    (g : Gp p) : locMap S p g • P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ell_smul_zero_point E (KS S) _
  · rcases c with _ | ⟨cx, cy, hc⟩
    · rw [Affine.Point.map_some] at hP
      exact absurd hP (fun h => by
        change Affine.Point.some _ _ _ = Affine.Point.zero at h
        cases h)
    · rw [Affine.Point.map_some, Affine.Point.map_some] at hP
      simp only [Affine.Point.some.injEq] at hP
      have hfix : ∀ z : KS S, ∀ cz : ℚ_[p], ksToOmega S p z = qpToOmega p cz →
          locMap S p g z = z := fun z cz hz => by
        apply (ksToOmega S p).toRingHom.injective
        change ksToOmega S p (locMap S p g z) = ksToOmega S p z
        rw [ksToOmega_locMap, hz]
        exact g.commutes cz
      obtain ⟨h', hσ⟩ := ell_smul_some E (KS S) (locMap S p g) h
      rw [hσ]
      simp only [Affine.Point.some.injEq]
      exact ⟨hfix x cx hP.1, hfix y cy hP.2⟩

open Classical in
include hM W hW h2 hgood in
/-- **`E[2ⁿ](K_S)^{G_p} ≃ E(ℚ_p)[2^∞]` for `n ≥ #E(ℚ_p)[2^∞]`.** `locPrim` is injective; for
surjectivity, a `2`-primary point `c ∈ E(ℚ_p)` is killed by `2ⁿ`, its image in `E[2ⁿ](Ω_p)`
comes from a point `P ∈ E[2ⁿ](K_S)` (`ksToOmega_tors_bijective`), which is fixed by `G_p`
(`fixed_of_map_eq`) and has local point `c`. -/
theorem natCard_fixedPts_eq
    [Finite (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[p]).Point 2)] (n : ℕ)
    (hn : Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[p]).Point 2) ≤ n) :
    Nat.card (FixedPts S E p n) =
      Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[p]).Point 2) := by
  refine Nat.card_congr (Equiv.ofBijective (locPrim S E p (n := n))
    ⟨locPrim_injective S E p n, fun c => ?_⟩)
  have hkill : (2 ^ n : ℕ) • (c : (Affine.baseChange E ℚ_[p]).Point) = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    rw [hd, pow_add, mul_nsmul, primary_nsmul_card_eq_zero c.2, nsmul_zero]
  obtain ⟨P, hP⟩ := (ksToOmega_tors_bijective S E hM W hW h2 hgood p n).2
    ⟨Affine.Point.map (W' := E) (qpToOmega p) (c : (Affine.baseChange E ℚ_[p]).Point), by
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← map_nsmul, hkill, map_zero]⟩
  have hP' : Affine.Point.map (W' := E) (ksToOmega S p) (P : ellPoints E (KS S)) =
      Affine.Point.map (W' := E) (qpToOmega p) (c : (Affine.baseChange E ℚ_[p]).Point) :=
    congrArg Subtype.val hP
  let a : FixedPts S E p n := ⟨P, fun g => Subtype.ext
    ((coe_ksGalTors S E n _ P).trans (fixed_of_map_eq S E p _ _ hP' g))⟩
  refine ⟨a, Subtype.ext ?_⟩
  apply Affine.Point.map_injective (W' := E) (qpToOmega p)
  change Affine.Point.map (W' := E) (qpToOmega p) (locPt S E p a) = _
  rw [locPt_spec]
  exact hP'

end Local

/-! ### Steps (c), (d): the limit and its length -/

section Assembly

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

open Classical in
include hM W hW h2 hgood hM3 hWP hLD in
/-- **`#lim_n ∏_v H²(G_v, A_n) = ∏_v #E(ℚ_v)[2^∞]`.** The transitions are surjective (step (a)),
and for `n ≥ Σ_v #E(ℚ_v)[2^∞]` the level `∏_v H²(G_v, A_n)` has order
`∏_v #A_n^{G_v} = ∏_v #E(ℚ_v)[2^∞]` (step (b)); a surjective system of finite groups of
eventually constant order has limit isomorphic to a late level. -/
theorem natCard_limHv_two (hTop : ∀ v : placesS S, TopDegreeVanishing (GvS S v)) :
    Nat.card ((gsTowerS S E invv invR).sysHv 2 hloc).L =
      ∏ v : placesS S,
        Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[v.1]).Point 2) := by
  have hfinv : ∀ v : placesS S,
      Finite (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[v.1]).Point 2) := fun v =>
    appEBd_localPrimary_finite E E.isUnit_Δ.ne_zero v.1 (hM3 v)
  let N := ∑ v : placesS S,
    Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[v.1]).Point 2)
  have hle : ∀ v : placesS S,
      Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[v.1]).Point 2) ≤ N :=
    fun v => Finset.single_le_sum (f := fun v : placesS S =>
      Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[v.1]).Point 2))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hX : ∀ n, N ≤ n → Nat.card (((gsTowerS S E invv invR).sysHv 2 hloc).X n) =
      ∏ v : placesS S,
        Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[v.1]).Point 2) :=
    fun n hn => by
      change Nat.card (∀ v, (gsDataS S invv invR).Hv v 2 ((gsTowerS S E invv invR).A n)) = _
      rw [Nat.card_pi]
      refine Finset.prod_congr rfl fun (v : placesS S) _ => ?_
      have := hfinv v
      rw [natCard_Hv_two S invv invR E hWP hLD v n,
        natCard_fixedPts_eq S E hM W hW h2 hgood v.1 n ((hle v).trans hn)]
  let eqv := invLimEquivOfCardEventuallyConst
    (sysHv_two_t_surjective S invv invR E hM W hW h2 hgood hloc hTop)
    ((gsTowerS S E invv invR).sysHv 2 hloc).fin N
    (fun n hn => (hX n hn).trans (hX N le_rfl).symm)
  rw [Nat.card_congr eqv.toEquiv, hX N le_rfl]

open Classical in
include hM W hW h2 hgood hM3 hWP hLD in
/-- **`G = Σ_v g_v`**, `g_v = log₂ #E(ℚ_v)[2^∞]` (`appEBdLocalTorsLen`), the sum over the
finite places `v = p ∈ S`. `G` is the length of the finite `ℤ₂`-module
`lim_n ∏_v H²(G_v, A_n)`, i.e. `log₂` of its order `∏_v #E(ℚ_v)[2^∞] = ∏_v 2^{g_v}`.
The hypothesis `hTop` is `cd₂ G_v ≤ 2` at every finite place (NSW (7.1.8)(i)). -/
theorem centralLengthE_G_eq (hTop : ∀ v : placesS S, TopDegreeVanishing (GvS S v)) :
    ((centralLengthE S invv invR E hM W hW h2 hgood hM3 hWP h1 hloc hPT hLD e he LC fin₂).G :
      ℤ) = ∑ v : placesS S, (appEBdLocalTorsLen E v.1 : ℤ) := by
  rw [centralLengthE_G]
  have := finLoc_S S invv invR E hloc hLD hWP hM3
  have hpow : ∏ v : placesS S,
      Nat.card (AddCommGroup.primaryComponent (Affine.baseChange E ℚ_[v.1]).Point 2) =
        2 ^ ∑ v : placesS S, appEBdLocalTorsLen E v.1 := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    have := appEBd_localPrimary_finite E E.isUnit_Δ.ne_zero v.1 (hM3 v)
    exact (appEBd_card_pow_localTorsLen E v.1).symm
  rw [flen_eq_log, natCard_limHv_two S invv invR E hM W hW h2 hgood hM3 hWP hloc hLD hTop, hpow,
    Nat.log_pow (by norm_num)]
  push_cast
  rfl

include hM W hW h2 hgood hM3 hWP hLD in
/-- **`G = Σ_{p ∈ S} g_p`** when every element of `S` is prime. -/
theorem centralLengthE_G_eq_sum_S (hTop : ∀ v : placesS S, TopDegreeVanishing (GvS S v))
    (hS : ∀ p ∈ S, p.Prime) :
    ((centralLengthE S invv invR E hM W hW h2 hgood hM3 hWP h1 hloc hPT hLD e he LC fin₂).G :
      ℤ) = ∑ p ∈ S, (appEBdLocalTorsLen E p : ℤ) := by
  rw [centralLengthE_G_eq S invv invR E hM W hW h2 hgood hM3 hWP h1 hloc hPT hLD e he LC fin₂
    hTop]
  exact (Finset.sum_subtype (p := fun p => p ∈ S ∧ p.Prime) (F := placesS_fintype S) S
    (fun x => ⟨fun hx => ⟨hx, hS x hx⟩, fun hx => hx.1⟩)
    (fun p => (appEBdLocalTorsLen E p : ℤ))).symm

end Assembly

end ZInQ.Contrib.GaloisPT
