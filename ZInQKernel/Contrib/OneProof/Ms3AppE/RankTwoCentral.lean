import ZInQKernel.Contrib.OneProof.Ms3AppE.FreeLocRank

/-!
# `CentralRationalRankTwo` at corank zero

Manuscript App. E, tex 7777 ("The central rational positive complex has only rank-two `H¹`"),
with (E.4a) (tex 7575–7576: degree-one cohomology free modulo torsion, degree-two cohomology
torsion) and the positive-cone sequences of tex 7734–7745:
`0 → T⁺ → P → K → 0` and `0 → coker(H¹_glob → H¹_ℝ) → H²(C_h⁺) → H²_glob → H²_ℝ → 0`,
with `P = H¹(C_h⁺)`, `K = ker(H¹_glob → H¹_ℝ)`, `T⁺ = H⁰(ℝ, T)`.

The tree's isolated statement `CentralModel.CentralRationalRankTwo E fam hN x` asks
`H¹(C_h⁺)/tors ≃+ ℤ₂²` and `H²(C_h⁺)` torsion. Both are PROVED here from:

* the two positive-cone sequences (`posConeOne`, `posConeTwo`, already PROVED in the tree from
  Milne ADT Cor. I.4.15 and the finiteness of `E^h(ℚ₂)[2^∞]`);
* the finite free limit model of `C_h⁺` (`centralPos_limitModel`, PROVED in the tree from the
  printed leaf `MilneADT_I_4_10_rat`), which makes `H¹(C_h⁺)` additively `ℤ₂ⁿ × (finite)`;
* `T⁺ ≅ ℤ₂` (`realInvariantGenerator_proof`, from the tree's `RealTwistedTorsionStructure`);
* the finiteness of `H¹(ℝ, T)` (`hReal_one_finite_card`, PROVED in the tree);
* `H¹_glob/tors ≃+ ℤ₂` and the finiteness of `H²_glob` (`RankTwoEuler.lean`, from the Selmer
  half of the cone sequence, Tate's Euler characteristic and the limit step).

## The argument

Degree two: `H²(C_h⁺)` maps to the finite `H²_glob` with kernel the image of the finite
`coker(H¹_glob → H¹_ℝ)`, so it is torsion.

Degree one: write `H¹(C_h⁺) ≅ ℤ₂ⁿ × F`, `π₀` the projection to `V = ℤ₂ⁿ` (its kernel is the
torsion). Define `α : ℤ₂ → V`, `c ↦ π₀(a(c t))` (`t` a generator of `T⁺`) and `β : V → ℤ₂`, the
composite of `b : P → H¹_glob` with `H¹_glob/tors ≅ ℤ₂`. Both are additive maps into
`2`-adically separated modules, hence `ℤ₂`-linear. `α` is injective (`a` injective, its image
meets the torsion trivially, `T⁺` torsion free), `β ∘ α = 0`, the cokernel of `α` in `ker β` is
torsion, and `β ≠ 0` (`K` has finite index in `H¹_glob`, as `H¹_ℝ` is finite). Rank–nullity over
the domain `ℤ₂` gives `n = rank V = rank(range β) + rank(ker β) = 1 + 1 = 2`.

## PROVED

* `posH_two_torsion` — `H²(C_h⁺)` is torsion;
* `posH_one_rankTwo` — `H¹(C_h⁺)/tors ≃+ ℤ₂²`;
* `centralRationalRankTwo_of_rank` — `CentralRationalRankTwo` from `H¹_glob/tors ≃+ ℤ₂` and
  `H²_glob` finite;
* `centralRationalRankTwo_of_head` — **headline**: `CentralRationalRankTwo` at corank zero from
  the Selmer half of the cone sequence, the printed leaves and the gap `EulerCharLimitRank`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.Ms2AppE ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.Ms2AppE.CentralModel ZInQ.Contrib.MsAppEPerfect

section Central

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2) [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E]

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
/-- An element killed by a nonzero natural number is `ℤ`-torsion. PROVED. -/
theorem mem_torsion_of_nsmul {G : Type*} [AddCommGroup G] {g : G} {n : ℕ} (hn : n ≠ 0)
    (h : n • g = 0) : g ∈ Submodule.torsion ℤ G := by
  refine (Submodule.mem_torsion_iff g).2
    ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩, ?_⟩
  change ((n : ℕ) : ℤ) • g = 0
  rw [natCast_zsmul]
  exact h

/-- **`H²(C_h⁺)` is torsion** when `H²_glob` is finite (tex 7740–7745: `H²(C_h⁺)` is an extension
of a subgroup of `H²_glob` by a quotient of the finite `H¹(ℝ,T)`). PROVED. -/
theorem posH_two_torsion (hM : MilneADTI415All (familyPlaces fam))
    (h2 : Finite (HGlob E fam hN x 2)) (y : PosH E fam hN x 2) :
    y ∈ Submodule.torsion ℤ (PosH E fam hN x 2) := by
  let P₂ := posConeTwo E fam hN x hM
  have := (hReal_one_finite_card E fam hN x).1
  have hcok : Finite (cokerR E fam hN x) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
  set n₁ := Nat.card (HGlob E fam hN x 2)
  set n₂ := Nat.card (cokerR E fam hN x)
  have hψ : P₂.ψ (n₁ • y) = 0 := by rw [map_nsmul]; exact card_nsmul_eq_zero'
  obtain ⟨c, hc⟩ := (P₂.φψ (n₁ • y)).1 hψ
  have h0 : (n₁ * n₂) • y = 0 := by
    rw [mul_nsmul, ← hc, ← map_nsmul, card_nsmul_eq_zero', map_zero]
  exact mem_torsion_of_nsmul (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') h0

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
/-- The image of torsion under an additive map is torsion. PROVED. -/
theorem map_mem_torsion {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) {g : G}
    (hg : g ∈ Submodule.torsion ℤ G) : f g ∈ Submodule.torsion ℤ H := by
  obtain ⟨k, hk⟩ := (Submodule.mem_torsion_iff g).1 hg
  refine (Submodule.mem_torsion_iff _).2 ⟨k, ?_⟩
  rw [Submonoid.smul_def] at hk ⊢
  rw [← map_zsmul, hk, map_zero]

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
/-- A nonzero element of `ℤ₂` kills no nonzero element of `T⁺ = H⁰(ℝ, T)`. PROVED. -/
theorem hReal_zero_smul_eq_zero {c : ℤ_[2]} {t : HReal E fam hN x 0} (hc : c ≠ 0)
    (h : c • t = 0) : t = 0 := by
  obtain ⟨u, k, rfl⟩ : ∃ (u : ℤ_[2]ˣ) (k : ℕ), c = u * ((2 : ℕ) : ℤ_[2]) ^ k :=
    ⟨_, _, PadicInt.unitCoeff_spec hc⟩
  rw [mul_smul] at h
  have h1 : (2 : ℤ_[2]) ^ k • t = 0 := by
    have h' : ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • ((u : ℤ_[2]) • (((2 : ℕ) : ℤ_[2]) ^ k • t)) = 0 := by
      rw [h, smul_zero]
    rw [smul_smul, Units.inv_mul, one_smul] at h'
    exact_mod_cast h'
  rw [two_pow_smul_eq_nsmul] at h1
  exact hReal_zero_torsionFree E fam hN x t _ (pow_ne_zero _ two_ne_zero) h1

/-- **`H¹(C_h⁺)/tors ≃+ ℤ₂²`** from the limit model, the first positive-cone sequence,
`T⁺ ≅ ℤ₂`, the finiteness of `H¹(ℝ,T)` and `H¹_glob/tors ≃+ ℤ₂`. PROVED. -/
theorem posH_one_rankTwo [Finite (H0Dloc E fam hN x placeTwo)] (hT : MilneADT_I_4_10_rat)
    (hM : MilneADTI415All (familyPlaces fam)) (hR : RealTwistedTorsionStructure E fam hN x)
    (e₁ : (HGlob E fam hN x 1 ⧸ Submodule.torsion ℤ (HGlob E fam hN x 1)) ≃+ ℤ_[2]) :
    Nonempty ((PosH E fam hN x 1 ⧸ Submodule.torsion ℤ (PosH E fam hN x 1)) ≃+ V2) := by
  classical
  let P₁ := posConeOne E fam hN x hM
  obtain ⟨t, ht0, ht⟩ := realInvariantGenerator_proof E fam hN x hR
  obtain ⟨r, D, -, -, ⟨eP⟩, -⟩ := centralPos_limitModel E fam hN x hT
  obtain ⟨n, ι, _, d, hd, ⟨f⟩⟩ := exists_free_prod_Zq (MH (D 0 1 rfl) (D 1 2 rfl))
  let eH := eP.trans f
  -- the free coordinate and its kernel
  let π₀ : PosH E fam hN x 1 →+ (Fin n → ℤ_[2]) :=
    (AddMonoidHom.fst _ _).comp eH.toAddMonoidHom
  have hπ₀ : ∀ h, π₀ h = (eH h).1 := fun _ => rfl
  have htors : ∀ s : (i : ι) → Zq (d i), eH.symm (0, s) ∈ Submodule.torsion ℤ _ := fun s => by
    obtain ⟨k, hk, hks⟩ := mem_torsion_pi_Zq d hd s
    refine (Submodule.mem_torsion_iff _).2 ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, ?_⟩
    change k • eH.symm (0, s) = 0
    rw [← map_zsmul, Prod.smul_mk, smul_zero, hks, Prod.mk_zero_zero, map_zero]
  have hsplit : ∀ h, eH.symm (π₀ h, 0) = h + -eH.symm (0, (eH h).2) := fun h => by
    rw [eq_add_neg_iff_add_eq, ← map_add, Prod.mk_add_mk, add_zero, zero_add, hπ₀, Prod.mk.eta,
      AddEquiv.symm_apply_apply]
  have hker : ∀ h, π₀ h = 0 ↔ h ∈ Submodule.torsion ℤ (PosH E fam hN x 1) := fun h => by
    constructor
    · intro h0
      have h1 := hsplit h
      rw [h0, Prod.mk_zero_zero, map_zero, eq_comm, add_neg_eq_zero] at h1
      rw [h1]
      exact htors _
    · intro hh
      obtain ⟨⟨k, hk⟩, hkh⟩ := (Submodule.mem_torsion_iff _).1 hh
      change k • h = 0 at hkh
      apply zsmul_eq_zero_fun (nonZeroDivisors.ne_zero hk)
      rw [← map_zsmul, hkh, map_zero]
  have hπ₀s : Function.Surjective π₀ := fun v => ⟨eH.symm (v, 0), by
    rw [hπ₀, AddEquiv.apply_symm_apply]⟩
  -- the quotient by torsion
  let π₀L := π₀.toIntLinearMap
  have hkerL : LinearMap.ker π₀L = Submodule.torsion ℤ (PosH E fam hN x 1) := by
    ext h
    exact hker h
  let eQ : (PosH E fam hN x 1 ⧸ Submodule.torsion ℤ (PosH E fam hN x 1)) ≃+ (Fin n → ℤ_[2]) :=
    ((Submodule.quotEquivOfEq _ _ hkerL.symm).trans
      (LinearMap.quotKerEquivOfSurjective π₀L hπ₀s)).toAddEquiv
  -- torsion maps to torsion along `b`
  have hbt : ∀ u ∈ Submodule.torsion ℤ (PosH E fam hN x 1),
      P₁.b u ∈ Submodule.torsion ℤ (HGlob E fam hN x 1) := fun u hu => map_mem_torsion P₁.b hu
  -- `α` and `β`
  let α₀ : ℤ_[2] →+ (Fin n → ℤ_[2]) :=
    π₀.comp (P₁.a.comp (LinearMap.toSpanSingleton ℤ_[2] _ t).toAddMonoidHom)
  have hα₀ : ∀ c, α₀ c = π₀ (P₁.a (c • t)) := fun _ => rfl
  let α : ℤ_[2] →ₗ[ℤ_[2]] (Fin n → ℤ_[2]) :=
    { toFun := α₀
      map_add' := α₀.map_add
      map_smul' := fun c v => map_smul_of_separated (twoSeparated_fun n) α₀ c v }
  let β₀ : (Fin n → ℤ_[2]) →+ ℤ_[2] :=
    e₁.toAddMonoidHom.comp ((Submodule.mkQ (Submodule.torsion ℤ (HGlob E fam hN x 1))).toAddMonoidHom.comp
      (P₁.b.comp (eH.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))))
  have hβ₀ : ∀ v, β₀ v = e₁ (Submodule.Quotient.mk (P₁.b (eH.symm (v, 0)))) := fun _ => rfl
  let β : (Fin n → ℤ_[2]) →ₗ[ℤ_[2]] ℤ_[2] :=
    { toFun := β₀
      map_add' := β₀.map_add
      map_smul' := fun c v => map_smul_of_separated twoSeparated_padicInt β₀ c v }
  have hβ : ∀ v, β v = β₀ v := fun _ => rfl
  have hα : ∀ c, α c = α₀ c := fun _ => rfl
  -- (K1) `β ∘ π₀ = e₁ ∘ mk ∘ b`
  have hK1 : ∀ h, β (π₀ h) = e₁ (Submodule.Quotient.mk (P₁.b h)) := fun h => by
    rw [hβ, hβ₀]
    congr 1
    rw [Submodule.Quotient.eq, hsplit, map_add, map_neg, add_sub_cancel_left]
    exact Submodule.neg_mem _ (hbt _ (htors _))
  -- (K2) `β ∘ α = 0`
  have hK2 : ∀ c, β (α c) = 0 := fun c => by
    rw [hα, hα₀, hK1, (P₁.ab _).2 ⟨_, rfl⟩, Submodule.Quotient.mk_zero, map_zero]
  -- (K3) the cokernel of `α` in `ker β` is torsion
  have hK3 : ∀ v, β v = 0 → ∃ m : ℤ, m ≠ 0 ∧ ∃ c, α c = (m : ℤ_[2]) • v := fun v hv => by
    have hv' : β (π₀ (eH.symm (v, 0))) = 0 := by rwa [hπ₀, AddEquiv.apply_symm_apply]
    rw [hK1] at hv'
    have hmem : P₁.b (eH.symm (v, 0)) ∈ Submodule.torsion ℤ (HGlob E fam hN x 1) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact e₁.injective (hv'.trans e₁.map_zero.symm)
    obtain ⟨⟨k, hk⟩, hkb⟩ := (Submodule.mem_torsion_iff _).1 hmem
    change k • P₁.b (eH.symm (v, 0)) = 0 at hkb
    rw [← map_zsmul] at hkb
    obtain ⟨y, hy⟩ := (P₁.ab _).1 hkb
    have hyt : y ∈ Submodule.span ℤ_[2] {t} := by rw [ht]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hyt
    refine ⟨k, nonZeroDivisors.ne_zero hk, c, ?_⟩
    rw [hα, hα₀, hy, map_zsmul, hπ₀, AddEquiv.apply_symm_apply, Int.cast_smul_eq_zsmul]
  -- (K4) `β ≠ 0`
  have hK4 : ∃ v, β v ≠ 0 := by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (e₁.symm 1)
    have hfin := (hReal_one_finite_card E fam hN x).1
    set m := Nat.card (HReal E fam hN x 1)
    have hK : m • w ∈ Kker E fam hN x := by
      rw [LinearMap.mem_ker, map_nsmul]
      exact card_nsmul_eq_zero'
    rw [← P₁.b_range] at hK
    obtain ⟨h, hh⟩ := hK
    refine ⟨π₀ h, ?_⟩
    rw [hK1]
    rw [show P₁.b h = m • w from hh, Submodule.Quotient.mk_smul, map_nsmul, hw,
      AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.card_pos.ne'
  -- (K5) `α` is injective
  have hK5 : Function.Injective α := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hα, hα₀, hker] at hc
    have h0 : P₁.a (c • t) = 0 := by
      have hm : P₁.a (c • t) ∈ LinearMap.range P₁.a.toIntLinearMap ⊓
          Submodule.torsion ℤ (PosH E fam hN x 1) := ⟨⟨c • t, rfl⟩, hc⟩
      rw [P₁.a_free] at hm
      exact hm
    have h1 : c • t = 0 := P₁.a_inj (h0.trans P₁.a.map_zero.symm)
    by_contra hc0
    exact ht0 (hReal_zero_smul_eq_zero E fam hN x hc0 h1)
  -- ranks
  have hrange : Module.rank ℤ_[2] (LinearMap.range β) = 1 := by
    apply le_antisymm
    · calc Module.rank ℤ_[2] (LinearMap.range β) ≤ Module.rank ℤ_[2] ℤ_[2] := Submodule.rank_le _
        _ = 1 := rank_self ℤ_[2]
    · rw [Cardinal.one_le_iff_pos, rank_pos_iff_exists_ne_zero]
      obtain ⟨v, hv⟩ := hK4
      exact ⟨⟨β v, v, rfl⟩, fun h => hv (congrArg Subtype.val h)⟩
  have hkerβ : Module.rank ℤ_[2] (LinearMap.ker β) = 1 := by
    have hle : LinearMap.range α ≤ LinearMap.ker β := by
      rintro _ ⟨c, rfl⟩
      exact hK2 c
    let A := (LinearMap.range α).comap (LinearMap.ker β).subtype
    have hA : Module.rank ℤ_[2] A = 1 := by
      rw [(Submodule.comapSubtypeEquivOfLe hle).rank_eq,
        ← (LinearEquiv.ofInjective α hK5).rank_eq, rank_self]
    have hQ : Module.rank ℤ_[2] (LinearMap.ker β ⧸ A) = 0 := by
      rw [rank_eq_zero_iff]
      intro q
      obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨m, hm, c, hc⟩ := hK3 v hv
      refine ⟨(m : ℤ_[2]), by exact_mod_cast hm, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact ⟨c, hc⟩
    rw [← Submodule.rank_quotient_add_rank A, hQ, hA, zero_add]
  have hn : (n : Cardinal) = 2 := by
    rw [← rank_fin_fun (R := ℤ_[2]) n, ← LinearMap.rank_range_add_rank_ker β, hrange, hkerβ]
    norm_num
  have hn2 : n = 2 := by exact_mod_cast hn
  subst hn2
  exact ⟨eQ⟩

/-- **`CentralRationalRankTwo`** from `H¹_glob/tors ≃+ ℤ₂` and the finiteness of `H²_glob`,
with the printed leaves `MilneADT_I_4_10_rat`, `MilneADTI415All` and the tree's
`RealTwistedTorsionStructure`. PROVED. -/
theorem centralRationalRankTwo_of_rank [Finite (H0Dloc E fam hN x placeTwo)]
    (hT : MilneADT_I_4_10_rat) (hM : MilneADTI415All (familyPlaces fam))
    (hR : RealTwistedTorsionStructure E fam hN x)
    (e₁ : (HGlob E fam hN x 1 ⧸ Submodule.torsion ℤ (HGlob E fam hN x 1)) ≃+ ℤ_[2])
    (h2 : Finite (HGlob E fam hN x 2)) : CentralRationalRankTwo E fam hN x :=
  ⟨posH_one_rankTwo E fam hN x hT hM hR e₁, posH_two_torsion E fam hN x hM h2⟩

end Central

/-- **`CentralRationalRankTwo` at corank zero** (tex 7777, 7575–7576, 7740–7745) from: the Selmer
half of the cone sequence for some identification `ι` and some `S_f` (`SelConeHead`), local
duality and finite local torsion at the places of `S_f`, full rational two-torsion, the printed
leaves `MilneADT_I_4_10_rat`, `MilneADTI415All`, `MilneADT_I_5_1_rat`, the tree's
`RealTwistedTorsionStructure`, and the limit step `EulerCharLimitRank`. PROVED. -/
theorem centralRationalRankTwo_of_head {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    {fam : BinaryFamily N} {hN : N ≠ 0} {x : Fin fam.b → ZMod 2} {τ : LocType2}
    {ι : CentralComparison E fam hN x τ} {Sf : Finset (HeightOneSpectrum (𝓞 ℚ))}
    [HasFullTwoTorsion ℚ (familyPlaces fam) E] [Finite (H0Dloc E fam hN x placeTwo)]
    (D : SelConeHead ι Sf) (hcz : CorankZero E (fam.h x))
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v)) (hT : MilneADT_I_4_10_rat)
    (hM : MilneADTI415All (familyPlaces fam)) (hR : RealTwistedTorsionStructure E fam hN x)
    (hP : MilneADT_I_5_1_rat) (hG : EulerCharLimitRank E fam hN x) :
    CentralRationalRankTwo E fam hN x :=
  let ⟨e₁⟩ := hGlob_one_rankOne_of_head D hcz hLD hfin hP hG
  centralRationalRankTwo_of_rank E fam hN x hT hM hR e₁ (finite_HGlob_two_of_head D hcz hLD hfin)

end ZInQ.Contrib.OneProof.Ms3AppE
