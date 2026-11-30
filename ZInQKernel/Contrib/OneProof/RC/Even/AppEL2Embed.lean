import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarSixTerm

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): `L₂` embeds in `ℤ₂` (a local statement)

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, the central calibration: `e₂` is "the
valuation of `exp*` on a generator of `L₂`" (tex 7660), with `L₂ = H¹(ℚ₂, T)/H¹_f(ℚ₂, T)`. This file
proves, from local data at `2` only, that `L₂` embeds `ℤ₂`-linearly into `ℤ₂`, so that the image of
any linear map into `L₂` is cyclic.

Inputs, all local at `2`:
* a dual exponential `dexp` on `lim_n H¹(G_{v₂}, A n)` with `K₂ ≤ ker dexp` (`DexpKillsKummer`) and
  `ker dexp ≤ K₂` (`DexpKerLeKummer`). Both are derived from printed local leaves (Kato, p. 242, with
  Bloch–Kato, Example 3.11; Berger, p. 116, with Bloch–Kato, Example 3.11) in
  `dexpKillsKummer_of_printed` and `dexpKerLeKummer_of_printed`;
* the description `L₂ ≅ lim_n H¹(G_{v₂}, A n)/K_{v₂}(n)` (`L₂Equiv`), a limit of finite levels killed
  by powers of `2`.

No global class, no `J₂` and no finiteness of `L₂ ⧸ J₂` is used.

The target of `dexp` is `ℚ₂` itself: `exp*` takes values in the one-dimensional `ℚ₂`-space
`D⁰_dR(V)` (the cotangent line of `E^h` over `ℚ₂`), written in a fixed basis. In lane (d)'s local
structure `EllLocalTwo` this is built in: `dexpΩ` and Bloch–Kato's `expStarV` are `ℚ₂`-valued, and the
choice of basis is the TRANSCRIPTION recorded with `hdexp`. Rank one of `L₂` comes from this
one-dimensional target through the injectivity `ker dexp ≤ K₂`. Separation of `L₂` rules out an
image equal to all of `ℚ₂`, so the image is `2^{−k} ℤ₂` and scaling gives an embedding into `ℤ₂`.

The conclusion of `L₂_embed_Z₂` has exactly the shape `(φ : L₂ … →ₗ[ℤ_[2]] ℤ_[2])`,
`(hφ : Function.Injective φ)` taken by the six-term lane's `hcyc`.

* `finSys_eq_zero_of_forall_two_pow_dvd` (PROVED): a limit of finite `2`-power torsion levels is
  `2`-adically separated.
* `L₂_eq_zero_of_forall_two_pow_dvd` (PROVED): so is `L₂`.
* `exists_valuation_bound` (PROVED, generic): an injective `ℤ₂`-linear map from a separated module to
  `ℚ₂` has values of valuation bounded below.
* `exists_cyclic_of_embedding`, `cyc_of_ker_le_torsion`, `exists_embedding_Z₂_of_embedding` (PROVED,
  generic): then the image of any linear map into the module is cyclic, a map with torsion kernel
  has cyclic free part in its source, and the module embeds into `ℤ₂`.
* `L₂dexp`, `L₂dexp_injective`, `L₂_embed_Z₂`, `L₂_range_cyclic` (PROVED): the statements for `L₂`.
-/

universe u v

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT

/-! ## Separation of limits of finite `2`-power torsion levels -/

section Separated

attribute [local instance] FinSys.md

/-- **A limit of finite `2`-power torsion levels is `2`-adically separated** (PROVED). -/
theorem finSys_eq_zero_of_forall_two_pow_dvd (T : FinSys) (x : T.L)
    (hx : ∀ m : ℕ, ∃ y : T.L, x = (2 : ℤ_[2]) ^ m • y) : x = 0 := by
  apply Subtype.ext
  funext n
  obtain ⟨y, hy⟩ := hx (T.k n)
  subst hy
  have h2 : ((2 : ℤ_[2]) ^ T.k n) = (((2 ^ T.k n : ℕ)) : ℤ_[2]) := by push_cast; ring
  show ((2 : ℤ_[2]) ^ T.k n) • ((y : ∀ n, T.X n) n) = ((0 : T.L) : ∀ n, T.X n) n
  rw [h2, Nat.cast_smul_eq_nsmul, T.hk n]
  rfl

end Separated

/-! ## Generic facts about embeddings into `ℚ₂` -/

section Generic

variable {L : Type u} [AddCommGroup L] [Module ℤ_[2] L]

theorem valuation_two_pow (m : ℕ) : ((2 : ℚ_[2]) ^ m).valuation = m := by
  have h2v : (2 : ℚ_[2]).valuation = 1 := by
    have := Padic.valuation_p (p := 2)
    rwa [Nat.cast_ofNat] at this
  rw [Padic.valuation_pow, h2v, mul_one]

/-- An element of `ℚ₂` of nonnegative valuation comes from `ℤ₂` (PROVED). -/
theorem exists_padicInt_of_valuation_nonneg {c : ℚ_[2]} (hc : 0 ≤ c.valuation) :
    ∃ c' : ℤ_[2], (c' : ℚ_[2]) = c :=
  ⟨⟨c, (Padic.norm_le_one_iff_val_nonneg c).mpr hc⟩, rfl⟩

theorem coe_two_pow (m : ℕ) : (((2 : ℤ_[2]) ^ m : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ m := by
  have h := map_pow (PadicInt.Coe.ringHom (p := 2)) 2 m
  rw [map_ofNat] at h
  exact h

/-- If `φ` is injective and `v(φ x) + m ≤ v(φ y)` with `φ x ≠ 0`, then `y ∈ 2^m L` (PROVED). -/
theorem exists_two_pow_smul_of_valuation_le (φ : L →ₗ[ℤ_[2]] ℚ_[2]) (hφ : Function.Injective φ)
    {x y : L} (hx : φ x ≠ 0) (m : ℕ) (hle : (φ x).valuation + m ≤ (φ y).valuation) :
    ∃ z : L, y = (2 : ℤ_[2]) ^ m • z := by
  by_cases hy : φ y = 0
  · refine ⟨0, ?_⟩
    rw [smul_zero]
    exact hφ (hy.trans (map_zero φ).symm)
  have h2m : (2 : ℚ_[2]) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hden : (2 : ℚ_[2]) ^ m * φ x ≠ 0 := mul_ne_zero h2m hx
  set c : ℚ_[2] := φ y / ((2 : ℚ_[2]) ^ m * φ x) with hc
  have hcv : 0 ≤ c.valuation := by
    rw [hc, div_eq_mul_inv, Padic.valuation_mul hy (inv_ne_zero hden), Padic.valuation_inv,
      Padic.valuation_mul h2m hx, valuation_two_pow]
    linarith
  obtain ⟨c', hc'⟩ := exists_padicInt_of_valuation_nonneg hcv
  refine ⟨c' • x, hφ ?_⟩
  rw [map_smul, map_smul, smul_eq_coe_mul, smul_eq_coe_mul, hc', coe_two_pow, hc]
  field_simp

/-- **Valuations of an injective map from a separated module to `ℚ₂` are bounded below** (PROVED). -/
theorem exists_valuation_bound
    (hsep : ∀ x : L, (∀ m : ℕ, ∃ y : L, x = (2 : ℤ_[2]) ^ m • y) → x = 0)
    (φ : L →ₗ[ℤ_[2]] ℚ_[2]) (hφ : Function.Injective φ) :
    ∃ b : ℤ, ∀ x : L, φ x ≠ 0 → b ≤ (φ x).valuation := by
  by_contra hne
  have hall : ∀ b : ℤ, ∃ x : L, φ x ≠ 0 ∧ (φ x).valuation < b := by
    intro b
    by_contra hb
    apply hne
    refine ⟨b, fun x hx => ?_⟩
    by_contra hlt
    exact hb ⟨x, hx, not_le.mp hlt⟩
  obtain ⟨x₀, hx₀, -⟩ := hall 0
  apply hx₀
  have hz : x₀ = 0 := hsep x₀ fun m => by
    obtain ⟨x, hx, hlt⟩ := hall ((φ x₀).valuation - m)
    exact exists_two_pow_smul_of_valuation_le φ hφ hx m (by linarith)
  rw [hz, map_zero]

/-- **The image of any linear map into a separated module embedded in `ℚ₂` is cyclic** (PROVED). -/
theorem exists_cyclic_of_embedding
    (hsep : ∀ x : L, (∀ m : ℕ, ∃ y : L, x = (2 : ℤ_[2]) ^ m • y) → x = 0)
    (φ : L →ₗ[ℤ_[2]] ℚ_[2]) (hφ : Function.Injective φ)
    {M : Type v} [AddCommGroup M] [Module ℤ_[2] M] (q : M →ₗ[ℤ_[2]] L) :
    ∃ g : M, ∀ y : M, ∃ c : ℤ_[2], q y = c • q g := by
  classical
  obtain ⟨b, hb⟩ := exists_valuation_bound hsep φ hφ
  by_cases hex : ∃ y : M, φ (q y) ≠ 0
  · obtain ⟨v₀, ⟨y₀, hy₀, hv₀⟩, hmin⟩ := Int.exists_least_of_bdd
      (P := fun v : ℤ => ∃ y : M, φ (q y) ≠ 0 ∧ (φ (q y)).valuation = v)
      ⟨b, fun z hz => by
        obtain ⟨y, hy, hyz⟩ := hz
        rw [← hyz]
        exact hb (q y) hy⟩
      (by
        obtain ⟨y, hy⟩ := hex
        exact ⟨_, y, hy, rfl⟩)
    refine ⟨y₀, fun y => ?_⟩
    by_cases hy : φ (q y) = 0
    · refine ⟨0, ?_⟩
      rw [zero_smul]
      exact hφ (hy.trans (map_zero φ).symm)
    · have hle : (φ (q y₀)).valuation ≤ (φ (q y)).valuation := by
        rw [hv₀]
        exact hmin _ ⟨y, hy, rfl⟩
      set c : ℚ_[2] := φ (q y) / φ (q y₀) with hc
      have hcv : 0 ≤ c.valuation := by
        rw [hc, div_eq_mul_inv, Padic.valuation_mul hy (inv_ne_zero hy₀), Padic.valuation_inv]
        linarith
      obtain ⟨c', hc'⟩ := exists_padicInt_of_valuation_nonneg hcv
      refine ⟨c', hφ ?_⟩
      rw [map_smul, smul_eq_coe_mul, hc', hc]
      field_simp
  · refine ⟨0, fun y => ⟨0, ?_⟩⟩
    rw [zero_smul]
    have h0 : φ (q y) = 0 := by
      by_contra h
      exact hex ⟨y, h⟩
    exact hφ (h0.trans (map_zero φ).symm)

/-- **A map with torsion kernel into a separated module embedded in `ℚ₂`: the source has cyclic free
part** (PROVED). -/
theorem cyc_of_ker_le_torsion
    (hsep : ∀ x : L, (∀ m : ℕ, ∃ y : L, x = (2 : ℤ_[2]) ^ m • y) → x = 0)
    (φ : L →ₗ[ℤ_[2]] ℚ_[2]) (hφ : Function.Injective φ)
    {M : Type v} [AddCommGroup M] [Module ℤ_[2] M] (q : M →ₗ[ℤ_[2]] L)
    (hker : ∀ m : M, q m = 0 → m ∈ Submodule.torsion ℤ_[2] M) :
    ∃ g : M, ∀ y : M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] M := by
  obtain ⟨g, hg⟩ := exists_cyclic_of_embedding hsep φ hφ q
  refine ⟨g, fun y => ?_⟩
  obtain ⟨c, hc⟩ := hg y
  refine ⟨c, hker _ ?_⟩
  rw [map_sub, map_smul, hc, sub_self]

/-- **A separated module embedded in `ℚ₂` embeds in `ℤ₂`** (PROVED). -/
theorem exists_embedding_Z₂_of_embedding
    (hsep : ∀ x : L, (∀ m : ℕ, ∃ y : L, x = (2 : ℤ_[2]) ^ m • y) → x = 0)
    (φ : L →ₗ[ℤ_[2]] ℚ_[2]) (hφ : Function.Injective φ) :
    ∃ ψ : L →ₗ[ℤ_[2]] ℤ_[2], Function.Injective ψ := by
  obtain ⟨b, hb⟩ := exists_valuation_bound hsep φ hφ
  set N : ℕ := (-b).toNat with hN
  have hNb : -b ≤ (N : ℤ) := Int.self_le_toNat (-b)
  have h2N : (2 : ℚ_[2]) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnorm : ∀ x : L, ‖(2 : ℚ_[2]) ^ N * φ x‖ ≤ 1 := by
    intro x
    rw [Padic.norm_le_one_iff_val_nonneg]
    by_cases hx : φ x = 0
    · rw [hx, mul_zero, Padic.valuation_zero]
    · rw [Padic.valuation_mul h2N hx, valuation_two_pow]
      have := hb x hx
      linarith
  let ψ : L →ₗ[ℤ_[2]] ℤ_[2] :=
    { toFun := fun x => ⟨(2 : ℚ_[2]) ^ N * φ x, hnorm x⟩
      map_add' := fun x y => by
        apply PadicInt.ext
        show (2 : ℚ_[2]) ^ N * φ (x + y) = (2 : ℚ_[2]) ^ N * φ x + (2 : ℚ_[2]) ^ N * φ y
        rw [map_add, mul_add]
      map_smul' := fun c x => by
        apply PadicInt.ext
        show (2 : ℚ_[2]) ^ N * φ (c • x) = (c : ℚ_[2]) * ((2 : ℚ_[2]) ^ N * φ x)
        rw [map_smul, smul_eq_coe_mul]
        ring }
  refine ⟨ψ, fun x y hxy => hφ ?_⟩
  have h : (2 : ℚ_[2]) ^ N * φ x = (2 : ℚ_[2]) ^ N * φ y :=
    congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hxy
  exact mul_left_cancel₀ h2N h

end Generic

/-! ## The statements for `L₂` -/

section L2

attribute [local instance] gsDataSDecEq

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
  (hloc : (gsDataS S invv invR).FiniteCohLocal) (h2 : 2 ∈ S)

/-- **`L₂` is `2`-adically separated** (PROVED, through `L₂Equiv`). -/
theorem L₂_eq_zero_of_forall_two_pow_dvd (x : L₂ S E invv invR hloc h2)
    (hx : ∀ m : ℕ, ∃ y : L₂ S E invv invR hloc h2, x = (2 : ℤ_[2]) ^ m • y) : x = 0 := by
  have h0 : L₂Equiv S E invv invR hloc h2 x = 0 :=
    finSys_eq_zero_of_forall_two_pow_dvd _ (L₂Equiv S E invv invR hloc h2 x) fun m => by
      obtain ⟨y, hy⟩ := hx m
      exact ⟨L₂Equiv S E invv invR hloc h2 y, by rw [hy, map_smul]⟩
  exact (L₂Equiv S E invv invR hloc h2).injective
    (h0.trans (map_zero (L₂Equiv S E invv invR hloc h2)).symm)

variable (dexp : (sysLoc S E invv invR hloc (placeTwo S h2)).L →ₗ[ℤ_[2]] ℚ_[2])

/-- The map `L₂ → ℚ₂` induced by a dual exponential killing `K₂`. -/
def L₂dexp (hK : DexpKillsKummer dexp (K₂ S E invv invR hloc h2)) :
    L₂ S E invv invR hloc h2 →ₗ[ℤ_[2]] ℚ_[2] :=
  (K₂ S E invv invR hloc h2).liftQ dexp hK

/-- **It is injective** when `ker dexp ≤ K₂` (PROVED). -/
theorem L₂dexp_injective (hK : DexpKillsKummer dexp (K₂ S E invv invR hloc h2))
    (hinj : DexpKerLeKummer dexp (K₂ S E invv invR hloc h2)) :
    Function.Injective (L₂dexp S E invv invR hloc h2 dexp hK) :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ hK hinj)

/-- **`L₂` embeds in `ℤ₂`** (PROVED from local data only: the dual exponential's two kernel
properties and `L₂Equiv`). -/
theorem L₂_embed_Z₂ (hK : DexpKillsKummer dexp (K₂ S E invv invR hloc h2))
    (hinj : DexpKerLeKummer dexp (K₂ S E invv invR hloc h2)) :
    ∃ φ : L₂ S E invv invR hloc h2 →ₗ[ℤ_[2]] ℤ_[2], Function.Injective φ :=
  exists_embedding_Z₂_of_embedding (L₂_eq_zero_of_forall_two_pow_dvd S E invv invR hloc h2) _
    (L₂dexp_injective S E invv invR hloc h2 dexp hK hinj)

/-- **The image of any linear map into `L₂` is cyclic** (PROVED from local data only). -/
theorem L₂_range_cyclic (hK : DexpKillsKummer dexp (K₂ S E invv invR hloc h2))
    (hinj : DexpKerLeKummer dexp (K₂ S E invv invR hloc h2))
    {M : Type u} [AddCommGroup M] [Module ℤ_[2] M] (q : M →ₗ[ℤ_[2]] L₂ S E invv invR hloc h2) :
    ∃ g : M, ∀ y : M, ∃ c : ℤ_[2], q y = c • q g :=
  exists_cyclic_of_embedding (L₂_eq_zero_of_forall_two_pow_dvd S E invv invR hloc h2) _
    (L₂dexp_injective S E invv invR hloc h2 dexp hK hinj) q

/-- **Cyclic free part from a torsion kernel into `L₂`** (PROVED): for `q : M → L₂` whose kernel is
torsion, `M/M_tors` is cyclic. With `q = mkQ ∘ loc₂` on the global `H¹` and the compact Selmer
torsion, this is the field `hcyc`. -/
theorem cyc_of_L₂ (hK : DexpKillsKummer dexp (K₂ S E invv invR hloc h2))
    (hinj : DexpKerLeKummer dexp (K₂ S E invv invR hloc h2))
    {M : Type u} [AddCommGroup M] [Module ℤ_[2] M] (q : M →ₗ[ℤ_[2]] L₂ S E invv invR hloc h2)
    (hker : ∀ m : M, q m = 0 → m ∈ Submodule.torsion ℤ_[2] M) :
    ∃ g : M, ∀ y : M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] M :=
  cyc_of_ker_le_torsion (L₂_eq_zero_of_forall_two_pow_dvd S E invv invR hloc h2) _
    (L₂dexp_injective S E invv invR hloc h2 dexp hK hinj) q hker

end L2

end ZInQ.Manuscript.RC.Even.ExpStar
