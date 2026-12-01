import ZInQKernel.Contrib.PAdicHodge.FilZeroHT
import ZInQKernel.Contrib.PAdicHodge.TFacts

/-!
# `grⁱ D_dR(V) ≅ (ℂ_p(i) ⊗ V)^{G_K}` for de Rham `V`

* `kSpan_decomp`: a finite-dimensional `ℚ_p`-subspace of `ℂ_p ⊗ V` stable under `K ⊂ ℂ_p` has a
  family `x : Fin r → X` with no `K`-linear relations and `dim_{ℚ_p} X = [K : ℚ_p] · r`;
* `sum_rank_Xinv_le`: for distinct twists `a, a + 1, …, a + T - 1`, the `K`-ranks of
  `(ℂ_p(i) ⊗ V)^{G_K}` add up to at most `dim V` (Tate, via `linearIndependent_cp_of_twists`);
* **`grD_surjective`** (`GrDSurj`): for de Rham `V`, every `w ∈ (ℂ_p(i) ⊗ V)^{G_K}` is `grD i e`
  for some `e ∈ Filⁱ D_dR(V)` (dimension squeeze between `Fil^{-M} = D_dR`, `Fil^N = 0`).

Local instances: none.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {V : TopRep.{u} ℚ_[p] (GK p K)}

variable (K) in
/-- `K → ℂ_p` as a `ℚ_p`-linear map. -/
def kToCpLin : K →ₗ[ℚ_[p]] ℂ_[p] :=
  (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).toLinearMap ∘ₗ K.val.toLinearMap

theorem kToCpLin_apply (k : K) : kToCpLin K k = ((k : PadicAlgCl p) : ℂ_[p]) :=
  (PadicComplex.coe_eq p _).symm

theorem kToCpLin_mul (k k' : K) : kToCpLin K (k * k') = kToCpLin K k * kToCpLin K k' := by
  simp only [kToCpLin_apply, IntermediateField.coe_mul, UniformSpace.Completion.coe_mul]

theorem kToCpLin_inv (k : K) : kToCpLin K k⁻¹ = (kToCpLin K k)⁻¹ := by
  change (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]) (K.val k⁻¹) =
    ((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]) (K.val k))⁻¹
  rw [map_inv₀, map_inv₀]

theorem kToCpLin_injective : Function.Injective (kToCpLin K) := fun a b h => by
  rw [kToCpLin_apply, kToCpLin_apply] at h
  exact kToCp_injective h

/-- No `K`-linear relations. -/
def KIndep {r : ℕ} (x : Fin r → ℂ_[p] ⊗[ℚ_[p]] V) : Prop :=
  ∀ c : Fin r → K, ∑ j, kToCpLin K (c j) • x j = 0 → c = 0

/-- `c ↦ Σⱼ ι(cⱼ) xⱼ`. -/
def kComb {r : ℕ} (x : Fin r → ℂ_[p] ⊗[ℚ_[p]] V) : (Fin r → K) →ₗ[ℚ_[p]] ℂ_[p] ⊗[ℚ_[p]] V :=
  ∑ j, (LinearMap.smulRight (kToCpLin K) (x j)) ∘ₗ LinearMap.proj j

theorem kComb_apply {r : ℕ} (x : Fin r → ℂ_[p] ⊗[ℚ_[p]] V) (c : Fin r → K) :
    kComb x c = ∑ j, kToCpLin K (c j) • x j := by
  rw [kComb, LinearMap.sum_apply]
  rfl

/-- `(ℂ_p(i) ⊗ V)^{G_K}` is stable under `K ⊂ ℂ_p` (PROVED). -/
theorem smul_mem_Xinv (i : ℤ) (k : K) {x : ℂ_[p] ⊗[ℚ_[p]] V} (hx : x ∈ Xinv V i) :
    kToCpLin K k • x ∈ Xinv V i := by
  intro g
  have hk : (g : GQp p) (k : PadicAlgCl p) = k := g.2 k
  rw [cpTensorAct_smul, hx g, kToCpLin_apply, cpAct_coe, hk]

/-- **`K`-span decomposition** (PROVED). -/
theorem kSpan_decomp [FiniteDimensional ℚ_[p] K] (X : Submodule ℚ_[p] (ℂ_[p] ⊗[ℚ_[p]] V))
    (hX : ∀ (k : K) x, x ∈ X → kToCpLin K k • x ∈ X) (B : ℕ)
    (hB : ∀ (r : ℕ) (x : Fin r → ℂ_[p] ⊗[ℚ_[p]] V), (∀ j, x j ∈ X) → KIndep x → r ≤ B) :
    ∃ (r : ℕ) (x : Fin r → ℂ_[p] ⊗[ℚ_[p]] V), (∀ j, x j ∈ X) ∧ KIndep x ∧
      Module.Finite ℚ_[p] X ∧ Module.finrank ℚ_[p] X = Module.finrank ℚ_[p] K * r := by
  classical
  let P : ℕ → Prop := fun r => ∃ x : Fin r → ℂ_[p] ⊗[ℚ_[p]] V, (∀ j, x j ∈ X) ∧ KIndep x
  have hbound : ∀ r, P r → r ≤ B := fun r ⟨x, hxX, hx⟩ => hB r x hxX hx
  have hP0 : P 0 := ⟨Fin.elim0, fun j => j.elim0, fun c _ => funext fun j => j.elim0⟩
  let r := Nat.findGreatest P B
  obtain ⟨x, hxX, hx⟩ : P r := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hnot : ¬ P (r + 1) := by
    intro h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) (hbound _ h) h
  refine ⟨r, x, hxX, hx, ?_⟩
  -- every element of `X` is a `K`-combination of `x`
  have hspan : ∀ y ∈ X, ∃ c : Fin r → K, kComb x c = y := by
    intro y hy
    by_contra hne
    push Not at hne
    apply hnot
    refine ⟨Fin.snoc x y, fun j => Fin.lastCases (by rw [Fin.snoc_last]; exact hy)
      (fun j => by rw [Fin.snoc_castSucc]; exact hxX j) j, fun c hc => ?_⟩
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last r) = 0 := by
      by_contra hcl
      apply hne (fun j => -(c (Fin.last r))⁻¹ * c (Fin.castSucc j))
      rw [kComb_apply]
      have hu : kToCpLin K (c (Fin.last r)) ≠ 0 := fun h0 =>
        hcl (kToCpLin_injective (h0.trans (map_zero _).symm))
      have e1 : kToCpLin K (c (Fin.last r)) • y =
          -∑ j, kToCpLin K (c (Fin.castSucc j)) • x j := eq_neg_of_add_eq_zero_right hc
      calc ∑ j, kToCpLin K (-(c (Fin.last r))⁻¹ * c (Fin.castSucc j)) • x j
          = (kToCpLin K (c (Fin.last r)))⁻¹ • -∑ j, kToCpLin K (c (Fin.castSucc j)) • x j := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [kToCpLin_mul, smul_smul, ← neg_smul, map_neg, kToCpLin_inv, neg_mul]
        _ = y := by rw [← e1, smul_smul, inv_mul_cancel₀ hu, one_smul]
    have hrest : (fun j => c (Fin.castSucc j)) = 0 := by
      apply hx
      rw [hlast, map_zero, zero_smul, add_zero] at hc
      exact hc
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact hlast
    · exact congrFun hrest j
  -- so `K^r → X` is bijective
  let T : (Fin r → K) →ₗ[ℚ_[p]] X := LinearMap.codRestrict X (kComb x) fun c => by
    rw [kComb_apply]
    exact Submodule.sum_mem _ fun j _ => hX _ _ (hxX j)
  have hTi : Function.Injective T := by
    intro c c' h
    have h' := congrArg Subtype.val h
    change kComb x c = kComb x c' at h'
    have h0 : kComb x (c - c') = 0 := by rw [map_sub, h', sub_self]
    rw [kComb_apply] at h0
    exact sub_eq_zero.mp (hx _ h0)
  have hTs : Function.Surjective T := fun y => by
    obtain ⟨c, hc⟩ := hspan y y.2
    exact ⟨c, Subtype.ext hc⟩
  let e := LinearEquiv.ofBijective T ⟨hTi, hTs⟩
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **The `K`-ranks of distinct twists add up to at most `dim V`** (PROVED: Tate). -/
theorem sum_rank_Xinv_le [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] (a : ℤ) {T : ℕ}
    (r : Fin T → ℕ) (x : ∀ j : Fin T, Fin (r j) → ℂ_[p] ⊗[ℚ_[p]] V)
    (hx : ∀ (j : Fin T) l, x j l ∈ Xinv V (a + ((j : ℕ) : ℤ))) (hind : ∀ j, KIndep (x j)) :
    ∑ j, r j ≤ Module.finrank ℚ_[p] V := by
  classical
  let X : (Σ j : Fin T, Fin (r j)) → ℂ_[p] ⊗[ℚ_[p]] V := fun t => x t.1 t.2
  let deg : (Σ j : Fin T, Fin (r j)) → ℤ := fun t => a + ((t.1 : ℕ) : ℤ)
  have hli : LinearIndependent ℂ_[p] X := by
    refine linearIndependent_cp_of_twists deg X (fun t g => hx t.1 t.2 g) ?_
    intro s k hs hsum t ht
    have hj : ∀ t' ∈ s, t'.1 = t.1 := fun t' ht' => by
      have := hs t' ht' t ht
      simp only [deg, add_right_inj, Nat.cast_inj] at this
      exact Fin.ext this
    let c : Fin (r t.1) → K := fun l => if (⟨t.1, l⟩ : Σ j : Fin T, Fin (r j)) ∈ s then
      k ⟨t.1, l⟩ else 0
    have hsub : s ⊆ Finset.univ.image
        (fun l : Fin (r t.1) => (⟨t.1, l⟩ : Σ j : Fin T, Fin (r j))) := by
      rintro ⟨j', l'⟩ ht'
      have h1 : j' = t.1 := hj _ ht'
      subst h1
      exact Finset.mem_image.mpr ⟨l', Finset.mem_univ _, rfl⟩
    have hc : ∑ l, kToCpLin K (c l) • x t.1 l = 0 := by
      rw [← hsum]
      calc ∑ l, kToCpLin K (c l) • x t.1 l
          = ∑ l, (if (⟨t.1, l⟩ : Σ j : Fin T, Fin (r j)) ∈ s then
              kToCpLin K (k ⟨t.1, l⟩) • X ⟨t.1, l⟩ else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [c]
            split_ifs
            · rfl
            · rw [map_zero, zero_smul]
        _ = ∑ t' ∈ Finset.univ.image
              (fun l : Fin (r t.1) => (⟨t.1, l⟩ : Σ j : Fin T, Fin (r j))),
              (if t' ∈ s then kToCpLin K (k t') • X t' else 0) := by
            rw [Finset.sum_image (fun l _ l' _ h => by simpa using h)]
        _ = ∑ t' ∈ s, kToCpLin K (k t') • X t' := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    have := hind t.1 c hc
    have h2 := congrFun this t.2
    simp only [c, ht, ite_true, Pi.zero_apply] at h2
    exact h2
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_sigma, Module.finrank_baseChange] at hcard
  simpa only [Fintype.card_fin] using hcard


/-- `K`-decomposition of `(ℂ_p(i) ⊗ V)^{G_K}`: finite, of `ℚ_p`-dimension `[K : ℚ_p] · r` with
`r ≤ dim V` (PROVED). -/
theorem Xinv_decomp [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] (i : ℤ) :
    ∃ (r : ℕ) (x : Fin r → ℂ_[p] ⊗[ℚ_[p]] V), (∀ j, x j ∈ Xinv V i) ∧ KIndep x ∧
      Module.Finite ℚ_[p] (Xinv V i) ∧
        Module.finrank ℚ_[p] (Xinv V i) = Module.finrank ℚ_[p] K * r := by
  refine kSpan_decomp (Xinv V i) (fun k x hx => smul_mem_Xinv i k hx) (Module.finrank ℚ_[p] V)
    fun r x hxX hx => ?_
  have h := sum_rank_Xinv_le (T := 1) i (fun _ => r) (fun _ => x)
    (fun j l => by
      have hj : ((j : ℕ) : ℤ) = 0 := by rw [Fin.val_eq_zero j]; rfl
      rw [hj, add_zero]
      exact hxX l) (fun _ => hx)
  simpa using h

variable (V) in
/-- `dim_{ℚ_p}` of the image of `grD j`. -/
def rkGr (j : ℤ) : ℕ := Module.finrank ℚ_[p] (LinearMap.range (grD (W := V) j))

/-- `dim Filⁱ ≤ dim Filⁱ⁺¹ + dim (range grD)` (PROVED). -/
theorem finrank_Fil_le_succ_range [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K)
    [FiniteDimensional ℚ_[p] V] (j : ℤ) :
    Module.finrank ℚ_[p] (Fil V j) ≤ Module.finrank ℚ_[p] (Fil V (j + 1)) + rkGr V j := by
  have hfj := Fil_finite hK (V := V) j
  have hfj1 := Fil_finite hK (V := V) (j + 1)
  let f : Fil V j →ₗ[ℚ_[p]] ℂ_[p] ⊗[ℚ_[p]] V := grD j
  have hrn := @LinearMap.finrank_range_add_finrank_ker ℚ_[p] (Fil V j) _ _ _
    (@Submodule.addCommGroup ℚ_[p] (DdR V) _ (Submodule.addCommGroup _) _ (Fil V j)) _
    (ℂ_[p] ⊗[ℚ_[p]] V) _ _ hfj f
  let ι : LinearMap.ker f →ₗ[ℚ_[p]] Fil V (j + 1) :=
    LinearMap.codRestrict (Fil V (j + 1)) ((Fil V j).subtype ∘ₗ (LinearMap.ker f).subtype)
      (fun x => (grD_eq_zero_iff j (x : Fil V j)).mp x.2)
  have hι : Function.Injective ι := by
    intro x y hxy
    have h := congrArg (fun z : Fil V (j + 1) => (z : DdR V)) hxy
    exact (LinearMap.ker f).injective_subtype ((Fil V j).injective_subtype h)
  have hker : Module.finrank ℚ_[p] (LinearMap.ker f) ≤ Module.finrank ℚ_[p] (Fil V (j + 1)) :=
    LinearMap.finrank_le_finrank_of_injective hι
  unfold rkGr
  change Module.finrank ℚ_[p] (Fil V j) ≤ Module.finrank ℚ_[p] (Fil V (j + 1)) +
    Module.finrank ℚ_[p] (LinearMap.range f)
  omega

theorem range_grD_le (hgal : TGalois p) (j : ℤ) : LinearMap.range (grD (W := V) j) ≤ Xinv V j := by
  rintro _ ⟨x, rfl⟩ g
  exact cpTensorAct_grD hgal j g x

theorem rkGr_le (hgal : TGalois p) (j : ℤ) [Module.Finite ℚ_[p] (Xinv V j)] :
    rkGr V j ≤ Module.finrank ℚ_[p] (Xinv V j) :=
  Submodule.finrank_mono (range_grD_le hgal j)

theorem range_grD_eq (hgal : TGalois p) (j : ℤ) [Module.Finite ℚ_[p] (Xinv V j)]
    (h : rkGr V j = Module.finrank ℚ_[p] (Xinv V j)) :
    LinearMap.range (grD (W := V) j) = Xinv V j :=
  Submodule.eq_of_le_of_finrank_eq (range_grD_le hgal j) h

theorem rkGr_le' (hgal : TGalois p) (j : ℤ) (r : ℕ) (hf : Module.Finite ℚ_[p] (Xinv V j))
    (hd : Module.finrank ℚ_[p] (Xinv V j) = Module.finrank ℚ_[p] K * r) :
    rkGr V j ≤ Module.finrank ℚ_[p] K * r := by
  rw [← hd]
  exact rkGr_le hgal j

theorem range_grD_eq' (hgal : TGalois p) (j : ℤ) (r : ℕ) (hf : Module.Finite ℚ_[p] (Xinv V j))
    (hd : Module.finrank ℚ_[p] (Xinv V j) = Module.finrank ℚ_[p] K * r)
    (h : rkGr V j = Module.finrank ℚ_[p] K * r) :
    LinearMap.range (grD (W := V) j) = Xinv V j :=
  range_grD_eq hgal j (h.trans hd.symm)

/-- The graded-surjectivity input of the Kato-formula proof. -/
def GrDSurj (V : TopRep.{u} ℚ_[p] (GK p K)) : Prop :=
  ∀ (i : ℤ) (w : ℂ_[p] ⊗[ℚ_[p]] V), w ∈ Xinv V i → ∃ e : Fil V i, grD i e = w

/-- The dimension squeeze (PROVED). -/
theorem range_grD_eq_of_squeeze [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K)
    (hgal : TGalois p) [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V) (a : ℤ) (T : ℕ)
    (hFa : Fil V a = ⊤) (hFb : Fil V (a + T) = ⊥) (rr : ℕ → ℕ)
    (hfin : ∀ j : ℕ, Module.Finite ℚ_[p] (Xinv V (a + (j : ℤ))))
    (hdim : ∀ j : ℕ, Module.finrank ℚ_[p] (Xinv V (a + (j : ℤ))) = Module.finrank ℚ_[p] K * rr j)
    (hup : ∑ j ∈ Finset.range T, rr j ≤ Module.finrank ℚ_[p] V) (j0 : ℕ) (hj0 : j0 < T) :
    LinearMap.range (grD (W := V) (a + (j0 : ℤ))) = Xinv V (a + (j0 : ℤ)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, ∀ j, R j = rkGr V (a + (j : ℤ)) := ⟨_, fun _ => rfl⟩
  have hRX : ∀ j, R j ≤ Module.finrank ℚ_[p] K * rr j := by
    intro j
    rw [hR j]
    exact rkGr_le' hgal (a + (j : ℤ)) (rr j) (hfin j) (hdim j)
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℕ, ∀ j, F j = Module.finrank ℚ_[p] (Fil V j) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ t : ℕ, F (a + (t : ℤ)) ≤ F (a + ((t + 1 : ℕ) : ℤ)) + R t := by
    intro t
    have h := finrank_Fil_le_succ_range hK (V := V) (a + (t : ℤ))
    have e : a + ((t + 1 : ℕ) : ℤ) = a + (t : ℤ) + 1 := by push_cast; ring
    rw [hF, hF, hR, e]
    exact h
  have htel : ∀ t : ℕ, F a ≤ F (a + (t : ℤ)) + ∑ j ∈ Finset.range t, R j := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have := hstep t
      omega
  have hlow := htel T
  rw [hF, hF, hFb, finrank_bot, zero_add, hFa, finrank_top] at hlow
  have hV' : Module.finrank ℚ_[p] (DdR V) =
      Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V := hV
  rw [hV'] at hlow
  have hXsum : ∑ j ∈ Finset.range T, Module.finrank ℚ_[p] K * rr j =
      Module.finrank ℚ_[p] K * ∑ j ∈ Finset.range T, rr j := by
    rw [Finset.mul_sum]
  have hsumle : ∑ j ∈ Finset.range T, R j ≤
      ∑ j ∈ Finset.range T, Module.finrank ℚ_[p] K * rr j :=
    Finset.sum_le_sum fun j _ => hRX j
  have hsumeq : ∑ j ∈ Finset.range T, R j =
      ∑ j ∈ Finset.range T, Module.finrank ℚ_[p] K * rr j := by
    have := Nat.mul_le_mul_left (Module.finrank ℚ_[p] K) hup
    omega
  have hRj0 : R j0 = Module.finrank ℚ_[p] K * rr j0 :=
    (Finset.sum_eq_sum_iff_of_le fun j _ => hRX j).mp hsumeq j0 (Finset.mem_range.mpr hj0)
  exact range_grD_eq' hgal _ _ (hfin j0) (hdim j0) ((hR j0).symm.trans hRj0)

/-- `K`-ranks `rr j` of `(ℂ_p(a + j) ⊗ V)^{G_K}`, with partial sums at most `dim V` (PROVED). -/
theorem Xinv_family [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] (a : ℤ) :
    ∃ rr : ℕ → ℕ, (∀ j : ℕ, Module.Finite ℚ_[p] (Xinv V (a + (j : ℤ)))) ∧
      (∀ j : ℕ, Module.finrank ℚ_[p] (Xinv V (a + (j : ℤ))) = Module.finrank ℚ_[p] K * rr j) ∧
      ∀ T : ℕ, ∑ j ∈ Finset.range T, rr j ≤ Module.finrank ℚ_[p] V := by
  choose rr xx hxx hind hfin hdim using fun j : ℕ => Xinv_decomp (V := V) (a + (j : ℤ))
  refine ⟨rr, hfin, hdim, fun T => ?_⟩
  have h := sum_rank_Xinv_le (T := T) a (fun j => rr j) (fun j => xx j)
    (fun j l => hxx j l) (fun j => hind j)
  rwa [Fin.sum_univ_eq_sum_range (fun j => rr j)] at h

theorem range_grD_eq_of_bounds [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K)
    (hgal : TGalois p) [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V) (a : ℤ) (T : ℕ)
    (hFa : Fil V a = ⊤) (hFb : Fil V (a + T) = ⊥) (j0 : ℕ) (hj0 : j0 < T) :
    LinearMap.range (grD (W := V) (a + (j0 : ℤ))) = Xinv V (a + (j0 : ℤ)) := by
  obtain ⟨rr, hfin, hdim, hup⟩ := Xinv_family (V := V) a
  exact range_grD_eq_of_squeeze hK hgal hV a T hFa hFb rr hfin hdim (hup T) j0 hj0

theorem exists_grD_of_range_eq {k : ℤ} (h : LinearMap.range (grD (W := V) k) = Xinv V k)
    {w : ℂ_[p] ⊗[ℚ_[p]] V} (hw : w ∈ Xinv V k) : ∃ e : Fil V k, grD k e = w := by
  rw [← h] at hw
  exact LinearMap.mem_range.mp hw

theorem exists_grD_of_bounds [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K)
    (hgal : TGalois p) [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V) (a : ℤ) (T : ℕ)
    (hFa : Fil V a = ⊤) (hFb : Fil V (a + T) = ⊥) (j0 : ℕ) (hj0 : j0 < T)
    {w : ℂ_[p] ⊗[ℚ_[p]] V} (hw : w ∈ Xinv V (a + (j0 : ℤ))) :
    ∃ e : Fil V (a + (j0 : ℤ)), grD (a + (j0 : ℤ)) e = w :=
  exists_grD_of_range_eq (range_grD_eq_of_bounds hK hgal hV a T hFa hFb j0 hj0) hw

theorem exists_grD_of_bounds' [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K)
    (hgal : TGalois p) [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V) (a : ℤ) (T : ℕ)
    (hFa : Fil V a = ⊤) (hFb : Fil V (a + T) = ⊥) (j0 : ℕ) (hj0 : j0 < T) (i : ℤ)
    (hai : a + (j0 : ℤ) = i) {w : ℂ_[p] ⊗[ℚ_[p]] V} (hw : w ∈ Xinv V i) :
    ∃ e : Fil V i, grD i e = w := by
  subst hai
  exact exists_grD_of_bounds hK hgal hV a T hFa hFb j0 hj0 hw

/-- A window `[a, a + T)` around `i` with `Fil^a = D_dR` and `Fil^{a+T} = 0` (PROVED). -/
theorem exists_Fil_window [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K)
    [FiniteDimensional ℚ_[p] V] (i : ℤ) :
    ∃ (a : ℤ) (T : ℕ), Fil V a = ⊤ ∧ Fil V (a + T) = ⊥ ∧ a ≤ i ∧ i < a + T := by
  obtain ⟨M, hM⟩ := exists_Fil_eq_top hK (V := V) (filBExhaustive_proof p)
  obtain ⟨N, hN⟩ := exists_Fil_eq_bot hK (V := V) (filBSeparated_proof p)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = min (-(M : ℤ)) i := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = max (N : ℤ) (i + 1) - a :=
    ⟨(max (N : ℤ) (i + 1) - a).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h1 : a ≤ -(M : ℤ) := by omega
  have h2 : (N : ℤ) ≤ a + T := by omega
  have h3 : a ≤ i := by omega
  have h4 : i < a + T := by omega
  refine ⟨a, T, ?_, ?_, h3, h4⟩
  · rw [eq_top_iff, ← hM]
    exact Fil_antitone V h1
  · rw [eq_bot_iff, ← hN]
    exact Fil_antitone V h2

/-- **`grⁱ D_dR(V) → (ℂ_p(i) ⊗ V)^{G_K}` is onto for de Rham `V`** (PROVED: dimension squeeze). -/
theorem grD_surjective [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K) (hgal : TGalois p)
    [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V) : GrDSurj V := by
  intro i w hw
  obtain ⟨a, T, hFa, hFb, h3, h4⟩ := exists_Fil_window hK (V := V) i
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, (j0 : ℤ) = i - a :=
    ⟨(i - a).toNat, Int.toNat_of_nonneg (sub_nonneg.mpr h3)⟩
  have hj0T : j0 < T := by
    have h1 : (j0 : ℤ) < (T : ℤ) := by
      rw [hj0]
      linarith
    exact_mod_cast h1
  exact exists_grD_of_bounds' hK hgal hV a T hFa hFb j0 hj0T i (by rw [hj0]; ring) hw

end ZInQ.Contrib.PAdicHodge
