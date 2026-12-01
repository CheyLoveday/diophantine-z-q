import ZInQKernel.Contrib.OneProof.K16BadPlaceH1

/-!
# K16 bad places, B1: naturality and Frobenius

Continuation of `K16BadPlaceH1`.

* `contH1MapAdd φ hφ`, `badCokerMap φ hφ`: the maps induced by a `G`-equivariant additive map
  `φ : M →+ M'` on `H¹` and on `M^N ⧸ (F - 1) M^N`; **`thetaH1_natural`**: `Θ` commutes with
  them (hence so does `badH1Equiv`, `badH1Equiv_natural`).
* `frobCocycleTw ψ hψ Fr hFr`, `frobH1Tw`: the Frobenius on cocycles and on `H¹`,
  `(Φ · f)(σ) = Fr (f (ψ σ))`, for `ψ : G →* G` continuous and `Fr : M →+ M` with
  `Fr (ψ g • m) = g • Fr m` (for `ψ = Φ⁻¹ (-) Φ` and `Fr` the action of a Frobenius lift `Φ`).
* `badCokerFrob`: the map induced by `Fr` on `M^N ⧸ (F - 1) M^N`, under `ψ N ≤ N`, the tame
  relation `F⁻¹ ψ(F)^q ∈ N ⊔ U` (every open `U`) and discreteness.
* **`thetaH1_frob`**: `q • Θ (Φ x) = Fr̄ (Θ x)` (so Frobenius acts on `M^N ⧸ (F - 1) M^N` as
  `q⁻¹ Fr̄` when `q` is invertible, as for `M(-1)` in the unramified case).
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicCohomology

section Helpers

variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {N : Subgroup G} {F : G}

/-- The class of an `N`-invariant element in `M^N ⧸ (F - 1) M^N`. -/
def cokMk (N : Subgroup G) (F : G) {x : M} (hx : x ∈ invN N M) : badCoker N F M :=
  QuotientAddGroup.mk ⟨x, hx⟩

theorem cokMk_congr {x y : M} (hx : x ∈ invN N M) (hy : y ∈ invN N M) (h : x = y) :
    cokMk N F hx = cokMk N F hy := by
  subst h
  rfl

theorem cokMk_add {x y : M} (hx : x ∈ invN N M) (hy : y ∈ invN N M) :
    cokMk N F (AddSubgroup.add_mem _ hx hy) = cokMk N F hx + cokMk N F hy := rfl

theorem frobNm_mem (hN : N.Normal) {z : M} (hz : z ∈ invN N M) (j : ℕ) :
    frobNm F z j ∈ invN N M :=
  AddSubgroup.sum_mem _ fun _ _ => smul_mem_invN hN _ hz

theorem frobNm_succ (z : M) (j : ℕ) : frobNm F z (j + 1) = frobNm F z j + F ^ j • z := by
  unfold frobNm
  rw [Finset.sum_range_succ]

/-- Telescoping: `F • Nm_j z - Nm_j z = F ^ j • z - z`. -/
theorem frobNm_telescope (z : M) (j : ℕ) :
    F • frobNm F z j - frobNm F z j = F ^ j • z - z := by
  induction j with
  | zero => simp [frobNm]
  | succ j ih =>
    rw [frobNm_succ, smul_add, ← mul_smul, ← pow_succ']
    rw [show F • frobNm F z j + F ^ (j + 1) • z - (frobNm F z j + F ^ j • z) =
      (F • frobNm F z j - frobNm F z j) + F ^ (j + 1) • z - F ^ j • z by abel, ih]
    abel

theorem cokMk_pow_smul (hN : N.Normal) {z : M} (hz : z ∈ invN N M) (j : ℕ) :
    cokMk N F (smul_mem_invN hN (F ^ j) hz) = cokMk N F hz := by
  unfold cokMk
  rw [QuotientAddGroup.eq]
  refine ⟨⟨-frobNm F z j, AddSubgroup.neg_mem _ (frobNm_mem hN hz j)⟩, ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, smul_neg]
  have h := frobNm_telescope (F := F) z j
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

theorem cokMk_frobNm (hN : N.Normal) {z : M} (hz : z ∈ invN N M) (j : ℕ) :
    cokMk N F (frobNm_mem (F := F) hN hz j) = j • cokMk N F hz := by
  induction j with
  | zero =>
    rw [zero_nsmul]
    unfold cokMk
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨0, by simp [frobNm]⟩
  | succ j ih =>
    rw [cokMk_congr _ (AddSubgroup.add_mem _ (frobNm_mem (F := F) hN hz j)
      (smul_mem_invN hN (F ^ j) hz)) (frobNm_succ z j),
      cokMk_add (frobNm_mem (F := F) hN hz j) (smul_mem_invN hN (F ^ j) hz), ih,
      cokMk_pow_smul hN hz j, succ_nsmul]

/-- Values of a cocycle on powers: `f (g ^ j) = ∑_{i < j} g ^ i • f g`. -/
theorem cocycle_pow_eq_frobNm {f : G → M} (hf : ∀ g h : G, f (g * h) = f g + g • f h) (g : G)
    (j : ℕ) : f (g ^ j) = frobNm g (f g) j := by
  induction j with
  | zero => simp [frobNm, cocycle_one hf]
  | succ j ih => rw [pow_succ, hf, ih, frobNm_succ]

end Helpers

section Natural

variable {G : Type u} [Group G] [TopologicalSpace G] {M : Type v} [AddCommGroup M]
  [DistribMulAction G M] {M' : Type w} [AddCommGroup M'] [DistribMulAction G M']
  {N : Subgroup G} {F : G}

/-- An equivariant additive map on continuous cocycles. -/
def cocycleMapAdd (φ : M →+ M') (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) :
    contCocycles1 G M →+ contCocycles1 G M' where
  toFun f := ⟨fun σ => φ ((f : G → M) σ), f.2.1.comp φ, fun g h => by
    show φ ((f : G → M) (g * h)) = φ ((f : G → M) g) + g • φ ((f : G → M) h)
    rw [f.2.2, map_add, hφ]⟩
  map_zero' := by
    apply Subtype.ext
    funext σ
    exact map_zero φ
  map_add' f f' := by
    apply Subtype.ext
    funext σ
    exact map_add φ _ _

theorem cocycleMapAdd_apply (φ : M →+ M') (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m)
    (f : contCocycles1 G M) (σ : G) :
    ((cocycleMapAdd φ hφ f : contCocycles1 G M') : G → M') σ = φ ((f : G → M) σ) := rfl

/-- The map on `H¹` induced by an equivariant additive map. -/
def contH1MapAdd (φ : M →+ M') (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) :
    contH1 G M →+ contH1 G M' :=
  QuotientAddGroup.map _ _ (cocycleMapAdd φ hφ) (by
    rintro f ⟨m, hm⟩
    refine ⟨φ m, fun g => ?_⟩
    rw [cocycleMapAdd_apply, hm g, map_sub, hφ])

omit [TopologicalSpace G] in
theorem invNMap_mem (φ : M →+ M') (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) {x : M}
    (hx : x ∈ invN N M) : φ x ∈ invN N M' := by
  intro n hn
  rw [← hφ, hx n hn]

/-- The map induced on `N`-invariants. -/
def invNMap (φ : M →+ M') (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) :
    invN N M →+ invN N M' where
  toFun x := ⟨φ x, invNMap_mem φ hφ x.2⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ (x : M) y)

/-- The map induced on `M^N ⧸ (F - 1) M^N`. -/
def badCokerMap (φ : M →+ M') (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) :
    badCoker N F M →+ badCoker N F M' :=
  QuotientAddGroup.map _ _ (invNMap φ hφ) (by
    rintro x ⟨y, hy⟩
    refine ⟨invNMap (N := N) φ hφ y, ?_⟩
    change φ (x : M) = F • φ (y : M) - φ y
    rw [hy, map_sub, hφ])

/-- **Naturality of `Θ`** in the coefficients. -/
theorem thetaH1_natural (hq : HasTwoAdicFrobenius N F) (hM : IsTwoPrimary M)
    (hM' : IsTwoPrimary M') (φ : M →+ M') (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m)
    (x : contH1 G M) :
    thetaH1 hq hM' (contH1MapAdd φ hφ x) = badCokerMap φ hφ (thetaH1 hq hM x) := by
  induction x using QuotientAddGroup.induction_on with
  | H f =>
    obtain ⟨m, hm⟩ := exists_restrict_coboundary hq hM f.2.1 f.2.2
    have hm' : ∀ n ∈ N, ((cocycleMapAdd φ hφ f : contCocycles1 G M') : G → M') n =
        n • φ m - φ m := by
      intro n hn
      rw [cocycleMapAdd_apply, hm n hn, map_sub, hφ]
    change thetaH1 hq hM' (QuotientAddGroup.mk (cocycleMapAdd φ hφ f)) = _
    rw [thetaH1_mk hq hM' _ hm', thetaH1_mk hq hM f hm]
    change _ = QuotientAddGroup.mk (invNMap (N := N) φ hφ _)
    congr 1
    apply Subtype.ext
    change φ ((f : G → M) F) - (F • φ m - φ m) = φ ((f : G → M) F - (F • m - m))
    rw [map_sub, map_sub, hφ]

variable [IsTopologicalGroup G]

theorem badH1Equiv_natural (hq : HasTwoAdicFrobenius N F) (hdisc : IsDiscreteAction G M)
    (hM : IsTwoPrimary M) (hdisc' : IsDiscreteAction G M') (hM' : IsTwoPrimary M')
    (φ : M →+ M') (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (x : contH1 G M) :
    badH1Equiv hq hdisc' hM' (contH1MapAdd φ hφ x) =
      badCokerMap φ hφ (badH1Equiv hq hdisc hM x) :=
  thetaH1_natural hq hM hM' φ hφ x

end Natural

section Frobenius

variable {G : Type u} [Group G] [TopologicalSpace G] {M : Type v} [AddCommGroup M]
  [DistribMulAction G M] {N : Subgroup G} {F : G}

/-- The Frobenius on cocycles: `(Φ · f)(σ) = Fr (f (ψ σ))`. -/
def frobCocycleTw (ψ : G →* G) (hψ : Continuous ψ) (Fr : M →+ M)
    (hFr : ∀ (g : G) (m : M), Fr (ψ g • m) = g • Fr m) :
    contCocycles1 G M →+ contCocycles1 G M where
  toFun f := ⟨fun σ => Fr ((f : G → M) (ψ σ)), (f.2.1.comp_continuous hψ).comp Fr,
    fun g h => by
      show Fr ((f : G → M) (ψ (g * h))) = Fr ((f : G → M) (ψ g)) + g • Fr ((f : G → M) (ψ h))
      rw [map_mul, f.2.2, map_add, hFr]⟩
  map_zero' := by
    apply Subtype.ext
    funext σ
    exact map_zero Fr
  map_add' f f' := by
    apply Subtype.ext
    funext σ
    exact map_add Fr _ _

theorem frobCocycleTw_apply (ψ : G →* G) (hψ : Continuous ψ) (Fr : M →+ M)
    (hFr : ∀ (g : G) (m : M), Fr (ψ g • m) = g • Fr m) (f : contCocycles1 G M) (σ : G) :
    ((frobCocycleTw ψ hψ Fr hFr f : contCocycles1 G M) : G → M) σ = Fr ((f : G → M) (ψ σ)) :=
  rfl

/-- The Frobenius on `H¹`. -/
def frobH1Tw (ψ : G →* G) (hψ : Continuous ψ) (Fr : M →+ M)
    (hFr : ∀ (g : G) (m : M), Fr (ψ g • m) = g • Fr m) : contH1 G M →+ contH1 G M :=
  QuotientAddGroup.map _ _ (frobCocycleTw ψ hψ Fr hFr) (by
    rintro f ⟨m, hm⟩
    refine ⟨Fr m, fun g => ?_⟩
    rw [frobCocycleTw_apply, hm, map_sub, hFr])

omit [TopologicalSpace G] in
theorem frob_mem_invN {ψ : G →* G} (hψN : ∀ n ∈ N, ψ n ∈ N) {Fr : M →+ M}
    (hFr : ∀ (g : G) (m : M), Fr (ψ g • m) = g • Fr m) {x : M} (hx : x ∈ invN N M) :
    Fr x ∈ invN N M := by
  intro n hn
  rw [← hFr, hx _ (hψN n hn)]

omit [TopologicalSpace G] in
/-- `Fr` restricted to `N`-invariants. -/
def invNFrob {ψ : G →* G} (hψN : ∀ n ∈ N, ψ n ∈ N) (Fr : M →+ M)
    (hFr : ∀ (g : G) (m : M), Fr (ψ g • m) = g • Fr m) : invN N M →+ invN N M where
  toFun x := ⟨Fr x, frob_mem_invN hψN hFr x.2⟩
  map_zero' := Subtype.ext (map_zero Fr)
  map_add' x y := Subtype.ext (map_add Fr (x : M) y)

/-- With the tame relation, `F • y = ψ(F)^q • y` on `N`-invariants. -/
theorem smul_eq_tame (hdisc : IsDiscreteAction G M) {ψ : G →* G} {q : ℕ}
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) {y : M}
    (hy : y ∈ invN N M) : ψ F ^ q • y = F • y := by
  set S := MulAction.stabilizer G y
  have hNS : N ≤ S := fun n hn => hy n hn
  have h : (F⁻¹ * ψ F ^ q) • y = y := (sup_le hNS le_rfl) (htame S (hdisc y))
  rw [mul_smul] at h
  have h' := congrArg (F • ·) h
  simpa using h'

/-- **The Frobenius on `M^N ⧸ (F - 1) M^N`.** -/
def badCokerFrob (hN : N.Normal) (hdisc : IsDiscreteAction G M) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (Fr : M →+ M) (hFr : ∀ (g : G) (m : M), Fr (ψ g • m) = g • Fr m)
    (q : ℕ) (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) :
    badCoker N F M →+ badCoker N F M :=
  QuotientAddGroup.map _ _ (invNFrob hψN Fr hFr) (by
    rintro x ⟨y, hy⟩
    have hz : Fr (y : M) ∈ invN N M := frob_mem_invN hψN hFr y.2
    refine ⟨⟨frobNm F (Fr y) q, frobNm_mem hN hz q⟩, ?_⟩
    change Fr (x : M) = F • frobNm F (Fr y) q - frobNm F (Fr y) q
    rw [frobNm_telescope, hy, map_sub, ← smul_eq_tame hdisc htame y.2, ← map_pow, hFr])

theorem badCokerFrob_cokMk (hN : N.Normal) (hdisc : IsDiscreteAction G M) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (Fr : M →+ M) (hFr : ∀ (g : G) (m : M), Fr (ψ g • m) = g • Fr m)
    (q : ℕ) (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) {x : M}
    (hx : x ∈ invN N M) :
    badCokerFrob hN hdisc hψN Fr hFr q htame (cokMk N F hx) =
      cokMk N F (frob_mem_invN hψN hFr hx) := rfl

/-- **Frobenius compatibility of `Θ`**: `q • Θ (Φ x) = Fr̄ (Θ x)`. -/
theorem thetaH1_frob [IsTopologicalGroup G] (hq : HasTwoAdicFrobenius N F)
    (hdisc : IsDiscreteAction G M) (hM : IsTwoPrimary M) {ψ : G →* G} (hψ : Continuous ψ)
    (hψN : ∀ n ∈ N, ψ n ∈ N) (Fr : M →+ M) (hFr : ∀ (g : G) (m : M), Fr (ψ g • m) = g • Fr m)
    (q : ℕ) (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U)
    (x : contH1 G M) :
    q • thetaH1 hq hM (frobH1Tw ψ hψ Fr hFr x) =
      badCokerFrob hq.normal hdisc hψN Fr hFr q htame (thetaH1 hq hM x) := by
  induction x using QuotientAddGroup.induction_on with
  | H f =>
    have hN := hq.normal
    have hf := f.2.2
    obtain ⟨m, hm⟩ := exists_restrict_coboundary hq hM f.2.1 f.2.2
    have hm' : ∀ n ∈ N, ((frobCocycleTw ψ hψ Fr hFr f : contCocycles1 G M) : G → M) n =
        n • Fr m - Fr m := by
      intro n hn
      rw [frobCocycleTw_apply, hm _ (hψN n hn), map_sub, hFr]
    change q • thetaH1 hq hM (QuotientAddGroup.mk (frobCocycleTw ψ hψ Fr hFr f)) = _
    rw [thetaH1_mk hq hM _ hm', thetaH1_mk hq hM f hm]
    -- the normalised cocycle
    set f₀ : G → M := fun σ => (f : G → M) σ - (σ • m - m) with hf₀
    have hc₀ : ∀ g h : G, f₀ (g * h) = f₀ g + g • f₀ h := cocycle_sub_cob hf m
    have hN₀ : ∀ n ∈ N, f₀ n = 0 := fun n hn => by simp only [hf₀, hm n hn, sub_self]
    have hmem₀ : ∀ σ, f₀ σ ∈ invN N M := fun σ => normVal_mem hN hf hm σ
    -- `f₀ F = f₀ (ψ F ^ q)` by the tame relation
    set K := zeroSubgroup ⊤ f₀ hc₀ with hK
    set U := zeroSubgroup ⊤ (f : G → M) hf ⊓ MulAction.stabilizer G m with hU
    have hUo : IsOpen (U : Set G) :=
      (isOpen_zeroSubgroup isOpen_univ f.2.1 hf).inter (hdisc _)
    have hUK : U ≤ K := by
      intro u hu
      refine ⟨trivial, ?_⟩
      have h1 : (f : G → M) u = 0 := hu.1.2
      have h2 : u • m = m := hu.2
      simp only [hf₀, h1, h2, sub_self]
    have hNK : N ≤ K := fun n hn => ⟨trivial, hN₀ n hn⟩
    have ht : F⁻¹ * ψ F ^ q ∈ K := (sup_le hNK hUK) (htame U hUo)
    have hval : f₀ (ψ F ^ q) = f₀ F := by
      have e := hc₀ F (F⁻¹ * ψ F ^ q)
      rw [mul_inv_cancel_left, ht.2, smul_zero, add_zero] at e
      exact e
    have hval' : f₀ F = frobNm (ψ F) (f₀ (ψ F)) q := by
      rw [← hval, cocycle_pow_eq_frobNm hc₀]
    -- Fr of the norm
    have hFrNm : Fr (frobNm (ψ F) (f₀ (ψ F)) q) = frobNm F (Fr (f₀ (ψ F))) q := by
      unfold frobNm
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_pow, hFr]
    have hz : Fr (f₀ (ψ F)) ∈ invN N M := frob_mem_invN hψN hFr (hmem₀ _)
    change q • cokMk N F _ = badCokerFrob hN hdisc hψN Fr hFr q htame (cokMk N F _)
    rw [badCokerFrob_cokMk]
    refine (congrArg (fun t => q • t) (cokMk_congr _ hz ?_)).trans
      ((cokMk_frobNm hN hz q).symm.trans (cokMk_congr _ _ ?_))
    · simp only [frobCocycleTw_apply, hf₀, map_sub, hFr]
    · rw [← hFrNm, ← hval']

theorem badH1Equiv_frob [IsTopologicalGroup G] (hq : HasTwoAdicFrobenius N F)
    (hdisc : IsDiscreteAction G M) (hM : IsTwoPrimary M) {ψ : G →* G} (hψ : Continuous ψ)
    (hψN : ∀ n ∈ N, ψ n ∈ N) (Fr : M →+ M) (hFr : ∀ (g : G) (m : M), Fr (ψ g • m) = g • Fr m)
    (q : ℕ) (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U)
    (x : contH1 G M) :
    q • badH1Equiv hq hdisc hM (frobH1Tw ψ hψ Fr hFr x) =
      badCokerFrob hq.normal hdisc hψN Fr hFr q htame (badH1Equiv hq hdisc hM x) :=
  thetaH1_frob hq hdisc hM hψ hψN Fr hFr q htame x

end Frobenius

end ZInQ.Contrib.K16LocalCone
