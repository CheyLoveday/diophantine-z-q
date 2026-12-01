import ZInQKernel.Contrib.OneProof.Ms2AppE.HGlobZ2
import ZInQKernel.Contrib.OneProof.Ms2AppE.L2Cyclic
import ZInQKernel.Contrib.OneProof.AppEK1.KatoReciprocityCentral

/-!
# `v₂ exp* z = v_free(z) + i + e₂` on the genuine central objects

Manuscript App. E, proof of Proposition `ex:app-central-calibration`, (E.7): tex 7657–7660
("`e₂` is the valuation of `exp*` on a generator of `L₂`") and tex 7752
("Finally `v₂ exp* z = v_free(z) + i + e₂`"). Here

* `vfree z = ℓ(H¹_glob / (ℤ₂ z + (H¹_glob)_tors))`, the index of `z` in `H¹(ℚ_S, T)/tors`
  (tex 7653, 7748–7749; the same shape as the tree's free index `mK`);
* `vexp ι ex z = v₂(ex(loc₂ z mod H¹_f))`, `ex` the composite of `exp*` and the period
  (clause R2, `KatoRecipCentral`);
* `i = iJ ι = ℓ(L₂/J₂)` (tree), and `e₂ ex g = v₂(ex g)` for a generator `g` of `L₂`.

## The argument (tex 7638–7639, 7707, 7752)

`L₂ = ℤ₂ g` is free of rank one, so `v₂(ex w) = e₂ + ℓ(L₂/ℤ₂ w)` for `w ≠ 0`
(`valuation_eq_add_length`). For `w = loc₂ z`, `ℤ₂ w ⊆ J₂ ⊆ L₂` gives
`ℓ(L₂/ℤ₂ w) = ℓ(L₂/J₂) + ℓ(J₂/ℤ₂ w)`, and `H¹_glob → J₂` is onto with kernel the torsion
(`FreeLocInjective` and the torsion-freeness of `L₂ ⊆ ℚ₂`), so `J₂/ℤ₂ w ≅ H¹_glob/(ℤ₂ z + tors)`.

## Leaves

* `LocLimFG E τ` (in `L2Cyclic.lean`) — finite generation of `H¹(ℚ₂, T_τ)` over `ℤ₂`.
* `FreeLocInjective ι` — the kernel of `H¹(ℚ_S, T) → L₂` is torsion. See its docstring.

## Headline theorems

* `expStarValuation_genuine` — `ExpStarValuation ι (vexp ι ex z) (vfree z) (e₂ ex g)` for every
  generator `g` of `L₂`, with the finiteness of `iJ ι` and of `ℓ(H¹_glob/(ℤ₂ z + tors))`.
* `exists_expStarValuation_genuine` — the same with a generator supplied by `l2_cyclic`.
* `expStarValuation_of_recipCentral` — the same for the functional `ex_τ` of clause R2.
* `not_hyp_of_torsion` — non-vacuity remark: the hypothesis `loc₂ z ∉ H¹_f` fails for the zero
  class and for every torsion class.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths

/-! ### The abstract computation -/

section Generic

variable {H L : Type} [AddCommGroup H] [Module ℤ_[2] H] [AddCommGroup L] [Module ℤ_[2] L]

/-- **`L ⊆ ℚ₂` is torsion-free**, so a `ℤ₂`-linear `φ : H → L` kills the `ℤ`-torsion of `H`.
PROVED. -/
theorem map_eq_zero_of_torsion {ex : L →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex)
    (φ : H →ₗ[ℤ_[2]] L) {t : H} (ht : t ∈ Submodule.torsion ℤ H) : φ t = 0 := by
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff t).mp ht
  have hn0 : ((n : ℤ) : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero n)
  have h1 : (n : ℤ) • φ t = 0 := by
    rw [← map_zsmul, Submonoid.smul_def] at *
    rw [hn, map_zero]
  apply hex
  have h2 := congrArg ex h1
  rw [map_zsmul, zsmul_eq_mul, map_zero] at h2
  rw [map_zero]
  exact (mul_eq_zero.mp h2).resolve_left hn0

/-- **The abstract form of tex 7752.** Let `L = ℤ₂ g` carry an injective `ℤ₂`-linear
`ex : L → ℚ₂`, let `φ : H → L` be `ℤ₂`-linear with image `J` and torsion kernel, and let
`φ z ≠ 0`. Then `ℓ(L/J)` and `ℓ(H/(ℤ₂ z + tors))` are finite and
`v₂(ex(φ z)) = ℓ(H/(ℤ₂ z + tors)) + ℓ(L/J) + v₂(ex g)`. PROVED. -/
theorem valuation_index_generic {ex : L →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex) {g : L}
    (hg : Submodule.span ℤ_[2] {g} = ⊤) (φ : H →ₗ[ℤ_[2]] L) (J : AddSubgroup L)
    (hJ : ∀ y, y ∈ J ↔ ∃ c, φ c = y)
    (hker : ∀ w, φ w = 0 → w ∈ Submodule.torsion ℤ H) {z : H} (hz : φ z ≠ 0) :
    length ℤ (L ⧸ J) ≠ ⊤ ∧
      length ℤ (H ⧸ ((Submodule.span ℤ_[2] {z}).restrictScalars ℤ ⊔
        Submodule.torsion ℤ H)) ≠ ⊤ ∧
      (ex (φ z)).valuation =
        ((length ℤ (H ⧸ ((Submodule.span ℤ_[2] {z}).restrictScalars ℤ ⊔
          Submodule.torsion ℤ H))).toNat : ℤ) + ((length ℤ (L ⧸ J)).toNat : ℤ) +
          (ex g).valuation := by
  set K : Submodule ℤ H := (Submodule.span ℤ_[2] {z}).restrictScalars ℤ ⊔
    Submodule.torsion ℤ H with hK
  obtain ⟨a, ha, hza, hg0, hcard⟩ := card_quot_generator hex hg hz
  set W : AddSubgroup L := (Submodule.span ℤ_[2] {φ z}).toAddSubgroup with hW
  have hWidx : W.index = 2 ^ a.valuation := hcard
  have hWJ : W ≤ J := by
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact (hJ _).mpr ⟨c • z, map_smul _ _ _⟩
  let φ' : H →+ J :=
    { toFun := fun c => ⟨φ c, (hJ _).mpr ⟨c, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun c d => Subtype.ext (map_add φ c d) }
  have hφ' : Function.Surjective φ' := by
    rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := (hJ y).mp hy
    exact ⟨c, rfl⟩
  have hcomap : (W.addSubgroupOf J).comap φ' = K.toAddSubgroup := by
    ext c
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup]
    change φ c ∈ Submodule.span ℤ_[2] {φ z} ↔ c ∈ K
    constructor
    · intro hc
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hc
      have h0 : φ (c - b • z) = 0 := by rw [map_sub, map_smul, hb, sub_self]
      refine Submodule.mem_sup.mpr ⟨b • z, ?_, c - b • z, hker _ h0, add_sub_cancel _ _⟩
      exact (Submodule.restrictScalars_mem ℤ _ _).mpr
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))
    · intro hc
      obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.mp hc
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp
        ((Submodule.restrictScalars_mem ℤ _ _).mp hy)
      rw [map_add, map_eq_zero_of_torsion hex φ ht, add_zero, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hrel : W.relIndex J = K.toAddSubgroup.index := by
    rw [← hcomap, AddSubgroup.index_comap_of_surjective _ hφ']
    rfl
  have hmul : K.toAddSubgroup.index * J.index = 2 ^ a.valuation := by
    rw [← hrel, AddSubgroup.relIndex_mul_index hWJ, hWidx]
  obtain ⟨k₁, -, hk₁⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hmul)
  obtain ⟨k₂, -, hk₂⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ hmul)
  have hsum : k₁ + k₂ = a.valuation := by
    rw [hk₁, hk₂, ← pow_add] at hmul
    exact Nat.pow_right_injective le_rfl hmul
  have hlK : length ℤ (H ⧸ K) = k₁ := length_int_eq_of_card hk₁
  have hlJ : length ℤ (L ⧸ J) = k₂ := length_int_eq_of_card hk₂
  refine ⟨by rw [hlJ]; exact ENat.natCast_ne_top _, by rw [hlK]; exact ENat.natCast_ne_top _, ?_⟩
  rw [hlK, hlJ, ENat.toNat_natCast, ENat.toNat_natCast, hza, map_smul, smul_padic_eq,
    Padic.valuation_mul (PadicInt.coe_ne_zero.mpr ha) hg0, PadicInt.valuation_coe, ← hsum]
  push_cast
  ring

end Generic

/-! ### The genuine central objects -/

section Central

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} {τ : LocType2}

/-- **`v_free(z)`**: the index of `z` in `H¹(ℚ_S, T)/tors`,
`ℓ(H¹_glob / (ℤ₂ z + (H¹_glob)_tors))` (tex 7653, 7748–7749), as a natural number. -/
def vfree (z : HGlob E fam hN x 1) : ℕ :=
  (length ℤ (HGlob E fam hN x 1 ⧸ ((Submodule.span ℤ_[2] {z}).restrictScalars ℤ ⊔
    Submodule.torsion ℤ (HGlob E fam hN x 1)))).toNat

variable [E.IsElliptic]

/-- **`v₂ exp* z`**: the valuation of `ex(loc₂ z mod H¹_f)`, `ex` the composite of `exp*` with
the period (clause R2). -/
def vexp (ι : CentralComparison E fam hN x τ) (ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2])
    (z : HGlob E fam hN x 1) : ℤ :=
  (ex (L2.mk E τ (kumLoc ι z))).valuation

/-- **Leaf — the kernel of `H¹(ℚ_S, T) → L₂` is torsion.** A global class whose localization at
two lies in `H¹_f(ℚ₂, T)` is torsion.

Manuscript: tex 7693–7714 (used implicitly at tex 7752). The kernel of `H¹(ℚ_S, T) → L₂` is the
compact Selmer group `lim_n Sel_{2^n}`-type object cut out by the finite-place Kummer conditions
(at finite `v ≠ 2` the compact Kummer image is all of local `H¹`, and there is no real degree-one
condition, tex 7707–7711); at Selmer corank zero (`Sel_{2^∞}(E^h/ℚ)` finite, Mordell–Weil rank
zero, tex 7693–7694) this compact Selmer group is torsion. What is missing to prove it here: the
identification of the kernel with the compact Selmer group on the genuine objects (the
Poitou–Tate/Kummer comparison of tex 7695–7714, Nekovář, *Selmer complexes*, 5.7.1.4–5.7.1.7),
and the corank-zero hypothesis, neither of which is stated on these objects in the tree. -/
def FreeLocInjective (ι : CentralComparison E fam hN x τ) : Prop :=
  ∀ w : HGlob E fam hN x 1, L2.mk E τ (kumLoc ι w) = 0 →
    w ∈ Submodule.torsion ℤ (HGlob E fam hN x 1)

/-- **(E.7), tex 7752: `v₂ exp* z = v_free(z) + i + e₂`** on the genuine objects, for every
generator `g` of `L₂`, every injective `ℤ₂`-linear `ex : L₂ → ℚ₂`, and every global class `z`
whose localization at two is not in `H¹_f`; with `i = ℓ(L₂/J₂)` and `ℓ(H¹_glob/(ℤ₂ z + tors))`
finite. PROVED from the leaf `FreeLocInjective`. -/
theorem expStarValuation_genuine (ι : CentralComparison E fam hN x τ)
    {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex) (hfree : FreeLocInjective ι)
    {g : L2 E τ} (hg : Submodule.span ℤ_[2] {g} = ⊤) {z : HGlob E fam hN x 1}
    (hz : kumLoc ι z ∉ H1f E τ) :
    iJ ι ≠ ⊤ ∧
      length ℤ (HGlob E fam hN x 1 ⧸ ((Submodule.span ℤ_[2] {z}).restrictScalars ℤ ⊔
        Submodule.torsion ℤ (HGlob E fam hN x 1))) ≠ ⊤ ∧
      ExpStarValuation ι (vexp ι ex z) (vfree z) (e₂ ex g) := by
  have hz' : (L2.mk E τ ∘ₗ kumLocZ2 ι) z ≠ 0 := fun h =>
    hz ((L2.mk_eq_zero_iff E τ _).mp h)
  obtain ⟨h1, h2, h3⟩ := valuation_index_generic hex hg (L2.mk E τ ∘ₗ kumLocZ2 ι) (J₂ ι)
    (mem_J₂_iff ι) hfree hz'
  exact ⟨h1, h2, h3⟩

/-- **(E.7), tex 7752, with a generator of `L₂`** supplied by `l2_cyclic` from the leaf
`LocLimFG`. PROVED from `LocLimFG` and `FreeLocInjective`. -/
theorem exists_expStarValuation_genuine (ι : CentralComparison E fam hN x τ)
    (hfg : LocLimFG E τ) {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex)
    (hfree : FreeLocInjective ι) {z : HGlob E fam hN x 1} (hz : kumLoc ι z ∉ H1f E τ) :
    ∃ g : L2 E τ, Submodule.span ℤ_[2] {g} = ⊤ ∧ iJ ι ≠ ⊤ ∧
      ExpStarValuation ι (vexp ι ex z) (vfree z) (e₂ ex g) := by
  obtain ⟨g, hg⟩ := l2_cyclic hfg hex
  obtain ⟨h1, -, h3⟩ := expStarValuation_genuine ι hex hfree hg hz
  exact ⟨g, hg, h1, h3⟩

/-- **(E.7), tex 7752, for the functional of clause R2**: given `KatoRecipCentral P`, its
functionals `ex_τ` satisfy `v₂ exp* z = v_free(z) + i + e₂` at every constituent with a central
identification `ι`, for every generator of `L₂` and every global class `z` with `loc₂ z ∉ H¹_f`.
PROVED from R2, `LocLimFG` and `FreeLocInjective`. -/
theorem expStarValuation_of_recipCentral {N : ℕ} {P : KatoRetainedPrint E N}
    (hR : KatoRecipCentral P) :
    ∃ ex : ∀ τ : LocType2, L2 E τ →ₗ[ℤ_[2]] ℚ_[2], (∀ τ, Function.Injective (ex τ)) ∧
      ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2)
        (ι : CentralComparison E fam hN x (famLocType fam x)),
        LocLimFG E (famLocType fam x) → FreeLocInjective ι →
        ∀ z : HGlob E fam hN x 1, kumLoc ι z ∉ H1f E (famLocType fam x) →
          ∃ g : L2 E (famLocType fam x), Submodule.span ℤ_[2] {g} = ⊤ ∧
            ExpStarValuation ι (vexp ι (ex _) z) (vfree z) (e₂ (ex _) g) := by
  obtain ⟨-, -, ex, -, -, -, hinj, -⟩ := hR
  refine ⟨ex, hinj, fun fam hN x ι hfg hfree z hz => ?_⟩
  obtain ⟨g, hg, -, h⟩ := exists_expStarValuation_genuine ι hfg (hinj _) hfree hz
  exact ⟨g, hg, h⟩

/-! ### Non-vacuity -/

/-- **Non-vacuity remark.** The hypothesis `loc₂ z ∉ H¹_f` of `expStarValuation_genuine` fails
for every torsion class (as `L₂ ⊆ ℚ₂` is torsion-free); in particular it fails for the zero
class, so the identity is asserted only for classes of infinite order. PROVED. -/
theorem not_hyp_of_torsion (ι : CentralComparison E fam hN x τ)
    {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex) {z : HGlob E fam hN x 1}
    (hz : z ∈ Submodule.torsion ℤ (HGlob E fam hN x 1)) : kumLoc ι z ∈ H1f E τ :=
  (L2.mk_eq_zero_iff E τ _).mp (map_eq_zero_of_torsion hex (L2.mk E τ ∘ₗ kumLocZ2 ι) hz)

/-- The zero class is excluded: `loc₂ 0 ∈ H¹_f`. PROVED. -/
theorem kumLoc_zero_mem (ι : CentralComparison E fam hN x τ) : kumLoc ι 0 ∈ H1f E τ := by
  rw [map_zero]
  exact zero_mem _

end Central

end ZInQ.Manuscript.Ms2AppE
