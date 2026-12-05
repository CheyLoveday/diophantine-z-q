import ZInQKernel.Contrib.RC53Assist.Finiteness.GaloisFiniteness
import ZInQKernel.Contrib.RC53Assist.CentralUniversal.Arithmetic

/-!
# The coefficient quotient of two-adic continuous cochains

Let `T = lim L_k` be a two-adic limit of discrete `G`-modules and let `M` be the union of the
levels, `ι_k : L_k ↪ M`, along `p_k t ↦ p_{k+1} (2t)`. For a compact group `G` the coefficient
quotient `ℚ₂ ⊗ C^•(G, T) / C^•(G, T)` of the continuous cochains, with integral scalars, is the
complex `C^•(G, M)` of continuous cochains, by `(1/2^m) ⊗ c ↦ ι_m ∘ p_m ∘ c`.

For an elliptic curve with full two-power torsion over `K_S`, `T = T_2E` and `M = E(K_S)[2^∞]`
is an instance, for `G_{K,S}` and for every compact group mapping continuously to it.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open CategoryTheory CategoryTheory.Limits
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.RC53Assist.Finiteness
open ZInQ.Manuscript.RC53Assist.CentralUniversal
open scoped TensorProduct

/-! ### Two-adic denominators -/

theorem padicInt_smul (r : ℤ_[2]) (q : ℚ_[2]) : r • q = (r : ℚ_[2]) * q := rfl

theorem coe_two_pow (k : ℕ) : (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]) = 2 ^ k := by
  push_cast; rfl

/-- Every `q ∈ ℚ₂` has a two-power multiple in `ℤ₂`. -/
theorem exists_two_pow_mul (q : ℚ_[2]) : ∃ (m : ℕ) (u : ℤ_[2]), (u : ℚ_[2]) = 2 ^ m * q := by
  rcases eq_or_ne q 0 with hq | hq
  · exact ⟨0, 0, by simp [hq]⟩
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := by
    have h : ‖((2 : ℤ_[2]) : ℚ_[2])‖ < 1 :=
      (PadicInt.norm_lt_one_iff_dvd (2 : ℤ_[2])).mpr (dvd_refl _)
    have e : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by simpa using coe_two_pow 1
    rwa [e] at h
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hq') h2
  refine ⟨m, ⟨2 ^ m * q, ?_⟩, rfl⟩
  change ‖(2 : ℚ_[2]) ^ m * q‖ ≤ 1
  rw [norm_mul, norm_pow]
  calc ‖(2 : ℚ_[2])‖ ^ m * ‖q‖ ≤ ‖q‖⁻¹ * ‖q‖ := by gcongr
    _ = 1 := inv_mul_cancel₀ hq'.ne'

/-- A two-power denominator of `q`. -/
def den (q : ℚ_[2]) : ℕ := (exists_two_pow_mul q).choose

/-- The numerator `2^(den q) q ∈ ℤ₂`. -/
def num (q : ℚ_[2]) : ℤ_[2] := (exists_two_pow_mul q).choose_spec.choose

theorem coe_num (q : ℚ_[2]) : (num q : ℚ_[2]) = 2 ^ den q * q :=
  (exists_two_pow_mul q).choose_spec.choose_spec

/-- Every element of `ℚ₂ ⊗ X` is `2^{-k} ⊗ c`. -/
theorem exists_eq_inv_tmul {X : Type} [AddCommGroup X] [Module ℤ_[2] X] (z : ℚ_[2] ⊗[ℤ_[2]] X) :
    ∃ (k : ℕ) (c : X), z = ((2 : ℚ_[2]) ^ k)⁻¹ ⊗ₜ c := by
  induction z using TensorProduct.inductionOn with
  | tmul q c =>
    refine ⟨den q, num q • c, ?_⟩
    rw [← TensorProduct.smul_tmul, padicInt_smul, coe_num]
    congr 1
    field_simp
  | add z z' hz hz' =>
    obtain ⟨k, c, rfl⟩ := hz
    obtain ⟨k', c', rfl⟩ := hz'
    refine ⟨k + k', (2 : ℤ_[2]) ^ k' • c + (2 : ℤ_[2]) ^ k • c', ?_⟩
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      padicInt_smul, padicInt_smul, coe_two_pow, coe_two_pow]
    congr 2 <;> field_simp <;> ring

theorem tensor_eq_zero {X : Type} [AddCommGroup X] [Module ℤ_[2] X] (h : ∀ x : X, x = 0)
    (z : ℚ_[2] ⊗[ℤ_[2]] X) : z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul q x => rw [h x, TensorProduct.tmul_zero]
  | add z z' hz hz' => rw [hz, hz', add_zero]

/-! ### Discrete coefficients for a two-adic limit -/

/-- Discrete coefficients `M = ⋃ L_k` for a two-adic limit `T = lim L_k`: injective equivariant
inclusions of the levels, compatible with `p_k t ↦ p_{k+1} (2t)`, exhausting `M`. -/
structure DivisibleLevels (G : Type) [Group G] {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    {L : ℕ → Type} [∀ k, AddCommGroup (L k)] [∀ k, DistribMulAction G (L k)]
    (p : ∀ k, T →+ L k) (M : Type) [AddCommGroup M] [DistribMulAction G M] where
  /-- The inclusion of the `k`-th level. -/
  ι : ∀ k, L k →+ M
  injective : ∀ k, Function.Injective (ι k)
  equivariant : ∀ k (g : G) (x : L k), ι k (g • x) = g • ι k x
  compat : ∀ k (t : T), ι (k + 1) (p (k + 1) ((2 : ℤ_[2]) • t)) = ι k (p k t)
  exhaustive : ∀ m : M, ∃ k x, ι k x = m

/-- Restriction to integral scalars, on complexes. -/
abbrev intCx : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (ModuleCat.restrictScalars (Int.castRingHom ℤ_[2])).mapHomologicalComplex (ComplexShape.up ℤ)

section Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T] [SMulCommClass G ℤ_[2] T]
  [TopologicalSpace T] [ContinuousAdd T] [ContinuousConstSMul ℤ_[2] T] [ContinuousSMul G T]
  {L : ℕ → Type} [∀ k, AddCommGroup (L k)] [∀ k, DistribMulAction G (L k)]
  [∀ k, TopologicalSpace (L k)] [∀ k, DiscreteTopology (L k)] [∀ k, ContinuousSMul G (L k)]
  {p : ∀ k, T →+ L k}
  {M : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M]
  (D : DivisibleLevels G p M) (hp : IsTwoAdicLimit p)

/-- Push a cochain with values in a level forward to `M`. -/
def pushCochain (k j : ℕ) : (contCochains ℤ G (L k)).X j →+ (contCochains ℤ G M).X j where
  toFun c := mkCochain (fun x => D.ι k (cochainFun c x))
    ((continuous_of_discreteTopology (f := D.ι k)).comp (continuous_cochainFun c))
  map_zero' := cochain_ext fun _ => map_zero (D.ι k)
  map_add' _ _ := cochain_ext fun _ => map_add (D.ι k) _ _

omit [DistribMulAction G T] [SMulCommClass G ℤ_[2] T] [TopologicalSpace T] [ContinuousAdd T]
  [ContinuousConstSMul ℤ_[2] T] [ContinuousSMul G T] in
theorem pushCochain_comm (k j : ℕ) (c : (contCochains ℤ G (L k)).X j) :
    pushCochain D k (j + 1) (((contCochains ℤ G (L k)).d j (j + 1)).hom c) =
      ((contCochains ℤ G M).d j (j + 1)).hom (pushCochain D k j c) := by
  apply cochain_ext
  intro g
  change D.ι k (cochainFun (((contCochains ℤ G (L k)).d j (j + 1)).hom c) g) = _
  rw [cochainFun_d, cochainFun_d, map_add, map_sum, D.equivariant]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

/-- The cochain `ι_k ∘ p_k ∘ c`. -/
def levelCochain (k j : ℕ) : (contCochains ℤ_[2] G T).X j →+ (contCochains ℤ G M).X j :=
  (pushCochain D k j).comp (redCochain G p hp k j)

theorem cochainFun_levelCochain (k j : ℕ) (c : (contCochains ℤ_[2] G T).X j) (x : Fin j → G) :
    cochainFun (levelCochain D hp k j c) x = D.ι k (p k (cochainFun c x)) := rfl

theorem levelCochain_comm (hG : IsEquivariantLevels G p) (k j : ℕ)
    (c : (contCochains ℤ_[2] G T).X j) :
    levelCochain D hp k (j + 1) (((contCochains ℤ_[2] G T).d j (j + 1)).hom c) =
      ((contCochains ℤ G M).d j (j + 1)).hom (levelCochain D hp k j c) := by
  change pushCochain D k (j + 1) (redCochain G p hp k (j + 1) _) = _
  rw [redCochain_comm hp hG, pushCochain_comm]
  rfl

theorem levelCochain_two_pow_smul (k i j : ℕ) (c : (contCochains ℤ_[2] G T).X j) :
    levelCochain D hp (k + i) j ((2 : ℤ_[2]) ^ i • c) = levelCochain D hp k j c := by
  induction i with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ i ih =>
    rw [← ih, ← add_assoc, pow_succ', mul_smul]
    exact cochain_ext fun x => D.compat (k + i) _

theorem levelCochain_eq {k k' : ℕ} {u u' : ℤ_[2]} (h : (2 : ℤ_[2]) ^ k' * u = 2 ^ k * u')
    (j : ℕ) (c : (contCochains ℤ_[2] G T).X j) :
    levelCochain D hp k j (u • c) = levelCochain D hp k' j (u' • c) := by
  rw [← levelCochain_two_pow_smul D hp k k' j (u • c),
    ← levelCochain_two_pow_smul D hp k' k j (u' • c), smul_smul, smul_smul, h, add_comm]

theorem levelCochain_num {q : ℚ_[2]} {k : ℕ} {u : ℤ_[2]} (hu : (u : ℚ_[2]) = 2 ^ k * q)
    (j : ℕ) (c : (contCochains ℤ_[2] G T).X j) :
    levelCochain D hp (den q) j (num q • c) = levelCochain D hp k j (u • c) :=
  levelCochain_eq D hp (PadicInt.ext (by
    rw [PadicInt.coe_mul, PadicInt.coe_mul, coe_two_pow, coe_two_pow, hu, coe_num]; ring)) j c

/-- The pairing `(q, c) ↦ ι_m ∘ p_m ∘ ((2^m q) c)`, independent of `m`. -/
def coefficientPairing (j : ℕ) :
    ℚ_[2] →+ (contCochains ℤ_[2] G T).X j →+ (contCochains ℤ G M).X j :=
  AddMonoidHom.mk'
    (fun q => AddMonoidHom.mk' (fun c => levelCochain D hp (den q) j (num q • c))
      (fun c c' => by rw [smul_add, map_add]))
    (fun q q' => by
      ext c
      rw [AddMonoidHom.add_apply]
      change levelCochain D hp (den (q + q')) j (num (q + q') • c) =
        levelCochain D hp (den q) j (num q • c) + levelCochain D hp (den q') j (num q' • c)
      rw [levelCochain_num D hp (k := den q + den q')
          (u := 2 ^ den q' * num q + 2 ^ den q * num q') (by
            rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_mul, coe_two_pow, coe_two_pow,
              coe_num, coe_num]; ring),
        levelCochain_num D hp (q := q) (k := den q + den q') (u := 2 ^ den q' * num q) (by
            rw [PadicInt.coe_mul, coe_two_pow, coe_num]; ring),
        levelCochain_num D hp (q := q') (k := den q + den q') (u := 2 ^ den q * num q') (by
            rw [PadicInt.coe_mul, coe_two_pow, coe_num]; ring),
        add_smul, map_add])

theorem coefficientPairing_smul (j : ℕ) (r : ℤ_[2]) (q : ℚ_[2])
    (c : (contCochains ℤ_[2] G T).X j) :
    coefficientPairing D hp j (r • q) c = coefficientPairing D hp j q (r • c) := by
  change levelCochain D hp (den (r • q)) j (num (r • q) • c) =
    levelCochain D hp (den q) j (num q • (r • c))
  rw [levelCochain_num D hp (k := den q) (u := r * num q) (by
      rw [padicInt_smul, PadicInt.coe_mul, coe_num]; ring), mul_comm, mul_smul]

/-- The degree-`j` coefficient map `ℚ₂ ⊗ Cʲ(G, T) → Cʲ(G, M)`. -/
def coefficientDeg (j : ℕ) :
    ℚ_[2] ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X j →+ (contCochains ℤ G M).X j :=
  TensorProduct.liftAddHom (coefficientPairing D hp j) fun r q c =>
    coefficientPairing_smul D hp j r q c

theorem coefficientDeg_tmul {q : ℚ_[2]} {k : ℕ} {u : ℤ_[2]} (hu : (u : ℚ_[2]) = 2 ^ k * q)
    (j : ℕ) (c : (contCochains ℤ_[2] G T).X j) :
    coefficientDeg D hp j (q ⊗ₜ c) = levelCochain D hp k j (u • c) := by
  rw [coefficientDeg, TensorProduct.liftAddHom_tmul]
  exact levelCochain_num D hp hu j c

theorem coefficientDeg_inv_tmul (k j : ℕ) (c : (contCochains ℤ_[2] G T).X j) :
    coefficientDeg D hp j (((2 : ℚ_[2]) ^ k)⁻¹ ⊗ₜ c) = levelCochain D hp k j c := by
  rw [coefficientDeg_tmul D hp (k := k) (u := 1)
    (by rw [PadicInt.coe_one, mul_inv_cancel₀ (pow_ne_zero k two_ne_zero)]), one_smul]

theorem coefficientDeg_one_tmul (j : ℕ) (c : (contCochains ℤ_[2] G T).X j) :
    coefficientDeg D hp j ((1 : ℚ_[2]) ⊗ₜ c) = 0 := by
  rw [coefficientDeg_tmul D hp (k := 0) (u := 1) (by simp), one_smul]
  refine cochain_ext fun x => ?_
  change D.ι 0 (p 0 (cochainFun c x)) = 0
  have h := hp.map_two_pow_smul 0 (cochainFun c x)
  rw [pow_zero, one_smul] at h
  rw [h, map_zero]

theorem coefficientDeg_tmul_d (hG : IsEquivariantLevels G p) (j : ℕ) (q : ℚ_[2])
    (c : (contCochains ℤ_[2] G T).X j) :
    coefficientDeg D hp (j + 1) (q ⊗ₜ (((contCochains ℤ_[2] G T).d j (j + 1)).hom c)) =
      ((contCochains ℤ G M).d j (j + 1)).hom (coefficientDeg D hp j (q ⊗ₜ c)) := by
  rw [coefficientDeg_tmul D hp (coe_num q), coefficientDeg_tmul D hp (coe_num q),
    ← LinearMap.map_smul, levelCochain_comm D hp hG]

/-- **Kernel**: the coefficient map vanishes exactly on the integral tensors. -/
theorem coefficientDeg_eq_zero {j : ℕ} {z : ℚ_[2] ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X j}
    (hz : coefficientDeg D hp j z = 0) : ∃ c, (1 : ℚ_[2]) ⊗ₜ c = z := by
  obtain ⟨k, c, rfl⟩ := exists_eq_inv_tmul z
  rw [coefficientDeg_inv_tmul] at hz
  have h0 : redCochain G p hp k j c = 0 := cochain_ext fun x => by
    have h : D.ι k (p k (cochainFun c x)) = 0 := congrArg (fun c' => cochainFun c' x) hz
    exact D.injective k (h.trans (map_zero (D.ι k)).symm)
  obtain ⟨c', hc'⟩ : ∃ y : (contCochains ℤ_[2] G T).X j, c = (2 : ℤ_[2]) ^ k • y :=
    red_ker hp k (Int.ofNat j) c h0
  refine ⟨c', ?_⟩
  rw [hc', ← TensorProduct.smul_tmul, padicInt_smul, coe_two_pow,
    mul_inv_cancel₀ (pow_ne_zero k two_ne_zero)]

/-- **Surjectivity**, from compactness of `Gʲ`. -/
theorem coefficientDeg_surjective [CompactSpace G] (j : ℕ) :
    Function.Surjective (coefficientDeg D hp j) := by
  intro f
  have hmono : Monotone fun k => Set.range (D.ι k) := by
    refine monotone_nat_of_le_succ fun k => ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨t, rfl⟩ := hp.surjective k y
    exact ⟨_, D.compat k t⟩
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover
    (fun k => cochainFun f ⁻¹' Set.range (D.ι k))
    (fun k => (isOpen_discrete _).preimage (continuous_cochainFun f))
    (fun x _ => by
      obtain ⟨k, y, hy⟩ := D.exhaustive (cochainFun f x)
      exact Set.mem_iUnion.mpr ⟨k, y, hy⟩)
    (Monotone.directed_le fun a b hab => Set.preimage_mono (hmono hab))
  let g : (Fin j → G) → L k := fun x => Function.invFun (D.ι k) (cochainFun f x)
  have hg : Continuous g :=
    (continuous_of_discreteTopology (f := Function.invFun (D.ι k))).comp (continuous_cochainFun f)
  obtain ⟨c, hc⟩ : ∃ c : (contCochains ℤ_[2] G T).X j, redCochain G p hp k j c = mkCochain g hg :=
    red_surjective hp k (Int.ofNat j) (mkCochain g hg)
  refine ⟨((2 : ℚ_[2]) ^ k)⁻¹ ⊗ₜ c, ?_⟩
  rw [coefficientDeg_inv_tmul]
  refine cochain_ext fun x => ?_
  have h1 : p k (cochainFun c x) = g x := congrArg (fun c' => cochainFun c' x) hc
  rw [cochainFun_levelCochain, h1]
  exact Function.invFun_eq (hk (Set.mem_univ x))

/-! ### The comparison of complexes -/

/-- An additive map out of a `ℤ₂`-module, read with integral scalars. -/
def intHom {X : ModuleCat.{0} ℤ_[2]} {Y : ModuleCat.{0} ℤ} (f : X →+ Y) :
    (ModuleCat.restrictScalars (Int.castRingHom ℤ_[2])).obj X ⟶ Y :=
  ModuleCat.ofHom (X := ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[2])).obj X : Type)) (Y := Y)
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun z x =>
        ((congrArg f (Int.cast_smul_eq_zsmul ℤ_[2] z (show X from x))).trans
          (map_zsmul f z _)).trans
          (@Int.cast_smul_eq_zsmul ℤ Y _ _ (ModuleCat.isModule Y) z (f x)).symm }

/-- The components of the comparison map, zero in negative degrees. -/
def coefficientHomF : ∀ n : ℤ,
    (integerCoefficientComplex (rationalCoefficientComplex
      (natCx (contCochains ℤ_[2] G T)).toCC)).X n ⟶ (natCx (contCochains ℤ G M)).toCC.X n
  | Int.ofNat j => intHom (coefficientDeg D hp j)
  | Int.negSucc _ => 0

theorem coefficientHomF_comm_aux (hG : IsEquivariantLevels G p) (a : ℕ)
    (z : ℚ_[2] ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X a) :
    ((natCx (contCochains ℤ G M)).toCC.d (Int.ofNat a) (Int.ofNat (a + 1))).hom
        (coefficientDeg D hp a z) =
      coefficientDeg D hp (a + 1) (((ModuleCat.extendScalars PadicInt.Coe.ringHom).map
        ((natCx (contCochains ℤ_[2] G T)).toCC.d (Int.ofNat a) (Int.ofNat (a + 1)))).hom z) := by
  induction z using TensorProduct.inductionOn with
  | tmul q c =>
    have e1 := GCx.toCC_d_hom (natCx (contCochains ℤ G M)) (Int.ofNat a) (Int.ofNat (a + 1)) rfl
      (coefficientDeg D hp a (q ⊗ₜ c))
    have e2 := GCx.toCC_d_hom (natCx (contCochains ℤ_[2] G T)) (Int.ofNat a) (Int.ofNat (a + 1))
      rfl c
    exact e1.trans ((coefficientDeg_tmul_d D hp hG a q c).symm.trans
      (congrArg (fun y => coefficientDeg D hp (a + 1) (q ⊗ₜ[ℤ_[2]] y)) e2.symm))
  | add z z' hz hz' =>
    have h1 := map_add ((natCx (contCochains ℤ G M)).toCC.d (Int.ofNat a) (Int.ofNat (a + 1))).hom
      (coefficientDeg D hp a z) (coefficientDeg D hp a z')
    have h2 := map_add ((ModuleCat.extendScalars PadicInt.Coe.ringHom).map
      ((natCx (contCochains ℤ_[2] G T)).toCC.d (Int.ofNat a) (Int.ofNat (a + 1)))).hom z z'
    have h3 := map_add (coefficientDeg D hp (a + 1))
      (((ModuleCat.extendScalars PadicInt.Coe.ringHom).map
        ((natCx (contCochains ℤ_[2] G T)).toCC.d (Int.ofNat a) (Int.ofNat (a + 1)))).hom z)
      (((ModuleCat.extendScalars PadicInt.Coe.ringHom).map
        ((natCx (contCochains ℤ_[2] G T)).toCC.d (Int.ofNat a) (Int.ofNat (a + 1)))).hom z')
    exact ((congrArg ((natCx (contCochains ℤ G M)).toCC.d (Int.ofNat a) (Int.ofNat (a + 1))).hom
      (map_add (coefficientDeg D hp a) z z')).trans (h1.trans ((congrArg₂ (· + ·) hz hz').trans
        (h3.symm.trans (congrArg (coefficientDeg D hp (a + 1)) h2.symm)))))

theorem coefficientHomF_comm (hG : IsEquivariantLevels G p) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel i j) :
    coefficientHomF D hp i ≫ (natCx (contCochains ℤ G M)).toCC.d i j =
      (integerCoefficientComplex (rationalCoefficientComplex
        (natCx (contCochains ℤ_[2] G T)).toCC)).d i j ≫ coefficientHomF D hp j := by
  change i + 1 = j at h
  rcases i with a | a
  · obtain rfl : j = Int.ofNat (a + 1) := h.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨z, rfl⟩ : ∃ z' : ℚ_[2] ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X a, z' = z := ⟨z, rfl⟩
    exact coefficientHomF_comm_aux D hp hG a z
  · subst h
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    have hz : z = 0 := tensor_eq_zero
      (X := (natCx (contCochains ℤ_[2] G T)).X (Int.negSucc a)) (fun _ => rfl) z
    simp only [hz, map_zero]

/-- **The comparison map** from rational coefficients to discrete coefficients. -/
def coefficientHom (hG : IsEquivariantLevels G p) :
    integerCoefficientComplex (rationalCoefficientComplex (natCx (contCochains ℤ_[2] G T)).toCC) ⟶
      (natCx (contCochains ℤ G M)).toCC where
  f := coefficientHomF D hp
  comm' i j h := coefficientHomF_comm D hp hG i j h

/-- The coefficient sequence, with integral scalars, ending at the discrete cochains. -/
def coefficientSES (hG : IsEquivariantLevels G p) :
    ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℤ) :=
  ShortComplex.mk (intCx.map (coefficientMap (natCx (contCochains ℤ_[2] G T)).toCC))
    (coefficientHom D hp hG) (by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      rcases n with j | a
      · exact coefficientDeg_one_tmul D hp j z
      · rfl)

theorem coefficientSES_exact (hG : IsEquivariantLevels G p) : (coefficientSES D hp hG).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rcases n with j | a
  · intro z
    obtain ⟨z, rfl⟩ : ∃ z' : ℚ_[2] ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X j, z' = z := ⟨z, rfl⟩
    constructor
    · intro hz
      obtain ⟨c, hc⟩ := coefficientDeg_eq_zero D hp hz
      exact ⟨c, hc⟩
    · rintro ⟨c, rfl⟩
      exact coefficientDeg_one_tmul D hp j c
  · intro z
    have hz : z = 0 := tensor_eq_zero
      (X := (natCx (contCochains ℤ_[2] G T)).X (Int.negSucc a)) (fun _ => rfl) z
    exact ⟨fun _ => ⟨0, by rw [map_zero, hz]⟩, fun _ => rfl⟩

theorem coefficientSES_epi [CompactSpace G] (hG : IsEquivariantLevels G p) :
    Epi (coefficientSES D hp hG).g := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  rw [ModuleCat.epi_iff_surjective]
  rcases n with j | a
  · exact coefficientDeg_surjective D hp j
  · exact fun _ => ⟨0, rfl⟩

/-- **The coefficient quotient of the two-adic cochains is the complex of discrete cochains**:
`ℚ₂ ⊗ C^•(G, T) / C^•(G, T) ≅ C^•(G, M)`, with integral scalars. -/
def coefficientQuotientIso [CompactSpace G] (hG : IsEquivariantLevels G p) :
    integerCoefficientComplex (coefficientQuotientComplex (natCx (contCochains ℤ_[2] G T)).toCC) ≅
      (natCx (contCochains ℤ G M)).toCC :=
  haveI := coefficientSES_epi D hp hG
  (CokernelCofork.mapIsColimit _ (cokernelIsCokernel (coefficientMap
    (natCx (contCochains ℤ_[2] G T)).toCC)) intCx).coconePointUniqueUpToIso
      (coefficientSES_exact D hp hG).gIsCokernel

/-- The isomorphism sends the class of a rational cochain to its image under the comparison map. -/
theorem coefficientQuotientIso_π [CompactSpace G] (hG : IsEquivariantLevels G p) :
    intCx.map (cokernel.π (coefficientMap (natCx (contCochains ℤ_[2] G T)).toCC)) ≫
      (coefficientQuotientIso D hp hG).hom = coefficientHom D hp hG := by
  have := coefficientSES_epi D hp hG
  exact (CokernelCofork.mapIsColimit _ (cokernelIsCokernel _) intCx).comp_coconePointUniqueUpToIso_hom
    (coefficientSES_exact D hp hG).gIsCokernel WalkingParallelPair.one

/-- **Formula**: the class of `2^{-m} ⊗ c` is the cochain `x ↦ ι_m (p_m (c x))`. -/
theorem coefficientQuotientIso_apply [CompactSpace G] (hG : IsEquivariantLevels G p) (j m : ℕ)
    (c : (contCochains ℤ_[2] G T).X j) (x : Fin j → G) :
    cochainFun (k := ℤ) (G := G) (M := M) (j := j)
      (((coefficientQuotientIso D hp hG).hom.f (Int.ofNat j)).hom
        (((cokernel.π (coefficientMap (natCx (contCochains ℤ_[2] G T)).toCC)).f (Int.ofNat j)).hom
          ((((2 : ℚ_[2]) ^ m)⁻¹ ⊗ₜ[ℤ_[2]] c : ℚ_[2] ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X j)))) x =
      D.ι m (p m (cochainFun c x)) := by
  have h := congrArg (fun φ => (φ.f (Int.ofNat j)).hom
    ((((2 : ℚ_[2]) ^ m)⁻¹ ⊗ₜ[ℤ_[2]] c : ℚ_[2] ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X j)))
    (coefficientQuotientIso_π D hp hG)
  have h2 := h.trans (coefficientDeg_inv_tmul D hp m j c)
  exact congrArg (fun c' => cochainFun (k := ℤ) (G := G) (M := M) (j := j) c' x) h2

end Generic

/-! ### The curve: `T_2E` and `E(K_S)[2^∞]` -/

section Curve

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.CoefModules

attribute [local instance] levTop continuousSMul_lev

theorem two_pow_nsmul_eq_zero_of_le {A : Type} [AddCommGroup A] {P : A} {k n : ℕ}
    (hk : (2 ^ k : ℕ) • P = 0) (h : k ≤ n) : (2 ^ n : ℕ) • P = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul, hk, smul_zero]

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  (W : WeierstrassCurve K)

/-- `E(K_S)[2^∞]`: the points of `E(K_S)` killed by a power of two. -/
def twoPowTorsion : AddSubgroup (Pt K S W) where
  carrier := {P | ∃ k : ℕ, (2 ^ k : ℕ) • P = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro P Q ⟨k, hk⟩ ⟨k', hk'⟩
    exact ⟨k + k', by rw [smul_add, two_pow_nsmul_eq_zero_of_le hk (Nat.le_add_right k k'),
      two_pow_nsmul_eq_zero_of_le hk' (Nat.le_add_left k' k), add_zero]⟩
  neg_mem' := by
    rintro P ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

omit [NumberField K] in
variable {K S W} in
theorem map_mem_twoPowTorsion (σ : GKS K S) {P : Pt K S W} (hP : P ∈ twoPowTorsion K S W) :
    Affine.Point.map (galS K S σ).toAlgHom P ∈ twoPowTorsion K S W := by
  obtain ⟨k, hk⟩ := hP
  exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- The Galois action on `E(K_S)[2^∞]`, on the coordinates of points. -/
scoped instance twoPowTorsionAction : DistribMulAction (GKS K S) (twoPowTorsion K S W) where
  smul σ P := ⟨Affine.Point.map (galS K S σ).toAlgHom P.1, map_mem_twoPowTorsion σ P.2⟩
  one_smul P := Subtype.ext (pointMap_one P.1)
  mul_smul σ τ P :=
    Subtype.ext (Affine.Point.map_map (galS K S τ).toAlgHom (galS K S σ).toAlgHom P.1).symm
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ _ _ := Subtype.ext (map_add _ _ _)

/-- The discrete topology on `E(K_S)[2^∞]`. -/
scoped instance twoPowTorsionTop : TopologicalSpace (twoPowTorsion K S W) := ⊥

scoped instance twoPowTorsion_discrete : DiscreteTopology (twoPowTorsion K S W) := ⟨rfl⟩

/-- The inclusion `E(K_S)[2^k] ⊆ E(K_S)[2^∞]`. -/
def levInclusion (k : ℕ) : Lev K S W k →+ twoPowTorsion K S W where
  toFun P := ⟨P.1, k, two_pow_nsmul_lev P⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **`E(K_S)[2^∞]` is a discrete `G_{K,S}`-module**: the stabilizer of a point of
`E(K_S)[2^k]` is open. -/
scoped instance twoPowTorsion_continuousSMul :
    ContinuousSMul (GKS K S) (twoPowTorsion K S W) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun P => ?_
  obtain ⟨k, hk⟩ := P.2
  have h : MulAction.stabilizer (GKS K S) P =
      MulAction.stabilizer (GKS K S) (⟨P.1, (mem_lev_iff _).mpr hk⟩ : Lev K S W k) := by
    ext σ
    simp only [MulAction.mem_stabilizer_iff]
    exact ⟨fun hσ => Subtype.ext (congrArg (fun Q : twoPowTorsion K S W => (Q : Pt K S W)) hσ),
      fun hσ => Subtype.ext (congrArg (fun Q : Lev K S W k => (Q : Pt K S W)) hσ)⟩
  rw [h]
  exact isOpen_stabilizer_torsS _

/-- **`E(K_S)[2^∞] = ⋃_k E(K_S)[2^k]`**, as discrete coefficients for `T_2E = lim E(K_S)[2^k]`. -/
def tateDivisibleLevels :
    DivisibleLevels (GKS K S) (L := fun k => Lev K S W k) (fun k => projLev k)
      (twoPowTorsion K S W) where
  ι := levInclusion K S W
  injective _ _ _ h := Subtype.ext (congrArg (fun Q : twoPowTorsion K S W => (Q : Pt K S W)) h)
  equivariant _ _ _ := rfl
  compat k t := Subtype.ext (by
    change ((2 : ℤ_[2]) • t).pt (k + 1) = t.pt k
    rw [TateS.pt_padicSmul, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from Nat.cast_ofNat.symm,
      resN_natCast, nsmul_mod_eq (two_pow_nsmul_lev ((t : ∀ n, Lev K S W n) (k + 1))),
      TateS.two_smul_pt])
  exhaustive P := by
    obtain ⟨k, hk⟩ := P.2
    exact ⟨k, ⟨P.1, (mem_lev_iff _).mpr hk⟩, rfl⟩

variable [W.IsElliptic] [HasFullTwoTorsion K S W]

/-- **The global coefficient quotient**:
`ℚ₂ ⊗ C^•(G_{K,S}, T_2E) / C^•(G_{K,S}, T_2E) ≅ C^•(G_{K,S}, E(K_S)[2^∞])`. -/
def globalCoefficientQuotientIso :
    integerCoefficientComplex (coefficientQuotientComplex
      (natCx (contCochains ℤ_[2] (GKS K S) (TateS K S W))).toCC) ≅
      (natCx (contCochains ℤ (GKS K S) (twoPowTorsion K S W))).toCC :=
  coefficientQuotientIso (tateDivisibleLevels K S W) (isTwoAdicLimit_tate K S W)
    (isEquivariantLevels_tate K S W)

theorem globalCoefficientQuotientIso_apply (j m : ℕ)
    (c : (contCochains ℤ_[2] (GKS K S) (TateS K S W)).X j) (x : Fin j → GKS K S) :
    cochainFun (k := ℤ) (G := GKS K S) (M := twoPowTorsion K S W) (j := j)
      (((globalCoefficientQuotientIso K S W).hom.f (Int.ofNat j)).hom
        (((cokernel.π (coefficientMap
          (natCx (contCochains ℤ_[2] (GKS K S) (TateS K S W))).toCC)).f (Int.ofNat j)).hom
          ((((2 : ℚ_[2]) ^ m)⁻¹ ⊗ₜ[ℤ_[2]] c :
            ℚ_[2] ⊗[ℤ_[2]] (contCochains ℤ_[2] (GKS K S) (TateS K S W)).X j)))) x =
      levInclusion K S W m (projLev m (cochainFun c x)) :=
  coefficientQuotientIso_apply (tateDivisibleLevels K S W) (isTwoAdicLimit_tate K S W)
    (isEquivariantLevels_tate K S W) j m c x

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* GKS K S)

/-- The same discrete coefficients, restricted along `φ : H → G_{K,S}`. -/
def resDivisibleLevels :
    DivisibleLevels H (L := fun k => ResMod φ (Lev K S W k)) (fun k => projLevRes φ k)
      (ResMod φ (twoPowTorsion K S W)) where
  ι k := levInclusion K S W k
  injective k := (tateDivisibleLevels K S W).injective k
  equivariant _ _ _ := rfl
  compat k t := (tateDivisibleLevels K S W).compat k t
  exhaustive := (tateDivisibleLevels K S W).exhaustive

/-- **The local coefficient quotient**, for a compact group `H` mapping to `G_{K,S}`:
`ℚ₂ ⊗ C^•(H, T_2E) / C^•(H, T_2E) ≅ C^•(H, E(K_S)[2^∞])`. -/
def localCoefficientQuotientIso [CompactSpace H] :
    integerCoefficientComplex (coefficientQuotientComplex
      (natCx (contCochains ℤ_[2] H (ResMod φ (TateS K S W)))).toCC) ≅
      (natCx (contCochains ℤ H (ResMod φ (twoPowTorsion K S W)))).toCC :=
  coefficientQuotientIso (resDivisibleLevels K S W φ) (isTwoAdicLimit_tateRes K S W φ)
    (isEquivariantLevels_tateRes K S W φ)

theorem localCoefficientQuotientIso_apply [CompactSpace H] (j m : ℕ)
    (c : (contCochains ℤ_[2] H (ResMod φ (TateS K S W))).X j) (x : Fin j → H) :
    cochainFun (k := ℤ) (G := H) (M := ResMod φ (twoPowTorsion K S W)) (j := j)
      (((localCoefficientQuotientIso K S W φ).hom.f (Int.ofNat j)).hom
        (((cokernel.π (coefficientMap
          (natCx (contCochains ℤ_[2] H (ResMod φ (TateS K S W)))).toCC)).f (Int.ofNat j)).hom
          ((((2 : ℚ_[2]) ^ m)⁻¹ ⊗ₜ[ℤ_[2]] c :
            ℚ_[2] ⊗[ℤ_[2]] (contCochains ℤ_[2] H (ResMod φ (TateS K S W))).X j)))) x =
      (resDivisibleLevels K S W φ).ι m (projLevRes φ m (cochainFun c x)) :=
  coefficientQuotientIso_apply (resDivisibleLevels K S W φ) (isTwoAdicLimit_tateRes K S W φ)
    (isEquivariantLevels_tateRes K S W φ) j m c x

end Curve

end ZInQ.Manuscript.RC53Assist.CentralBridge
