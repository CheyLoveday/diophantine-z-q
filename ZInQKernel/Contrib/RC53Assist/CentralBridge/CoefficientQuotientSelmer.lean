import ZInQKernel.Contrib.RC53Assist.CentralBridge.CoefficientQuotient
import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge

/-!
# The coefficient quotient of the compact Kummer complex

The compact Kummer complex `C_K` is the Selmer complex of continuous cochains with values in
`T₂E = lim E(K_S)[2^k]`, with the two-adic Kummer conditions at the places of `S`. With integral
scalars, its coefficient quotient `ℚ₂ ⊗ C_K / C_K` is the Selmer complex of continuous cochains
with values in `E(K_S)[2^∞]`, with the discrete Kummer conditions: in degree one, the span of the
reductions `ι_m ∘ p_m ∘ κ(P)` of the Kummer cocycles together with the coboundaries. The comparison
is `(1/2^m) ⊗ c ↦ ι_m ∘ p_m ∘ c` in every component. Its kernel is the integral lattice because the
Kummer lattice is saturated, and it is onto because `S` is finite.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.RC53Assist.Finiteness ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC53Assist.CentralUniversal ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.RC53Assist.CalibrationShape
open scoped TensorProduct

/-! ### Compatible reductions -/

/-- Compatible reductions `λ_k : X → Y` of a `ℤ₂`-module (`λ_{k+1}(2x) = λ_k x`), with `λ_0 = 0`,
kernel of `λ_k` equal to `2^k X`, and every element of `Y` of the form `λ_k x`. -/
structure LevelMaps (X Y : Type) [AddCommGroup X] [Module ℤ_[2] X] [AddCommGroup Y] where
  /-- The reduction at level `k`. -/
  lam : ℕ → X →+ Y
  compat : ∀ k x, lam (k + 1) ((2 : ℤ_[2]) • x) = lam k x
  zero : ∀ x, lam 0 x = 0
  ker : ∀ k x, lam k x = 0 → ∃ y, x = (2 : ℤ_[2]) ^ k • y
  surj : ∀ y, ∃ k x, lam k x = y

namespace LevelMaps

variable {X Y : Type} [AddCommGroup X] [Module ℤ_[2] X] [AddCommGroup Y] (L : LevelMaps X Y)

theorem lam_two_pow (k i : ℕ) (x : X) : L.lam (k + i) ((2 : ℤ_[2]) ^ i • x) = L.lam k x := by
  induction i with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ i ih => rw [← ih, ← add_assoc, pow_succ', mul_smul, L.compat]

theorem lam_eq {k k' : ℕ} {u u' : ℤ_[2]} (h : (2 : ℤ_[2]) ^ k' * u = 2 ^ k * u') (x : X) :
    L.lam k (u • x) = L.lam k' (u' • x) := by
  rw [← L.lam_two_pow k k' (u • x), ← L.lam_two_pow k' k (u' • x), smul_smul, smul_smul, h,
    add_comm]

theorem lam_num {q : ℚ_[2]} {k : ℕ} {u : ℤ_[2]} (hu : (u : ℚ_[2]) = 2 ^ k * q) (x : X) :
    L.lam (den q) (num q • x) = L.lam k (u • x) :=
  L.lam_eq (PadicInt.ext (by
    rw [PadicInt.coe_mul, PadicInt.coe_mul, coe_two_pow, coe_two_pow, hu, coe_num]; ring)) x

/-- The pairing `(q, x) ↦ λ_m((2^m q) x)`, for any `m` with `2^m q ∈ ℤ₂`. -/
def pairing : ℚ_[2] →+ X →+ Y :=
  AddMonoidHom.mk'
    (fun q => AddMonoidHom.mk' (fun x => L.lam (den q) (num q • x))
      (fun x x' => by rw [smul_add, map_add]))
    (fun q q' => by
      ext x
      rw [AddMonoidHom.add_apply]
      change L.lam (den (q + q')) (num (q + q') • x) =
        L.lam (den q) (num q • x) + L.lam (den q') (num q' • x)
      rw [L.lam_num (k := den q + den q') (u := 2 ^ den q' * num q + 2 ^ den q * num q') (by
          rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_mul, coe_two_pow, coe_two_pow,
            coe_num, coe_num]; ring),
        L.lam_num (q := q) (k := den q + den q') (u := 2 ^ den q' * num q) (by
          rw [PadicInt.coe_mul, coe_two_pow, coe_num]; ring),
        L.lam_num (q := q') (k := den q + den q') (u := 2 ^ den q * num q') (by
          rw [PadicInt.coe_mul, coe_two_pow, coe_num]; ring),
        add_smul, map_add])

theorem pairing_smul (r : ℤ_[2]) (q : ℚ_[2]) (x : X) :
    L.pairing (r • q) x = L.pairing q (r • x) := by
  change L.lam (den (r • q)) (num (r • q) • x) = L.lam (den q) (num q • r • x)
  rw [L.lam_num (k := den q) (u := r * num q) (by
      rw [padicInt_smul, PadicInt.coe_mul, coe_num]; ring), mul_comm, mul_smul]

/-- The map `ℚ₂ ⊗ X → Y`, `2^{-k} ⊗ x ↦ λ_k x`. -/
def hom : ℚ_[2] ⊗[ℤ_[2]] X →+ Y :=
  TensorProduct.liftAddHom L.pairing fun r q x => L.pairing_smul r q x

theorem hom_tmul {q : ℚ_[2]} {k : ℕ} {u : ℤ_[2]} (hu : (u : ℚ_[2]) = 2 ^ k * q) (x : X) :
    L.hom (q ⊗ₜ x) = L.lam k (u • x) := by
  rw [hom, TensorProduct.liftAddHom_tmul]
  exact L.lam_num hu x

theorem hom_inv_tmul (k : ℕ) (x : X) : L.hom (((2 : ℚ_[2]) ^ k)⁻¹ ⊗ₜ x) = L.lam k x := by
  rw [L.hom_tmul (k := k) (u := 1)
    (by rw [PadicInt.coe_one, mul_inv_cancel₀ (pow_ne_zero k two_ne_zero)]), one_smul]

theorem hom_one_tmul (x : X) : L.hom ((1 : ℚ_[2]) ⊗ₜ x) = 0 := by
  rw [L.hom_tmul (k := 0) (u := 1) (by simp), one_smul, L.zero]

theorem hom_eq_zero {z : ℚ_[2] ⊗[ℤ_[2]] X} (hz : L.hom z = 0) : ∃ c, (1 : ℚ_[2]) ⊗ₜ c = z := by
  obtain ⟨k, c, rfl⟩ := exists_eq_inv_tmul z
  rw [L.hom_inv_tmul] at hz
  obtain ⟨y, rfl⟩ := L.ker k c hz
  refine ⟨y, ?_⟩
  rw [← TensorProduct.smul_tmul, padicInt_smul, coe_two_pow,
    mul_inv_cancel₀ (pow_ne_zero k two_ne_zero)]

theorem hom_surjective : Function.Surjective L.hom := fun y => by
  obtain ⟨k, x, rfl⟩ := L.surj y
  exact ⟨_, L.hom_inv_tmul k x⟩

/-- Naturality of `hom` for maps compatible with the reductions. -/
theorem hom_natural {X' Y' : Type} [AddCommGroup X'] [Module ℤ_[2] X'] [AddCommGroup Y']
    (L' : LevelMaps X' Y') (F : ℚ_[2] ⊗[ℤ_[2]] X →+ ℚ_[2] ⊗[ℤ_[2]] X') (f : X →ₗ[ℤ_[2]] X')
    (g : Y →+ Y') (hF : ∀ q x, F (q ⊗ₜ x) = q ⊗ₜ f x)
    (h : ∀ k x, L'.lam k (f x) = g (L.lam k x)) (z : ℚ_[2] ⊗[ℤ_[2]] X) :
    L'.hom (F z) = g (L.hom z) := by
  induction z using TensorProduct.inductionOn with
  | tmul q x => rw [hF, L'.hom_tmul (coe_num q), L.hom_tmul (coe_num q), ← f.map_smul, h]
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Reductions on a product. -/
def prod {X₂ Y₂ : Type} [AddCommGroup X₂] [Module ℤ_[2] X₂] [AddCommGroup Y₂]
    (L₂ : LevelMaps X₂ Y₂) : LevelMaps (X × X₂) (Y × Y₂) where
  lam k := (L.lam k).prodMap (L₂.lam k)
  compat k x := Prod.ext (L.compat k x.1) (L₂.compat k x.2)
  zero x := Prod.ext (L.zero x.1) (L₂.zero x.2)
  ker k x hx := by
    obtain ⟨y₁, h₁⟩ := L.ker k x.1 (congrArg Prod.fst hx)
    obtain ⟨y₂, h₂⟩ := L₂.ker k x.2 (congrArg Prod.snd hx)
    exact ⟨(y₁, y₂), Prod.ext h₁ h₂⟩
  surj y := by
    obtain ⟨k₁, x₁, h₁⟩ := L.surj y.1
    obtain ⟨k₂, x₂, h₂⟩ := L₂.surj y.2
    refine ⟨k₁ + k₂, ((2 : ℤ_[2]) ^ k₂ • x₁, (2 : ℤ_[2]) ^ k₁ • x₂), Prod.ext ?_ ?_⟩
    · exact (L.lam_two_pow k₁ k₂ x₁).trans h₁
    · change L₂.lam (k₁ + k₂) ((2 : ℤ_[2]) ^ k₁ • x₂) = y.2
      rw [add_comm]
      exact (L₂.lam_two_pow k₂ k₁ x₂).trans h₂

/-- Reductions on a finite product. -/
def pi {ι : Type} [Finite ι] {X Y : ι → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, Module ℤ_[2] (X i)] [∀ i, AddCommGroup (Y i)] (L : ∀ i, LevelMaps (X i) (Y i)) :
    LevelMaps (∀ i, X i) (∀ i, Y i) where
  lam k := AddMonoidHom.pi fun i => ((L i).lam k).comp (Pi.evalAddMonoidHom X i)
  compat k x := funext fun i => (L i).compat k (x i)
  zero x := funext fun i => (L i).zero (x i)
  ker k x hx := by
    choose y hy using fun i => (L i).ker k (x i) (congrFun hx i)
    exact ⟨y, funext hy⟩
  surj y := by
    have := Fintype.ofFinite ι
    choose k x hx using fun i => (L i).surj (y i)
    refine ⟨∑ i, k i, fun i => (2 : ℤ_[2]) ^ (∑ j, k j - k i) • x i, funext fun i => ?_⟩
    have hle : k i ≤ ∑ j, k j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
    change (L i).lam (∑ j, k j) ((2 : ℤ_[2]) ^ (∑ j, k j - k i) • x i) = y i
    calc (L i).lam (∑ j, k j) ((2 : ℤ_[2]) ^ (∑ j, k j - k i) • x i)
        = (L i).lam (k i + (∑ j, k j - k i)) ((2 : ℤ_[2]) ^ (∑ j, k j - k i) • x i) := by
          rw [Nat.add_sub_cancel' hle]
      _ = y i := ((L i).lam_two_pow _ _ _).trans (hx i)

/-- Reductions between subsingletons. -/
def ofSubsingleton [Subsingleton X] [Subsingleton Y] : LevelMaps X Y where
  lam _ := 0
  compat _ _ := rfl
  zero _ := rfl
  ker _ x _ := ⟨x, Subsingleton.elim _ _⟩
  surj _ := ⟨0, 0, Subsingleton.elim _ _⟩

end LevelMaps

/-- The reductions exist (between zero modules). -/
example : LevelMaps PUnit PUnit := LevelMaps.ofSubsingleton

/-! ### Reductions of continuous cochains -/

section Cochains

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T] [SMulCommClass G ℤ_[2] T]
  [TopologicalSpace T] [ContinuousAdd T] [ContinuousConstSMul ℤ_[2] T] [ContinuousSMul G T]
  {L : ℕ → Type} [∀ k, AddCommGroup (L k)] [∀ k, DistribMulAction G (L k)]
  [∀ k, TopologicalSpace (L k)] [∀ k, DiscreteTopology (L k)] [∀ k, ContinuousSMul G (L k)]
  {p : ∀ k, T →+ L k}
  {M : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M]
  (D : DivisibleLevels G p M) (hp : IsTwoAdicLimit p)

theorem levelCochain_zero (j : ℕ) (c : (contCochains ℤ_[2] G T).X j) :
    levelCochain D hp 0 j c = 0 := by
  have h := coefficientDeg_one_tmul D hp j c
  rwa [coefficientDeg_tmul D hp (k := 0) (u := 1) (by simp), one_smul] at h

theorem levelCochain_ker {k j : ℕ} {c : (contCochains ℤ_[2] G T).X j}
    (hc : levelCochain D hp k j c = 0) : ∃ y, c = (2 : ℤ_[2]) ^ k • y := by
  have h0 : redCochain G p hp k j c = 0 := cochain_ext fun x => by
    have h : D.ι k (p k (cochainFun c x)) = 0 := congrArg (fun c' => cochainFun c' x) hc
    exact D.injective k (h.trans (map_zero (D.ι k)).symm)
  exact red_ker hp k (Int.ofNat j) c h0

theorem levelCochain_surj [CompactSpace G] (j : ℕ) (y : (contCochains ℤ G M).X j) :
    ∃ k c, levelCochain D hp k j c = y := by
  obtain ⟨z, rfl⟩ := coefficientDeg_surjective D hp j y
  obtain ⟨k, c, rfl⟩ := exists_eq_inv_tmul z
  exact ⟨k, c, (coefficientDeg_inv_tmul D hp k j c).symm⟩

theorem levelCochain_padic_smul (k j : ℕ) (a : ℤ_[2]) (c : (contCochains ℤ_[2] G T).X j) :
    levelCochain D hp k j (a • c) = a.appr k • levelCochain D hp k j c := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k a)
  rw [Nat.cast_ofNat, mul_comm] at hb
  have hab : a = (a.appr k : ℤ_[2]) + 2 ^ k * b := by rw [hb]; ring
  have h2 : levelCochain D hp k j ((2 : ℤ_[2]) ^ k • (b • c)) = 0 := by
    have := levelCochain_two_pow_smul D hp 0 k j (b • c)
    rw [zero_add] at this
    rw [this, levelCochain_zero]
  have hac : a • c = (a.appr k) • c + (2 : ℤ_[2]) ^ k • (b • c) := by
    conv_lhs => rw [hab]
    rw [add_smul, Nat.cast_smul_eq_nsmul, mul_smul]
  rw [hac, map_add, map_nsmul, h2, add_zero]

omit [∀ k, DistribMulAction G (L k)] [∀ k, DiscreteTopology (L k)] [∀ k, ContinuousSMul G (L k)] in
include hp in
theorem cochain_two_pow_smul_eq_zero {j : ℕ} {y : (contCochains ℤ_[2] G T).X j} :
    ∀ k : ℕ, (2 : ℤ_[2]) ^ k • y = 0 → y = 0
  | 0, h => by rwa [pow_zero, one_smul] at h
  | k + 1, h => cochain_two_pow_smul_eq_zero k
      (cochains_torsionFree hp (Int.ofNat j) _ (by rwa [pow_succ', mul_smul] at h))

/-- The reductions of the continuous cochains, extended by zero in negative degrees. -/
def natLevels [CompactSpace G] : ∀ n : ℤ,
    LevelMaps ((natCx (contCochains ℤ_[2] G T)).X n) ((natCx (contCochains ℤ G M)).X n)
  | Int.ofNat j =>
    { lam := fun k => levelCochain D hp k j
      compat := fun k c => by
        have h := levelCochain_two_pow_smul D hp k 1 j c
        rw [pow_one] at h
        exact h
      zero := levelCochain_zero D hp j
      ker := fun _ _ hc => levelCochain_ker D hp hc
      surj := levelCochain_surj D hp j }
  | Int.negSucc _ => @LevelMaps.ofSubsingleton _ _ _ _ _ (inferInstanceAs (Subsingleton PUnit))
      (inferInstanceAs (Subsingleton PUnit))

theorem natLevels_d [CompactSpace G] (hG : IsEquivariantLevels G p) (k : ℕ) :
    ∀ (i j : ℤ) (h : i + 1 = j) (x : (natCx (contCochains ℤ_[2] G T)).X i),
      (natLevels D hp j).lam k ((natCx (contCochains ℤ_[2] G T)).d i j h x) =
        (natCx (contCochains ℤ G M)).d i j h ((natLevels D hp i).lam k x)
  | Int.ofNat a, _, rfl, x => levelCochain_comm D hp hG k a x
  | Int.negSucc _, j, _, _ => by
    change (natLevels D hp j).lam k 0 = 0
    exact map_zero _

variable {P : SubCx (contCochains ℤ_[2] G T)} {P' : SubCx (contCochains ℤ G M)}
  (hmap : ∀ j k (c : (contCochains ℤ_[2] G T).X j), c ∈ P.P j → levelCochain D hp k j c ∈ P'.P j)
  (hsat : ∀ j k (y : (contCochains ℤ_[2] G T).X j), (2 : ℤ_[2]) ^ k • y ∈ P.P j → y ∈ P.P j)
  (himg : ∀ j (y : (contCochains ℤ G M).X j), y ∈ P'.P j →
    ∃ k, ∃ c ∈ P.P j, levelCochain D hp k j c = y)

/-- The reductions of a subcomplex of the continuous cochains, extended by zero. -/
def subLevels : ∀ n : ℤ, LevelMaps ((natCx P.toCx).X n) ((natCx P'.toCx).X n)
  | Int.ofNat j =>
    { lam := fun k =>
        { toFun := fun c => ⟨levelCochain D hp k j c.1, hmap j k c.1 c.2⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun c c' => Subtype.ext (map_add _ c.1 c'.1) }
      compat := fun k c => Subtype.ext (by
        have h := levelCochain_two_pow_smul D hp k 1 j c.1
        rw [pow_one] at h
        exact h)
      zero := fun c => Subtype.ext (levelCochain_zero D hp j c.1)
      ker := fun k c hc => by
        obtain ⟨y, hy⟩ := levelCochain_ker D hp (congrArg Subtype.val hc)
        exact ⟨⟨y, hsat j k y (by rw [← hy]; exact c.2)⟩, Subtype.ext hy⟩
      surj := fun y => by
        obtain ⟨k, c, hc, h⟩ := himg j y.1 y.2
        exact ⟨k, ⟨c, hc⟩, Subtype.ext h⟩ }
  | Int.negSucc _ => @LevelMaps.ofSubsingleton _ _ _ _ _ (inferInstanceAs (Subsingleton PUnit))
      (inferInstanceAs (Subsingleton PUnit))

theorem subLevels_d (hG : IsEquivariantLevels G p) (k : ℕ) :
    ∀ (i j : ℤ) (h : i + 1 = j) (x : (natCx P.toCx).X i),
      (subLevels D hp hmap hsat himg j).lam k ((natCx P.toCx).d i j h x) =
        (natCx P'.toCx).d i j h ((subLevels D hp hmap hsat himg i).lam k x)
  | Int.ofNat a, _, rfl, x => by
    apply Subtype.ext
    have e := SubCx.toCx_d_apply P a x
    have e' := SubCx.toCx_d_apply P' a ((subLevels D hp hmap hsat himg (Int.ofNat a)).lam k x)
    exact (congrArg (levelCochain D hp k (a + 1)) e).trans
      ((levelCochain_comm D hp hG k a x.1).trans e'.symm)
  | Int.negSucc _, j, _, _ => by
    change (subLevels D hp hmap hsat himg j).lam k 0 = 0
    exact map_zero _

theorem subLevels_ι [CompactSpace G] (k : ℕ) : ∀ (i j : ℤ) (h : i = j) (x : (natCx P.toCx).X i),
    (natLevels D hp j).lam k ((natHom P.ι).f i j h x) =
      (natHom P'.ι).f i j h ((subLevels D hp hmap hsat himg i).lam k x)
  | Int.ofNat _, _, rfl, _ => rfl
  | Int.negSucc _, _, rfl, _ => rfl

end Cochains

/-! ### The discrete Kummer conditions -/

section Curve

attribute [local instance] levTop continuousSMul_lev

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))

include hFull in
theorem tateLimit :
    IsTwoAdicLimit (T := TateS K S W) (L := fun k => Lev K S W k) (fun k => projLev k) :=
  haveI : HasFullTwoTorsion K S W := ⟨hFull⟩
  isTwoAdicLimit_tate K S W

include hFull in
theorem tateResLimit (v : HeightOneSpectrum (𝓞 K)) :
    IsTwoAdicLimit (T := ResMod (locMap K S v) (TateS K S W))
      (L := fun k => ResMod (locMap K S v) (Lev K S W k)) (fun k => projLevRes (locMap K S v) k) :=
  haveI : HasFullTwoTorsion K S W := ⟨hFull⟩
  isTwoAdicLimit_tateRes K S W (locMap K S v)

section Place

variable (v : HeightOneSpectrum (𝓞 K))

/-- The reduction `ι_k ∘ p_k` of local continuous cochains. -/
def placeLevel (k j : ℕ) :
    contCochain ℤ_[2] (Gloc K v) (ResMod (locMap K S v) (TateS K S W)) j →+
      contCochain ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) j :=
  levelCochain (resDivisibleLevels K S W (locMap K S v)) (tateResLimit W hFull v) k j

theorem placeLevel_two_pow (k i j : ℕ) (c) :
    placeLevel W hFull v (k + i) j ((2 : ℤ_[2]) ^ i • c) = placeLevel W hFull v k j c :=
  levelCochain_two_pow_smul _ _ k i j c

theorem placeLevel_d (k j : ℕ) (c) :
    placeLevel W hFull v k (j + 1) (contD ℤ_[2] _ _ j c) =
      contD ℤ _ _ j (placeLevel W hFull v k j c) :=
  levelCochain_comm _ _ (isEquivariantLevels_tateRes K S W (locMap K S v)) k j c

theorem placeLevel_d0 (k : ℕ) (c) :
    placeLevel W hFull v k 1 (contD ℤ_[2] _ _ 0 c) = contD ℤ _ _ 0 (placeLevel W hFull v k 0 c) :=
  placeLevel_d W hFull v k 0 c

theorem placeLevel_smul (k j : ℕ) (a : ℤ_[2]) (c) :
    placeLevel W hFull v k j (a • c) = a.appr k • placeLevel W hFull v k j c :=
  levelCochain_padic_smul _ _ k j a c

theorem placeLevel_surj (j : ℕ) (y) : ∃ k c, placeLevel W hFull v k j c = y :=
  levelCochain_surj (resDivisibleLevels K S W (locMap K S v)) (tateResLimit W hFull v) j y

variable [DecidableEq (v.adicCompletion K)]

/-- The discrete Kummer cocycles at `v`: the span over `ℤ` of the reductions `ι_m ∘ p_m ∘ κ(P)` of
the two-adic Kummer cocycles `κ(P)` of the points `P ∈ E(K_v)`. -/
def discreteKummerZ :
    Submodule ℤ (contCochain ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) 1) :=
  cochainSpan (Set.range fun mP : ℕ × (W.baseChange (v.adicCompletion K)).toAffine.Point =>
    placeLevel W hFull v mP.1 1 (tateKummerCocycle W hFull v mP.2))

/-- The discrete Kummer cochains are cocycles. -/
theorem discreteKummerZ_cocycle :
    ∀ z ∈ discreteKummerZ W hFull v,
      contD ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) 1 z = 0 :=
  cochainSpan_cocycle _ (by
    rintro _ ⟨⟨m, P⟩, rfl⟩
    exact (placeLevel_d W hFull v m 1 _).symm.trans ((congrArg (placeLevel W hFull v m (1 + 1))
      (tateKummerCocycleOf_isCocycle W hFull v _)).trans (map_zero _)))

/-- The discrete Kummer condition at `v`: the continuous `0`-cochains in degree zero, the discrete
Kummer cocycles and the coboundaries in degree one. -/
abbrev discreteKummerCondition : GCx ℤ :=
  cocycleCondition (discreteKummerZ W hFull v) (discreteKummerZ_cocycle W hFull v)

/-- The inclusion of the discrete Kummer condition into the local cochains. -/
abbrev discreteKummerConditionι :
    GHom (discreteKummerCondition W hFull v)
      (natCx (contCochains ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)))) :=
  cocycleConditionι (discreteKummerZ W hFull v) (discreteKummerZ_cocycle W hFull v)

theorem placeLevel_mem (k : ℕ) {z} (hz : z ∈ tateKummerZ W hFull v) :
    placeLevel W hFull v k 1 z ∈ discreteKummerZ W hFull v := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, rfl⟩ := hx
    exact Submodule.subset_span ⟨(k, P), rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [placeLevel_smul]; exact nsmul_mem hx _

theorem kummer_sum {k k' : ℕ} {c c'} (hc : c ∈ condP (tateKummerZ W hFull v) 1)
    (hc' : c' ∈ condP (tateKummerZ W hFull v) 1) :
    ∃ k'', ∃ c'' ∈ condP (tateKummerZ W hFull v) 1,
      placeLevel W hFull v k'' 1 c'' = placeLevel W hFull v k 1 c + placeLevel W hFull v k' 1 c' :=
  ⟨k + k', (2 : ℤ_[2]) ^ k' • c + (2 : ℤ_[2]) ^ k • c',
    add_mem (Submodule.smul_mem _ _ hc) (Submodule.smul_mem _ _ hc'), by
      rw [map_add]
      refine congrArg₂ (· + ·) (placeLevel_two_pow W hFull v k k' 1 c) ?_
      rw [add_comm k k']
      exact placeLevel_two_pow W hFull v k' k 1 c'⟩

theorem kummer_imgZ {z} (hz : z ∈ discreteKummerZ W hFull v) :
    ∃ k, ∃ c ∈ condP (tateKummerZ W hFull v) 1, placeLevel W hFull v k 1 c = z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, P⟩, rfl⟩ := hx
    exact ⟨m, _, Submodule.mem_sup_left (Submodule.subset_span ⟨P, rfl⟩), rfl⟩
  | zero => exact ⟨0, 0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, c, hc, rfl⟩ := hx
    obtain ⟨k', c', hc', rfl⟩ := hy
    exact kummer_sum W hFull v hc hc'
  | smul a x _ hx =>
    obtain ⟨k, c, hc, rfl⟩ := hx
    exact ⟨k, a • c, zsmul_mem hc a, map_zsmul _ a c⟩

theorem kummer_map : ∀ j k (c : contCochain ℤ_[2] (Gloc K v)
    (ResMod (locMap K S v) (TateS K S W)) j),
    c ∈ condP (tateKummerZ W hFull v) j →
      placeLevel W hFull v k j c ∈ condP (discreteKummerZ W hFull v) j
  | 0, _, _, _ => trivial
  | 1, k, c, hc => by
    obtain ⟨z, hz, b, ⟨c0, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    rw [map_add]
    exact Submodule.add_mem_sup (placeLevel_mem W hFull v k hz)
      ⟨placeLevel W hFull v k 0 c0, (placeLevel_d W hFull v k 0 c0).symm⟩
  | j + 2, _, c, hc => by
    rw [(Submodule.mem_bot _).1 hc, map_zero]
    exact zero_mem _

theorem kummer_sat : ∀ j k (y : contCochain ℤ_[2] (Gloc K v)
    (ResMod (locMap K S v) (TateS K S W)) j),
    (2 : ℤ_[2]) ^ k • y ∈ condP (tateKummerZ W hFull v) j → y ∈ condP (tateKummerZ W hFull v) j
  | 0, _, _, _ => trivial
  | 1, k, y, hy => localKummer_saturated W hFull v k y hy
  | _ + 2, k, _, hy => (Submodule.mem_bot _).2
      (cochain_two_pow_smul_eq_zero (tateResLimit W hFull v) k ((Submodule.mem_bot _).1 hy))

theorem kummer_img_add {y y'}
    (h : ∃ k, ∃ c ∈ condP (tateKummerZ W hFull v) 1, placeLevel W hFull v k 1 c = y)
    (h' : ∃ k, ∃ c ∈ condP (tateKummerZ W hFull v) 1, placeLevel W hFull v k 1 c = y') :
    ∃ k, ∃ c ∈ condP (tateKummerZ W hFull v) 1, placeLevel W hFull v k 1 c = y + y' := by
  obtain ⟨k, c, hc, rfl⟩ := h
  obtain ⟨k', c', hc', rfl⟩ := h'
  exact kummer_sum W hFull v hc hc'

theorem kummer_imgB {b} (hb : b ∈ contB1 ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W))) :
    ∃ k, ∃ c ∈ condP (tateKummerZ W hFull v) 1, placeLevel W hFull v k 1 c = b := by
  obtain ⟨c0', hc0'⟩ := hb
  obtain ⟨k₀, c0, hc0⟩ := placeLevel_surj W hFull v 0 c0'
  refine ⟨k₀, contD ℤ_[2] _ _ 0 c0, Submodule.mem_sup_right ⟨c0, rfl⟩, ?_⟩
  rw [placeLevel_d0, hc0]
  exact hc0'

theorem kummer_img_one (y : contCochain ℤ (Gloc K v)
    (ResMod (locMap K S v) (twoPowTorsion K S W)) 1) (hy : y ∈ condP (discreteKummerZ W hFull v) 1) :
    ∃ k, ∃ c ∈ condP (tateKummerZ W hFull v) 1, placeLevel W hFull v k 1 c = y := by
  obtain ⟨z, hz, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  exact kummer_img_add W hFull v (kummer_imgZ W hFull v hz) (kummer_imgB W hFull v hb)

theorem kummer_img : ∀ j (y : contCochain ℤ (Gloc K v)
    (ResMod (locMap K S v) (twoPowTorsion K S W)) j),
    y ∈ condP (discreteKummerZ W hFull v) j →
      ∃ k, ∃ c ∈ condP (tateKummerZ W hFull v) j, placeLevel W hFull v k j c = y
  | 0, y, _ => by
    obtain ⟨k, c, h⟩ := placeLevel_surj W hFull v 0 y
    exact ⟨k, c, trivial, h⟩
  | 1, y, hy => kummer_img_one W hFull v y hy
  | _ + 2, y, hy => by
    refine ⟨0, 0, zero_mem _, ?_⟩
    rw [map_zero, (Submodule.mem_bot ℤ).1 hy]

end Place

variable (S) in
open scoped Classical in
/-- The discrete Kummer local conditions at the places of `S`. -/
def discreteKummerLocalConditions : GaloisLocalConditions K S ℤ (twoPowTorsion K S W) :=
  ⟨fun v => discreteKummerCondition W hFull v.1, fun v => discreteKummerConditionι W hFull v.1⟩

variable (S) in
/-- The Selmer data with coefficients `E(K_S)[2^∞]` and the discrete Kummer conditions. -/
def discreteKummerSelData : SelData ℤ :=
  galoisSelData K S ℤ (twoPowTorsion K S W) (discreteKummerLocalConditions S W hFull)

variable (S) in
/-- The discrete Kummer complex. -/
def discreteKummerComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (selCx (discreteKummerSelData S W hFull)).toCC

/-! ### The comparison of Selmer complexes -/

open scoped Classical in
/-- The reductions of the two-adic Kummer condition at a place. -/
def kummerLevels (v : Places K S) (n : ℤ) :
    LevelMaps ((tateKummerCondition W hFull v.1).X n) ((discreteKummerCondition W hFull v.1).X n) :=
  subLevels (resDivisibleLevels K S W (locMap K S v.1)) (tateResLimit W hFull v.1)
    (P := condSubCx (tateKummerZ W hFull v.1) (tateKummerZ_cocycle W hFull v.1))
    (P' := condSubCx (discreteKummerZ W hFull v.1) (discreteKummerZ_cocycle W hFull v.1))
    (kummer_map W hFull v.1) (kummer_sat W hFull v.1) (kummer_img W hFull v.1) n

variable (S) in
/-- The reductions of the compact Kummer complex, in every degree. -/
def selLevels (hS : S.Finite) (n : ℤ) :
    LevelMaps (selT (tateKummerSelData S W hFull) n) (selT (discreteKummerSelData S W hFull) n) :=
  haveI := hS.to_subtype
  (natLevels (tateDivisibleLevels K S W) (tateLimit W hFull) n).prod
    ((LevelMaps.pi fun v => kummerLevels W hFull v n).prod
      (LevelMaps.pi fun v : Places K S =>
        natLevels (resDivisibleLevels K S W (locMap K S v.1)) (tateResLimit W hFull v.1) (n - 1)))

theorem natLevels_res (v : Places K S) (k : ℕ) : ∀ (i j : ℤ) (h : i = j)
    (a : (natCx (contCochains ℤ_[2] (GKS K S) (TateS K S W))).X i),
    (natLevels (resDivisibleLevels K S W (locMap K S v.1)) (tateResLimit W hFull v.1) j).lam k
        ((natHom (resCochains (k := ℤ_[2]) (M := TateS K S W) (locMap K S v.1))).f i j h a) =
      (natHom (resCochains (k := ℤ) (M := twoPowTorsion K S W) (locMap K S v.1))).f i j h
        ((natLevels (tateDivisibleLevels K S W) (tateLimit W hFull) i).lam k a)
  | Int.ofNat _, _, rfl, _ => cochain_ext fun _ => rfl
  | Int.negSucc _, _, rfl, _ => rfl

theorem selLevels_d (hS : S.Finite) (k : ℕ) (i j : ℤ) (h : i + 1 = j)
    (c : selT (tateKummerSelData S W hFull) i) :
    (selLevels S W hFull hS j).lam k (selD (tateKummerSelData S W hFull) i j h c) =
      selD (discreteKummerSelData S W hFull) i j h ((selLevels S W hFull hS i).lam k c) := by
  classical
  obtain ⟨a, u, x⟩ := c
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact natLevels_d (tateDivisibleLevels K S W) (tateLimit W hFull)
      (isEquivariantLevels_tate K S W) k i j h a
  · funext v
    exact subLevels_d (resDivisibleLevels K S W (locMap K S v.1)) (tateResLimit W hFull v.1)
      (P := condSubCx (tateKummerZ W hFull v.1) (tateKummerZ_cocycle W hFull v.1))
      (P' := condSubCx (discreteKummerZ W hFull v.1) (discreteKummerZ_cocycle W hFull v.1))
      (kummer_map W hFull v.1) (kummer_sat W hFull v.1) (kummer_img W hFull v.1)
      (isEquivariantLevels_tateRes K S W (locMap K S v.1)) k i j h (u v)
  · funext v
    have e1 := natLevels_res W hFull v k i (j - 1) (by omega) a
    have e2 := subLevels_ι (resDivisibleLevels K S W (locMap K S v.1)) (tateResLimit W hFull v.1)
      (P := condSubCx (tateKummerZ W hFull v.1) (tateKummerZ_cocycle W hFull v.1))
      (P' := condSubCx (discreteKummerZ W hFull v.1) (discreteKummerZ_cocycle W hFull v.1))
      (kummer_map W hFull v.1) (kummer_sat W hFull v.1) (kummer_img W hFull v.1) k i (j - 1)
      (by omega) (u v)
    have e3 := natLevels_d (resDivisibleLevels K S W (locMap K S v.1)) (tateResLimit W hFull v.1)
      (isEquivariantLevels_tateRes K S W (locMap K S v.1)) k (i - 1) (j - 1) (by omega) (x v)
    exact (map_sub _ _ _).trans
      (congrArg₂ (· - ·) ((map_sub _ _ _).trans (congrArg₂ (· - ·) e1 e2)) e3)

theorem kummerHom_comm (hS : S.Finite) (i j : ℤ) (h : i + 1 = j)
    (z : ℚ_[2] ⊗[ℤ_[2]] selT (tateKummerSelData S W hFull) i) :
    selD (discreteKummerSelData S W hFull) i j h ((selLevels S W hFull hS i).hom z) =
      (selLevels S W hFull hS j).hom (((ModuleCat.extendScalars PadicInt.Coe.ringHom).map
        ((compactKummerComplex S W hFull).d i j)).hom z) :=
  ((selLevels S W hFull hS i).hom_natural (selLevels S W hFull hS j)
    ((ModuleCat.extendScalars PadicInt.Coe.ringHom).map
      ((compactKummerComplex S W hFull).d i j)).hom.toAddMonoidHom
    (selD (tateKummerSelData S W hFull) i j h)
    (selD (discreteKummerSelData S W hFull) i j h).toAddMonoidHom
    (fun q x => by
      show ((ModuleCat.extendScalars PadicInt.Coe.ringHom).map
        ((compactKummerComplex S W hFull).d i j)).hom (q ⊗ₜ[ℤ_[2]] x) = _
      exact (ModuleCat.ExtendScalars.map_tmul PadicInt.Coe.ringHom
        ((compactKummerComplex S W hFull).d i j) q x).trans
        (congrArg (q ⊗ₜ[ℤ_[2]] ·) (GCx.toCC_d_hom (selCx (tateKummerSelData S W hFull)) i j h x)))
    (fun k x => selLevels_d W hFull hS k i j h x) z).symm

variable (S) in
/-- The comparison map from rational coefficients to the discrete Kummer complex. -/
def kummerCoefficientHom (hS : S.Finite) :
    intCx.obj (rationalCoefficientComplex (compactKummerComplex S W hFull)) ⟶
      discreteKummerComplex S W hFull where
  f n := intHom (selLevels S W hFull hS n).hom
  comm' i j h := by
    change i + 1 = j at h
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨z, rfl⟩ : ∃ z' : ℚ_[2] ⊗[ℤ_[2]] selT (tateKummerSelData S W hFull) i, z' = z :=
      ⟨z, rfl⟩
    exact (GCx.toCC_d_hom (selCx (discreteKummerSelData S W hFull)) i j h _).trans
      (kummerHom_comm W hFull hS i j h z)

variable (S) in
/-- The coefficient sequence of the compact Kummer complex, with integral scalars. -/
def kummerCoefficientSES (hS : S.Finite) : ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℤ) :=
  ShortComplex.mk (intCx.map (coefficientMap (compactKummerComplex S W hFull)))
    (kummerCoefficientHom S W hFull hS) (by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      exact (selLevels S W hFull hS n).hom_one_tmul c)

theorem kummerCoefficientSES_exact (hS : S.Finite) :
    (kummerCoefficientSES S W hFull hS).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro z
  obtain ⟨z, rfl⟩ : ∃ z' : ℚ_[2] ⊗[ℤ_[2]] selT (tateKummerSelData S W hFull) n, z' = z := ⟨z, rfl⟩
  exact ⟨(selLevels S W hFull hS n).hom_eq_zero,
    by rintro ⟨c, rfl⟩; exact (selLevels S W hFull hS n).hom_one_tmul c⟩

theorem kummerCoefficientSES_epi (hS : S.Finite) : Epi (kummerCoefficientSES S W hFull hS).g := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  rw [ModuleCat.epi_iff_surjective]
  exact (selLevels S W hFull hS n).hom_surjective

/-- **The coefficient quotient of the compact Kummer complex is the discrete Kummer complex**:
`ℚ₂ ⊗ C_K / C_K ≅ C(E(K_S)[2^∞])`, with integral scalars, for finite `S`. -/
def coefficientQuotientKummerIso (hS : S.Finite) :
    integerCoefficientComplex (coefficientQuotientComplex (compactKummerComplex S W hFull)) ≅
      discreteKummerComplex S W hFull :=
  haveI := kummerCoefficientSES_epi W hFull hS
  (CokernelCofork.mapIsColimit _ (cokernelIsCokernel
    (coefficientMap (compactKummerComplex S W hFull))) intCx).coconePointUniqueUpToIso
      (kummerCoefficientSES_exact W hFull hS).gIsCokernel

/-- The isomorphism sends the class of a rational cochain to its image under the comparison. -/
theorem coefficientQuotientKummerIso_π (hS : S.Finite) :
    intCx.map (cokernel.π (coefficientMap (compactKummerComplex S W hFull))) ≫
      (coefficientQuotientKummerIso W hFull hS).hom = kummerCoefficientHom S W hFull hS := by
  have := kummerCoefficientSES_epi W hFull hS
  exact (CokernelCofork.mapIsColimit _ (cokernelIsCokernel _) intCx).comp_coconePointUniqueUpToIso_hom
    (kummerCoefficientSES_exact W hFull hS).gIsCokernel WalkingParallelPair.one

end Curve

end ZInQ.Manuscript.RC53Assist.CentralBridge
