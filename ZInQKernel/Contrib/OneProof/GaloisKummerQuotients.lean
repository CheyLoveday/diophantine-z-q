import ZInQKernel.Contrib.OneProof.GaloisKummerLocal
import ZInQKernel.Contrib.OneProof.GaloisConcreteFacts
import ZInQKernel.Contrib.OneProof.GaloisPTTower

/-! # The local quotients `H¹(k_v, E[2ⁿ]) / (Kummer image)` vanish in the limit away from `2`

Let `S` be a finite set of primes with `2 ∈ S`, `E/ℚ` an elliptic curve, `A n = E[2ⁿ](K_S)` and, for a
place `v` of `S`, `W_{v,n} = kummerImage S E v n ⊆ H¹(G_v, A n)` the Kummer image (at the real place
`kummerImageR S E h2 n`). This file studies the inverse system of local quotients
`Q v n = H¹(G_v, A n) / W_{v,n}` (`QSys`, finite places) and `QR n` (`QRSys`, the real place),
with transitions induced by multiplication by `2` (`towerU`), and proves that their limits vanish at
the odd places and at `ℝ`.

1. **Kummer injection** (`kummerIncl_ker`, `inclQ`, `inclQ_injective`, `inclQ_t`). The long exact
   sequence of the Kummer sequence `0 → E[2ⁿ](Ω) → E(Ω) →(2ⁿ) E(Ω) → 0` shows that the kernel of
   `H¹(H, E[2ⁿ](Ω)) → H¹(H, E(Ω))` is the image of the connecting map `δₙ`; pulling back along
   `A n → E[2ⁿ](Ω)` the kernel of `H¹(H, A n) → H¹(H, E(Ω))` is exactly the Kummer image. Hence
   `Q v n ↪ H¹(G_v, E(Ω_v))`, and since `torsU ≫ torsIncl = torsIncl ≫ 2` these injections satisfy
   `incl_n ∘ t_n = 2 • incl_{n+1}` (the transition on `H¹(G_v, E(Ω_v))` being the identity).
2. **Size of the Kummer image** (`kummerMap_ker`, `natCard_kummerImageGen`). The kernel of `δₙ` on
   `H⁰(H, E(Ω)) = Hom_H(ℤ, E(Ω))` is `2ⁿ H⁰` (exactness at `H⁰(E(Ω)) →(2ⁿ) H⁰(E(Ω)) → H¹(E[2ⁿ])`),
   so `#W = #(E(Ω)^H / 2ⁿ)` when `A n ≅ E[2ⁿ](Ω)` (Milne's Proposition 8.1 hypotheses, `towerIso`).
3. **Bounds.** A finite-index subgroup `U ⊆ E(F)` with `2U = U` bounds `#(E(Ω)^H / 2ⁿ)` by `[E(F) : U]`
   once every `H`-invariant point is defined over `F` (`natCard_H0_quot_le`; at `p` by
   `InfiniteGalois.mem_range_algebraMap_iff_fixed`, at `ℝ` by `conj z = z ↔ z ∈ ℝ`). Such `U` exist
   at odd `p` (leaf `MilneADT_I_3_3_odd`, Milne ADT I Lemma 3.3) and at `ℝ` (leaf
   `MilneADT_I_3_7_real`, Milne ADT I Remark 3.7). Self-annihilation of `W` (`W^⊥ = W`, the first half
   of the hypothesis `KummerSelfAnnihilating`) makes `x ↦ ⟨x, ·⟩|_W` an injection `H¹/W ↪ W^∨`, and
   `#W^∨ = #W` for a finite group killed by `2ⁿ`; hence **`#Q v n ≤ #W_{v,n}`** (`natCard_Q_le`,
   `natCard_QR_le`). This route uses no local duality. If moreover the local degree-one pairing is
   perfect (hypothesis `WeilLocalDualityH1`, resp. `WeilLocalDualityH1R`), the injection is onto and
   `#Q v n = #W_{v,n}` (`natCard_Q_eq`, `natCard_QR_eq`); the vanishing theorems do not use this.
4. **Vanishing** (`FinSys.eq_zero_of_incl`, `QSys_lim_eq_zero`, `QRSys_lim_eq_zero`, and the
   assembled `QSys_lim_eq_zero_of_kummer`, `QRSys_lim_eq_zero_of_kummer`). For `x = (x_n)` in the
   limit, the images `y_n = incl_n x_n` satisfy `y_n = 2 y_{n+1} = 2^m y_{n+m}`. Every element of
   `Q v (n+m)` has order a power of `2` and at most the uniform bound `B ≥ #Q v (n+m)`, hence divides
   `2^B`; with `m = B` this gives `y_n = 0`, so `x_n = 0` by injectivity.

Hypotheses consumed (none is proved here): `MilneEC2Prop81C` (with the integral model data `W`, `hW`,
`hgood`), `MilneADT_I_3_3_odd` (finite places), `MilneADT_I_3_7_real` (real place),
`KummerSelfAnnihilating`, finiteness of `H¹(G_v, A n)` (`FiniteCohLocal`; at `ℝ` it is proved,
`finH1R`), and, only for the equalities of item 3, `WeilLocalDualityH1` / `WeilLocalDualityH1R`.
-/

open CategoryTheory Limits Abelian WeierstrassCurve ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent
  ZInQ.Contrib.DiscreteTensor

noncomputable section

namespace ZInQ.Contrib.GaloisPT

attribute [local instance] ksDecEq omegaDecEq

/-! ## 0. An abstract vanishing criterion -/

/-- **Vanishing criterion.** Let `Q` be an inverse system of finite groups of `2`-power exponent
with injections `ι n : Q.X n ↪ Y` into a fixed group satisfying `ι n (t x) = 2 • ι (n+1) x`, and
`#Q.X n ≤ B` for all `n`. Then `lim Q = 0`: `ι n x_n = 2^B • ι (n+B) x_{n+B}`, and `x_{n+B}` has
order `2^j ≤ B < 2^B`, so `2^B • x_{n+B} = 0`. -/
theorem FinSys.eq_zero_of_incl (Q : FinSys) {Y : Type} [AddCommGroup Y]
    (ι : ∀ n, Q.X n →+ Y) (hι : ∀ n, Function.Injective (ι n))
    (hsq : ∀ n x, ι n (Q.t n x) = 2 • ι (n + 1) x) (B : ℕ)
    (hB : ∀ n, Nat.card (Q.X n) ≤ B) (x : Q.L) : x = 0 := by
  have key : ∀ m n, ι n ((x : ∀ n, Q.X n) n) =
      2 ^ m • ι (n + m) ((x : ∀ n, Q.X n) (n + m)) := by
    intro m
    induction m with
    | zero => intro n; rw [pow_zero, one_smul]; rfl
    | succ m ih =>
      intro n
      rw [ih n, ← invLim_compat x (n + m), hsq, smul_smul, ← pow_succ]
      rfl
  apply Subtype.ext
  funext n
  have hz : 2 ^ B • (x : ∀ n, Q.X n) (n + B) = 0 := by
    have := Q.fin (n + B)
    set z := (x : ∀ n, Q.X n) (n + B)
    have h1 : addOrderOf z ∣ 2 ^ Q.k (n + B) := addOrderOf_dvd_of_nsmul_eq_zero (Q.hk _ z)
    obtain ⟨j, -, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
    have h2 : addOrderOf z ≤ B :=
      (Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard z)).trans (hB _)
    have h3 : j ≤ B := by
      rw [hjeq] at h2
      exact (Nat.lt_two_pow_self.trans_le h2).le
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hjeq]
    exact pow_dvd_pow 2 h3
  have h := key B n
  rw [← map_nsmul, hz, map_zero] at h
  exact hι n (h.trans (map_zero _).symm)

/-- If `π : A ↠ M` maps the finite-index subgroup `U` into `N`, then `#(M/N) ≤ [A : U]`
(`A/U ↠ M/N`). -/
theorem natCard_quot_le_index {A M : Type} [AddCommGroup A] [AddCommGroup M] (π : A →+ M)
    (hπ : Function.Surjective π) (N : AddSubgroup M) (U : AddSubgroup A) (hU : U.FiniteIndex)
    (hUN : ∀ u ∈ U, π u ∈ N) : Nat.card (M ⧸ N) ≤ U.index := by
  have : Finite (A ⧸ U) := AddSubgroup.finite_quotient_of_finiteIndex
  have hs : Function.Surjective (QuotientAddGroup.map U N π hUN) := by
    intro q
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨a, rfl⟩ := hπ m
    exact ⟨a, rfl⟩
  exact Nat.card_le_card_of_surjective _ hs

/-- If every element of `U` is twice an element of `U`, then every element of `U` is `2ⁿ` times an
element of `U`. -/
theorem exists_two_pow_nsmul_eq {A : Type} [AddCommGroup A] (U : AddSubgroup A)
    (hU : ∀ u ∈ U, ∃ w ∈ U, 2 • w = u) (n : ℕ) : ∀ u ∈ U, ∃ w ∈ U, (2 ^ n : ℕ) • w = u := by
  induction n with
  | zero => exact fun u hu => ⟨u, hu, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    intro u hu
    obtain ⟨w, hw, rfl⟩ := ih u hu
    obtain ⟨w', hw', rfl⟩ := hU w hw
    exact ⟨w', hw', by rw [smul_smul, ← pow_succ]⟩

/-! ## H⁰ of the local points -/

section H0

variable (E : WeierstrassCurve ℚ) {F Ω : Type} [Field F] [Field Ω] [CharZero Ω]
  [Algebra F Ω] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ρ : H →* (Ω ≃ₐ[F] Ω))
  (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[F] Ω) z : Set (Ω ≃ₐ[F] Ω))))

/-- Multiplication by `2ⁿ` on `H⁰(H, E(Ω)) = Hom_H(ℤ, E(Ω))`. -/
def twoPowH0 (n : ℕ) :
    (trivialZDisc H ⟶ ptsMod E ρ hρ) →+ (trivialZDisc H ⟶ ptsMod E ρ hρ) :=
  Preadditive.rightComp _ (mulMap E ρ hρ n)

lemma twoPowH0_apply (n : ℕ) (f : trivialZDisc H ⟶ ptsMod E ρ hρ) :
    twoPowH0 E ρ hρ n f = f ≫ mulMap E ρ hρ n := rfl

variable [CharZero F]

/-- The structure map `F → Ω` as a map of `ℚ`-algebras (both fields have characteristic zero). -/
def baseToΩ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [CharZero Ω] [Algebra F Ω] :
    F →ₐ[ℚ] Ω :=
  (algebraMap F Ω).toRatAlgHom

omit [IsTopologicalGroup H] in
/-- Points defined over `F` are fixed by `Gal(Ω/F)`: `σ` fixes the image of `F`. -/
lemma galPt_baseToΩ (σ : Ω ≃ₐ[F] Ω) (P : (Affine.baseChange E F).Point) :
    galPt E σ (Affine.Point.map (W' := E) (baseToΩ F Ω) P) =
      Affine.Point.map (W' := E) (baseToΩ F Ω) P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨σ.commutes x, σ.commutes y⟩

/-- The morphism `ℤ ⟶ E(Ω)`, `1 ↦ P`, of an `H`-invariant point `P`. -/
def ptMor (P : ellPoints E Ω) (hP : ∀ h : H, galPt E (ρ h) P = P) :
    trivialZDisc H ⟶ ptsMod E ρ hρ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom ((zmultiplesHom (ellPoints E Ω) P).comp
        AddEquiv.ulift.toAddMonoidHom)
      comm := fun h => by
        ext ⟨k⟩
        change k • P = galPt E (ρ h) (k • P)
        rw [map_zsmul, hP] }

omit [CharZero F] in
lemma ptMor_val (P : ellPoints E Ω) (hP : ∀ h : H, galPt E (ρ h) P = P) :
    (ptMor E ρ hρ P hP).hom.hom.hom (ULift.up 1) = P :=
  one_zsmul P

omit [CharZero F] in
/-- A morphism `ℤ ⟶ E(Ω)` is determined by the image of `1`. -/
lemma h0_ext {f g : trivialZDisc H ⟶ ptsMod E ρ hρ}
    (h : f.hom.hom.hom (ULift.up 1) = g.hom.hom.hom (ULift.up 1)) : f = g := by
  refine DiscMod.hom_ext fun x => ?_
  obtain ⟨k⟩ := x
  have hk : (k • (ULift.up 1 : ULift.{0} ℤ)) = ULift.up k := by
    ext
    simp
  exact (congrArg f.hom.hom.hom hk.symm).trans ((map_zsmul f.hom.hom.hom k _).trans
    ((congrArg (k • ·) h).trans ((map_zsmul g.hom.hom.hom k _).symm.trans
      (congrArg g.hom.hom.hom hk))))

/-- **`E(F) → H⁰(H, E(Ω)) = Hom_H(ℤ, E(Ω))`**, `P ↦ (1 ↦ P)`; additive since the value at
`k` is `k • P`. -/
def localH0Map : (Affine.baseChange E F).Point →+ (trivialZDisc H ⟶ ptsMod E ρ hρ) :=
  AddMonoidHom.mk' (fun P => ptMor E ρ hρ (Affine.Point.map (W' := E) (baseToΩ F Ω) P)
      fun h => galPt_baseToΩ E (ρ h) P)
    fun P Q => DiscMod.hom_ext fun k => by
      rw [DiscMod.add_apply]
      change (ULift.down k) • Affine.Point.map (W' := E) (baseToΩ F Ω) (P + Q) =
        (ULift.down k) • Affine.Point.map (W' := E) (baseToΩ F Ω) P +
          (ULift.down k) • Affine.Point.map (W' := E) (baseToΩ F Ω) Q
      rw [map_add, smul_add]

lemma localH0Map_val (P : (Affine.baseChange E F).Point) :
    (localH0Map E ρ hρ P).hom.hom.hom (ULift.up 1) =
      Affine.Point.map (W' := E) (baseToΩ F Ω) P :=
  ptMor_val E ρ hρ _ fun h => galPt_baseToΩ E (ρ h) P

/-- `E(F) → H⁰(H, E(Ω))` intertwines multiplication by `2ⁿ` on `E(F)` with `twoPowH0`. -/
lemma localH0Map_nsmul (n : ℕ) (P : (Affine.baseChange E F).Point) :
    localH0Map E ρ hρ ((2 ^ n : ℕ) • P) = twoPowH0 E ρ hρ n (localH0Map E ρ hρ P) := by
  apply h0_ext
  rw [localH0Map_val, map_nsmul, twoPowH0_apply]
  change _ = ((2 ^ n : ℕ) : ℤ) • (localH0Map E ρ hρ P).hom.hom.hom (ULift.up 1)
  rw [localH0Map_val]
  exact (natCast_zsmul _ _).symm

/-- **Every `H`-invariant point of `E(Ω)` is defined over `F`**, when the `H`-invariants of `Ω`
are `F`. -/
theorem localH0Map_surjective
    (hfix : ∀ z : Ω, (∀ h : H, ρ h z = z) → z ∈ Set.range (algebraMap F Ω)) :
    Function.Surjective (localH0Map E ρ hρ) := by
  intro f
  set m : ellPoints E Ω := f.hom.hom.hom (ULift.up 1) with hmdef
  have hmfix : ∀ h : H, galPt E (ρ h) m = m := fun h => by
    have h1 := congrArg (fun φ => φ.hom (ULift.up (1 : ℤ))) (f.hom.comm h)
    exact h1.symm
  obtain ⟨P, hP⟩ : ∃ P : (Affine.baseChange E F).Point,
      Affine.Point.map (W' := E) (baseToΩ F Ω) P = m := by
    rcases hmP : m with _ | ⟨x, y, hxy⟩
    · exact ⟨0, rfl⟩
    · have hfx : ∀ h : H, ρ h x = x ∧ ρ h y = y := fun h => by
        have h1 := hmfix h
        rw [hmP] at h1
        obtain ⟨h', he⟩ := galPt_some E (ρ h) hxy
        rw [he, Affine.Point.some.injEq] at h1
        exact h1
      obtain ⟨cX, hcX⟩ := hfix x fun h => (hfx h).1
      obtain ⟨cY, hcY⟩ := hfix y fun h => (hfx h).2
      have hcX' : baseToΩ F Ω cX = x := hcX
      have hcY' : baseToΩ F Ω cY = y := hcY
      have hns0 := hxy
      rw [← hcX', ← hcY'] at hns0
      have hns := (E.toAffine.baseChange_nonsingular (f := baseToΩ F Ω)
        (baseToΩ F Ω).toRingHom.injective cX cY).mp hns0
      refine ⟨Affine.Point.some cX cY hns, ?_⟩
      rw [Affine.Point.map_some]
      simp only [Affine.Point.some.injEq]
      exact ⟨hcX', hcY'⟩
  refine ⟨P, h0_ext E ρ hρ ?_⟩
  rw [localH0Map_val, hP]

/-- **Bound on `#(E(Ω)^H / 2ⁿ)`** from a finite-index subgroup `U ⊆ E(F)` with `2U = U`: the
surjection `E(F) ↠ H⁰(H, E(Ω))` carries `U = 2ⁿU` into `2ⁿ H⁰`, so
`#(H⁰ / 2ⁿ H⁰) ≤ [E(F) : U]` for every `n`. -/
theorem natCard_H0_quot_le
    (hfix : ∀ z : Ω, (∀ h : H, ρ h z = z) → z ∈ Set.range (algebraMap F Ω))
    (U : AddSubgroup (Affine.baseChange E F).Point) (hU : U.FiniteIndex)
    (hU2 : ∀ u ∈ U, ∃ w ∈ U, 2 • w = u) (n : ℕ) :
    Nat.card ((trivialZDisc H ⟶ ptsMod E ρ hρ) ⧸ (twoPowH0 E ρ hρ n).range) ≤ U.index :=
  natCard_quot_le_index _ (localH0Map_surjective E ρ hρ hfix) _ U hU fun u hu => by
    obtain ⟨w, -, rfl⟩ := exists_two_pow_nsmul_eq U hU2 n u hu
    exact ⟨localH0Map E ρ hρ w, (localH0Map_nsmul E ρ hρ n w).symm⟩

end H0

/-! ## 1. Kummer injection (generic local setting) -/

section Generic

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) {F Ω : Type} [Field F] [CharZero F] [Field Ω]
  [CharZero Ω] [Algebra F Ω] [IsAlgClosed Ω]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ρ : H →* (Ω ≃ₐ[F] Ω))
  (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[F] Ω) z : Set (Ω ≃ₐ[F] Ω))))
  (φ : H →ₜ* GS S) (hφ : ∀ h, φ h = locMapGen F Ω S (ρ h)) [E.IsElliptic]
  [HasExt.{0} (DiscMod H)]

/-- The map `H¹(H, φ^* E[2ⁿ](K_S)) → H¹(H, E(Ω))` induced by `E[2ⁿ](K_S) → E[2ⁿ](Ω) ⊆ E(Ω)`. -/
def kummerIncl (n : ℕ) :
    Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj (towerA S E n)) 1 →+
      Ext.{0} (trivialZDisc H) (ptsMod E ρ hρ) 1 :=
  extMap (trivialZDisc H) 1 (torsCompare S E ρ hρ φ hφ n ≫ torsIncl E ρ hρ n)

/-- **The kernel of `H¹(H, E[2ⁿ](K_S)) → H¹(H, E(Ω))` is the Kummer image.** By exactness of
`H⁰(H, E(Ω)) →δₙ H¹(H, E[2ⁿ](Ω)) → H¹(H, E(Ω))` (long exact sequence of the Kummer sequence,
`Ext.covariant_sequence_exact₁` and `extClass_comp`), a class `y ∈ H¹(H, E[2ⁿ](Ω))` dies in
`H¹(H, E(Ω))` iff `y ∈ δₙ(E(Ω)^H)`; apply this to the image of `x`. -/
theorem kummerIncl_ker (n : ℕ) :
    (kummerIncl S E ρ hρ φ hφ n).ker = kummerImageGen S E ρ hρ φ hφ n := by
  ext x
  rw [AddMonoidHom.mem_ker]
  change extMap (trivialZDisc H) 1 (torsCompare S E ρ hρ φ hφ n ≫ torsIncl E ρ hρ n) x = 0 ↔
    extMap (trivialZDisc H) 1 (torsCompare S E ρ hρ φ hφ n) x ∈ kummerRange E ρ hρ n
  rw [extMap_comp]
  generalize extMap (trivialZDisc H) 1 (torsCompare S E ρ hρ φ hφ n) x = y
  constructor
  · intro hy
    rw [extMap_apply] at hy
    obtain ⟨x₃, hx₃⟩ : ∃ x₃ : Ext.{0} (trivialZDisc H) (ptsMod E ρ hρ) 0,
        x₃.comp (kummerClass E ρ hρ n) (zero_add 1) = y :=
      Ext.covariant_sequence_exact₁ (X := trivialZDisc H) (kummerSC_shortExact E ρ hρ n) y hy
        (zero_add 1)
    refine ⟨Ext.homEquiv₀ x₃, ?_⟩
    rw [kummerMap_apply, Ext.mk₀_homEquiv₀_apply]
    exact hx₃
  · rintro ⟨f, rfl⟩
    have h0 : (kummerClass E ρ hρ n).comp (Ext.mk₀ (torsIncl E ρ hρ n)) (add_zero 1) = 0 :=
      (kummerSC_shortExact E ρ hρ n).extClass_comp
    rw [extMap_apply, kummerMap_apply, Ext.comp_assoc_of_third_deg_zero, h0, Ext.comp_zero]

omit [CharZero F] [IsAlgClosed Ω] [E.IsElliptic] [HasExt.{0} (DiscMod H)] in
/-- `torsU ≫ torsIncl = torsIncl ≫ 2`: doubling `E[2ⁿ⁺¹](Ω) → E[2ⁿ](Ω)` followed by the inclusion is
the inclusion followed by doubling on `E(Ω)`. -/
lemma torsU_torsIncl (n : ℕ) :
    torsU E ρ hρ n ≫ torsIncl E ρ hρ n = torsIncl E ρ hρ (n + 1) ≫ (𝟙 _ + 𝟙 _) :=
  DiscMod.hom_ext fun (P : ellTorsion E Ω (n + 1)) => by
    change (2 : ℤ) • (P : ellPoints E Ω) = (P : ellPoints E Ω) + P
    exact two_zsmul _

omit [E.IsElliptic] in
/-- **Compatibility square**: `incl_n ∘ u_* = 2 • incl_{n+1}` on `H¹(H, A (n+1))`, where `u_*` is
induced by `towerU` (multiplication by `2`). -/
theorem kummerIncl_towerU (n : ℕ)
    (x : Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj (towerA S E (n + 1))) 1) :
    kummerIncl S E ρ hρ φ hφ n
        (extMap (trivialZDisc H) 1 ((pullbackDisc φ).map (towerU S E n)) x) =
      2 • kummerIncl S E ρ hρ φ hφ (n + 1) x := by
  have hsq : (pullbackDisc φ).map (towerU S E n) ≫ torsCompare S E ρ hρ φ hφ n ≫
      torsIncl E ρ hρ n =
      (torsCompare S E ρ hρ φ hφ (n + 1) ≫ torsIncl E ρ hρ (n + 1)) ≫ (𝟙 _ + 𝟙 _) := by
    rw [← Category.assoc, torsCompare_towerU, Category.assoc, torsU_torsIncl, Category.assoc]
  rw [kummerIncl, kummerIncl, ← extMap_comp, hsq, extMap_comp, extMap_add, extMap_id, two_nsmul]

/-! ## 2. Size of the Kummer image -/

omit [CharZero F] in
/-- **The kernel of the Kummer map is `2ⁿ H⁰(H, E(Ω))`**: exactness of
`H⁰(E(Ω)) →(2ⁿ) H⁰(E(Ω)) →δₙ H¹(E[2ⁿ](Ω))` (`Ext.covariant_sequence_exact₃`, `comp_extClass`). -/
theorem kummerMap_ker (n : ℕ) :
    (kummerMap E ρ hρ n).ker = (twoPowH0 E ρ hρ n).range := by
  ext f
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hf
    rw [kummerMap_apply] at hf
    obtain ⟨x₂, hx₂⟩ : ∃ x₂ : Ext.{0} (trivialZDisc H) (ptsMod E ρ hρ) 0,
        x₂.comp (Ext.mk₀ (mulMap E ρ hρ n)) (add_zero 0) = Ext.mk₀ f :=
      Ext.covariant_sequence_exact₃ (X := trivialZDisc H) (kummerSC_shortExact E ρ hρ n)
        (Ext.mk₀ f) (zero_add 1) hf
    refine ⟨Ext.homEquiv₀ x₂, ?_⟩
    apply (Ext.mk₀_bijective _ _).1
    rw [twoPowH0_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
    exact hx₂
  · rintro ⟨g, rfl⟩
    have h0 : (Ext.mk₀ (mulMap E ρ hρ n)).comp (kummerClass E ρ hρ n) (zero_add 1) = 0 :=
      (kummerSC_shortExact E ρ hρ n).comp_extClass
    rw [twoPowH0_apply, kummerMap_apply, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      h0, Ext.comp_zero]

/-- **`#(Kummer image) = #(E(Ω)^H / 2ⁿ E(Ω)^H)`** under the hypotheses of Milne's Proposition 8.1:
the Kummer image is the transport of `δₙ(E(Ω)^H)` along the isomorphism `towerIso`
(`kummerImageGen_eq_map`), and `δₙ(E(Ω)^H) ≅ E(Ω)^H / ker δₙ = E(Ω)^H / 2ⁿ` (`kummerMap_ker`). -/
theorem natCard_kummerImageGen (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ) :
    Nat.card (kummerImageGen S E ρ hρ φ hφ n) =
      Nat.card ((trivialZDisc H ⟶ ptsMod E ρ hρ) ⧸ (twoPowH0 E ρ hρ n).range) := by
  rw [kummerImageGen_eq_map S E ρ hρ φ hφ hM W hW h2 hgood n]
  set e := towerIso S E ρ hρ φ hφ hM W hW h2 hgood n
  have hinj : Function.Injective (extMap (trivialZDisc H) 1 e.inv) := fun a b hab => by
    have := congrArg (extMap (trivialZDisc H) 1 e.hom) hab
    rwa [← extMap_comp, ← extMap_comp, Iso.inv_hom_id, extMap_id, extMap_id] at this
  rw [← Nat.card_congr ((kummerRange E ρ hρ n).equivMapOfInjective _ hinj).toEquiv, kummerRange,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange _).toEquiv, kummerMap_ker]

end Generic

/-! ## 3. Counting through a self-annihilating subgroup -/

section Counting

/-- **`#(V/W) ≤ #W` for a self-annihilating `W`.** If `W ⊆ V` (finite, killed by `2ⁿ`) equals
`{x | ∀ y ∈ W, P x y = 0}` for a bi-additive `P : V → V → Λ₂`, then `x ↦ P x|_W` has kernel `W`, so
`V/W ↪ W^∨ = Hom(W, Λ₂)`, and `#W^∨ = #W` (`natCard_dual_of_two_pow_nsmul_eq_zero`). -/
theorem natCard_quot_le_of_selfAnnihilating {V : Type} [AddCommGroup V] [Finite V]
    (P : V →+ (V →+ Λ₂)) (Wk : AddSubgroup V)
    (hW : (Wk : Set V) = {x | ∀ y ∈ Wk, P x y = 0}) (n : ℕ)
    (hkill : ∀ x : V, (2 ^ n : ℕ) • x = 0) : Nat.card (V ⧸ Wk) ≤ Nat.card Wk := by
  let Φ : V →+ dual Wk := (dualMap Wk.subtype).comp P
  have hker : Φ.ker = Wk := by
    ext x
    rw [AddMonoidHom.mem_ker, ← SetLike.mem_coe, hW, Set.mem_ofPred_eq]
    constructor
    · intro h y hy
      exact DFunLike.congr_fun h ⟨y, hy⟩
    · intro h
      ext ⟨y, hy⟩
      exact h y hy
  have hk : ∀ x : Wk, 2 ^ n • x = 0 := fun x => Subtype.ext (hkill x.1)
  have : Finite (dual Wk) := finite_dual_of_two_pow_nsmul_eq_zero n hk
  let e : V ⧸ Wk ≃+ Φ.range :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans (QuotientAddGroup.quotientKerEquivRange Φ)
  rw [Nat.card_congr e.toEquiv, ← natCard_dual_of_two_pow_nsmul_eq_zero n hk]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- **`#(V/W) = #W` for a self-annihilating `W` under a perfect pairing.** If moreover
`P : V → V^∨` is onto, then `V/W → W^∨` is onto (restriction `V^∨ → W^∨` is onto since `Λ₂` is
injective), hence an isomorphism. -/
theorem natCard_quot_eq_of_selfAnnihilating {V : Type} [AddCommGroup V] [Finite V]
    (P : V →+ (V →+ Λ₂)) (hP : Function.Surjective P) (Wk : AddSubgroup V)
    (hW : (Wk : Set V) = {x | ∀ y ∈ Wk, P x y = 0}) (n : ℕ)
    (hkill : ∀ x : V, (2 ^ n : ℕ) • x = 0) : Nat.card (V ⧸ Wk) = Nat.card Wk := by
  let Φ : V →+ dual Wk := (dualMap Wk.subtype).comp P
  have hker : Φ.ker = Wk := by
    ext x
    rw [AddMonoidHom.mem_ker, ← SetLike.mem_coe, hW, Set.mem_ofPred_eq]
    constructor
    · intro h y hy
      exact DFunLike.congr_fun h ⟨y, hy⟩
    · intro h
      ext ⟨y, hy⟩
      exact h y hy
  have hsurj : Function.Surjective Φ := fun ψ => by
    obtain ⟨χ, hχ⟩ := dualMap_surjective_of_injective (f := Wk.subtype) Subtype.val_injective ψ
    obtain ⟨x, hx⟩ := hP χ
    exact ⟨x, by rw [AddMonoidHom.comp_apply, hx, hχ]⟩
  have hk : ∀ x : Wk, 2 ^ n • x = 0 := fun x => Subtype.ext (hkill x.1)
  let e : V ⧸ Wk ≃+ dual Wk :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj)
  rw [Nat.card_congr e.toEquiv, natCard_dual_of_two_pow_nsmul_eq_zero n hk]

end Counting

/-! ## 4. The literature leaves -/

/-- **Consumed form of Milne ADT I Lemma 3.3 at an odd prime.** For `p ≠ 2` and every elliptic
`W/ℚ_p`, `W(ℚ_p)` has a subgroup `U` of finite index on which multiplication by `2` is bijective.
It is derived natively (`odd_of_printed`, with `bijective_two_nsmul_of_padicInt`: `2` is a unit of
`ℤ_p` for odd `p`) from the printed statement `MilneADT_I_3_3_printed`, J. S. Milne, *Arithmetic
Duality Theorems*, 2nd ed., I Lemma 3.3, p. 41: "In the situation of the theorem, A(K) contains an
open subgroup of finite index isomorphic to R^{dim(A)}; …" (openness dropped; `A = W`,
`dim A = 1`, `R = ℤ_p`). Relation to the existing node `MilneADT_I_3_3` (in `AppEBoundsGlobal`):
that node also drops openness but keeps `R` and the exponent abstract, which only yields
finiteness of the `2`-primary torsion. For `p = 2` the consumed form would be false. -/
def MilneADT_I_3_3_odd (p : ℕ) [Fact p.Prime] : Prop :=
  p ≠ 2 → ∀ W : WeierstrassCurve ℚ_[p], W.IsElliptic →
    ∃ U : AddSubgroup W.toAffine.Point, U.FiniteIndex ∧ Function.Bijective (fun u : U => 2 • u)

/-- **Consumed form at the real place.** For every elliptic `W/ℝ`, `W(ℝ)` has a subgroup `U` of
finite index in which every element is twice an element of `U`. It is derived natively
(`real_of_printed`: `ℝ/ℤ` is `2`-divisible) from the two parts of Milne, *Arithmetic Duality
Theorems*, 2nd ed., I Remark 3.7, p. 46, stated as `MilneRealIdentity` (the identity component is
`ℝ/ℤ`) and `MilneRealIndex` (`2·A(ℝ) ⊆ A(ℝ)°`, of finite index); see their docstrings. -/
def MilneADT_I_3_7_real : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.IsElliptic →
    ∃ U : AddSubgroup W.toAffine.Point, U.FiniteIndex ∧ ∀ u ∈ U, ∃ w ∈ U, 2 • w = u

/-- **The printed form of Milne's Lemma 3.3 implies the consumed form at odd `p`**: if a subgroup
`U` is isomorphic to `ℤ_p^d` with `p ≠ 2`, multiplication by `2` is bijective on `U`, since `2` is a
unit of `ℤ_p` (`‖2‖ = 1`). -/
theorem bijective_two_nsmul_of_padicInt (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {A : Type}
    [AddCommGroup A] (U : AddSubgroup A) (d : ℕ) (e : U ≃+ (Fin d → ℤ_[p])) :
    Function.Bijective (fun u : U => 2 • u) := by
  have hu : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Nat.prime_two).mpr hp))
  have hb : Function.Bijective (fun x : Fin d → ℤ_[p] => 2 • x) := by
    have h := MulAction.bijective (β := Fin d → ℤ_[p]) hu.unit
    convert h using 1
    funext x
    rw [Units.smul_def, IsUnit.unit_spec, Nat.cast_smul_eq_nsmul]
  have hfun : (fun u : U => 2 • u) = e.symm ∘ (fun x : Fin d → ℤ_[p] => 2 • x) ∘ e :=
    funext fun u => by simp only [Function.comp_apply, ← map_nsmul, AddEquiv.symm_apply_apply]
  rw [hfun]
  exact e.symm.bijective.comp (hb.comp e.bijective)

/-! ## 5. The finite places -/

section Finite

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]

omit [E.IsElliptic] in
/-- `H^q(C, φ^* E[2ⁿ](K_S))` is killed by `2ⁿ`, since `2ⁿ • 𝟙 = 0` on `E[2ⁿ](K_S)`. -/
lemma towerExt_kill {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [HasExt.{0} (DiscMod C)] (φ : C →ₜ* GS S) (n q : ℕ)
    (y : Ext.{0} (trivialZDisc C) ((pullbackDisc φ).obj (towerA S E n)) q) :
    (2 ^ n : ℕ) • y = 0 :=
  ext_nsmul_eq_zero _ q _ (sum_id_eq_zero (A := (pullbackDisc φ).obj (towerA S E n)) (2 ^ n)
    fun P => by
      apply Subtype.ext
      change (2 ^ n : ℕ) • ((show ellTorsion E (KS S) n from P) : ellPoints E (KS S)) = 0
      rw [← natCast_zsmul]
      exact (Submodule.mem_torsionBy_iff _ _).mp (show ellTorsion E (KS S) n from P).2) y

/-- **The system `Q v n = H¹(G_v, E[2ⁿ](K_S)) / kummerImage v n`** at a finite place `v = p ∈ S`
(the `Hv v 1 (A n)` of `gsDataS`, modulo the Kummer image), with transitions induced by `towerU`
(they preserve the Kummer images: `kummerImage_towerU`), exponent `2ⁿ` at level `n`, finite by the
hypothesis `hfin` (see `finH1_of_finiteCohLocal`). -/
def QSys (v : placesS S) (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (GvS S v))
    ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1)) : FinSys where
  X n := Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1 ⧸
    kummerImage S E v n
  t n := QuotientAddGroup.map _ _
    (extMap (trivialZDisc (GvS S v)) 1 ((pullbackDisc (φvS S v)).map (towerU S E n)))
    fun x hx => kummerImage_towerU S E v n x hx
  k n := n
  hk n q := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, towerExt_kill S E _ n 1 y, QuotientAddGroup.mk_zero]
  fin n := by
    have := hfin n
    exact Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (kummerImage S E v n))

/-- Finiteness of `H¹(G_v, E[2ⁿ](K_S))` from `FiniteCohLocal` (NSW (7.1.8)(iii)). -/
lemma finH1_of_finiteCohLocal
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hloc : (gsDataS S invv invR).FiniteCohLocal) (v : placesS S) (n : ℕ) :
    Finite (Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1) :=
  hloc v (towerA S E n) (towerA_isFinTwo S E n) 1

/-- The map `H¹(G_v, E[2ⁿ](K_S)) → H¹(G_v, E(ℚ̄_p))` at a finite place `v = p`. -/
def kummerInclV (v : placesS S) (n : ℕ) :
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1 →+
      Ext.{0} (trivialZDisc (GvS S v)) (ptsMod E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v)) 1 :=
  kummerIncl S E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) (φvS S v) (fun _ => rfl) n

/-- **The Kummer injection** `Q v n ↪ H¹(G_v, E(ℚ̄_p))`: `kummerInclV` kills exactly the Kummer
image (`kummerIncl_ker`). -/
def inclQ (v : placesS S) (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (GvS S v))
    ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1)) (n : ℕ) :
    (QSys S E v hfin).X n →+
      Ext.{0} (trivialZDisc (GvS S v)) (ptsMod E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v)) 1 :=
  QuotientAddGroup.lift (kummerImage S E v n) (kummerInclV S E v n)
    (kummerIncl_ker S E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) (φvS S v)
      (fun _ => rfl) n).ge

theorem inclQ_injective (v : placesS S) (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (GvS S v))
    ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1)) (n : ℕ) :
    Function.Injective (inclQ S E v hfin n) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hx : x ∈ (kummerInclV S E v n).ker := hq
  exact AddSubgroup.mem_bot.mpr ((QuotientAddGroup.eq_zero_iff x).mpr
    ((kummerIncl_ker S E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) (φvS S v)
      (fun _ => rfl) n).le hx))

/-- **The compatibility square** `incl_n ∘ t_n = 2 • incl_{n+1}` for the Kummer injections of the
system `Q v`; the transition on `H¹(G_v, E(ℚ̄_p))` is the identity. -/
theorem inclQ_t (v : placesS S) (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (GvS S v))
    ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1)) (n : ℕ) (q : (QSys S E v hfin).X (n + 1)) :
    inclQ S E v hfin n ((QSys S E v hfin).t n q) = 2 • inclQ S E v hfin (n + 1) q := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact kummerIncl_towerU S E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) (φvS S v)
    (fun _ => rfl) n y

/-- `weilCupLoc` is additive in the first variable. -/
lemma weilCupLoc_add_left (ep : ∀ n, WeilPairingData S E n) (v : placesS S) (n : ℕ)
    (x x' y : Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1) :
    weilCupLoc S E ep v n (x + x') y = weilCupLoc S E ep v n x y + weilCupLoc S E ep v n x' y :=
  pair₁₁_add_left x x' _

/-- `weilCupLoc` is additive in the second variable. -/
lemma weilCupLoc_add_right (ep : ∀ n, WeilPairingData S E n) (v : placesS S) (n : ℕ)
    (x y y' : Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1) :
    weilCupLoc S E ep v n x (y + y') = weilCupLoc S E ep v n x y + weilCupLoc S E ep v n x y' := by
  have h1 : extMap (trivialZDisc (GvS S v)) 1
      (ihomPullbackIso (φvS S v) (towerA S E n) (μS S)).hom (wLoc S E ep v n (y + y')) =
      extMap (trivialZDisc (GvS S v)) 1
        (ihomPullbackIso (φvS S v) (towerA S E n) (μS S)).hom (wLoc S E ep v n y) +
      extMap (trivialZDisc (GvS S v)) 1
        (ihomPullbackIso (φvS S v) (towerA S E n) (μS S)).hom (wLoc S E ep v n y') := by
    simp only [map_add]
    exact map_add _ _ _
  exact (congrArg (pair₁₁ ((pullbackDisc (φvS S v)).obj (μS S)) x) h1).trans
    (pair₁₁_add_right x _ _)

/-- The bi-additive pairing `(x, y) ↦ inv_v(x ∪_{eₙ} y)` on `H¹(G_v, A n)` (Weil cup product
`weilCupLoc` followed by the given `inv_v`), as a map `H¹ → H¹^∨`. -/
def cupPairingLoc (ep : ∀ n, WeilPairingData S E n)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (v : placesS S) (n : ℕ) :
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1 →+
      (Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1 →+ Λ₂) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => invv v (weilCupLoc S E ep v n x y))
      fun y y' => by
        simp only [weilCupLoc_add_right, map_add])
    fun x x' => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, weilCupLoc_add_left, map_add]

lemma cupPairingLoc_apply (ep : ∀ n, WeilPairingData S E n)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (v : placesS S) (n : ℕ) (x y) :
    cupPairingLoc S E ep invv v n x y = invv v (weilCupLoc S E ep v n x y) := rfl

/-- **Local duality in degree one at the finite places (hypothesis; not proved here).** The pairing
`(x, y) ↦ inv_v(x ∪_{eₙ} y)` induces a bijection `H¹(G_v, A n) → Hom(H¹(G_v, A n), Λ₂)`. This is
the degree-one case of local Tate duality for finite modules (Milne, *Arithmetic Duality
Theorems*, I §2; NSW (7.2.6)) transported along the Weil isomorphism `A n ≅ Hom(A n, μ)`: the Weil-transported form of
`GSData.LocalDualityH1`, where NSW (7.2.6) is quoted. It is used only by `natCard_Q_eq`, not by the vanishing theorems. -/
def WeilLocalDualityH1 (ep : ∀ n, WeilPairingData S E n)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂) : Prop :=
  ∀ (v : placesS S) (n : ℕ), Function.Bijective (cupPairingLoc S E ep invv v n)

/-- **`#Q v n ≤ #kummerImage v n`**, from self-annihilation of the Kummer image alone
(`natCard_quot_le_of_selfAnnihilating`). -/
theorem natCard_Q_le (v : placesS S) (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (GvS S v))
    ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1)) (ep : ∀ n, WeilPairingData S E n)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (n : ℕ) (hSA : (kummerImage S E v n : Set _) =
      {x | ∀ y ∈ kummerImage S E v n, invv v (weilCupLoc S E ep v n x y) = 0}) :
    Nat.card ((QSys S E v hfin).X n) ≤ Nat.card (kummerImage S E v n) :=
  haveI := hfin n
  natCard_quot_le_of_selfAnnihilating (cupPairingLoc S E ep invv v n) _ hSA n
    (towerExt_kill S E _ n 1)

/-- **`#Q v n = #kummerImage v n`**, from self-annihilation and local duality in degree one. -/
theorem natCard_Q_eq (v : placesS S) (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (GvS S v))
    ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1)) (ep : ∀ n, WeilPairingData S E n)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (hLD : WeilLocalDualityH1 S E ep invv)
    (n : ℕ) (hSA : (kummerImage S E v n : Set _) =
      {x | ∀ y ∈ kummerImage S E v n, invv v (weilCupLoc S E ep v n x y) = 0}) :
    Nat.card ((QSys S E v hfin).X n) = Nat.card (kummerImage S E v n) :=
  haveI := hfin n
  natCard_quot_eq_of_selfAnnihilating (cupPairingLoc S E ep invv v n) (hLD v n).2 _ hSA n
    (towerExt_kill S E _ n 1)

/-- **`#kummerImage v n` is bounded in `n` at an odd place**: `#W = #(E(ℚ̄_p)^{G_p} / 2ⁿ)`
(`natCard_kummerImageGen`), and the `G_p`-invariant points of `E(ℚ̄_p)` come from `E(ℚ_p)`, which
has a finite-index subgroup `U = 2U` by leaf (a); the bound is `[E(ℚ_p) : U]`. -/
theorem kummerImage_card_bound (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (v : placesS S) (hv : v.1 ≠ 2)
    (hL : MilneADT_I_3_3_odd v.1) : ∃ B : ℕ, ∀ n, Nat.card (kummerImage S E v n) ≤ B := by
  obtain ⟨U, hU, hbij⟩ := hL hv (E.baseChange ℚ_[v.1])
    (inferInstanceAs (E.map (algebraMap ℚ ℚ_[v.1])).IsElliptic)
  refine ⟨U.index, fun n => ?_⟩
  exact (natCard_kummerImageGen S E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) (φvS S v)
    (fun _ => rfl) hM W hW h2 hgood n).trans_le
    (natCard_H0_quot_le E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v)
      (fun z hz => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr hz) U hU
      (fun u hu => by
        obtain ⟨w, hw⟩ := hbij.2 ⟨u, hu⟩
        exact ⟨w.1, w.2, congrArg Subtype.val hw⟩) n)

/-- **Vanishing at an odd place.** For `v = p ∈ S` with `p ≠ 2`, every element of
`lim_n H¹(G_p, E[2ⁿ](K_S)) / kummerImage p n` is zero (Kummer injection, compatibility square,
`#Q p n ≤ #kummerImage p n ≤ B`, `FinSys.eq_zero_of_incl`). -/
theorem QSys_lim_eq_zero (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (v : placesS S) (hv : v.1 ≠ 2)
    (hL : MilneADT_I_3_3_odd v.1)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (GvS S v))
      ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1)) (ep : ∀ n, WeilPairingData S E n)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (hSA : ∀ n, (kummerImage S E v n : Set _) =
      {x | ∀ y ∈ kummerImage S E v n, invv v (weilCupLoc S E ep v n x y) = 0})
    (x : (QSys S E v hfin).L) : x = 0 := by
  obtain ⟨B, hB⟩ := kummerImage_card_bound S E hM W hW h2 hgood v hv hL
  exact FinSys.eq_zero_of_incl _ (inclQ S E v hfin) (inclQ_injective S E v hfin)
    (inclQ_t S E v hfin) B (fun n => (natCard_Q_le S E v hfin ep invv n (hSA n)).trans (hB n)) x

end Finite

/-! ## 6. The real place -/

section Real

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic] (h2 : 2 ∈ S)

/-- `H¹(G_ℝ, E[2ⁿ](K_S))` is finite (`G_ℝ` is a finite discrete group, `ext_finite`). -/
lemma finH1R (n : ℕ) : Finite (Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1) :=
  ext_finite (H := HrealS S) 1 _ (towerA_isFinTwo S E n).1

/-- **The system `QR n = H¹(G_ℝ, E[2ⁿ](K_S)) / kummerImageR n`** at the real place, with
transitions induced by `towerU` (`kummerImageR_towerU`). -/
def QRSys : FinSys where
  X n := Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1 ⧸ kummerImageR S E h2 n
  t n := QuotientAddGroup.map _ _
    (extMap (trivialZDisc (HrealS S)) 1
      ((pullbackDisc (subgroupIncl (HrealS S))).map (towerU S E n)))
    fun x hx => kummerImageR_towerU S E h2 n x hx
  k n := n
  hk n q := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, towerExt_kill S E _ n 1 y, QuotientAddGroup.mk_zero]
  fin n := by
    have := finH1R S E n
    exact Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (kummerImageR S E h2 n))

/-- The map `H¹(G_ℝ, E[2ⁿ](K_S)) → H¹(G_ℝ, E(ℂ))`. -/
def kummerInclR (n : ℕ) :
    Ext.{0} (trivialZDisc (HrealS S))
        ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1 →+
      Ext.{0} (trivialZDisc (HrealS S)) (ptsMod E (ρR S h2) (isOpen_stab_real S h2)) 1 :=
  kummerIncl S E (ρR S h2) (isOpen_stab_real S h2) (subgroupIncl (HrealS S))
    (subgroupIncl_hrealS S h2) n

/-- **The Kummer injection** `QR n ↪ H¹(G_ℝ, E(ℂ))`. -/
def inclQR (n : ℕ) :
    (QRSys S E h2).X n →+
      Ext.{0} (trivialZDisc (HrealS S)) (ptsMod E (ρR S h2) (isOpen_stab_real S h2)) 1 :=
  QuotientAddGroup.lift (kummerImageR S E h2 n) (kummerInclR S E h2 n)
    (kummerIncl_ker S E (ρR S h2) (isOpen_stab_real S h2) (subgroupIncl (HrealS S))
      (subgroupIncl_hrealS S h2) n).ge

theorem inclQR_injective (n : ℕ) : Function.Injective (inclQR S E h2 n) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hx : x ∈ (kummerInclR S E h2 n).ker := hq
  exact AddSubgroup.mem_bot.mpr ((QuotientAddGroup.eq_zero_iff x).mpr
    ((kummerIncl_ker S E (ρR S h2) (isOpen_stab_real S h2) (subgroupIncl (HrealS S))
      (subgroupIncl_hrealS S h2) n).le hx))

/-- **The compatibility square at `ℝ`**: `incl_n ∘ t_n = 2 • incl_{n+1}`. -/
theorem inclQR_t (n : ℕ) (q : (QRSys S E h2).X (n + 1)) :
    inclQR S E h2 n ((QRSys S E h2).t n q) = 2 • inclQR S E h2 (n + 1) q := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact kummerIncl_towerU S E (ρR S h2) (isOpen_stab_real S h2) (subgroupIncl (HrealS S))
    (subgroupIncl_hrealS S h2) n y

omit h2 in
/-- `weilCupR` is additive in the first variable. -/
lemma weilCupR_add_left (ep : ∀ n, WeilPairingData S E n) (n : ℕ)
    (x x' y : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1) :
    weilCupR S E ep n (x + x') y = weilCupR S E ep n x y + weilCupR S E ep n x' y :=
  pair₁₁_add_left x x' _

omit h2 in
/-- `weilCupR` is additive in the second variable. -/
lemma weilCupR_add_right (ep : ∀ n, WeilPairingData S E n) (n : ℕ)
    (x y y' : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1) :
    weilCupR S E ep n x (y + y') = weilCupR S E ep n x y + weilCupR S E ep n x y' := by
  have h1 : extMap (trivialZDisc (HrealS S)) 1
      (ihomPullbackIso (subgroupIncl (HrealS S)) (towerA S E n) (μS S)).hom (wR S E ep n (y + y')) =
      extMap (trivialZDisc (HrealS S)) 1
        (ihomPullbackIso (subgroupIncl (HrealS S)) (towerA S E n) (μS S)).hom (wR S E ep n y) +
      extMap (trivialZDisc (HrealS S)) 1
        (ihomPullbackIso (subgroupIncl (HrealS S)) (towerA S E n) (μS S)).hom (wR S E ep n y') := by
    simp only [map_add]
    exact map_add _ _ _
  exact (congrArg (pair₁₁ ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) x) h1).trans
    (pair₁₁_add_right x _ _)

omit h2 in
/-- The bi-additive pairing `(x, y) ↦ inv_ℝ(x ∪_{eₙ} y)` on `H¹(G_ℝ, A n)`, as a map `H¹ → H¹^∨`. -/
def cupPairingR (ep : ∀ n, WeilPairingData S E n)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) (n : ℕ) :
    Ext.{0} (trivialZDisc (HrealS S))
        ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1 →+
      (Ext.{0} (trivialZDisc (HrealS S))
        ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1 →+ Λ₂) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => invR (weilCupR S E ep n x y))
      fun y y' => by
        simp only [weilCupR_add_right, map_add])
    fun x x' => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, weilCupR_add_left, map_add]

omit h2 in
lemma cupPairingR_apply (ep : ∀ n, WeilPairingData S E n)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) (n : ℕ) (x y) :
    cupPairingR S E ep invR n x y = invR (weilCupR S E ep n x y) := rfl

omit h2 in
/-- **Local duality in degree one at `ℝ` (hypothesis; not proved here).** The pairing
`(x, y) ↦ inv_ℝ(x ∪_{eₙ} y)` induces a bijection `H¹(G_ℝ, A n) → Hom(H¹(G_ℝ, A n), Λ₂)` (the
Weil-transported form of `GSData.LocalDualityH1R`, where NSW (7.2.17) and Milne ADT I 2.13(a)
are quoted). Used only by `natCard_QR_eq`. -/
def WeilLocalDualityH1R (ep : ∀ n, WeilPairingData S E n)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) : Prop :=
  ∀ n : ℕ, Function.Bijective (cupPairingR S E ep invR n)

/-- **`#QR n ≤ #kummerImageR n`**, from self-annihilation of the real Kummer image alone. -/
theorem natCard_QR_le (ep : ∀ n, WeilPairingData S E n)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (n : ℕ) (hSA : (kummerImageR S E h2 n : Set _) =
      {x | ∀ y ∈ kummerImageR S E h2 n, invR (weilCupR S E ep n x y) = 0}) :
    Nat.card ((QRSys S E h2).X n) ≤ Nat.card (kummerImageR S E h2 n) :=
  haveI := finH1R S E n
  natCard_quot_le_of_selfAnnihilating (cupPairingR S E ep invR n) _ hSA n
    (towerExt_kill S E _ n 1)

/-- **`#QR n = #kummerImageR n`**, from self-annihilation and local duality at `ℝ`. -/
theorem natCard_QR_eq (ep : ∀ n, WeilPairingData S E n)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hLD : WeilLocalDualityH1R S E ep invR)
    (n : ℕ) (hSA : (kummerImageR S E h2 n : Set _) =
      {x | ∀ y ∈ kummerImageR S E h2 n, invR (weilCupR S E ep n x y) = 0}) :
    Nat.card ((QRSys S E h2).X n) = Nat.card (kummerImageR S E h2 n) :=
  haveI := finH1R S E n
  natCard_quot_eq_of_selfAnnihilating (cupPairingR S E ep invR n) (hLD n).2 _ hSA n
    (towerExt_kill S E _ n 1)

omit [E.IsElliptic] in
/-- The complex numbers fixed by `G_ℝ` (acting through `ρR`) are real: complex conjugation is in
the image, and `conj z = z ↔ z = re z`. -/
lemma mem_range_of_fixed_real (z : ℂ) (hz : ∀ h : HrealS S, ρR S h2 h z = z) :
    z ∈ Set.range (algebraMap ℝ ℂ) := by
  have hc : (starRingEnd ℂ) z = z := by
    have h1 := hz (hrealEquiv S h2 Complex.conjAe)
    change ((hrealEquiv S h2).symm (hrealEquiv S h2 Complex.conjAe)) z = z at h1
    rw [MulEquiv.symm_apply_apply] at h1
    exact h1
  exact ⟨z.re, by simpa [Complex.coe_algebraMap] using Complex.conj_eq_iff_re.mp hc⟩

/-- **`#kummerImageR n` is bounded in `n`**: `#W = #(E(ℂ)^{G_ℝ} / 2ⁿ)`, the `G_ℝ`-invariant points
come from `E(ℝ)`, which has a finite-index `2`-divisible subgroup by leaf (b). -/
theorem kummerImageR_card_bound (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (hL : MilneADT_I_3_7_real) : ∃ B : ℕ, ∀ n, Nat.card (kummerImageR S E h2 n) ≤ B := by
  obtain ⟨U, hU, hdiv⟩ := hL (E.baseChange ℝ)
    (inferInstanceAs (E.map (algebraMap ℚ ℝ)).IsElliptic)
  refine ⟨U.index, fun n => ?_⟩
  exact (natCard_kummerImageGen S E (ρR S h2) (isOpen_stab_real S h2) (subgroupIncl (HrealS S))
    (subgroupIncl_hrealS S h2) hM W hW h2 hgood n).trans_le
    (natCard_H0_quot_le E (ρR S h2) (isOpen_stab_real S h2) (mem_range_of_fixed_real S h2) U hU
      hdiv n)

/-- **Vanishing at the real place.** Every element of
`lim_n H¹(G_ℝ, E[2ⁿ](K_S)) / kummerImageR n` is zero. -/
theorem QRSys_lim_eq_zero (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (hL : MilneADT_I_3_7_real) (ep : ∀ n, WeilPairingData S E n)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hSA : ∀ n, (kummerImageR S E h2 n : Set _) =
      {x | ∀ y ∈ kummerImageR S E h2 n, invR (weilCupR S E ep n x y) = 0})
    (x : (QRSys S E h2).L) : x = 0 := by
  obtain ⟨B, hB⟩ := kummerImageR_card_bound S E h2 hM W hW hgood hL
  exact FinSys.eq_zero_of_incl _ (inclQR S E h2) (inclQR_injective S E h2)
    (inclQR_t S E h2) B (fun n => (natCard_QR_le S E h2 ep invR n (hSA n)).trans (hB n)) x

end Real

/-! ## 7. Assembled statements -/

section Assembled

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)

/-- **Vanishing at the odd places, from `KummerSelfAnnihilating`** (its finite-place half) and
`FiniteCohLocal`. -/
theorem QSys_lim_eq_zero_of_kummer (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (hloc : (gsDataS S invv invR).FiniteCohLocal) (ep : ∀ n, WeilPairingData S E n)
    (hSA : KummerSelfAnnihilating S E h2 ep invv invR)
    (v : placesS S) (hv : v.1 ≠ 2) (hL : MilneADT_I_3_3_odd v.1)
    (x : (QSys S E v (finH1_of_finiteCohLocal S E invv invR hloc v)).L) : x = 0 :=
  QSys_lim_eq_zero S E hM W hW h2 hgood v hv hL _ ep invv (fun n => hSA.1 v n) x

/-- **Vanishing at the real place, from `KummerSelfAnnihilating`** (its real-place half). -/
theorem QRSys_lim_eq_zero_of_kummer (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (ep : ∀ n, WeilPairingData S E n) (hSA : KummerSelfAnnihilating S E h2 ep invv invR)
    (hL : MilneADT_I_3_7_real) (x : (QRSys S E h2).L) : x = 0 :=
  QRSys_lim_eq_zero S E h2 hM W hW hgood hL ep invR hSA.2 x

end Assembled


end ZInQ.Contrib.GaloisPT
