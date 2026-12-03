import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.StageMap
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.ProfiniteBC

/-!
# Q2′, part 15: the Tate module and the coefficient map `θ` (piece CP4b1)

The consumer obligations of the base change of continuous cochains (`ProfiniteBC.lean`) at the
coefficient map `θ : T → Rz s ⊗_{A_s} M_s` of the stage comparison (`StageMap.lean`).

* `lev_finite`, `isClosed_tateSub`, `tateS_compactSpace` (PROVED): with full `2`-power torsion
  over `K_S` the levels `E(K_S)[2^n]` are finite and the Tate module is compact.
* `resMod_compactSpace`, `resMod_t2Space` (PROVED; local instances in this file only):
  compactness and the Hausdorff property pass to the restricted module `ResMod φ M`.
* `tateS_eq_zero_of_two_smul` (PROVED): the Tate module has no `2`-torsion.
* `transLevKerEquiv`, `transLev_surjective`, `projLev_surjective` (PROVED): with full torsion the
  transition maps `P ↦ 2P` and the projections `T → E(K_S)[2^s]` are surjective.
* `constRead`, `fibreInv` (definitions), `fibreInv_fibreCoef_oneTmul`,
  `fibreCoef_oneTmul_surjective` (PROVED): in the fibre `t = 0`, `(ℤ/2^s ⊗ T)(χ) → Rz s ⊗_{A_s} M_s`
  is inverted on `T` (killed by `2^s`) by the constant-coefficient reading, and is surjective.
* `dictEquiv`, `thetaBar` (definitions), `thetaG_eq_thetaBar`, **`thetaBar_bijective`** (PROVED):
  `θ = θ̄ ∘ projLev` with `θ̄ : E_W(K_S)[2^s] ≅ Rz s ⊗_{A_s} M_s` (the bijectivity of `θ` on
  `T/2^s T` that the CP4 assembly cites).
* `levRz` (definition), `levRz_smulCommClass`, `projLev_smulA`, `projLev_eq_zero_iff`,
  **`levBC_bijective`**, **`levBC_bijective_loc`** (PROVED): the base change of continuous cochains
  (`profiniteCochainBaseChange`) along `projLev : T → E(K_S)[2^s]`, globally over `G_{K,S}` and
  locally over `G_{K_v}`.

The consumer obligations of `ProfiniteBC.lean` are discharged here: compactness and the Hausdorff
property of `T` and of the restricted modules, the absence of `2`-torsion, the surjectivity of
`projLev` and the kernel `2^s T`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex (GKS ResMod inflMap)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.LambdaCoef

section Tate

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K}

attribute [local instance] levTop

omit [NumberField K] in
/-- **With full torsion the levels are finite.** PROVED. -/
theorem lev_finite {n : ℕ} (hF : FullTorsion K S W (2 ^ n)) : Finite (Lev K S W n) := by
  apply Nat.finite_of_card_ne_zero
  have hc : Nat.card (Lev K S W n) = (2 ^ n) ^ 2 := hF
  rw [hc]
  positivity

/-- The compatible sequences form a closed subset of the product of the discrete levels.
PROVED. -/
theorem isClosed_tateSub :
    IsClosed ((tateSub K S W : AddSubgroup (∀ n, Lev K S W n)) : Set (∀ n, Lev K S W n)) := by
  have e : ((tateSub K S W : AddSubgroup (∀ n, Lev K S W n)) : Set (∀ n, Lev K S W n)) =
      ⋂ n, {P | transLev K S W n (P (n + 1)) = P n} := by
    ext P
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [e]
  exact isClosed_iInter fun n => isClosed_eq
    ((continuous_of_discreteTopology (f := transLev K S W n)).comp (continuous_apply (n + 1)))
    (continuous_apply n)

/-- **The Tate module is compact** (full torsion: the levels are finite). PROVED. -/
theorem tateS_compactSpace (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) :
    CompactSpace (TateS K S W) := by
  have : ∀ n, Finite (Lev K S W n) := fun n => lev_finite (hFull n)
  exact isCompact_iff_compactSpace.mp isClosed_tateSub.isCompact

/-- **The Tate module has no `2`-torsion.** PROVED. -/
theorem tateS_eq_zero_of_two_smul (P : TateS K S W) (h : (2 : ℤ_[2]) • P = 0) : P = 0 := by
  have h2 : P + P = 0 := by
    rw [← two_smul ℤ_[2] P]
    exact h
  refine TateS.ext' fun n => ?_
  have hn : (P + P).pt (n + 1) = 0 := by
    rw [h2]
    rfl
  rw [TateS.pt_add] at hn
  rw [TateS.pt_zero, ← P.two_smul_pt n, two_nsmul]
  exact hn

/-- **The kernel of `P ↦ 2P` on `E(K_S)[2^{n+1}]` is `E(K_S)[2]`.** Definition. -/
def transLevKerEquiv (n : ℕ) : (transLev K S W n).ker ≃ Lev K S W 1 where
  toFun P := ⟨((P : Lev K S W (n + 1)) : Pt K S W), by
    have h := congrArg (fun Q : Lev K S W n => (Q : Pt K S W)) ((AddMonoidHom.mem_ker).mp P.2)
    rw [mem_lev_iff, pow_one]
    exact h⟩
  invFun Q :=
    have hQ : (2 : ℕ) • (Q : Pt K S W) = 0 :=
      (congrArg (fun m : ℕ => m • (Q : Pt K S W)) (pow_one 2).symm).trans (two_pow_nsmul_lev Q)
    ⟨⟨(Q : Pt K S W), (mem_lev_iff _).mpr (by rw [pow_succ, ← smul_smul, hQ, smul_zero])⟩,
      (AddMonoidHom.mem_ker).mpr (Subtype.ext hQ)⟩
  left_inv P := Subtype.ext (Subtype.ext rfl)
  right_inv Q := Subtype.ext rfl

/-- **With full torsion `P ↦ 2P : E(K_S)[2^{n+1}] → E(K_S)[2^n]` is surjective** (both sides
have `4^·` points and the kernel has `4`). PROVED. -/
theorem transLev_surjective (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (n : ℕ) :
    Function.Surjective (transLev K S W n) := by
  have : Finite (Lev K S W (n + 1)) := lev_finite (hFull (n + 1))
  have : Finite (Lev K S W n) := lev_finite (hFull n)
  have hker : Nat.card (transLev K S W n).ker = 4 := by
    rw [Nat.card_congr (transLevKerEquiv n)]
    have h1 : Nat.card (Lev K S W 1) = (2 ^ 1) ^ 2 := hFull 1
    rw [h1]
    norm_num
  have hq : Nat.card ((Lev K S W (n + 1)) ⧸ (transLev K S W n).ker) =
      Nat.card (transLev K S W n).range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (transLev K S W n)).toEquiv
  have htot := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (transLev K S W n).ker
  have hc1 : Nat.card (Lev K S W (n + 1)) = (2 ^ (n + 1)) ^ 2 := hFull (n + 1)
  have hc0 : Nat.card (Lev K S W n) = (2 ^ n) ^ 2 := hFull n
  have hr : Nat.card (transLev K S W n).range = Nat.card (Lev K S W n) := by
    rw [hc0]
    rw [hc1, hker, hq] at htot
    have e : (2 ^ (n + 1)) ^ 2 = (2 ^ n) ^ 2 * 4 := by ring
    rw [e] at htot
    exact (Nat.eq_of_mul_eq_mul_right (by norm_num) htot).symm
  rw [← AddMonoidHom.range_eq_top]
  exact AddSubgroup.eq_top_of_card_eq _ hr

/-- **With full torsion the projections `T → E(K_S)[2^s]` are surjective** (lift along the
surjective transition maps). PROVED. -/
theorem projLev_surjective (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (s : ℕ) :
    Function.Surjective (projLev (K := K) (S := S) (W := W) s) := by
  intro x
  choose lift hlift using fun n => transLev_surjective hFull n
  let up : (k : ℕ) → Lev K S W (s + k) := fun k =>
    Nat.rec (motive := fun k => Lev K S W (s + k)) x (fun k y => lift (s + k) y) k
  have up_succ : ∀ k, (2 : ℕ) • ((up (k + 1) : Lev K S W (s + (k + 1))) : Pt K S W) =
      (up k : Pt K S W) := fun k =>
    congrArg (fun Q : Lev K S W (s + k) => (Q : Pt K S W)) (hlift (s + k) (up k))
  let pt : ℕ → Pt K S W := fun n =>
    if s ≤ n then (up (n - s) : Pt K S W) else (2 ^ (s - n) : ℕ) • (x : Pt K S W)
  have hmem : ∀ n, pt n ∈ AddSubgroup.torsionBy (Pt K S W) ((2 ^ n : ℕ) : ℤ) := fun n => by
    by_cases hn : s ≤ n
    · dsimp only [pt]
      simp only [hn, ↓reduceIte]
      exact (mem_lev_iff _).mpr ((congrArg (fun m : ℕ => (2 ^ m : ℕ) • (up (n - s) : Pt K S W))
        (Nat.add_sub_cancel' hn).symm).trans (two_pow_nsmul_lev (up (n - s))))
    · dsimp only [pt]
      simp only [hn, ↓reduceIte]
      rw [mem_lev_iff, smul_smul, ← pow_add, Nat.add_sub_cancel' (by omega : n ≤ s)]
      exact two_pow_nsmul_lev x
  have hcompat : ∀ n, (2 : ℕ) • pt (n + 1) = pt n := fun n => by
    by_cases hn : s ≤ n
    · have hn1 : s ≤ n + 1 := by omega
      dsimp only [pt]
      simp only [hn, hn1, ↓reduceIte]
      rw [show n + 1 - s = (n - s) + 1 by omega]
      exact up_succ (n - s)
    · by_cases hn1 : s ≤ n + 1
      · dsimp only [pt]
        simp only [hn, hn1, ↓reduceIte]
        rw [show n + 1 - s = 0 by omega, show s - n = 1 by omega, pow_one]
        rfl
      · dsimp only [pt]
        simp only [hn, hn1, ↓reduceIte]
        rw [smul_smul, ← pow_succ', show s - (n + 1) + 1 = s - n by omega]
  refine ⟨⟨fun n => ⟨pt n, hmem n⟩, fun n => Subtype.ext (hcompat n)⟩, ?_⟩
  apply Subtype.ext
  change pt s = (x : Pt K S W)
  dsimp only [pt]
  simp only [le_refl, ↓reduceIte]
  have e : s - s = 0 := Nat.sub_self s
  rw [e]
  rfl

end Tate

/-! ### Compactness and the Hausdorff property of restricted modules -/

/-- Compactness passes to the restricted module. A local instance (below). -/
theorem resMod_compactSpace {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (φ : H →ₜ* G) (M : Type) [TopologicalSpace M] [CompactSpace M] :
    CompactSpace (ResMod φ M) :=
  inferInstanceAs (CompactSpace M)

/-- The Hausdorff property passes to the restricted module. A local instance (below). -/
theorem resMod_t2Space {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (φ : H →ₜ* G) (M : Type) [TopologicalSpace M] [T2Space M] :
    T2Space (ResMod φ M) :=
  inferInstanceAs (T2Space M)

attribute [local instance] resMod_compactSpace resMod_t2Space

/-! ### The coefficient map `θ` on `T/2^s T` -/

section Theta

open ZInQ.Manuscript.RC.CoefModules (KS TorsS CoefMod quadChar intUnitsTo)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (StageRing stageCompModule)
open ZInQ.Manuscript.RC.KummerMaps (acoefConst oneTmul oneTmul_apply compTorsEquiv twistTors
  localSqrt_ne_zero localSqrt_sq localTwist_eq_baseChange)
open ZInQ.Manuscript.RC.Limits (stageEquiv)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz fib0)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef bcTmul)

attribute [local instance] fibAlgebra stageCompModule

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))} (s : ℕ)
  (α : GKS K S₀ →* (Acoef s)ˣ) (T : Type) [AddCommGroup T]

/-- **The constant-coefficient reading** `(A_s ⊗ T)(α) → T`, `a ⊗ t ↦ a(0) • t`, for `T` killed
by `2^s`. Definition. -/
def constRead (hs : s ≠ 0) (hT : ∀ t : T, (2 ^ s : ℕ) • t = 0) : CoefMod (Acoef s) α T →+ T :=
  letI : Module (ZMod (2 ^ s)) T := AddCommGroup.zmodModule hT
  (TensorProduct.lift (LinearMap.mk₂ ℤ (fun (a : Acoef s) (t : T) => acoefConst s hs a • t)
    (fun a a' t => by rw [map_add, add_smul])
    (fun c a t => by rw [map_zsmul, smul_assoc])
    (fun a t t' => smul_add _ _ _)
    (fun c a t => smul_comm _ _ _))).toAddMonoidHom.comp
    (CoefMod.equiv (Acoef s) α T).symm.toAddEquiv.toAddMonoidHom

omit [NumberField K] in
theorem constRead_tmul (hs : s ≠ 0) (hT : ∀ t : T, (2 ^ s : ℕ) • t = 0) (a : Acoef s) (t : T) :
    constRead s α T hs hT (CoefMod.equiv (Acoef s) α T (a ⊗ₜ[ℤ] t)) =
      (letI : Module (ZMod (2 ^ s)) T := AddCommGroup.zmodModule hT
       acoefConst s hs a • t) := by
  show (TensorProduct.lift _) ((CoefMod.equiv (Acoef s) α T).symm
    ((CoefMod.equiv (Acoef s) α T) (a ⊗ₜ[ℤ] t))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
  rfl

omit [NumberField K] in
/-- The reading is semilinear for `a ↦ a(0)`. PROVED. -/
theorem constRead_smul (hs : s ≠ 0) (hT : ∀ t : T, (2 ^ s : ℕ) • t = 0) (a : Acoef s)
    (m : CoefMod (Acoef s) α T) :
    constRead s α T hs hT (a • m) =
      (letI : Module (ZMod (2 ^ s)) T := AddCommGroup.zmodModule hT
       acoefConst s hs a • constRead s α T hs hT m) := by
  let _inst : Module (ZMod (2 ^ s)) T := AddCommGroup.zmodModule hT
  obtain ⟨w, rfl⟩ := (CoefMod.equiv (Acoef s) α T).surjective m
  rw [← map_smul]
  induction w using TensorProduct.inductionOn with
  | tmul a' t =>
    rw [TensorProduct.smul_tmul', constRead_tmul, constRead_tmul, smul_eq_mul, map_mul,
      mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]

/-- **The inverse reading** `Rz s ⊗_{A_s} (A_s ⊗ T)(α) → T`, `b ⊗ m ↦ b • m(0)`, for `T` killed
by `2^s`. Definition. -/
def fibreInv (hs : s ≠ 0) (hT : ∀ t : T, (2 ^ s : ℕ) • t = 0) :
    BCoef (StageRing s) (Rz s) (CoefMod (Acoef s) α T) →+ T :=
  letI : Module (ZMod (2 ^ s)) T := AddCommGroup.zmodModule hT
  letI : Module (StageRing s) T := Module.compHom T ((rzEquiv s).toRingHom.comp (fib0 s))
  (TensorProduct.lift (LinearMap.mk₂ (StageRing s)
    (fun (b : Rz s) (m : CoefMod (Acoef s) α T) => rzEquiv s b • constRead s α T hs hT m)
    (fun b b' m => by rw [map_add, add_smul])
    (fun y b m => by
      change rzEquiv s (y • b) • constRead s α T hs hT m =
        rzEquiv s (fib0 s y) • (rzEquiv s b • constRead s α T hs hT m)
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, mul_smul])
    (fun b m m' => by rw [map_add, smul_add])
    (fun y b m => by
      change rzEquiv s b • constRead s α T hs hT ((stageEquiv s y : Acoef s) • m) =
        rzEquiv s (fib0 s y) • (rzEquiv s b • constRead s α T hs hT m)
      rw [constRead_smul, ← rzEquiv_fib0 s hs, smul_comm]))).toAddMonoidHom

omit [NumberField K] in
/-- **The inverse reading inverts `fibreCoef ∘ oneTmul`.** PROVED. -/
theorem fibreInv_fibreCoef_oneTmul (hs : s ≠ 0) (hT : ∀ t : T, (2 ^ s : ℕ) • t = 0)
    (χ : GKS K S₀ →* ℤˣ) (t : T) :
    fibreInv s α T hs hT (fibreCoef s α χ T
      (oneTmul (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T t)) = t := by
  let _inst : Module (ZMod (2 ^ s)) T := AddCommGroup.zmodModule hT
  rw [oneTmul_apply, fibreCoef_tmul, bcTmul]
  change rzEquiv s ((rzEquiv s).symm 1) • constRead s α T hs hT (oneTmul (Acoef s) α T t) = t
  rw [RingEquiv.apply_symm_apply, one_smul, oneTmul_apply, constRead_tmul, map_one, one_smul]

omit [NumberField K] in
/-- **`fibreCoef ∘ oneTmul` is surjective**: in the fibre `t = 0`,
`b ⊗ (a ⊗ x) = (b · a(0)) ⊗ (1 ⊗ x)`. PROVED. -/
theorem fibreCoef_oneTmul_surjective (χ : GKS K S₀ →* ℤˣ) :
    Function.Surjective ((fibreCoef s α χ T).comp
      (oneTmul (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T)) := by
  rw [← AddMonoidHom.range_eq_top, eq_top_iff]
  intro z _
  refine TensorProduct.inductionOn (motive := fun z : BCoef (StageRing s) (Rz s)
      (CoefMod (Acoef s) α T) => z ∈ ((fibreCoef s α χ T).comp
        (oneTmul (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T)).range) z ?_ ?_
  · intro b m
    obtain ⟨w, rfl⟩ := (CoefMod.equiv (Acoef s) α T).surjective m
    refine TensorProduct.inductionOn (motive := fun w => b ⊗ₜ[StageRing s]
        (CoefMod.equiv (Acoef s) α T w) ∈ ((fibreCoef s α χ T).comp
          (oneTmul (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T)).range) w ?_ ?_
    · intro a t
      let y : StageRing s := (stageEquiv s).symm a
      let c : ZMod (2 ^ s) := rzEquiv s (fib0 s y * b)
      refine ⟨c.val • t, ?_⟩
      have h1 : oneTmul (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T (c.val • t) =
          CoefMod.equiv (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T (c ⊗ₜ[ℤ] t) := by
        rw [map_nsmul, oneTmul_apply, ← map_nsmul, TensorProduct.smul_tmul', nsmul_eq_mul,
          mul_one, ZMod.natCast_zmod_val]
      have h2 : CoefMod.equiv (Acoef s) α T (a ⊗ₜ[ℤ] t) =
          y • CoefMod.equiv (Acoef s) α T ((1 : Acoef s) ⊗ₜ[ℤ] t) := by
        change CoefMod.equiv (Acoef s) α T (a ⊗ₜ[ℤ] t) =
          (stageEquiv s y : Acoef s) • CoefMod.equiv (Acoef s) α T ((1 : Acoef s) ⊗ₜ[ℤ] t)
        rw [RingEquiv.apply_symm_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
          mul_one]
      rw [AddMonoidHom.comp_apply, h1, fibreCoef_tmul, bcTmul, h2, ← TensorProduct.smul_tmul,
        Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingEquiv.symm_apply_apply,
        oneTmul_apply]
    · intro x w hx hw
      rw [map_add, TensorProduct.tmul_add]
      exact add_mem hx hw
  · intro x y hx hy
    exact add_mem hx hy

end Theta

/-! ### `θ` on the level `2^s` -/

section ThetaBar

open ZInQ.Manuscript.RC.CoefModules (KS TorsS quadChar)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (StageRing stageCompModule)
open ZInQ.Manuscript.RC.KummerMaps (oneTmul compTorsEquiv twistTors localSqrt_ne_zero
  localSqrt_sq localTwist_eq_baseChange)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef)

attribute [local instance] fibAlgebra stageCompModule

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (E : WeierstrassCurve K) [E.IsElliptic] (h : K) [(twistK E h).IsElliptic]
  (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n)) (s : ℕ)
  (hFullE : FullTorsion K S₀ E (2 ^ s)) (sh : KS K S₀)
  (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0) (α : GKS K S₀ →* (Acoef s)ˣ)
  (v₀ : HeightOneSpectrum (𝓞 K))

/-- The level reading `E_W(K_S)[2^s] ≃ E(K_{S₀})[2^s]`, `j_E⁻¹ φ_q j_W`, of `dictPt`.
Definition. -/
def dictEquiv : Lev K S (twistK E h) s ≃+ TorsS K S₀ E ((2 ^ s : ℕ) : ℤ) :=
  (compTorsEquiv (twistK E h) (2 ^ s) (hFullW s) v₀).trans
    ((torsCast (localTwist_eq_baseChange E h v₀).symm (2 ^ s)).trans
      ((twistTors (E.baseChange (v₀.adicCompletion K)) (algebraMap K (v₀.adicCompletion K) h)
        two_ne_zero (localSqrt_ne_zero sh hsh0 v₀) (localSqrt_sq sh hsh v₀) (2 ^ s)).trans
        (compTorsEquiv E (2 ^ s) hFullE v₀).symm))

/-- **`θ` on the level**: `θ̄ : E_W(K_S)[2^s] → Rz s ⊗_{A_s} M_s`, with `θ = θ̄ ∘ projLev`
(`thetaG_eq_thetaBar`). Definition. -/
def thetaBar : Lev K S (twistK E h) s →+
    BCoef (StageRing s) (Rz s) (ZInQ.Manuscript.RC.CoefModules.MinS (Set.Subset.refl S₀) E s α) :=
  (bcResCast E s α).comp ((fibreCoef s α (quadChar sh hsh hsh0)
    (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))).comp ((oneTmul (ZMod (2 ^ s)) (chiZ s sh hsh hsh0)
      (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))).comp
        (dictEquiv E h hFullW s hFullE sh hsh hsh0 v₀).toAddMonoidHom))

theorem thetaG_eq_thetaBar (x : TateS K S (twistK E h)) :
    thetaG E h hFullW s hFullE sh hsh hsh0 α v₀ x =
      thetaBar E h hFullW s hFullE sh hsh hsh0 α v₀ (projLev s x) :=
  rfl

/-- **`θ̄` is bijective** (`T/2^s T ≅ Rz s ⊗_{A_s} M_s`): the level reading is an isomorphism, and
`fibreCoef ∘ oneTmul` is inverted by `fibreInv` and surjective. PROVED. -/
theorem thetaBar_bijective (hs : s ≠ 0) :
    Function.Bijective (thetaBar E h hFullW s hFullE sh hsh hsh0 α v₀) := by
  have hT : ∀ t : TorsS K S₀ E ((2 ^ s : ℕ) : ℤ), (2 ^ s : ℕ) • t = 0 := fun t =>
    two_pow_nsmul_lev' (K := K) (S := S₀) (W := E) t
  have e1 : ∀ y, fibreInv s α (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ)) hs hT
      (thetaBar E h hFullW s hFullE sh hsh hsh0 α v₀ y) =
        dictEquiv E h hFullW s hFullE sh hsh hsh0 v₀ y := fun y =>
    fibreInv_fibreCoef_oneTmul s α _ hs hT (quadChar sh hsh hsh0) _
  constructor
  · intro y y' hyy
    have h1 := congrArg (fibreInv s α (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ)) hs hT) hyy
    rw [e1, e1] at h1
    exact (dictEquiv E h hFullW s hFullE sh hsh hsh0 v₀).injective h1
  · intro z
    obtain ⟨t, ht⟩ := fibreCoef_oneTmul_surjective s α (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ))
      (quadChar sh hsh hsh0) z
    obtain ⟨w, rfl⟩ := (dictEquiv E h hFullW s hFullE sh hsh hsh0 v₀).surjective t
    exact ⟨w, ht⟩

end ThetaBar

/-! ### Base change along the level projection -/

section LevBC

open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc locMap)

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} (s : ℕ)

/-- `E(K_S)[2^s]` as a `ℤ/2^s`-module. Definition. -/
abbrev levZMod : Module (ZMod (2 ^ s)) (Lev K S W s) :=
  AddCommGroup.zmodModule (fun y => two_pow_nsmul_lev' y)

/-- `E(K_S)[2^s]` as an `Rz s`-module, through `Rz s ≅ ℤ/2^s`. Definition. -/
abbrev levRz : Module (Rz s) (Lev K S W s) :=
  letI := levZMod (K := K) (S := S) (W := W) s
  Module.compHom (Lev K S W s) (rzEquiv s).toRingHom

attribute [local instance] levRz levTop continuousSMul_lev

/-- `ℤ₂` acts continuously on the Tate module. PROVED. -/
theorem tateS_continuousConstSMul : ContinuousConstSMul ℤ_[2] (TateS K S W) :=
  ⟨fun c => continuous_induced_rng.mpr (continuous_pi fun n =>
    (continuous_of_discreteTopology (f := fun y : Lev K S W n => resN n c • y)).comp
      ((continuous_apply n).comp continuous_coe_tate))⟩

attribute [local instance] tateS_continuousConstSMul

theorem levRz_smul (c : Rz s) (y : Lev K S W s) : c • y = (rzEquiv s c).val • y := by
  let _inst := levZMod (K := K) (S := S) (W := W) s
  change (rzEquiv s c) • y = _
  conv_lhs => rw [← ZMod.natCast_zmod_val (rzEquiv s c)]
  exact Nat.cast_smul_eq_nsmul (ZMod (2 ^ s)) _ y

/-- The Galois action on `E(K_S)[2^s]` commutes with `Rz s`. PROVED. -/
theorem levRz_smulCommClass : SMulCommClass (GKS K S) (Rz s) (Lev K S W s) where
  smul_comm σ c y := by
    rw [levRz_smul, levRz_smul]
    exact smul_comm σ (rzEquiv s c).val y

attribute [local instance] levRz_smulCommClass

/-- The level projection is `ℤ₂`-semilinear for `ℤ₂ → Rz s`. PROVED. -/
theorem projLev_smulA (c : ℤ_[2]) (P : TateS K S W) :
    projLev s (c • P) = algebraMap ℤ_[2] (Rz s) c • projLev s P := by
  apply Subtype.ext
  rw [levRz_smul, algebraMap_rz, map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (resN_lt s c)]
  rfl

theorem projLev_eq_zero_iff (t : TateS K S W) :
    projLev s t = 0 ↔ ∃ u : TateS K S W, t = (2 : ℤ_[2]) ^ s • u := by
  constructor
  · intro ht
    obtain ⟨Q, hQ⟩ := (mem_ker_projLev_iff s t).mp (congrArg Subtype.val ht)
    exact ⟨Q, hQ.symm⟩
  · rintro ⟨u, rfl⟩
    rw [projLev_smulA, show algebraMap ℤ_[2] (Rz s) ((2 : ℤ_[2]) ^ s) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl), zero_smul]

/-- **Base change along the level projection** (global): with full torsion,
`Rz s ⊗_{ℤ₂} Cⁿ_cont(G_{K,S}, T) → Cⁿ_cont(G_{K,S}, E(K_S)[2^s])`, `b ⊗ f ↦ b • (pr_s ∘ f)`, is
bijective. PROVED. -/
theorem levBC_bijective (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (n : ℕ) :
    Function.Bijective (natLiftF (B := Rz s)
      (fun m => inflAdd (ContinuousMonoidHom.id (GKS K S))
        (projLev (K := K) (S := S) (W := W) s) (continuous_projLev s) m)
      (fun m c _ => inflC_smul (ContinuousMonoidHom.id (GKS K S)) (projLev s)
        (continuous_projLev s) (projLev_smulA s) m c _) n) := by
  have := tateS_compactSpace hFull
  have key := profiniteCochainBaseChange s (G := GKS K S) (T := TateS K S W)
    (N := Lev K S W s) (projLev s) (continuous_projLev s) (projLev_smulA s)
    tateS_eq_zero_of_two_smul (projLev_surjective hFull s) (projLev_eq_zero_iff s) n
  exact key

/-- The level projection between the modules restricted to a decomposition group. Definition. -/
def projLevLoc (v : HeightOneSpectrum (𝓞 K)) :
    ResMod (locMap K S v) (TateS K S W) →+ ResMod (locMap K S v) (Lev K S W s) :=
  projLev s

theorem continuous_projLevLoc (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (projLevLoc (K := K) (S := S) (W := W) s v) :=
  continuous_projLev s

theorem projLevLoc_smulA (v : HeightOneSpectrum (𝓞 K)) (c : ℤ_[2])
    (P : ResMod (locMap K S v) (TateS K S W)) :
    projLevLoc s v (c • P) = algebraMap ℤ_[2] (Rz s) c • projLevLoc s v P :=
  projLev_smulA s c P

theorem projLevLoc_surjective (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
    (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective (projLevLoc (K := K) (S := S) (W := W) s v) :=
  projLev_surjective hFull s

theorem projLevLoc_eq_zero_iff (v : HeightOneSpectrum (𝓞 K))
    (t : ResMod (locMap K S v) (TateS K S W)) :
    projLevLoc s v t = 0 ↔ ∃ u : ResMod (locMap K S v) (TateS K S W), t = (2 : ℤ_[2]) ^ s • u :=
  projLev_eq_zero_iff s t

theorem resMod_tateS_eq_zero_of_two_smul (v : HeightOneSpectrum (𝓞 K))
    (P : ResMod (locMap K S v) (TateS K S W)) (h : (2 : ℤ_[2]) • P = 0) : P = 0 :=
  tateS_eq_zero_of_two_smul P h

/-- The restricted Tate module is a topological additive monoid. PROVED. -/
theorem resMod_tateS_continuousAdd (v : HeightOneSpectrum (𝓞 K)) :
    ContinuousAdd (ResMod (locMap K S v) (TateS K S W)) :=
  inferInstanceAs (ContinuousAdd (TateS K S W))

attribute [local instance] resMod_tateS_continuousAdd

/-- **Base change along the level projection** (local): with full torsion,
`Rz s ⊗_{ℤ₂} Cⁿ_cont(G_{K_v}, T) → Cⁿ_cont(G_{K_v}, E(K_S)[2^s])` is bijective. PROVED. -/
theorem levBC_bijective_loc (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    Function.Bijective (natLiftF (B := Rz s)
      (fun m => inflAdd (ContinuousMonoidHom.id (Gloc K v)) (projLevLoc (K := K) (S := S)
        (W := W) s v) (continuous_projLevLoc s v) m)
      (fun m c _ => inflC_smul (ContinuousMonoidHom.id (Gloc K v)) (projLevLoc s v)
        (continuous_projLevLoc s v) (projLevLoc_smulA s v) m c _) n) := by
  have := tateS_compactSpace hFull
  exact profiniteCochainBaseChange s (projLevLoc s v) (continuous_projLevLoc s v)
    (projLevLoc_smulA s v) (resMod_tateS_eq_zero_of_two_smul v) (projLevLoc_surjective s hFull v)
    (projLevLoc_eq_zero_iff s v) n

end LevBC

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
