import ZInQKernel.Contrib.RC53Assist.CentralBridge.CoefficientQuotientSelmer
import ZInQKernel.Contrib.RC53Assist.CentralKummer.RationalKummer

/-!
# The local Kummer condition with discrete coefficients

Let `v` be a place of a number field `K` and `E/K` an elliptic curve whose two-power torsion is
defined over `K_S`. With coefficients `M = E(K_S)[2^∞]`, the Kummer condition at `v` is
`Z_v + B¹`, where `Z_v = discreteKummerZ` is the `ℤ`-span of the level-`m` images
`σ ↦ σ R_m − R_m` of the two-adic Kummer cocycles of the points of `E(K_v)`, for all `m`, and
`B¹` are the continuous coboundaries.

A local `1`-cochain `y` with values in `M` lies in `Z_v + B¹` exactly when its values, read in
`E(K̄_v)` through the fixed embedding `K_S → K̄_v`, are `σ ↦ σ Q − Q` for a point `Q ∈ E(K̄_v)`.

## Main results

* `isPtCoboundary_of_mem_sup`: elements of `Z_v + B¹` are point coboundaries.
* `mem_sup_of_isPtCoboundary`: conversely. The values of `y` lie in `E(K_S)[2^m]` for one `m`
  (compactness); then `2^m Q` is fixed by `G_{K_v}`, hence is a point `P ∈ E(K_v)` (Galois
  descent), and `y` is the level-`m` image of the Kummer cocycle of a tower of division points of
  `P` passing through `Q`.
* `levelCochain_mem_sup`: the level-`m` image of the two-adic condition `Z ⊔ B¹` lies in the
  discrete condition: a two-adic multiple `u • z` goes to `(u mod 2^m) • z`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
  ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Contrib.RC53Assist.Finiteness ZInQ.Manuscript.RC53Assist.CentralKummer

attribute [local instance] levTop continuousSMul_lev

/-! ### Towers through a given division point -/

section Tower

variable {F : Type} [Field F] [CharZero F] {B : WeierstrassCurve F} [B.IsElliptic]

/-- Repeated halving in `B(F̄)`: `Q`, a chosen half of `Q`, a chosen half of that, and so on. -/
private def halving (Q : PtAlg F B) : ℕ → PtAlg F B
  | 0 => Q
  | n + 1 => Classical.choose (exists_nsmul_eq (F := F) (B := B) 2 (halving Q n))

private theorem two_smul_halving (Q : PtAlg F B) (n : ℕ) :
    2 • halving Q (n + 1) = halving Q n :=
  Classical.choose_spec (exists_nsmul_eq (F := F) (B := B) 2 (halving Q n))

/-- The sequence `2^{m-i} Q` for `i ≤ m`, continued by repeated halving above `m`. -/
private def towerThrough (Q : PtAlg F B) (m i : ℕ) : PtAlg F B :=
  (2 ^ (m - i)) • halving Q (i - m)

private theorem towerThrough_self (Q : PtAlg F B) (m : ℕ) : towerThrough Q m m = Q := by
  rw [towerThrough, Nat.sub_self, pow_zero, one_nsmul]
  rfl

private theorem two_smul_towerThrough (Q : PtAlg F B) (m i : ℕ) :
    2 • towerThrough Q m (i + 1) = towerThrough Q m i := by
  rw [towerThrough, towerThrough]
  rcases lt_or_ge i m with h | h
  · rw [show m - i = m - (i + 1) + 1 by omega, show i + 1 - m = 0 by omega,
      show i - m = 0 by omega, pow_succ, mul_nsmul]
  · rw [show m - (i + 1) = 0 by omega, show m - i = 0 by omega,
      show i + 1 - m = i - m + 1 by omega, pow_zero, one_nsmul, one_nsmul]
    exact two_smul_halving Q (i - m)

/-- If `2^m Q = P ∈ B(F)`, the tower through `Q` is a compatible tower of division points of
`P`. -/
private theorem isDivTower_towerThrough [DecidableEq F] {P : B.toAffine.Point} {Q : PtAlg F B}
    {m : ℕ} (hP : basePt F B P = 2 ^ m • Q) : IsDivTower F B P (towerThrough Q m) := by
  refine ⟨?_, two_smul_towerThrough Q m⟩
  rw [hP, towerThrough, Nat.sub_zero, Nat.zero_sub]
  rfl

end Tower

/-! ### Level-`m` images of two-adic cochains -/

section Levels

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {φ : H →ₜ* GKS K S} (hp : IsTwoAdicLimit (fun k => projLevRes (W := W) φ k))

/-- **Reduction modulo `2^m`**: at level `m`, a two-adic multiple `u • c` has the image of the
integer multiple `(u mod 2^m) • c`. -/
theorem levelCochain_padicInt_smul (m j : ℕ) (u : ℤ_[2])
    (c : (contCochains ℤ_[2] H (ResMod φ (TateS K S W))).X j) :
    levelCochain (resDivisibleLevels K S W φ) hp m j (u • c) =
      resN m u • levelCochain (resDivisibleLevels K S W φ) hp m j c := by
  refine cochain_ext fun x => ?_
  change (resDivisibleLevels K S W φ).ι m
      (projLevRes φ m (u • cochainFun (M := ResMod φ (TateS K S W)) c x)) =
    resN m u • (resDivisibleLevels K S W φ).ι m
      (projLevRes φ m (cochainFun (M := ResMod φ (TateS K S W)) c x))
  rw [← map_nsmul]
  congr 1

end Levels

section LevelOne

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K))

/-- The level-`m` image of two-adic local `1`-cochains, as cochains with values in
`E(K_S)[2^∞]`. -/
private def levelOne (hp : IsTwoAdicLimit (fun k => projLevRes (W := W) (locMap K S v) k))
    (m : ℕ) : contCochain ℤ_[2] (Gloc K v) (ResMod (locMap K S v) (TateS K S W)) 1 →+
      contCochain ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) 1 :=
  levelCochain (resDivisibleLevels K S W (locMap K S v)) hp m 1

end LevelOne

/-! ### Point coboundaries -/

section Points

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K))

/-- An element of `E(K_S)[2^∞]`, with `G_{K_v}` acting through the localization, read as a point
of `E(K_S)`. -/
def twoPowPt : ResMod (locMap K S v) (twoPowTorsion K S W) →+ Pt K S W :=
  (twoPowTorsion K S W).subtype

/-- The comparison of points is equivariant on `E(K_S)[2^∞]`. -/
theorem compPt_twoPowPt_smul (σ : Gloc K v) (t : ResMod (locMap K S v) (twoPowTorsion K S W)) :
    compPt W v (twoPowPt W v (σ • t)) = σ • compPt W v (twoPowPt W v t) :=
  compPt_smul W v σ (twoPowPt W v t)

/-- **Point coboundaries**: a local `1`-cochain `y` with values in `E(K_S)[2^∞]` whose values,
read in `E(K̄_v)` through the fixed embedding `K_S → K̄_v`, are `σ ↦ σ Q − Q` for a point
`Q ∈ E(K̄_v)`. -/
def IsPtCoboundary
    (y : contCochain ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) 1) : Prop :=
  ∃ Q : PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)),
    ∀ σ : Gloc K v, compPt W v (twoPowPt W v (cfun y fun _ => σ)) = σ • Q - Q

/-- The point coboundaries form a subgroup. -/
private def ptCoboundaries :
    Submodule ℤ (contCochain ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) 1) where
  carrier := {y | IsPtCoboundary W v y}
  add_mem' := by
    rintro y y' ⟨Q, hQ⟩ ⟨Q', hQ'⟩
    refine ⟨Q + Q', fun σ => ?_⟩
    change compPt W v (twoPowPt W v (cfun y (fun _ => σ) + cfun y' (fun _ => σ))) = _
    rw [map_add, map_add, hQ σ, hQ' σ, smul_add]
    abel
  zero_mem' := ⟨0, fun σ => by
    change compPt W v (twoPowPt W v 0) = _
    rw [map_zero, map_zero, smul_zero, sub_zero]⟩
  smul_mem' := by
    rintro a y ⟨Q, hQ⟩
    refine ⟨a • Q, fun σ => ?_⟩
    change compPt W v (twoPowPt W v (a • cfun y (fun _ => σ))) = _
    rw [map_zsmul, map_zsmul, hQ σ, smul_sub, (smul_comm σ a Q).symm]

/-- Continuous coboundaries are point coboundaries. -/
private theorem contB1_le_ptCoboundaries :
    contB1 ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) ≤ ptCoboundaries W v := by
  rintro _ ⟨c, rfl⟩
  refine ⟨compPt W v (twoPowPt W v (cfun c default)), fun σ => ?_⟩
  have h := contD_zero_apply (k := ℤ) (G := Gloc K v)
    (M := ResMod (locMap K S v) (twoPowTorsion K S W)) c (fun _ => σ)
  rw [h, map_sub, map_sub]
  exact congrArg (· - _) (compPt_twoPowPt_smul W v σ _)

end Points

/-! ### The discrete Kummer condition -/

section Kummer

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
  (v : HeightOneSpectrum (𝓞 K)) [DecidableEq (v.adicCompletion K)]

/-- The level-`m` image of the Kummer cocycle of a tower `R` is `σ ↦ σ R_m − R_m` in
`E(K̄_v)`. -/
theorem compPt_levelCochain_tateKummerCocycleOf
    (hp : IsTwoAdicLimit (fun k => projLevRes (W := W) (locMap K S v) k))
    {P : (W.baseChange (v.adicCompletion K)).toAffine.Point}
    {R : ℕ → PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K))}
    (h : IsDivTower _ _ P R) (m : ℕ) (σ : Gloc K v) :
    compPt W v (twoPowPt W v (cfun (levelCochain (resDivisibleLevels K S W (locMap K S v)) hp m 1
      (tateKummerCocycleOf W hFull v h)) fun _ => σ)) = σ • R m - R m := by
  have h2 := congrArg Subtype.val (compTors_tateKummerFunOf W hFull v h σ m)
  rw [coe_towerKummerOf] at h2
  exact h2

/-- **The level-`m` image of the two-adic Kummer condition lies in the discrete one.** -/
theorem levelCochain_mem_sup
    (hp : IsTwoAdicLimit (fun k => projLevRes (W := W) (locMap K S v) k)) (m : ℕ)
    {z : contCochain ℤ_[2] (Gloc K v) (ResMod (locMap K S v) (TateS K S W)) 1}
    (hz : z ∈ tateKummerZ W hFull v ⊔
      contB1 ℤ_[2] (Gloc K v) (ResMod (locMap K S v) (TateS K S W))) :
    levelCochain (resDivisibleLevels K S W (locMap K S v)) hp m 1 z ∈ discreteKummerZ W hFull v ⊔
      contB1 ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
  clear hz
  show levelOne W v hp m (a + b) ∈ _
  rw [map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P, rfl⟩ := hx
      exact Submodule.subset_span ⟨(m, P), rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul u x _ hx =>
      rw [show levelOne W v hp m (u • x) = resN m u • levelOne W v hp m x from
        levelCochain_padicInt_smul hp m 1 u x]
      exact nsmul_mem hx _
  · obtain ⟨c, rfl⟩ := (mem_contB1_iff _).1 hb
    exact LinearMap.mem_range.2 ⟨levelCochain (resDivisibleLevels K S W (locMap K S v)) hp m 0 c,
      (levelCochain_comm _ hp (isEquivariantLevels_tateRes K S W (locMap K S v)) m 0 c).symm⟩

/-- **(fwd)** Elements of the discrete Kummer condition `Z_v + B¹` are point coboundaries. -/
theorem isPtCoboundary_of_mem_sup
    {y : contCochain ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) 1}
    (hy : y ∈ discreteKummerZ W hFull v ⊔
      contB1 ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W))) :
    IsPtCoboundary W v y := by
  refine (sup_le (Submodule.span_le.2 ?_) (contB1_le_ptCoboundaries W v) :
    discreteKummerZ W hFull v ⊔ _ ≤ ptCoboundaries W v) hy
  rintro _ ⟨⟨m, P⟩, rfl⟩
  exact ⟨divTower _ _ P m, fun σ => compPt_levelCochain_tateKummerCocycleOf W hFull v _
    (isDivTower_divTower _ _ P) m σ⟩

/-- **(conv)** A point coboundary lies in the discrete Kummer condition `Z_v + B¹`. -/
theorem mem_sup_of_isPtCoboundary
    {y : contCochain ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) 1}
    (hy : IsPtCoboundary W v y) :
    y ∈ discreteKummerZ W hFull v ⊔
      contB1 ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) := by
  have : HasFullTwoTorsion K S W := ⟨hFull⟩
  obtain ⟨Q, hQ⟩ := hy
  -- the values of `y` lie in `E(K_S)[2^k]` for one `k`
  obtain ⟨z, hz⟩ := coefficientDeg_surjective (resDivisibleLevels K S W (locMap K S v))
    (isTwoAdicLimit_tateRes K S W (locMap K S v)) 1 y
  obtain ⟨k, c, rfl⟩ := exists_eq_inv_tmul z
  rw [coefficientDeg_inv_tmul] at hz
  have hk : ∀ σ : Gloc K v, (2 ^ k : ℕ) • twoPowPt W v (cfun y fun _ => σ) = 0 := fun σ => by
    rw [← hz]
    exact two_pow_nsmul_lev _
  -- `2^k Q` is fixed by `G_{K_v}`
  have hfix : ∀ σ : Gloc K v, σ • ((2 ^ k : ℕ) • Q) = (2 ^ k : ℕ) • Q := fun σ => by
    have h1 := congrArg (compPt W v) (hk σ)
    rw [map_nsmul, hQ σ, map_zero, nsmul_sub, sub_eq_zero] at h1
    rw [smul_comm, h1]
  obtain ⟨P, hP⟩ := exists_basePt_of_fixed hfix
  have hR := isDivTower_towerThrough hP
  -- `y` is the level-`k` image of the Kummer cocycle of the tower through `Q`
  have hy : levelOne W v (isTwoAdicLimit_tateRes K S W (locMap K S v)) k
      (tateKummerCocycleOf W hFull v hR) = y := by
    refine cochain_ext fun x => ?_
    have hx : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
    rw [hx]
    refine Subtype.ext (compPt_injective W v ?_)
    refine (compPt_levelCochain_tateKummerCocycleOf W hFull v _ hR k (x 0)).trans ?_
    rw [towerThrough_self]
    exact (hQ (x 0)).symm
  rw [← hy]
  exact levelCochain_mem_sup W hFull v _ k (tateKummerCocycleOf_mem_sup W hFull v hR)

/-- **The discrete Kummer condition at `v` is the set of point coboundaries.** -/
theorem mem_sup_iff_isPtCoboundary
    (y : contCochain ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) 1) :
    y ∈ discreteKummerZ W hFull v ⊔
        contB1 ℤ (Gloc K v) (ResMod (locMap K S v) (twoPowTorsion K S W)) ↔
      IsPtCoboundary W v y :=
  ⟨isPtCoboundary_of_mem_sup W hFull v, mem_sup_of_isPtCoboundary W hFull v⟩

end Kummer

end ZInQ.Manuscript.RC53Assist.CentralBridge
