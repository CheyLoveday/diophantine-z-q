import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.PinLimNC
import ZInQKernel.Contrib.CloudB3RC53.PairedFunctional.HeightOneProposition

/-!
# The localized δ-inverses at the no-chain frame (`hloc`)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional`, proof (tex 3756–3768):
at a height-one prime `𝔭 ≠ (2)` of `Λ` the representative uses the contractions integral at `𝔭`:
the inertia contraction at the active primes (inertia minus one is `−2`, a unit at `𝔭 ≠ (2)`),
the inertia contraction at the moving prime (inertia minus one is `t` times a unit) unless
`𝔭 = (t)`, and at `(t)` the Frobenius contraction with nonzero central determinant (the trace
bounds of the moving primes, tex 3686–3692).

* **`LocPlaceU N s' v`** (data, off `(t)`): a local contraction at the old place `v` whose scalar is
  the stage image of `2^a X^e w` with `a ≤ 2`, `e ≤ 2`, `w` a unit of `Λ`;
  `LocPlaceU.ofActive` (from a3-i's `ActiveData`: `c = −1`, scalar `4`) and `LocPlaceU.ofMoving`
  (from a3-i's `MovingData` with `c − 1 = X · w` exactly) (definitions);
* **`LocPlaceT N b s' v`** (data, at `(t)`): a local contraction whose scalar is the stage image of
  `d` with `constantCoeff d = 2^k u`, `k ≤ b`, `u` a `2`-adic unit; `LocPlaceT.ofActive`
  (definition, `b ≥ 2`);
* `A3ii.oldContrOfLC` (definition): the product of per-place contractions, rescaled to a common
  scalar;
* **`locInv_noChain`** (PROVED): from `LocPlaceU` and `LocPlaceT` data at every old place and a
  uniform bound on the number of places, a `LocInv` of the no-chain frame at every height-one
  `𝔭 ≠ (2)`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageIdeal ulim)
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (noChainFrame)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **A localized old-place contraction off `(t)`** (tex 3756–3763): at the old place `v` of the
stage `s'+1`, a local contraction of the full local complex of the dual module whose scalar is the
stage image of `2^a X^e w`, with `a ≤ 2`, `e ≤ 2` and `w` a unit of `Λ`. Definition (data). -/
structure LocPlaceU (s' : ℕ) (v : Places C.K (N.S₀ (s' + 1))) where
  /-- the scalar -/
  δ : StageRing (s' + 1)
  /-- the local contraction -/
  LC : LocalContraction (Gloc C.K v.1)
    (ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) δ
  /-- the exponent of `2` -/
  a : ℕ
  /-- the exponent of `X` -/
  e : ℕ
  ha : a ≤ 2
  he : e ≤ 2
  /-- the unit part -/
  w : Lambda
  hw : IsUnit w
  /-- the scalar is the stage image of `2^a X^e w` -/
  hd : δ = Ideal.Quotient.mk (stageIdeal (s' + 1)) (2 ^ a * PowerSeries.X ^ e * w)

/-- **A localized old-place contraction at `(t)`** (tex 3763–3766): at the old place `v` of the
stage `s'+1`, a local contraction whose scalar is the stage image of `d ∈ Λ`, with
`constantCoeff d = 2^k u`, `k ≤ b` and `u` a `2`-adic unit (the bounded central determinant).
Definition (data). -/
structure LocPlaceT (b s' : ℕ) (v : Places C.K (N.S₀ (s' + 1))) where
  /-- the scalar -/
  δ : StageRing (s' + 1)
  /-- the local contraction -/
  LC : LocalContraction (Gloc C.K v.1)
    (ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) δ
  /-- a lift of the scalar -/
  d : Lambda
  /-- the scalar is its stage image -/
  hd : δ = Ideal.Quotient.mk (stageIdeal (s' + 1)) d
  /-- the `2`-adic order of the central value -/
  k : ℕ
  hk : k ≤ b
  /-- the unit part of the central value -/
  u : ℤ_[2]ˣ
  /-- the central value is `2^k u` -/
  hcc : PowerSeries.constantCoeff d = 2 ^ k * ↑u

variable {N}

namespace LocPlaceU

/-- **The active place off `(t)`** (tex 3760–3762): the inertia contraction with `c = −1`, scalar
`(−2)² = 4`. Definition. -/
def ofActive {s' : ℕ} {v : Places C.K (N.S₀ (s' + 1))} (A : ActiveData N s' v) :
    LocPlaceU N s' v where
  δ := (-1 - 1) ^ 2
  LC := inertiaContraction A.φ A.σ A.I A.P A.q A.hgen A.hPI A.hI A.hrel A.hP (-1)
    (fun m => by rw [A.hσ m, neg_one_smul]) 1 isUnit_one
      (by linear_combination Odd.neg_one_pow (α := StageRing (s' + 1)) A.hq)
  a := 2
  e := 0
  ha := le_refl 2
  he := Nat.zero_le 2
  w := 1
  hw := isUnit_one
  hd := by
    rw [pow_zero, mul_one, mul_one, map_pow, map_ofNat]
    ring

/-- **The moving place off `(t)`** (tex 3762–3763): the inertia contraction with
`c − 1 = X · w` exactly, scalar `(c − 1)² = X² w²`. Definition. -/
def ofMoving {s' : ℕ} {v : Places C.K (N.S₀ (s' + 1))} (M : MovingData N s' v) (w : Lambda)
    (hw : IsUnit w) (hcX : M.c - 1 = Ideal.Quotient.mk (stageIdeal (s' + 1)) (PowerSeries.X * w)) :
    LocPlaceU N s' v where
  δ := (M.c - 1) ^ 2
  LC := inertiaContraction M.φ M.σ M.I M.P M.q M.hgen M.hPI M.hI M.hrel M.hP M.c M.hc M.w M.hw
    M.hcq
  a := 0
  e := 2
  ha := Nat.zero_le 2
  he := le_refl 2
  w := w ^ 2
  hw := hw.pow 2
  hd := by
    rw [hcX, ← map_pow, pow_zero, one_mul]
    ring_nf

end LocPlaceU

/-- **The active place at `(t)`** (tex 3760–3762): the inertia contraction with `c = −1`, scalar
`4`, central value `2² · 1`. Definition. -/
def LocPlaceT.ofActive {b s' : ℕ} (hb : 2 ≤ b) {v : Places C.K (N.S₀ (s' + 1))}
    (A : ActiveData N s' v) : LocPlaceT N b s' v where
  δ := (LocPlaceU.ofActive A).δ
  LC := (LocPlaceU.ofActive A).LC
  d := 4
  hd := by
    change (-1 - 1) ^ 2 = Ideal.Quotient.mk (stageIdeal (s' + 1)) (4 : Lambda)
    rw [map_ofNat]
    ring
  k := 2
  hk := hb
  u := 1
  hcc := by
    rw [map_ofNat, Units.val_one, mul_one]
    norm_num

namespace A3ii

section Product

open scoped Classical

variable {s' : ℕ} [Fintype (Places C.K (N.S₀ (s' + 1)))]

/-- The per-place scalar, `1` above `2N`. Definition. -/
def scalAt (δv : ∀ v : Places C.K (N.S₀ (s' + 1)), v.1 ∉ placesTwoN C.K ℓ → StageRing (s' + 1))
    (v : Places C.K (N.S₀ (s' + 1))) : StageRing (s' + 1) :=
  if h : v.1 ∉ placesTwoN C.K ℓ then δv v h else 1

variable (N) in
/-- **The product of per-place contractions**, each rescaled to the common scalar `∏_v δ_v`.
Definition. -/
def oldContrOfLC (δv : ∀ v : Places C.K (N.S₀ (s' + 1)), v.1 ∉ placesTwoN C.K ℓ → StageRing (s' + 1))
    (LCv : ∀ v (hv : v.1 ∉ placesTwoN C.K ℓ), LocalContraction (Gloc C.K v.1)
      (ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) (δv v hv)) :
    OldContr N s' where
  δ := ∏ v, scalAt δv v
  LC v hv := by
    have hmem : v ∈ (Finset.univ : Finset (Places C.K (N.S₀ (s' + 1)))) := Finset.mem_univ v
    have he : (∏ w ∈ Finset.univ.erase v, scalAt δv w) * δv v hv = ∏ v, scalAt δv v := by
      rw [mul_comm, ← Finset.mul_prod_erase _ _ hmem, scalAt]
      simp only [hv, not_false_eq_true, dite_true]
    exact he ▸ (LCv v hv).smul (∏ w ∈ Finset.univ.erase v, scalAt δv w)

omit [(Ecurve ℓ).IsElliptic] in
/-- The common scalar of lifted per-place scalars is the stage image of the product. PROVED. -/
theorem prod_scalAt (δv : ∀ v : Places C.K (N.S₀ (s' + 1)), v.1 ∉ placesTwoN C.K ℓ →
      StageRing (s' + 1)) (dv : ∀ v : Places C.K (N.S₀ (s' + 1)), v.1 ∉ placesTwoN C.K ℓ → Lambda)
    (hd : ∀ v hv, δv v hv = Ideal.Quotient.mk (stageIdeal (s' + 1)) (dv v hv)) :
    ∏ v, scalAt δv v = Ideal.Quotient.mk (stageIdeal (s' + 1))
      (∏ v, if h : v.1 ∉ placesTwoN C.K ℓ then dv v h else 1) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold scalAt
  by_cases h : v.1 ∉ placesTwoN C.K ℓ
  · simp only [h, not_false_eq_true, dite_true, hd]
  · simp only [h, dite_false, map_one]

end Product

/-- **A localized δ-inverse of the no-chain frame from stage old-place contractions** whose limit
scalar is outside `P` (a3-i's PROVED stage identities `kO_cycle`, `δ_sub_jk`). Definition. -/
def locInv_of_oldContr {U : Ultrafilter ℕ} (G : Set ℕ) (P : Ideal Lambda) (OC : ∀ s', OldContr N s')
    (h : ulimS U G (fun s _ => δF OC s) ∉ P) : LocInv (noChainFrame N) U G P where
  δ s _ := δF OC s
  k1 s _ := kO OC s
  H s _ := hO OC s
  hP2 s _ z hz := kO_cycle OC s z hz
  hP4 s _ z hz := δ_sub_jk OC s z hz
  hδ := h

section Lim

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (G : Set ℕ)

include hU in
/-- **The ultralimit of stage scalars with given lifts.** PROVED. -/
theorem ulimS_eq_ulim (δ : ∀ s ∈ G, StageRing s) (E : ℕ → Lambda)
    (hδ : ∀ s (h : s ∈ G), δ s h = Ideal.Quotient.mk (stageIdeal s) (E s))
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) : ulimS U G δ = ulim U E := by
  unfold ulimS
  refine ZInQ.Manuscript.RC.Limits.ulim_eq_ulim_of_sub_mem
    ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero hU ?_
  filter_upwards [hG] with s hs
  simp only [hs, dite_true, hδ s hs]
  exact Ideal.Quotient.eq.mp (by rw [liftS, Ideal.Quotient.mk_out])

/-- An element of `Λ` outside `(2, X)` is a unit. PROVED. -/
theorem isUnit_of_not_mem_twoX (y : Lambda) (hy : y ∉ twoX 1) : IsUnit y := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  by_contra hu
  apply hy
  have h2 : (2 : ℤ_[2]) ∣ PowerSeries.constantCoeff y := by
    have := (PadicInt.norm_lt_one_iff_dvd (PowerSeries.constantCoeff y)).mp
      (lt_of_le_of_ne (PadicInt.norm_le_one _) fun h => hu (PadicInt.isUnit_iff.mpr h))
    exact_mod_cast this
  obtain ⟨t, ht⟩ := h2
  have hX : PowerSeries.X ∣ y - PowerSeries.C (PowerSeries.constantCoeff y) := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨g, hg⟩ := hX
  have e : y = 2 * PowerSeries.C t + PowerSeries.X ^ 1 * g := by
    rw [pow_one, ← hg, ht, map_mul, map_ofNat]
    ring
  rw [e]
  exact Ideal.mem_span_pair.mpr ⟨PowerSeries.C t, g, by ring⟩

/-- A unit of `ℤ₂` is not divisible by `2`. PROVED. -/
theorem not_two_dvd_unit (u : ℤ_[2]ˣ) : ¬ (2 : ℤ_[2]) ∣ ↑u := by
  intro h
  have h1 : ‖(u : ℤ_[2])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr (by exact_mod_cast h)
  rw [PadicInt.isUnit_iff.mp u.isUnit] at h1
  exact lt_irrefl _ h1

/-- **Off `(2)` and `(X)`, an ultralimit of `2^a X^e · unit` with bounded exponents is outside
the prime.** PROVED. -/
theorem ulim_not_mem_off (P : Ideal Lambda) [P.IsPrime] (h2 : (2 : Lambda) ∉ P)
    (hX : (PowerSeries.X : Lambda) ∉ P) (E : ℕ → Lambda) (A B : ℕ → ℕ) (W : ℕ → Lambda) (M : ℕ)
    (hA : ∀ s, A s ≤ M) (hB : ∀ s, B s ≤ M) (hW : ∀ s, IsUnit (W s))
    (hE : ∀ s, E s = 2 ^ A s * PowerSeries.X ^ B s * W s) : ulim U E ∉ P := by
  obtain ⟨a, -, ha⟩ := ZInQ.Manuscript.RC.Limits.bounded_ranks_fixed U A hA
  obtain ⟨b, -, hb⟩ := ZInQ.Manuscript.RC.Limits.bounded_ranks_fixed U B hB
  have e : ulim U E = (2 ^ a * PowerSeries.X ^ b : Lambda) * ulim U W := by
    rw [ZInQ.Manuscript.RC.Limits.ulim_congr (y := fun s => (2 ^ a * PowerSeries.X ^ b : Lambda) *
      W s) (by filter_upwards [ha, hb] with s h1 h2; rw [hE, h1, h2]),
      ZInQ.Manuscript.RC.Limits.ulim_mul U (fun _ => (2 ^ a * PowerSeries.X ^ b : Lambda)) W,
      ZInQ.Manuscript.RC.Limits.ulim_const]
  have hWm : ulim U W ∉ twoX 1 := by
    rw [ZInQ.Contrib.RC53Assist.InnerLimit.ulim_mem_iff _ (twoX_isOpen 1)]
    intro h
    obtain ⟨s, hs⟩ := h.exists
    have h1 : (1 : Lambda) ∈ twoX 1 := by
      obtain ⟨w, hw⟩ := hW s
      have := Ideal.mul_mem_right (↑w⁻¹ : Lambda) _ hs
      rwa [← hw, Units.mul_inv] at this
    exact X_pow_not_mem_twoX (e := 0) Nat.zero_lt_one (by rwa [pow_zero])
  have hWP : ulim U W ∉ P := fun h =>
    (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_of_isUnit_mem P h
      (isUnit_of_not_mem_twoX _ hWm)))
  rw [e]
  intro hm
  rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
  · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h' | h'
    · exact h2 (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h')
    · exact hX (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h')
  · exact hWP h

/-- The ideal `(2^n, X)` of `Λ` is open. PROVED. -/
theorem isOpen_two_pow_X (n : ℕ) :
    IsOpen ((Ideal.span {(2 : Lambda) ^ n, PowerSeries.X} : Ideal Lambda) : Set Lambda) := by
  refine Submodule.isOpen_mono ?_ (ZInQ.Manuscript.RC.Limits.stageIdeal_isOpen n)
  rw [ZInQ.Manuscript.RC.Limits.stageIdeal, Ideal.span_le]
  intro y hy
  rcases hy with rfl | hy
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff] at hy
    rw [hy]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, ← pow_zero (2 : Lambda)]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _
        (Set.mem_singleton _)))

/-- An element with central value `2^k · unit`, `k < n`, is outside `(2^n, X)`. PROVED. -/
theorem not_mem_two_pow_X {n k : ℕ} (hk : k < n) (f : Lambda) (u : ℤ_[2]ˣ)
    (hcc : PowerSeries.constantCoeff f = 2 ^ k * ↑u) :
    f ∉ Ideal.span {(2 : Lambda) ^ n, PowerSeries.X} := by
  intro hs
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hs
  have hc := congrArg PowerSeries.constantCoeff hab
  rw [map_add, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero, map_pow,
    map_ofNat, hcc] at hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h2 : (2 : ℤ_[2]) ≠ 0 := by norm_num
  have hu : (↑u : ℤ_[2]) = PowerSeries.constantCoeff a * 2 ^ (m + 1) := by
    refine mul_left_cancel₀ (pow_ne_zero k h2) ?_
    rw [← hc]
    ring
  apply not_two_dvd_unit u
  rw [hu]
  exact Dvd.dvd.mul_left (dvd_pow_self 2 (Nat.succ_ne_zero m)) _

/-- **At `(X)`, an ultralimit of elements with central value `2^k · unit`, `k ≤ M`, is outside
`(X)`.** PROVED. -/
theorem ulim_not_mem_X (E : ℕ → Lambda) (M : ℕ)
    (hE : ∀ s, ∃ k ≤ M, ∃ u : ℤ_[2]ˣ, PowerSeries.constantCoeff (E s) = 2 ^ k * ↑u) :
    ulim U E ∉ Ideal.span {(PowerSeries.X : Lambda)} := by
  have hm : ulim U E ∉ Ideal.span {(2 : Lambda) ^ (M + 1), PowerSeries.X} := by
    rw [ZInQ.Contrib.RC53Assist.InnerLimit.ulim_mem_iff _ (isOpen_two_pow_X (M + 1))]
    intro h
    obtain ⟨s, hs⟩ := h.exists
    obtain ⟨k, hk, u, hcc⟩ := hE s
    exact not_mem_two_pow_X (Nat.lt_succ_of_le hk) (E s) u hcc hs
  exact fun h => hm (Ideal.span_mono (Set.singleton_subset_iff.mpr
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))) h)

end Lim

section Assemble

open scoped Classical

variable [∀ s, Fintype (Places C.K (N.S₀ s))]

/-- The per-stage exponent of `2` of the `LocPlaceU` scalars. Definition. -/
def expU2 (datU : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → LocPlaceU N s' v) :
    ℕ → ℕ
  | 0 => 0
  | s' + 1 => ∑ v, if h : v.1 ∉ placesTwoN C.K ℓ then (datU s' v h).a else 0

/-- The per-stage exponent of `X` of the `LocPlaceU` scalars. Definition. -/
def expUX (datU : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → LocPlaceU N s' v) :
    ℕ → ℕ
  | 0 => 0
  | s' + 1 => ∑ v, if h : v.1 ∉ placesTwoN C.K ℓ then (datU s' v h).e else 0

/-- The per-stage unit part of the `LocPlaceU` scalars. Definition. -/
def unitU (datU : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → LocPlaceU N s' v) :
    ℕ → Lambda
  | 0 => 1
  | s' + 1 => ∏ v, if h : v.1 ∉ placesTwoN C.K ℓ then (datU s' v h).w else 1

/-- The per-stage lift of the `LocPlaceT` scalars. Definition. -/
def liftT {b : ℕ}
    (datT : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → LocPlaceT N b s' v) :
    ℕ → Lambda
  | 0 => 1
  | s' + 1 => ∏ v, if h : v.1 ∉ placesTwoN C.K ℓ then (datT s' v h).d else 1

omit [(Ecurve ℓ).IsElliptic] in
theorem stageIdeal_zero_eq_top : stageIdeal 0 = ⊤ := by
  rw [ZInQ.Manuscript.RC.Limits.stageIdeal, pow_zero, Ideal.eq_top_iff_one]
  exact Ideal.subset_span (Set.mem_insert _ _)

omit [(Ecurve ℓ).IsElliptic] in
theorem mk_stage_zero (e : Lambda) : Ideal.Quotient.mk (stageIdeal 0) e = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, stageIdeal_zero_eq_top]
  exact Submodule.mem_top

/-- **`hloc` at the no-chain frame** (tex 3756–3768): from the localized old-place data off `(t)`
(`LocPlaceU`) and at `(t)` (`LocPlaceT`, with a uniform bound `b` on the `2`-adic order of the
central values) and a uniform bound `K` on the number of places of `S₀`, a localized δ-inverse
of the no-chain frame at every height-one prime `𝔭 ≠ (2)`. Definition. -/
def locInv_noChain {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (G : Set ℕ)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (K : ℕ)
    (hK : ∀ s', Fintype.card (Places C.K (N.S₀ (s' + 1))) ≤ K)
    (datU : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → LocPlaceU N s' v)
    (b : ℕ)
    (datT : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → LocPlaceT N b s' v)
    (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (hne : P ≠ Ideal.span {(2 : Lambda)}) :
    LocInv (noChainFrame N) U G P := by
  by_cases hX : P = Ideal.span {(PowerSeries.X : Lambda)}
  · refine locInv_of_oldContr G P (fun s' => oldContrOfLC N (fun v hv => (datT s' v hv).δ)
      (fun v hv => (datT s' v hv).LC)) ?_
    rw [ulimS_eq_ulim U hU G _ (liftT datT) ?_ hG, hX]
    · refine ulim_not_mem_X U (liftT datT) (K * b) fun s => ?_
      rcases s with _ | s'
      · exact ⟨0, Nat.zero_le _, 1, by rw [liftT, map_one, pow_zero, Units.val_one, mul_one]⟩
      · refine ⟨∑ v, if h : v.1 ∉ placesTwoN C.K ℓ then (datT s' v h).k else 0, ?_,
          ∏ v, if h : v.1 ∉ placesTwoN C.K ℓ then (datT s' v h).u else 1, ?_⟩
        · calc (∑ v, if h : v.1 ∉ placesTwoN C.K ℓ then (datT s' v h).k else 0)
              ≤ Fintype.card (Places C.K (N.S₀ (s' + 1))) • b := by
                rw [← Finset.card_univ]
                refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
                by_cases h : v.1 ∉ placesTwoN C.K ℓ
                · simp only [h, not_false_eq_true, dite_true]
                  exact (datT s' v h).hk
                · simp only [h, dite_false]
                  exact Nat.zero_le _
            _ ≤ K * b := by
                rw [smul_eq_mul]
                exact Nat.mul_le_mul_right b (hK s')
        · rw [liftT, map_prod, Units.coe_prod, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ => ?_
          by_cases h : v.1 ∉ placesTwoN C.K ℓ
          · simp only [h, not_false_eq_true, dite_true]
            exact (datT s' v h).hcc
          · simp only [h, dite_false, map_one, pow_zero, Units.val_one, mul_one]
    · intro s hs
      rcases s with _ | s'
      · exact (mk_stage_zero _).symm
      · exact prod_scalAt _ (fun v hv => (datT s' v hv).d) (fun v hv => (datT s' v hv).hd)
  · refine locInv_of_oldContr G P (fun s' => oldContrOfLC N (fun v hv => (datU s' v hv).δ)
      (fun v hv => (datU s' v hv).LC)) ?_
    have hE : ∀ s, (fun s => 2 ^ expU2 datU s * PowerSeries.X ^ expUX datU s * unitU datU s) s =
        2 ^ expU2 datU s * PowerSeries.X ^ expUX datU s * unitU datU s := fun _ => rfl
    rw [ulimS_eq_ulim U hU G _
      (fun s => 2 ^ expU2 datU s * PowerSeries.X ^ expUX datU s * unitU datU s) ?_ hG]
    · have hbd : ∀ (f : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → ℕ),
          (∀ s' v h, f s' v h ≤ 2) → ∀ s', (∑ v, if h : v.1 ∉ placesTwoN C.K ℓ then f s' v h
            else 0) ≤ 2 * K := fun f hf s' => by
        calc (∑ v, if h : v.1 ∉ placesTwoN C.K ℓ then f s' v h else 0)
            ≤ Fintype.card (Places C.K (N.S₀ (s' + 1))) • 2 := by
              rw [← Finset.card_univ]
              refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
              by_cases h : v.1 ∉ placesTwoN C.K ℓ
              · simp only [h, not_false_eq_true, dite_true]
                exact hf s' v h
              · simp only [h, dite_false]
                exact Nat.zero_le _
          _ ≤ 2 * K := by
              rw [smul_eq_mul, mul_comm]
              exact Nat.mul_le_mul_left 2 (hK s')
      refine ulim_not_mem_off U P (activeInertiaUnit_proof P hP hne).1
        (movingInertiaUnit_proof P hP hX).1 _ (expU2 datU) (expUX datU) (unitU datU) (2 * K)
        ?_ ?_ ?_ hE
      · rintro (_ | s')
        · exact Nat.zero_le _
        · exact hbd (fun s' v h => (datU s' v h).a) (fun s' v h => (datU s' v h).ha) s'
      · rintro (_ | s')
        · exact Nat.zero_le _
        · exact hbd (fun s' v h => (datU s' v h).e) (fun s' v h => (datU s' v h).he) s'
      · rintro (_ | s')
        · exact isUnit_one
        · refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
            (fun v _ => ?_)
          by_cases h : v.1 ∉ placesTwoN C.K ℓ
          · simp only [h, not_false_eq_true, dite_true]
            exact (datU s' v h).hw
          · simp only [h, dite_false]
            exact isUnit_one
    · intro s hs
      rcases s with _ | s'
      · exact (mk_stage_zero _).symm
      · change ∏ v, scalAt (fun v hv => (datU s' v hv).δ) v = _
        rw [prod_scalAt _ (fun v hv => 2 ^ (datU s' v hv).a * PowerSeries.X ^ (datU s' v hv).e *
          (datU s' v hv).w) (fun v hv => (datU s' v hv).hd)]
        congr 1
        rw [expU2, expUX, unitU, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        by_cases h : v.1 ∉ placesTwoN C.K ℓ
        · simp only [h, not_false_eq_true, dite_true]
        · simp only [h, dite_false, pow_zero, mul_one]

end Assemble

end A3ii

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
