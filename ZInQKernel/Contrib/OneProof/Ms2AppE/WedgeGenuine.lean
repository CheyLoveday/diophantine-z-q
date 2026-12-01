import ZInQKernel.Contrib.OneProof.Ms2AppE.DVRDeterminant
import ZInQKernel.Contrib.OneProof.Ms2AppE.ExpStarGenuine
import ZInQKernel.Contrib.OneProof.MsAppELengths.PosConeProof
import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralCalibration

/-!
# `WedgeDeterminantContribution` on the genuine central objects

Manuscript App. E: (E.4)/(E.4a) (tex 7519–7589) specialized at the centre (tex 7653–7658,
7746–7752): "the wedge adds `a_s + 1 + v_free(z) − m`, and conversion to the inverse determinant
adds `p₀ − ℓH²(C_h⁺)`".

## The model and the determinant valuation

* `CentralPosModel E fam hN x σ ρ` — a finite free model of the central positive complex `C_h⁺`
  over `ℤ₂` in Smith form (Smith entries `e`, `d`), with additive isomorphisms of its `H¹`, `H²`
  with the genuine `PosH 1`, `PosH 2` (`MsAppELengths/CentralObjects.lean`).
* `vuCentral M a w` — the `2`-adic valuation of the torsion coordinate of `M` augmented by the
  frame `(a, w)` (`DVRDeterminant.lean`): the coordinate of `a ∧ w` on the inverse determinant
  line of `M`.

## Results (PROVED)

* `map_smul_of_separated`, `twoSeparated_precLim`, `twoSeparated_V2` — additive maps into
  `2`-adically separated `ℤ₂`-modules are `ℤ₂`-linear; this makes the needed submodules
  `ℤ₂`-stable without a `ℤ₂`-structure on `H¹(C_h⁺)`;
* `aSat_eq` — `a_s` is the saturation index of `π(a t)` in `H¹(C_h⁺)/tors = ℤ₂²`;
* `frame_indep` — the frame `(a t, w)` has no `ℤ₂`-relations modulo torsion;
* `idx_central` — the index of `w̄` modulo the saturated real line is `1 + v_free(z) − m`;
* `wedgeDeterminantContribution_of_model`, `wedgeDeterminantContribution_posConeOne` —
  **the leaf** `WedgeDeterminantContribution P (vuCentral M (a t) w) (vfree z)`;
* `exists_lift_two_smul` — lifts of `2z` exist when real `H¹` is killed by two.

## Isolated gaps (named `Prop`s, not asserted)

* `CentralPosModelExists` — existence of the model (perfection of `C_h⁺` over `ℤ₂`);
* `CentralScalarIsDeterminant` — the central value `v₂ u_h^{ev}(0)` is `vuCentral`
  (character evaluation and derived central specialization, tex 7537–7543);
  `wedgeDeterminantContribution_of_central` derives the leaf from it;
* `RealInvariantGenerator` — `T⁺ = H⁰(ℝ, T)` is nonzero cyclic over `ℤ₂`;
* `RealH1KilledByTwo` — `2 H¹(ℝ, T) = 0`.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open Module

/-! ### Automatic `ℤ₂`-linearity -/

section Auto

/-- A `ℤ₂`-module is **`2`-adically separated** if only `0` is divisible by every `2^k`. -/
def TwoSeparated (N : Type*) [AddCommGroup N] [Module ℤ_[2] N] : Prop :=
  ∀ y : N, (∀ k : ℕ, ∃ y' : N, y = (2 : ℤ_[2]) ^ k • y') → y = 0

theorem two_pow_smul_eq_nsmul {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] (k : ℕ) (m : M) :
    (2 : ℤ_[2]) ^ k • m = (2 ^ k : ℕ) • m := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2]]; push_cast; rfl

/-- **Additive maps into a `2`-adically separated `ℤ₂`-module are `ℤ₂`-linear** (PROVED): for
`c = n + 2^k c'` with `n ∈ ℕ` (`PadicInt.appr`), `f(cm) − c f(m) = 2^k (f(c'm) − c' f(m))`. -/
theorem map_smul_of_separated {M N : Type*} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup N]
    [Module ℤ_[2] N] (hN : TwoSeparated N) (f : M →+ N) (c : ℤ_[2]) (m : M) :
    f (c • m) = c • f m := by
  have key : f (c • m) - c • f m = 0 := by
    refine hN _ fun k => ?_
    obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k c)
    have hc : c = ((c.appr k : ℕ) : ℤ_[2]) + 2 ^ k * c' := by
      push_cast at hc'
      linear_combination -hc'
    refine ⟨f (c' • m) - c' • f m, ?_⟩
    rw [hc, add_smul, add_smul, map_add, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      map_nsmul, mul_smul, mul_smul, two_pow_smul_eq_nsmul, two_pow_smul_eq_nsmul, map_nsmul,
      two_pow_smul_eq_nsmul, smul_sub]
    abel
  exact sub_eq_zero.1 key

/-- `ℤ₂²` is `2`-adically separated. PROVED. -/
theorem twoSeparated_V2 : TwoSeparated V2 := by
  intro y hy
  funext j
  by_contra hj
  obtain ⟨y', hy'⟩ := hy ((y j).valuation + 1)
  have hyj : y j = (2 : ℤ_[2]) ^ ((y j).valuation + 1) * y' j := congrFun hy' j
  have hmem : y j ∈ Ideal.span {(2 : ℤ_[2]) ^ ((y j).valuation + 1)} :=
    Ideal.mem_span_singleton'.2 ⟨y' j, by rw [mul_comm]; exact hyj.symm⟩
  have := (PadicInt.mem_span_pow_iff_le_valuation (y j) hj _).1 (by exact_mod_cast hmem)
  omega

/-- A nonzero `ℤ₂`-multiple of a non-torsion element is not `ℤ`-torsion. PROVED. -/
theorem eq_zero_of_smul_mem_torsion {H : Type*} [AddCommGroup H] [Module ℤ_[2] H] {z : H}
    (hz : z ∉ Submodule.torsion ℤ H) {c : ℤ_[2]} (hc : c • z ∈ Submodule.torsion ℤ H) :
    c = 0 := by
  by_contra hc0
  obtain ⟨⟨n, hn⟩, hnz⟩ := (Submodule.mem_torsion_iff _).1 hc
  have hn0 : (n : ℤ_[2]) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)
  change n • c • z = 0 at hnz
  rw [← Int.cast_smul_eq_zsmul ℤ_[2], smul_smul] at hnz
  have hm : (n : ℤ_[2]) * c ≠ 0 := mul_ne_zero hn0 hc0
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[2]ˣ, (n : ℤ_[2]) * c = u * (2 : ℤ_[2]) ^ ((n : ℤ_[2]) * c).valuation :=
    ⟨_, by simpa using PadicInt.unitCoeff_spec hm⟩
  rw [hu, mul_smul] at hnz
  have h2 : (2 : ℤ_[2]) ^ ((n : ℤ_[2]) * c).valuation • z = 0 := by
    have := congrArg (fun y => (↑u⁻¹ : ℤ_[2]) • y) hnz
    simpa [smul_smul] using this
  apply hz
  refine (Submodule.mem_torsion_iff _).2 ⟨⟨(2 : ℤ) ^ ((n : ℤ_[2]) * c).valuation,
    mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  change ((2 : ℤ) ^ ((n : ℤ_[2]) * c).valuation) • z = 0
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]]
  push_cast
  exact h2

/-- Additive maps send `ℤ`-torsion to `ℤ`-torsion. -/
theorem map_mem_torsion {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) {p : A}
    (hp : p ∈ Submodule.torsion ℤ A) : f p ∈ Submodule.torsion ℤ B := by
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).1 hp
  refine (Submodule.mem_torsion_iff _).2 ⟨n, ?_⟩
  change (n : ℤ) • f p = 0
  rw [← map_zsmul]
  change f ((n : ℤ) • p) = 0 at *
  rw [show (n : ℤ) • p = 0 from hn, map_zero]

/-- The torsion of the torsion is the torsion. -/
theorem mem_torsion_of_zsmul {A : Type*} [AddCommGroup A] {p : A} {n : ℤ} (hn : n ≠ 0)
    (hp : n • p ∈ Submodule.torsion ℤ A) : p ∈ Submodule.torsion ℤ A := by
  obtain ⟨⟨m, hm⟩, hmp⟩ := (Submodule.mem_torsion_iff _).1 hp
  refine (Submodule.mem_torsion_iff _).2
    ⟨⟨m * n, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero hm) hn)⟩, ?_⟩
  change (m * n) • p = 0
  rw [mul_smul]; exact hmp

/-- A frame `(u, w)` of `ℤ₂²` without `ℤ₂`-relations has `det(u, w) ≠ 0`. PROVED. -/
theorem det_ne_zero_of_indep {u w : V2}
    (h : ∀ c c' : ℤ_[2], c • u = c' • w → c = 0 ∧ c' = 0) : u 0 * w 1 - w 0 * u 1 ≠ 0 := by
  intro hd
  obtain ⟨hw1, hu1⟩ := h (w 1) (u 1) (by
    funext i; fin_cases i
    · show w 1 * u 0 = u 1 * w 0
      linear_combination hd
    · show w 1 * u 1 = u 1 * w 1
      ring)
  obtain ⟨hw0, hu0⟩ := h (w 0) (u 0) (by
    funext i; fin_cases i
    · show w 0 * u 0 = u 0 * w 0
      ring
    · show w 0 * u 1 = u 0 * w 1
      linear_combination -hd)
  have := (h 1 0 (by
    funext i; fin_cases i
    · show 1 * u 0 = 0 * w 0
      rw [hu0]; ring
    · show 1 * u 1 = 0 * w 1
      rw [hu1]; ring)).1
  exact one_ne_zero this

end Auto


/-! ### The genuine central objects -/

section Genuine

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths

/-- **`lim_i H^q(G, M_{k,i})` is `2`-adically separated**: `2^i` kills the precision-`i`
component. PROVED. -/
theorem twoSeparated_precLim {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : IwTower G) (q k : ℕ) : TwoSeparated (precLim T q k) := by
  intro y hy
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨y', hy'⟩ := hy i
  show (y : ∀ j, T.H q k j) i = 0
  rw [hy', two_pow_smul_eq_nsmul, AddSubmonoidClass.coe_nsmul, Pi.smul_apply]
  exact two_pow_nsmul_towerH T q k i _

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **A finite free model of the central positive complex `C_h⁺` over `ℤ₂`, in Smith form.**
The model is the complex
`ℤ₂^σ --(diag e; 0; 0)--> ℤ₂^σ ⊕ ℤ₂² ⊕ ℤ₂^ρ --(0 | 0 | diag d)--> ℤ₂^ρ` (degrees `0, 1, 2`, zero
elsewhere) with nonzero Smith entries `e`, `d`; its cohomology is `SmithH1 e` in degree one,
`SmithH2 d` in degree two and zero elsewhere. The identification required is an additive
isomorphism of these with the genuine `H¹(C_h⁺) = PosH 1` and `H²(C_h⁺) = PosH 2`
(`ℤ₂`-linearity is automatic on what is used, see `map_smul_of_separated`). Existence of such
a model (perfection of `C_h⁺` over `ℤ₂` plus the elementary divisor theorem) is the gap
`CentralPosModelExists`. -/
structure CentralPosModel (σ ρ : Type) [Fintype σ] [Fintype ρ] where
  /-- Smith entries of the degree-zero differential. -/
  e : σ → ℤ_[2]
  /-- Smith entries of the degree-one differential onto degree two. -/
  d : ρ → ℤ_[2]
  he : ∀ s, e s ≠ 0
  hd : ∀ i, d i ≠ 0
  /-- `H¹` of the model is `H¹(C_h⁺)`. -/
  iso1 : SmithH1 e ≃+ PosH E fam hN x 1
  /-- `H²` of the model is `H²(C_h⁺)`. -/
  iso2 : SmithH2 d ≃+ PosH E fam hN x 2

variable {E fam hN x} {σ ρ : Type} [Fintype σ] [Fintype ρ]

/-- A cocycle representative of a class of the Smith model (any one: the torsion coordinate
does not depend on it, `frameTorsion_eq`). -/
def liftCoc (e : σ → ℤ_[2]) (h : SmithH1 e) : Coc1 σ := (cls_surjective e h).choose

omit [Fintype σ] in
theorem cls_liftCoc (e : σ → ℤ_[2]) (h : SmithH1 e) : cls e (liftCoc e h) = h :=
  (cls_surjective e h).choose_spec

/-- **The genuine central determinant valuation**: for classes `a, w ∈ H¹(C_h⁺)`, the
`2`-adic valuation of the torsion coordinate of the model `M` augmented by the frame `(a, w)`
(the coordinate of `a ∧ w` against the inverse determinant basis of `M`, tex 7567–7583). -/
def vuCentral [DecidableEq σ] [DecidableEq ρ] (M : CentralPosModel E fam hN x σ ρ) (a w : PosH E fam hN x 1) : ℤ :=
  (frameTorsion M.e M.d (liftCoc M.e (M.iso1.symm a)) (liftCoc M.e (M.iso1.symm w))).valuation

/-- The free part `H¹(C_h⁺) → H¹/H¹_tors = ℤ₂²` given by the model. -/
def piM (M : CentralPosModel E fam hN x σ ρ) : PosH E fam hN x 1 →+ V2 :=
  (LinearMap.snd ℤ ((s : σ) → Zq (M.e s)) V2).toAddMonoidHom.comp M.iso1.symm.toAddMonoidHom

theorem piM_iso_cls (M : CentralPosModel E fam hN x σ ρ) (f : Coc1 σ) :
    piM M (M.iso1 (cls M.e f)) = f.2 := by
  simp [piM]

theorem piM_eq_zero_iff (M : CentralPosModel E fam hN x σ ρ) (p : PosH E fam hN x 1) :
    piM M p = 0 ↔ p ∈ Submodule.torsion ℤ (PosH E fam hN x 1) := by
  have h1 : p ∈ Submodule.torsion ℤ (PosH E fam hN x 1) ↔
      M.iso1.symm p ∈ Submodule.torsion ℤ (SmithH1 M.e) := by
    constructor
    · intro hp; exact map_mem_torsion M.iso1.symm.toAddMonoidHom hp
    · intro hp
      have := map_mem_torsion M.iso1.toAddMonoidHom hp
      simpa using this
  rw [h1, torsion_SmithH1 M.e M.he, LinearMap.mem_ker]
  rfl

theorem piM_surjective (M : CentralPosModel E fam hN x σ ρ) : Function.Surjective (piM M) := by
  intro v
  refine ⟨M.iso1 (0, v), ?_⟩
  simp [piM]

/-- `p₀ = Σ_s v₂(e_s)`. PROVED. -/
theorem p₀_eq (M : CentralPosModel E fam hN x σ ρ) :
    p₀ E fam hN x = ((∑ s, (M.e s).valuation : ℕ) : ℕ∞) := by
  exact (ZInQ.Manuscript.MsAppELengths.length_torsion_congr M.iso1.symm.toIntLinearEquiv).trans
    (length_torsion_SmithH1 M.e M.he)

/-- `ℓ H²(C_h⁺) = Σ_i v₂(d_i)`. PROVED. -/
theorem lenH2pos_eq (M : CentralPosModel E fam hN x σ ρ) :
    lenH2pos E fam hN x = ((∑ i, (M.d i).valuation : ℕ) : ℕ∞) := by
  exact M.iso2.symm.toIntLinearEquiv.length_eq.trans (length_SmithH2 M.d M.hd)

theorem mem_satur_iff {A : Type*} [AddCommGroup A] (S : Submodule ℤ A) (v : A) :
    v ∈ satur S ↔ ∃ n : ℤ, n ≠ 0 ∧ n • v ∈ S := by
  rw [Submodule.mem_comap, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨⟨n, hn⟩, h⟩
    refine ⟨n, nonZeroDivisors.ne_zero hn, ?_⟩
    change n • S.mkQ v = 0 at h
    rwa [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  · rintro ⟨n, hn, h⟩
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    change n • S.mkQ v = 0
    rwa [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-! #### The central computation -/

section Central

variable (P : PosConeOne E fam hN x) (M : CentralPosModel E fam hN x σ ρ)

/-- The cocycle map `Z¹(model) → H¹(C_h⁺) → H¹(ℚ_S, T)`; it is `ℤ₂`-linear. -/
def phiC : Coc1 σ →+ HGlob E fam hN x 1 :=
  P.b.comp (M.iso1.toAddMonoidHom.comp (cls M.e).toAddMonoidHom)

theorem phiC_smul (c : ℤ_[2]) (f : Coc1 σ) : phiC P M (c • f) = c • phiC P M f :=
  map_smul_of_separated (twoSeparated_precLim _ 1 0) (phiC P M) c f

theorem piM_a_smul (c : ℤ_[2]) (s : HReal E fam hN x 0) :
    piM M (P.a (c • s)) = c • piM M (P.a s) :=
  map_smul_of_separated twoSeparated_V2 ((piM M).comp P.a) c s

variable {P M} {t : HReal E fam hN x 0} {w : PosH E fam hN x 1} {z : HGlob E fam hN x 1}

theorem fst_frame_snd : (liftCoc M.e (M.iso1.symm (P.a t))).2 = piM M (P.a t) := by
  rw [← snd_cls M.e, cls_liftCoc]; rfl

theorem snd_frame_snd : (liftCoc M.e (M.iso1.symm w)).2 = piM M w := by
  rw [← snd_cls M.e, cls_liftCoc]; rfl

theorem phiC_frame_w : phiC P M (liftCoc M.e (M.iso1.symm w)) = P.b w := by
  simp [phiC, cls_liftCoc]

theorem iso_cls_smul_w (c : ℤ_[2]) :
    piM M (M.iso1 (cls M.e (c • liftCoc M.e (M.iso1.symm w)))) = c • piM M w := by
  rw [piM_iso_cls, Prod.smul_snd, snd_frame_snd]

/-- The `ℤ₂`-image of the real line in `H¹/H¹_tors = ℤ₂²` is the line through the image of the
generator. -/
theorem comap_piM_line (ht : Submodule.span ℤ_[2] {t} = ⊤) :
    (line (piM M (P.a t))).comap (piM M).toIntLinearMap =
      LinearMap.range P.a.toIntLinearMap ⊔ Submodule.torsion ℤ (PosH E fam hN x 1) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hp
    have hc' : c • piM M (P.a t) = piM M p := hc
    have h0 : piM M (p - P.a (c • t)) = 0 := by
      rw [map_sub, piM_a_smul, ← hc']; exact sub_self _
    rw [piM_eq_zero_iff] at h0
    have : p = P.a (c • t) + (p - P.a (c • t)) := by abel
    rw [this]
    exact Submodule.add_mem_sup ⟨c • t, rfl⟩ h0
  · refine sup_le ?_ ?_
    · rintro _ ⟨s, rfl⟩
      have hs : s ∈ Submodule.span ℤ_[2] {t} := ht ▸ Submodule.mem_top
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
      show piM M (P.a (c • t)) ∈ line (piM M (P.a t))
      rw [piM_a_smul]
      exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
    · intro p hp
      show piM M p ∈ line (piM M (P.a t))
      rw [(piM_eq_zero_iff M p).2 hp]
      exact Submodule.zero_mem _

/-- **`a_s` through the model**: the saturation index of the real line in `P/P_tors` is the
saturation index of `π(a t)` in `ℤ₂²`. PROVED. -/
theorem aSat_eq (ht : Submodule.span ℤ_[2] {t} = ⊤) :
    aSat P = length ℤ (Submodule.torsion ℤ (V2 ⧸ line (piM M (P.a t)))) := by
  let g : PosH E fam hN x 1 →ₗ[ℤ] V2 ⧸ line (piM M (P.a t)) :=
    (line (piM M (P.a t))).mkQ.comp (piM M).toIntLinearMap
  have hg : Function.Surjective g := (Submodule.mkQ_surjective _).comp (piM_surjective M)
  have hker : LinearMap.ker g =
      LinearMap.range P.a.toIntLinearMap ⊔ Submodule.torsion ℤ (PosH E fam hN x 1) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, comap_piM_line ht]
  exact ZInQ.Manuscript.MsAppELengths.length_torsion_congr
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg))

include P in
theorem t_not_torsion (ht0 : t ≠ 0) : t ∉ Submodule.torsion ℤ (HReal E fam hN x 0) := by
  intro htor
  have h1 := map_mem_torsion P.a htor
  have h2 : P.a t ∈ LinearMap.range P.a.toIntLinearMap ⊓ Submodule.torsion ℤ (PosH E fam hN x 1) :=
    ⟨⟨t, rfl⟩, h1⟩
  rw [P.a_free, Submodule.mem_bot] at h2
  exact ht0 (P.a_inj (h2.trans (map_zero _).symm))

theorem two_smul_eq (z : HGlob E fam hN x 1) : (2 : ℤ_[2]) • z = 2 • z := by
  rw [two_smul, two_nsmul]

/-- **The frame has no `ℤ₂`-relations** in `H¹/H¹_tors`: the real line meets nothing of the
line through `2z`, `z` non-torsion. PROVED. -/
theorem frame_indep (ht0 : t ≠ 0) (hz : z ∉ Submodule.torsion ℤ (HGlob E fam hN x 1))
    (hw : P.b w = 2 • z) (c c' : ℤ_[2]) (hcc : c • piM M (P.a t) = c' • piM M w) :
    c = 0 ∧ c' = 0 := by
  set f₂ := liftCoc M.e (M.iso1.symm w)
  set p := M.iso1 (cls M.e (c' • f₂))
  have hbp : P.b p = (c' * 2) • z := by
    change phiC P M (c' • f₂) = _
    rw [phiC_smul, phiC_frame_w, hw, ← two_smul_eq, smul_smul]
  have hpi : piM M (p - P.a (c • t)) = 0 := by
    rw [map_sub, iso_cls_smul_w, piM_a_smul, hcc, sub_self]
  rw [piM_eq_zero_iff] at hpi
  have hb := map_mem_torsion P.b hpi
  rw [map_sub, P.ab.apply_apply_eq_zero, sub_zero, hbp] at hb
  have hc'2 := eq_zero_of_smul_mem_torsion hz hb
  have hc' : c' = 0 := (mul_eq_zero.1 hc'2).resolve_right two_ne_zero
  refine ⟨?_, hc'⟩
  rw [hc', zero_smul, ← piM_a_smul, piM_eq_zero_iff] at hcc
  have h2 : P.a (c • t) ∈
      LinearMap.range P.a.toIntLinearMap ⊓ Submodule.torsion ℤ (PosH E fam hN x 1) :=
    ⟨⟨c • t, rfl⟩, hcc⟩
  rw [P.a_free, Submodule.mem_bot] at h2
  have hct : c • t = 0 := P.a_inj (h2.trans (map_zero _).symm)
  exact eq_zero_of_smul_mem_torsion (t_not_torsion (P := P) ht0) (hct ▸ Submodule.zero_mem _)

end Central

end Genuine


/-! ### Two length identities in `H¹(ℚ_S, T)` -/

section Index

variable {H : Type*} [AddCommGroup H] [Module ℤ_[2] H]

/-- **The `+1`**: for `z` non-torsion,
`ℓ(H/(ℤ₂·2z + H_tors)) = 1 + ℓ(H/(ℤ₂z + H_tors))`. PROVED. -/
theorem length_quot_two_smul {z : H} (hz : z ∉ Submodule.torsion ℤ H) :
    length ℤ (H ⧸ (line ((2 : ℤ_[2]) • z) ⊔ Submodule.torsion ℤ H)) =
      1 + length ℤ (H ⧸ (line z ⊔ Submodule.torsion ℤ H)) := by
  set T := Submodule.torsion ℤ H
  have hle : line ((2 : ℤ_[2]) • z) ⊔ T ≤ line z ⊔ T := by
    refine sup_le_sup_right ?_ T
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact Submodule.mem_span_singleton.2 ⟨c * 2, by rw [mul_smul]⟩
  let f : Zq 2 →ₗ[ℤ] H ⧸ (line ((2 : ℤ_[2]) • z) ⊔ T) :=
    Submodule.mapQ _ _ ((LinearMap.toSpanSingleton ℤ_[2] H z).restrictScalars ℤ) (by
      intro r hr
      obtain ⟨c, rfl⟩ := mem_restrict_span.1 hr
      refine Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨c, ?_⟩)
      simp [mul_smul])
  let g : H ⧸ (line ((2 : ℤ_[2]) • z) ⊔ T) →ₗ[ℤ] H ⧸ (line z ⊔ T) :=
    Submodule.mapQ _ _ LinearMap.id hle
  have hf : ∀ r : ℤ_[2], f (Submodule.Quotient.mk r) = Submodule.Quotient.mk (r • z) :=
    fun _ => rfl
  have hg : ∀ h : H, g (Submodule.Quotient.mk h) = Submodule.Quotient.mk h := fun _ => rfl
  rw [← length_Zq_two]
  refine length_eq_add_of_exact f g ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, hf, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hq
    obtain ⟨y, hy, τ, hτ, hsum⟩ := hq
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h1 : (r - c * 2) • z ∈ T := by
      rw [sub_smul, mul_smul, ← hsum]; simpa using hτ
    have h2 := eq_zero_of_smul_mem_torsion hz h1
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact mem_restrict_span.2 ⟨c, by rw [sub_eq_zero] at h2; rw [h2]⟩
  · intro q
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk h, rfl⟩
  · intro q
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro hq
      rw [hg, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hq
      obtain ⟨y, hy, τ, hτ, rfl⟩ := hq
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine ⟨Submodule.Quotient.mk r, ?_⟩
      rw [hf, Submodule.Quotient.eq]
      exact Submodule.mem_sup_right (by simpa using Submodule.neg_mem _ hτ)
    · rintro ⟨q', hq'⟩
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      rw [← hq', hf, hg, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨r, rfl⟩)

omit [Module ℤ_[2] H] in
/-- **Cokernel splitting along the image of `b`**: for `b : A → H`, `T ≤ Y ≤ b(A) + T`,
`ℓ(H/Y) = ℓ(image of A in H/Y) + ℓ(H/(b(A) + T))`. PROVED. -/
theorem length_quot_range_split {A : Type*} [AddCommGroup A] (b : A →ₗ[ℤ] H)
    (T Y : Submodule ℤ H) (hT : T ≤ Y) (hY : Y ≤ LinearMap.range b ⊔ T) :
    length ℤ (H ⧸ Y) = length ℤ (LinearMap.range (Y.mkQ ∘ₗ b)) +
      length ℤ (H ⧸ (LinearMap.range b ⊔ T)) := by
  let g : H ⧸ Y →ₗ[ℤ] H ⧸ (LinearMap.range b ⊔ T) := Submodule.mapQ _ _ LinearMap.id hY
  have hg : ∀ h : H, g (Submodule.Quotient.mk h) = Submodule.Quotient.mk h := fun _ => rfl
  refine length_eq_add_of_exact (LinearMap.range (Y.mkQ ∘ₗ b)).subtype g
    (Submodule.injective_subtype _) ?_ ?_
  · intro q
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk h, rfl⟩
  · intro q
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro hq
      rw [hg, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hq
      obtain ⟨y, ⟨p, rfl⟩, τ, hτ, rfl⟩ := hq
      refine ⟨⟨Y.mkQ (b p), ⟨p, rfl⟩⟩, ?_⟩
      change Submodule.Quotient.mk (b p) = Submodule.Quotient.mk (b p + τ)
      rw [Submodule.Quotient.eq]
      exact hT (by simpa using Submodule.neg_mem _ hτ)
    · rintro ⟨⟨_, ⟨p, rfl⟩⟩, hq'⟩
      change Y.mkQ (b p) = _ at hq'
      rw [← hq', Submodule.mkQ_apply, hg, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left ⟨p, rfl⟩

end Index

/-! ### The leaf on the genuine objects -/

section Leaf

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} {σ ρ : Type} [Fintype σ] [Fintype ρ]
  {P : PosConeOne E fam hN x} {M : CentralPosModel E fam hN x σ ρ}
  {t : HReal E fam hN x 0} {w : PosH E fam hN x 1} {z : HGlob E fam hN x 1}

theorem b_iso_cls_smul (hw : P.b w = 2 • z) (c : ℤ_[2]) :
    P.b (M.iso1 (cls M.e (c • liftCoc M.e (M.iso1.symm w)))) = c • ((2 : ℤ_[2]) • z) := by
  change phiC P M (c • _) = _
  rw [phiC_smul, phiC_frame_w, hw, two_smul_eq]

/-- **The index of `w̄` modulo the saturated real line, transported to `H¹(ℚ_S, T)`**: the
preimage of `sat(ℤ₂π(a t)) + ℤ₂π(w)` in `P` is the preimage under `b` of `ℤ₂·2z + H¹_tors`.
PROVED. -/
theorem comap_piM_satur (ht : Submodule.span ℤ_[2] {t} = ⊤) (hw : P.b w = 2 • z) :
    (satur (line (piM M (P.a t))) ⊔ line (piM M w)).comap (piM M).toIntLinearMap =
      (line ((2 : ℤ_[2]) • z) ⊔ Submodule.torsion ℤ (HGlob E fam hN x 1)).comap
        P.b.toIntLinearMap := by
  set f₂ := liftCoc M.e (M.iso1.symm w)
  apply le_antisymm
  · intro p hp
    simp only [Submodule.mem_comap, AddMonoidHom.coe_toIntLinearMap] at hp ⊢
    obtain ⟨s', hs', v, hv, hsum⟩ := Submodule.mem_sup.1 hp
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hv
    set p₂ := M.iso1 (cls M.e (c' • f₂))
    have hp₁ : piM M (p - p₂) = s' := by
      rw [map_sub, iso_cls_smul_w, ← hsum, add_sub_cancel_right]
    obtain ⟨n, hn, hns⟩ := (mem_satur_iff _ _).1 hs'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hns
    have h0 : piM M (n • (p - p₂) - P.a (c • t)) = 0 := by
      rw [map_sub, map_zsmul, hp₁, piM_a_smul, hc, sub_self]
    rw [piM_eq_zero_iff] at h0
    have hb := map_mem_torsion P.b h0
    rw [map_sub, P.ab.apply_apply_eq_zero, sub_zero, map_zsmul] at hb
    have hb₁ := mem_torsion_of_zsmul hn hb
    have : P.b p = P.b p₂ + P.b (p - p₂) := by rw [map_sub]; abel
    rw [this, b_iso_cls_smul hw]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨c', rfl⟩) hb₁
  · intro p hp
    simp only [Submodule.mem_comap, AddMonoidHom.coe_toIntLinearMap] at hp ⊢
    obtain ⟨y, hy, τ, hτ, hsum⟩ := Submodule.mem_sup.1 hp
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    set p₂ := M.iso1 (cls M.e (c • f₂))
    have hbτ : P.b (p - p₂) = τ := by
      rw [map_sub, b_iso_cls_smul hw, ← hsum, add_sub_cancel_left]
    obtain ⟨⟨n, hn⟩, hnτ⟩ := (Submodule.mem_torsion_iff _).1 hτ
    change n • τ = 0 at hnτ
    have hker : P.b (n • (p - p₂)) = 0 := by rw [map_zsmul, hbτ, hnτ]
    obtain ⟨s, hs⟩ := (P.ab _).1 hker
    have hst : s ∈ Submodule.span ℤ_[2] {t} := ht ▸ Submodule.mem_top
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.1 hst
    have hsat : piM M (p - p₂) ∈ satur (line (piM M (P.a t))) := by
      refine (mem_satur_iff _ _).2 ⟨n, nonZeroDivisors.ne_zero hn, ?_⟩
      rw [← map_zsmul, ← hs, piM_a_smul]
      exact Submodule.mem_span_singleton.2 ⟨c₀, rfl⟩
    have : piM M p = piM M (p - p₂) + c • piM M w := by
      rw [← iso_cls_smul_w, map_sub, sub_add_cancel]
    rw [this]
    exact Submodule.add_mem_sup hsat (Submodule.mem_span_singleton.2 ⟨c, rfl⟩)

/-- **The index `idx`**: `ℓ(ℤ₂²/(sat(ℤ₂π(a t)) + ℤ₂π(w)))` is the length of the image of
`P` in `H¹/(ℤ₂·2z + H¹_tors)`. PROVED. -/
theorem length_idx (ht : Submodule.span ℤ_[2] {t} = ⊤) (hw : P.b w = 2 • z) :
    length ℤ (V2 ⧸ (satur (line (piM M (P.a t))) ⊔ line (piM M w))) =
      length ℤ (LinearMap.range
        ((line ((2 : ℤ_[2]) • z) ⊔ Submodule.torsion ℤ (HGlob E fam hN x 1)).mkQ ∘ₗ
          P.b.toIntLinearMap)) := by
  set X := satur (line (piM M (P.a t))) ⊔ line (piM M w)
  set Y := line ((2 : ℤ_[2]) • z) ⊔ Submodule.torsion ℤ (HGlob E fam hN x 1)
  let g : PosH E fam hN x 1 →ₗ[ℤ] V2 ⧸ X := X.mkQ.comp (piM M).toIntLinearMap
  have hg : Function.Surjective g := (Submodule.mkQ_surjective _).comp (piM_surjective M)
  have hker : LinearMap.ker g = LinearMap.ker (Y.mkQ ∘ₗ P.b.toIntLinearMap) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, LinearMap.ker_comp, Submodule.ker_mkQ,
      comap_piM_satur ht hw]
  rw [← (g.quotKerEquivOfSurjective hg).length_eq,
    (Submodule.quotEquivOfEq _ _ hker).length_eq, (LinearMap.quotKerEquivRange _).length_eq]

end Leaf


/-! ### The headline -/

section Headline

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} {σ ρ : Type} [Fintype σ] [Fintype ρ]

/-- **The index of `w̄` modulo the saturated real line** (tex 7653, 7748–7750; PROVED): in
`H¹(C_h⁺)/H¹(C_h⁺)_tors = ℤ₂²`, `ℓ(ℤ₂²/(sat(ℤ₂ā) + ℤ₂w̄)) = 1 + v_free(z) − m` for a lift `w`
of `2z`, `z` non-torsion with finite free index. -/
theorem idx_central (P : PosConeOne E fam hN x) (M : CentralPosModel E fam hN x σ ρ)
    {t : HReal E fam hN x 0} (ht : Submodule.span ℤ_[2] {t} = ⊤)
    {z : HGlob E fam hN x 1} (hz : z ∉ Submodule.torsion ℤ (HGlob E fam hN x 1))
    (hfin : length ℤ (HGlob E fam hN x 1 ⧸
      ((Submodule.span ℤ_[2] {z}).restrictScalars ℤ ⊔
        Submodule.torsion ℤ (HGlob E fam hN x 1))) ≠ ⊤)
    {w : PosH E fam hN x 1} (hw : P.b w = 2 • z) :
    ((length ℤ (V2 ⧸ (satur (line (piM M (P.a t))) ⊔ line (piM M w)))).toNat : ℤ) =
      1 + (vfree z : ℤ) - (mK E fam hN x).toNat := by
  rw [length_idx ht hw]
  set T := Submodule.torsion ℤ (HGlob E fam hN x 1)
  set Y := line ((2 : ℤ_[2]) • z) ⊔ T
  have hY : Y ≤ LinearMap.range P.b.toIntLinearMap ⊔ T := by
    refine sup_le_sup_right ?_ T
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨_, b_iso_cls_smul (M := M) hw c⟩
  have hF := length_quot_range_split P.b.toIntLinearMap T Y le_sup_right hY
  rw [P.b_range] at hF
  have hG := length_quot_two_smul hz
  set I := length ℤ (LinearMap.range (Y.mkQ ∘ₗ P.b.toIntLinearMap))
  set m := mK E fam hN x
  set L := length ℤ (HGlob E fam hN x 1 ⧸ (line z ⊔ T))
  have hIm : I + m = 1 + L := hF.symm.trans hG
  have hne : I + m ≠ ⊤ := by
    rw [hIm]; exact WithTop.add_ne_top.2 ⟨ENat.one_ne_top, hfin⟩
  obtain ⟨hI, hm⟩ := WithTop.add_ne_top.1 hne
  have key := congrArg ENat.toNat hIm
  rw [ENat.toNat_add hI hm, ENat.toNat_add ENat.one_ne_top hfin, ENat.toNat_one] at key
  have hvf : (vfree z : ℤ) = (L.toNat : ℤ) := rfl
  have key' : (I.toNat : ℤ) + (m.toNat : ℤ) = 1 + (L.toNat : ℤ) := by exact_mod_cast key
  rw [hvf]
  linarith

/-- **`WedgeDeterminantContribution` for the genuine determinant valuation** (manuscript
(E.4)/(E.4a) at the centre, tex 7653–7658, 7746–7750; PROVED). Let `P : 0 → T⁺ → H¹(C_h⁺) → K → 0`
be the positive cone, `M` a finite free model of `C_h⁺` over `ℤ₂`, `t` a generator of the real
invariant lattice `T⁺ = H⁰(ℝ, T)`, `z ∈ H¹(ℚ_S, T)` non-torsion with finite free index, and
`w ∈ H¹(C_h⁺)` a lift of `2z` (`b(w) = 2z`). Then the valuation `vuCentral M (a t) w` of the
coordinate of `a ∧ w` on the inverse determinant line of `M` is
`(a_s + 1 + v_free(z) − m) + (p₀ − ℓH²(C_h⁺))`. -/
theorem wedgeDeterminantContribution_of_model [DecidableEq σ] [DecidableEq ρ]
    (P : PosConeOne E fam hN x) (M : CentralPosModel E fam hN x σ ρ)
    {t : HReal E fam hN x 0} (ht : Submodule.span ℤ_[2] {t} = ⊤) (ht0 : t ≠ 0)
    {z : HGlob E fam hN x 1} (hz : z ∉ Submodule.torsion ℤ (HGlob E fam hN x 1))
    (hfin : length ℤ (HGlob E fam hN x 1 ⧸
      ((Submodule.span ℤ_[2] {z}).restrictScalars ℤ ⊔
        Submodule.torsion ℤ (HGlob E fam hN x 1))) ≠ ⊤)
    {w : PosH E fam hN x 1} (hw : P.b w = 2 • z) :
    WedgeDeterminantContribution P (vuCentral M (P.a t) w) (vfree z) := by
  set f₁ := liftCoc M.e (M.iso1.symm (P.a t)) with hf₁
  set f₂ := liftCoc M.e (M.iso1.symm w) with hf₂
  have hΔ : frameDet f₁ f₂ ≠ 0 := by
    have := det_ne_zero_of_indep (frame_indep (P := P) (M := M) ht0 hz hw)
    rw [frameDet, fst_frame_snd, snd_frame_snd]
    exact this
  have hv := dvr_determinant_decomp M.e M.d M.he M.hd f₁ f₂ hΔ
  rw [fst_frame_snd, snd_frame_snd, ← aSat_eq ht, idx_central P M ht hz hfin hw,
    length_torsion_SmithH1 M.e M.he, ← p₀_eq M, length_SmithH2 M.d M.hd, ← lenH2pos_eq M] at hv
  rw [WedgeDeterminantContribution, show vuCentral M (P.a t) w =
    (frameTorsion M.e M.d f₁ f₂).valuation from rfl, hv]
  ring

/-- **The leaf for the constructed positive cone** `posConeOne` (PROVED from the model). -/
theorem wedgeDeterminantContribution_posConeOne [DecidableEq σ] [DecidableEq ρ] [E.IsElliptic]
    (hM : MilneADTI415All (familyPlaces fam)) [Finite (H0Dloc E fam hN x placeTwo)]
    (M : CentralPosModel E fam hN x σ ρ)
    {t : HReal E fam hN x 0} (ht : Submodule.span ℤ_[2] {t} = ⊤) (ht0 : t ≠ 0)
    {z : HGlob E fam hN x 1} (hz : z ∉ Submodule.torsion ℤ (HGlob E fam hN x 1))
    (hfin : length ℤ (HGlob E fam hN x 1 ⧸
      ((Submodule.span ℤ_[2] {z}).restrictScalars ℤ ⊔
        Submodule.torsion ℤ (HGlob E fam hN x 1))) ≠ ⊤)
    {w : PosH E fam hN x 1} (hw : posB E fam hN x w = 2 • z) :
    WedgeDeterminantContribution (posConeOne E fam hN x hM)
      (vuCentral M (posA E fam hN x t) w) (vfree z) :=
  wedgeDeterminantContribution_of_model (posConeOne E fam hN x hM) M ht ht0 hz hfin hw

/-! ### The isolated gaps -/

variable (E fam hN x) in
/-- **Gap (a): a finite free `ℤ₂`-model of the central positive complex.** There is a Smith-form
complex of finite free `ℤ₂`-modules in degrees `0, 1, 2` (`CentralPosModel`) whose degree-one and
degree-two cohomology are additively isomorphic to `H¹(C_h⁺) = PosH 1` and `H²(C_h⁺) = PosH 2`.

What the tree gives: `famTower_posLambdaPerfect` / `posLambdaPerfect_of_tate` (and
`famTower_lambdaGPerfect`) give one bounded complex of finite free `Λ`-modules whose
specialization at every level and precision `(k, i)` is a finite free model of `C⁺_{k,i}` over
`(ℤ/2^i)[Γ_{k+2}]` — for the family tower `famTower`, at finite precision. What is missing:
(1) the same for the constituent tower `primTower` at `k = 0` (its `TowerHyp`, or the passage
from `famTower` through the character `χ_x`); (2) the central collapse of `(ℤ/2^i)[Γ_2]`-models
to `ℤ/2^i`-models (`centralCollapse`); (3) the limit over `i`: for the resulting finite free
`ℤ₂`-complex `F`, `H^q(F) ≅ lim_i H^q(F/2^i) = PosH q` (Mittag-Leffler for finitely generated
`ℤ₂`-modules); (4) vanishing of `H⁰` and `H³` of `C_h⁺` (so the model sits in degrees `0..2`
after cancelling) and the elementary divisor theorem for the differentials. -/
def CentralPosModelExists : Prop :=
  ∃ (σ ρ : Type) (_ : Fintype σ) (_ : Fintype ρ), Nonempty (CentralPosModel E fam hN x σ ρ)

variable (E fam hN x) in
/-- **Gap (c): a generator of the real invariant lattice** (tex 7511–7514): `T⁺ = H⁰(ℝ, T)` is a
nonzero cyclic `ℤ₂`-module. (The tree proves it torsion free, `hReal_zero_torsionFree`; its
rank one is not proved.) -/
def RealInvariantGenerator : Prop :=
  ∃ t : HReal E fam hN x 0, t ≠ 0 ∧ Submodule.span ℤ_[2] {t} = ⊤

variable (E fam hN x) in
/-- **Real `H¹` is killed by two** (tex 7514–7517, `H¹` of the group of order two). Not proved in
the tree; it supplies the lift `w` of `2z`. -/
def RealH1KilledByTwo : Prop := ∀ y : HReal E fam hN x 1, 2 • y = 0

/-- With real `H¹` killed by two, every `2z` lifts to `H¹(C_h⁺)` along the positive cone.
PROVED. -/
theorem exists_lift_two_smul (P : PosConeOne E fam hN x) (h2 : RealH1KilledByTwo E fam hN x)
    (z : HGlob E fam hN x 1) : ∃ w : PosH E fam hN x 1, P.b w = 2 • z := by
  have hK : 2 • z ∈ Kker E fam hN x := by
    rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, map_nsmul]
    exact h2 _
  rw [← P.b_range] at hK
  obtain ⟨w, hw⟩ := hK
  exact ⟨w, hw⟩

/-- **Gap (b): the central value of the family scalar is the determinant valuation**
(tex 7537–7543: "character evaluation and derived central specialization preserve this
equality and its cone maps"). The integer `vu` stands for `v₂ u_h^{ev}(0)`, the valuation of the
character evaluation at `χ_h` of the family scalar `u^{ev}` of (E.4), specialized at `t = 0`;
the claim is that it is the valuation of the coordinate of `a ∧ w` on the inverse determinant
line of the centrally specialized model `M`. The family scalar `u^{ev}` is not constructed in the
tree (it enters `central_calibration` as a free integer), so this is stated for a given `vu`;
proving it needs the construction of `u^{ev}` on the perfect complex over `Λ[G]`, base change
of determinant lines along `Λ[G] → ℤ₂` (character, then `t ↦ 0`), and the compatibility of the
cone maps with this base change (Knudsen–Mumford functoriality of `det`, UNREAD). -/
def CentralScalarIsDeterminant [DecidableEq σ] [DecidableEq ρ]
    (M : CentralPosModel E fam hN x σ ρ) (a w : PosH E fam hN x 1) (vu : ℤ) : Prop :=
  vu = vuCentral M a w

/-- **The leaf from gap (b)** (PROVED from `CentralScalarIsDeterminant` and the model). -/
theorem wedgeDeterminantContribution_of_central [DecidableEq σ] [DecidableEq ρ]
    (P : PosConeOne E fam hN x) (M : CentralPosModel E fam hN x σ ρ)
    {t : HReal E fam hN x 0} (ht : Submodule.span ℤ_[2] {t} = ⊤) (ht0 : t ≠ 0)
    {z : HGlob E fam hN x 1} (hz : z ∉ Submodule.torsion ℤ (HGlob E fam hN x 1))
    (hfin : length ℤ (HGlob E fam hN x 1 ⧸
      ((Submodule.span ℤ_[2] {z}).restrictScalars ℤ ⊔
        Submodule.torsion ℤ (HGlob E fam hN x 1))) ≠ ⊤)
    {w : PosH E fam hN x 1} (hw : P.b w = 2 • z) {vu : ℤ}
    (hvu : CentralScalarIsDeterminant M (P.a t) w vu) :
    WedgeDeterminantContribution P vu (vfree z) := by
  rw [hvu]
  exact wedgeDeterminantContribution_of_model P M ht ht0 hz hfin hw

end Headline

end ZInQ.Manuscript.Ms2AppE
