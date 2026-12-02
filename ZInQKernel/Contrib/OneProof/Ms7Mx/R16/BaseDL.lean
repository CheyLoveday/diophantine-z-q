import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.Basic
import ZInQKernel.Contrib.OneProof.Ms3Eq35.Claims
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.RankBound
import ZInQKernel.Contrib.OneProof.MsEq35.Package

/-!
# The base datum with its functional on the retained limit model

The base datum of the ring-instance step (tex 3837–3862): the retained inner-limit model `X` of the
base complexes, a closed functional on `X` integral after `2^a` (tex 3705–3714, 3864–3870), and the
retained models of the genuine stage complexes `riCx P s`, whose differentials are the projections
of those of `X` ("stage objects are the projections of the limit cochains"; nothing closed is
asserted at a finite stage, tex 3723–3724). The functional is integral in the (2)-adic completion
`S` of the limit ring (tex 3864–3872), not over `Λ`: it has no projection to the finite stages
(`t` is a unit at `(2)` but nilpotent in `Λ / (2^s, t^s)`), and none is asserted.

* `RetainedInstanceDataL` (data): the presentation, the class, the stage retained models (retracts
  of the genuine `riCx P s` with free bases of constant ranks, Euler relation), the limit model
  `X`, the projection ties for `d⁰, d¹, d²`, the functional `lam` on `X` over `S`, integral
  in `O` with `a = 0` (tex 3864–3872), and the fixed multiplier `L` (tex 3071–3075);
* `retained_d_eq_zero_of_limit` (PROVED, no degenerate solution): if a differential of `X`
  vanishes, so does the corresponding differential of every retained stage model; the ties pin `X`;
* `limit_eq_of_ties`, `X_determined` (PROVED): two limit models with the same ties on a cofinal set
  of stages are equal, so `X` is determined by the genuine stage complexes (not a free choice).

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQKernel.OneProof.R16.BaseDL

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Manuscript.RC.Wiring (StageRing RetainedModel matIn)
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Manuscript.MsEq35 (RIPresentation riCx)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (LimClosedFunctional)

/-- The projection of the limit ring to the stage ring `Λ / (2^s, t^s)`. -/
abbrev proj (s : ℕ) : Lambda →+* StageRing s := Ideal.Quotient.mk (stageIdeal s)

/-- **The base datum over the limit model** (tex 3837–3862). For a `Λ`-algebra `S` (the
`(2)`-adic completion where `j⁻¹` exists) with its integral ring `O`, the functional takes values in
`S`, integral in `O` with exponent `a = 0` (tex 3864–3872). Definition (data). -/
structure RetainedInstanceDataL (S : Type) [CommRing S] [Algebra Lambda S] (O : Subring S) {ℓ : ℕ}
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] (W : ZInQ.Manuscript.RC.Wiring.WData ℓ)
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) where
  /-- the presentation -/
  P : RIPresentation ℓ r.h r.k
  /-- decidable equality on the places -/
  dec : (s : ℕ) → DecidableEq (ZInQ.Manuscript.RC.SelmerComplex.Places P.K (P.S₀ s))
  /-- the support text -/
  hS : ZInQ.Contrib.OneProof.Ms3Eq35.RISupportText P
  /-- the ultrafilter of retained stages -/
  U : Ultrafilter ℕ
  /-- it is non-principal -/
  hU : (U : Filter ℕ) ≤ Filter.cofinite
  /-- the class at each stage -/
  x : (s : ℕ) → (riCx P s).X 1
  /-- it is a cocycle -/
  hx : ∀ s, (riCx P s).d 1 2 rfl (x s) = 0
  /-- the retained ranks -/
  a : Fin 4 → ℕ
  /-- the retained stages -/
  G : Set ℕ
  /-- they are positive -/
  hpos : ∀ s ∈ G, 0 < s
  /-- they are `U`-almost all stages -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G
  /-- the residual ranks are constant on them -/
  hrk : ∀ s ∈ G, ∀ j : Fin 4,
    ZInQ.Contrib.OneProof.CommonCoordinateLeaf.resRk (riCx P) s (j : ℕ) = a j
  /-- the Euler relation -/
  euler : a 1 + a 3 = a 0 + a 2
  /-- the retained model of the genuine stage complex -/
  RM : (s : ℕ) → s ∈ G → RetainedModel (riCx P s) (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3))
  /-- the retained limit model -/
  X : FourCx Lambda (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3))
  /-- the stage `d⁰` is the projection of the limit `d⁰` -/
  tie0 : ∀ s (hs : s ∈ G), matIn (RM s hs).b.e0 (RM s hs).b.e1 ((RM s hs).Y.d 0 1 rfl) =
    X.d0.map (proj s)
  /-- the stage `d¹` is the projection of the limit `d¹` -/
  tie1 : ∀ s (hs : s ∈ G), matIn (RM s hs).b.e1 (RM s hs).b.e2 ((RM s hs).Y.d 1 2 rfl) =
    X.d1.map (proj s)
  /-- the stage `d²` is the projection of the limit `d²` -/
  tie2 : ∀ s (hs : s ∈ G), matIn (RM s hs).b.e2 (RM s hs).b.e3 ((RM s hs).Y.d 2 3 rfl) =
    X.d2.map (proj s)
  /-- the closed functional on the limit model, with values in `S`, integral in `O` after `2^a` -/
  lam : LimClosedFunctional S O X
  /-- the normalization `a = 0`: the functional itself is integral in `O` (tex 3864–3872) -/
  ha0 : lam.a = 0
  /-- the fixed multiplier `m₀·C_π·C_bad·2^{2e}` of the classes (tex 3071–3075); its tie to the
  classes `x` is not part of this datum -/
  L : ℕ
  /-- it is positive -/
  hL : 0 < L

namespace RetainedInstanceDataL

variable {S : Type} [CommRing S] [Algebra Lambda S] {O : Subring S} {ℓ : ℕ}
  [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
  {r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W}

/-- A linear map whose matrix in two bases vanishes is zero. -/
theorem eq_zero_of_matIn_eq_zero {A : Type} [CommRing A] {V V' : Type} [AddCommGroup V]
    [Module A V] [AddCommGroup V'] [Module A V'] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (e : V ≃ₗ[A] ι → A) (e' : V' ≃ₗ[A] κ → A) (φ : V →ₗ[A] V') (h : matIn e e' φ = 0) :
    φ = 0 := by
  have h1 : (e' : V' →ₗ[A] κ → A) ∘ₗ φ ∘ₗ (e.symm : (ι → A) →ₗ[A] V) = 0 := by
    have := congrArg Matrix.toLin' h
    simpa [matIn, Matrix.toLin'_toMatrix'] using this
  ext v
  have h2 := congrArg (fun f => f (e v)) h1
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply] at h2
  simpa using congrArg e'.symm h2

/-- **No degenerate limit model** (the ties pin `X` to the genuine stage complexes): if a
differential of `X` vanishes, the corresponding differential of every retained stage model of the
genuine complex vanishes. PROVED. -/
theorem retained_d_eq_zero_of_limit (D : RetainedInstanceDataL S O W r) :
    (D.X.d0 = 0 → ∀ s (hs : s ∈ D.G), (D.RM s hs).Y.d 0 1 rfl = 0) ∧
    (D.X.d1 = 0 → ∀ s (hs : s ∈ D.G), (D.RM s hs).Y.d 1 2 rfl = 0) ∧
    (D.X.d2 = 0 → ∀ s (hs : s ∈ D.G), (D.RM s hs).Y.d 2 3 rfl = 0) := by
  refine ⟨fun h0 s hs => ?_, fun h1 s hs => ?_, fun h2 s hs => ?_⟩
  · exact eq_zero_of_matIn_eq_zero _ _ _ (by rw [D.tie0 s hs, h0, Matrix.map_zero _ (map_zero _)])
  · exact eq_zero_of_matIn_eq_zero _ _ _ (by rw [D.tie1 s hs, h1, Matrix.map_zero _ (map_zero _)])
  · exact eq_zero_of_matIn_eq_zero _ _ _ (by rw [D.tie2 s hs, h2, Matrix.map_zero _ (map_zero _)])

end RetainedInstanceDataL

/-! ### The limit model is determined by the stages -/

/-- A power series over `ℤ₂` lying in `(2^s, t^s)` for arbitrarily large `s` is zero. PROVED. -/
theorem eq_zero_of_mem_stageIdeal (f : Lambda) (G : Set ℕ) (hG : ∀ n : ℕ, ∃ s ∈ G, n ≤ s)
    (hf : ∀ s ∈ G, f ∈ stageIdeal s) : f = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [map_zero]
  -- the `n`-th coefficient is divisible by `2^s` for every large `s ∈ G`
  have hdvd : ∀ m : ℕ, (2 : ℤ_[2]) ^ m ∣ PowerSeries.coeff n f := by
    intro m
    obtain ⟨s, hsG, hs⟩ := hG (max m (n + 1))
    have hfs := hf s hsG
    rw [stageIdeal, Ideal.mem_span_pair] at hfs
    obtain ⟨u, v, huv⟩ := hfs
    have hc := congrArg (PowerSeries.coeff n) huv
    rw [map_add, PowerSeries.coeff_mul_X_pow'] at hc
    simp only [show ¬ s ≤ n from by omega, ↓reduceIte, add_zero] at hc
    have h2 : (2 : PowerSeries ℤ_[2]) ^ s = PowerSeries.C ((2 : ℤ_[2]) ^ s) := by
      rw [map_pow, map_ofNat]
    rw [h2, mul_comm, PowerSeries.coeff_C_mul] at hc
    rw [← hc]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 (le_trans (le_max_left _ _) hs)) _
  by_contra hne
  have hmem : PowerSeries.coeff n f ∈
      Ideal.span {((2 : ℕ) : ℤ_[2]) ^ ((PowerSeries.coeff n f).valuation + 1)} := by
    rw [Ideal.mem_span_singleton, Nat.cast_ofNat]
    exact hdvd _
  have := (PadicInt.mem_span_pow_iff_le_valuation _ hne _).mp hmem
  omega

/-- **The limit model is determined by the genuine stage complexes**: two limit models whose
projections agree with the same stage matrices on a cofinal set of stages are equal. PROVED. -/
theorem limit_eq_of_ties {ι0 ι1 ι2 ι3 : Type} [Fintype ι1] [Fintype ι2]
    (X X' : FourCx Lambda ι0 ι1 ι2 ι3) (G : Set ℕ) (hG : ∀ n : ℕ, ∃ s ∈ G, n ≤ s)
    (h0 : ∀ s ∈ G, X.d0.map (proj s) = X'.d0.map (proj s))
    (h1 : ∀ s ∈ G, X.d1.map (proj s) = X'.d1.map (proj s))
    (h2 : ∀ s ∈ G, X.d2.map (proj s) = X'.d2.map (proj s)) :
    X.d0 = X'.d0 ∧ X.d1 = X'.d1 ∧ X.d2 = X'.d2 := by
  have key : ∀ f g : Lambda, (∀ s ∈ G, proj s f = proj s g) → f = g := by
    intro f g hfg
    rw [← sub_eq_zero]
    refine eq_zero_of_mem_stageIdeal _ G hG fun s hs => ?_
    rw [← Ideal.Quotient.eq]
    exact hfg s hs
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.ext fun i j => key _ _ fun s hs => congrFun (congrFun (h0 s hs) i) j
  · exact Matrix.ext fun i j => key _ _ fun s hs => congrFun (congrFun (h1 s hs) i) j
  · exact Matrix.ext fun i j => key _ _ fun s hs => congrFun (congrFun (h2 s hs) i) j

namespace RetainedInstanceDataL

variable {S : Type} [CommRing S] [Algebra Lambda S] {O : Subring S} {ℓ : ℕ}
  [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
  {r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W}

/-- The retained stages are cofinal (they are `U`-almost all stages, `U` non-principal). -/
theorem G_cofinal (D : RetainedInstanceDataL S O W r) : ∀ n : ℕ, ∃ s ∈ D.G, n ≤ s := by
  intro n
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  have hsub : D.G ⊆ Set.Iio n := fun s hs => h s hs
  have hfin : (Set.Iio n : Set ℕ) ∈ (D.U : Filter ℕ) := Filter.mem_of_superset D.hG hsub
  have hcof : (Set.Iio n : Set ℕ)ᶜ ∈ (D.U : Filter ℕ) :=
    D.hU (Filter.mem_cofinite.mpr (by simp))
  have h3 := Filter.inter_mem hfin hcof
  rw [Set.inter_compl_self] at h3
  exact D.U.neBot.ne (Filter.empty_mem_iff_bot.mp h3)

/-- **The limit model of the datum is the only one with its ties**: any four-term complex over `Λ`
whose projections are the matrices of the genuine retained stage models equals `X`. PROVED. -/
theorem X_determined (D : RetainedInstanceDataL S O W r)
    (X' : FourCx Lambda (Fin (D.a 0)) (Fin (D.a 1)) (Fin (D.a 2)) (Fin (D.a 3)))
    (h0 : ∀ s (hs : s ∈ D.G), matIn (D.RM s hs).b.e0 (D.RM s hs).b.e1
      ((D.RM s hs).Y.d 0 1 rfl) = X'.d0.map (proj s))
    (h1 : ∀ s (hs : s ∈ D.G), matIn (D.RM s hs).b.e1 (D.RM s hs).b.e2
      ((D.RM s hs).Y.d 1 2 rfl) = X'.d1.map (proj s))
    (h2 : ∀ s (hs : s ∈ D.G), matIn (D.RM s hs).b.e2 (D.RM s hs).b.e3
      ((D.RM s hs).Y.d 2 3 rfl) = X'.d2.map (proj s)) :
    X'.d0 = D.X.d0 ∧ X'.d1 = D.X.d1 ∧ X'.d2 = D.X.d2 :=
  limit_eq_of_ties X' D.X D.G D.G_cofinal
    (fun s hs => (h0 s hs).symm.trans (D.tie0 s hs))
    (fun s hs => (h1 s hs).symm.trans (D.tie1 s hs))
    (fun s hs => (h2 s hs).symm.trans (D.tie2 s hs))

end RetainedInstanceDataL

end ZInQKernel.OneProof.R16.BaseDL
