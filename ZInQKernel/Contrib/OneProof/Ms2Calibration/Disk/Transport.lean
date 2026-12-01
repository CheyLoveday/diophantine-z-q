import ZInQKernel.Contrib.RC53Assist.Calibration.GenuineLocalBlocks

/-!
# Transport of local presentations (calibration, local blocks)

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4029–4034, 4062–4078).

Pure glue for the integral presentations `presMov`, `presMov'`, `presAct` of
`GenuineLocalBlockModel`: a presentation `PresentsLocalQuotient … B` is produced from

* an `A_i`-linear endomorphism `L` of a module `N` (in the application: `Fr_v − N(v)` acting on
  the coefficient module `M_i`), identified with the reduction `B̄` of `B` up to a unit, through an
  `A_i`-linear isomorphism `N ≃ A_i^m`; and
* `A_i`-linear isomorphisms `H¹(quotient) ≃ ker L`, `H²(K_v, M_i) ≃ coker L`.

For the minimal model `2 · 1_m`, the kernel of the reduction is `A_i[2]^m` (`kerTwoPi`) and the
cokernel `(A_i/2)^m` (`cokerTwoEquiv`), so a presentation follows from `H¹(quotient) ≃ A_i[2]^m`
and `H²(K_v, M_i) ≃ (A_i/2)^m` (`presentsTwoOfEquiv`): the finite-level reduction
(`Tor₁` and `⊗`) of a quotient with only degree-two cohomology `(ℤ/2)^m`. `acoef_two_mul_eq_zero_iff`
describes `A_i[2] = 2^{i-1} A_i`.

All results in this file are PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Disk

open NumberField IsDedekindDomain Matrix Polynomial
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.RC53Assist.Calibration

/-! ### Conjugation of endomorphisms -/

section Conj

variable {R : Type*} [CommRing R] {N P : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- If `f ∘ L = u • (g ∘ f)` for a linear isomorphism `f` and a unit `u`, then `f` carries
`ker L` onto `ker g`. PROVED. -/
theorem map_ker_conj (f : N ≃ₗ[R] P) (L : N →ₗ[R] N) (g : P →ₗ[R] P) (u : Rˣ)
    (h : ∀ x, f (L x) = (u : R) • g (f x)) :
    (LinearMap.ker L).map (f : N →ₗ[R] P) = LinearMap.ker g := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := h x
    rw [hx, map_zero] at h1
    have h2 := congrArg (fun y => ((u⁻¹ : Rˣ) : R) • y) h1.symm
    simpa only [smul_smul, Units.inv_mul, one_smul, smul_zero] using h2
  · intro hy
    refine ⟨f.symm y, ?_, by simp⟩
    apply f.injective
    rw [h, LinearEquiv.apply_symm_apply, hy, smul_zero, map_zero]

/-- If `f ∘ L = u • (g ∘ f)` for a linear isomorphism `f` and a unit `u`, then `f` carries
`range L` onto `range g`. PROVED. -/
theorem map_range_conj (f : N ≃ₗ[R] P) (L : N →ₗ[R] N) (g : P →ₗ[R] P) (u : Rˣ)
    (h : ∀ x, f (L x) = (u : R) • g (f x)) :
    (LinearMap.range L).map (f : N →ₗ[R] P) = LinearMap.range g := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(u : R) • f x, by rw [h, map_smul]⟩
  · rintro ⟨z, rfl⟩
    refine ⟨L (f.symm (((u⁻¹ : Rˣ) : R) • z)), ⟨_, rfl⟩, ?_⟩
    rw [h, LinearEquiv.apply_symm_apply, map_smul, smul_smul, Units.mul_inv, one_smul]

/-- The kernel isomorphism induced by a conjugation. -/
def kerEquivOfConj (f : N ≃ₗ[R] P) (L : N →ₗ[R] N) (g : P →ₗ[R] P) (u : Rˣ)
    (h : ∀ x, f (L x) = (u : R) • g (f x)) : LinearMap.ker L ≃ₗ[R] LinearMap.ker g :=
  LinearEquiv.ofSubmodules f _ _ (map_ker_conj f L g u h)

/-- The cokernel isomorphism induced by a conjugation. -/
def cokerEquivOfConj (f : N ≃ₗ[R] P) (L : N →ₗ[R] N) (g : P →ₗ[R] P) (u : Rˣ)
    (h : ∀ x, f (L x) = (u : R) • g (f x)) :
    (N ⧸ LinearMap.range L) ≃ₗ[R] (P ⧸ LinearMap.range g) :=
  Submodule.Quotient.equiv _ _ f (map_range_conj f L g u h)

end Conj

/-! ### Presentations from an endomorphism model -/

section Presentation

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {i : ℕ} {α : GKS K S →* (Acoef i)ˣ} [IsOpenKer α]
  {v : Places K S} {s : KS K S} {h : K} {hs : s ^ 2 = algebraMap K (KS K S) h} {hs0 : s ≠ 0}
  {hFull : FullTorsion K S W (2 ^ i)} {hα : IsLocallyQuadAt i α (quadChar s hs hs0) v.1}

/-- **A presentation from an endomorphism model.** If `L` is an endomorphism of an `A_i`-module
`N`, `f : N ≃ A_i^m` conjugates `L` to `u · B̄` for a unit `u`, and `H¹` of the central
full/Kummer quotient at `v` is `ker L` and `H²(K_v, M_i)` is `coker L`, then `B` presents the
quotient at `v`. PROVED. -/
def presentsOfEndo {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ_[2]) {N : Type*} [AddCommGroup N]
    [Module (Acoef i) N] (L : N →ₗ[Acoef i] N) (f : N ≃ₗ[Acoef i] (Fin m → Acoef i))
    (u : (Acoef i)ˣ)
    (hf : ∀ x, f (L x) = (u : Acoef i) • Matrix.mulVecLin (B.map (constRed i)) (f x))
    (E1 : quotH1 W i α v s hs hs0 hFull hα ≃ₗ[Acoef i] LinearMap.ker L)
    (E2 : locH W i α v 2 ≃ₗ[Acoef i] (N ⧸ LinearMap.range L)) :
    PresentsLocalQuotient W i α v s hs hs0 hFull hα B where
  eH1 := (kerEquivOfConj f L _ u hf).symm.trans E1.symm
  eH2 := (cokerEquivOfConj f L _ u hf).symm.trans E2.symm

end Presentation

/-! ### The minimal model `2 · 1_m` -/

section Two

/-- In `ℤ/2^i` (`i ≠ 0`), `2c = 0` iff `c ∈ 2^{i-1}(ℤ/2^i)`. PROVED. -/
theorem zmod_two_mul_eq_zero_iff {i : ℕ} (hi : i ≠ 0) (c : ZMod (2 ^ i)) :
    (2 : ZMod (2 ^ i)) * c = 0 ↔ ∃ d : ZMod (2 ^ i), c = (2 : ZMod (2 ^ i)) ^ (i - 1) * d := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  have hi' : 2 ^ i = 2 * 2 ^ (i - 1) := by
    rw [← pow_succ']; congr 1; omega
  constructor
  · intro h0
    have : ((2 * n : ℕ) : ZMod (2 ^ i)) = 0 := by push_cast; exact h0
    rw [ZMod.natCast_eq_zero_iff, hi'] at this
    obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).1 this
    exact ⟨(k : ZMod (2 ^ i)), by rw [hk]; push_cast; ring⟩
  · rintro ⟨d, hd⟩
    rw [hd, ← mul_assoc, ← pow_succ']
    have : (2 : ZMod (2 ^ i)) ^ (i - 1 + 1) = 0 := by
      rw [show i - 1 + 1 = i by omega,
        show (2 : ZMod (2 ^ i)) ^ i = ((2 ^ i : ℕ) : ZMod (2 ^ i)) by push_cast; ring]
      exact ZMod.natCast_self _
    rw [this, zero_mul]

/-- In `ℤ/2^i` (`i ≠ 0`), `2^{i-1} c = 0` iff `c ∈ 2(ℤ/2^i)`. PROVED. -/
theorem zmod_pow_mul_eq_zero_iff {i : ℕ} (hi : i ≠ 0) (c : ZMod (2 ^ i)) :
    (2 : ZMod (2 ^ i)) ^ (i - 1) * c = 0 ↔ ∃ d : ZMod (2 ^ i), c = 2 * d := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  have hi' : 2 ^ i = 2 ^ (i - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  constructor
  · intro h0
    have : ((2 ^ (i - 1) * n : ℕ) : ZMod (2 ^ i)) = 0 := by push_cast; exact h0
    rw [ZMod.natCast_eq_zero_iff, hi'] at this
    obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (i - 1))).1 this
    exact ⟨(k : ZMod (2 ^ i)), by rw [hk]; push_cast; ring⟩
  · rintro ⟨d, hd⟩
    rw [hd, ← mul_assoc, ← pow_succ]
    have : (2 : ZMod (2 ^ i)) ^ (i - 1 + 1) = 0 := by
      rw [show i - 1 + 1 = i by omega,
        show (2 : ZMod (2 ^ i)) ^ i = ((2 ^ i : ℕ) : ZMod (2 ^ i)) by push_cast; ring]
      exact ZMod.natCast_self _
    rw [this, zero_mul]

/-- The coordinates of `A_i = (ℤ/2^i)[t]/(t^i)` over `ℤ/2^i` (power basis). -/
def acoefCoord (i : ℕ) :
    Acoef i ≃ₗ[ZMod (2 ^ i)]
      (Fin (AdjoinRoot.powerBasis' (monic_X_pow (R := ZMod (2 ^ i)) i)).dim → ZMod (2 ^ i)) :=
  (AdjoinRoot.powerBasis' (monic_X_pow (R := ZMod (2 ^ i)) i)).basis.equivFun

theorem acoef_smul_eq (i : ℕ) (c : ZMod (2 ^ i)) (x : Acoef i) :
    c • x = algebraMap (ZMod (2 ^ i)) (Acoef i) c * x := Algebra.smul_def c x

/-- In `A_i` (`i ≠ 0`), `2y = 0` iff `y ∈ 2^{i-1} A_i`. PROVED. -/
theorem acoef_two_mul_eq_zero_iff {i : ℕ} (hi : i ≠ 0) (y : Acoef i) :
    (2 : Acoef i) * y = 0 ↔ ∃ x : Acoef i, y = (2 : Acoef i) ^ (i - 1) * x := by
  have h2 : (2 : Acoef i) = algebraMap (ZMod (2 ^ i)) (Acoef i) 2 := by rw [map_ofNat]
  have h2p : (2 : Acoef i) ^ (i - 1) =
      algebraMap (ZMod (2 ^ i)) (Acoef i) ((2 : ZMod (2 ^ i)) ^ (i - 1)) := by
    rw [map_pow, map_ofNat]
  set e := acoefCoord i
  constructor
  · intro hy
    have hc : ∀ j, (2 : ZMod (2 ^ i)) * e y j = 0 := by
      intro j
      have := congrArg (fun z => e z j) hy
      simp only [h2, ← acoef_smul_eq, map_smul, map_zero, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at this
      exact this
    choose d hd using fun j => (zmod_two_mul_eq_zero_iff hi (e y j)).1 (hc j)
    refine ⟨e.symm d, ?_⟩
    apply e.injective
    ext j
    rw [h2p, ← acoef_smul_eq, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply,
      smul_eq_mul, hd j]
  · rintro ⟨x, rfl⟩
    rw [← mul_assoc, ← pow_succ', show i - 1 + 1 = i by omega]
    have : (2 : Acoef i) ^ i = algebraMap (ZMod (2 ^ i)) (Acoef i) ((2 ^ i : ℕ) : ZMod (2 ^ i)) := by
      rw [map_natCast]; push_cast; ring
    rw [this, ZMod.natCast_self, map_zero, zero_mul]

/-- In `A_i` (`i ≠ 0`), `2^{i-1} y = 0` iff `y ∈ 2 A_i`. PROVED. -/
theorem acoef_pow_mul_eq_zero_iff {i : ℕ} (hi : i ≠ 0) (y : Acoef i) :
    (2 : Acoef i) ^ (i - 1) * y = 0 ↔ ∃ x : Acoef i, y = 2 * x := by
  have h2 : (2 : Acoef i) = algebraMap (ZMod (2 ^ i)) (Acoef i) 2 := by rw [map_ofNat]
  have h2p : (2 : Acoef i) ^ (i - 1) =
      algebraMap (ZMod (2 ^ i)) (Acoef i) ((2 : ZMod (2 ^ i)) ^ (i - 1)) := by
    rw [map_pow, map_ofNat]
  set e := acoefCoord i
  constructor
  · intro hy
    have hc : ∀ j, (2 : ZMod (2 ^ i)) ^ (i - 1) * e y j = 0 := by
      intro j
      have := congrArg (fun z => e z j) hy
      simp only [h2p, ← acoef_smul_eq, map_smul, map_zero, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at this
      exact this
    choose d hd using fun j => (zmod_pow_mul_eq_zero_iff hi (e y j)).1 (hc j)
    refine ⟨e.symm d, ?_⟩
    apply e.injective
    ext j
    rw [h2, ← acoef_smul_eq, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply,
      smul_eq_mul, hd j]
  · rintro ⟨x, rfl⟩
    rw [← mul_assoc, ← pow_succ, show i - 1 + 1 = i by omega]
    have : (2 : Acoef i) ^ i = algebraMap (ZMod (2 ^ i)) (Acoef i) ((2 ^ i : ℕ) : ZMod (2 ^ i)) := by
      rw [map_natCast]; push_cast; ring
    rw [this, ZMod.natCast_self, map_zero, zero_mul]

variable (i : ℕ) (m : ℕ)

/-- The reduction of `2 · 1_m` acts on `A_i^m` as multiplication by `2`. PROVED. -/
theorem mulVecLin_two_one (x : Fin m → Acoef i) :
    Matrix.mulVecLin (((2 : ℤ_[2]) • (1 : Matrix (Fin m) (Fin m) ℤ_[2])).map (constRed i)) x =
      (2 : Acoef i) • x := by
  rw [Matrix.mulVecLin_apply]
  have : ((2 : ℤ_[2]) • (1 : Matrix (Fin m) (Fin m) ℤ_[2])).map (constRed i) =
      (2 : Acoef i) • (1 : Matrix (Fin m) (Fin m) (Acoef i)) := by
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  rw [this, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The range of `2 · 1_m` reduced to `A_i` is `2 A_i^m = ∏ (2)`. PROVED. -/
theorem range_two_one :
    LinearMap.range (Matrix.mulVecLin
        (((2 : ℤ_[2]) • (1 : Matrix (Fin m) (Fin m) ℤ_[2])).map (constRed i))) =
      Submodule.pi Set.univ (fun _ : Fin m => (Ideal.span {(2 : Acoef i)} : Submodule _ _)) := by
  ext x
  simp only [LinearMap.mem_range, mulVecLin_two_one, Submodule.mem_pi, Set.mem_univ,
    forall_true_left]
  constructor
  · rintro ⟨y, rfl⟩ j
    rw [Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro hx
    choose y hy using fun j => Ideal.mem_span_singleton'.1 (hx j)
    exact ⟨y, by ext j; rw [Pi.smul_apply, smul_eq_mul, ← hy j, mul_comm]⟩

/-- **The cokernel of `2 · 1_m` over `A_i` is `(A_i/2)^m`.** PROVED. -/
def cokerTwoEquiv :
    ((Fin m → Acoef i) ⧸ LinearMap.range (Matrix.mulVecLin
        (((2 : ℤ_[2]) • (1 : Matrix (Fin m) (Fin m) ℤ_[2])).map (constRed i)))) ≃ₗ[Acoef i]
      (Fin m → Acoef i ⧸ Ideal.span {(2 : Acoef i)}) :=
  (Submodule.quotEquivOfEq _ _ (range_two_one i m)).trans
    (Submodule.quotientPi (fun _ : Fin m => (Ideal.span {(2 : Acoef i)} : Submodule _ _)))

/-- The kernel of `2 · 1_m` reduced to `A_i` is `∏ A_i[2]`. -/
def kerTwoPi : LinearMap.ker (Matrix.mulVecLin
      (((2 : ℤ_[2]) • (1 : Matrix (Fin m) (Fin m) ℤ_[2])).map (constRed i))) ≃ₗ[Acoef i]
    (Fin m → LinearMap.ker (LinearMap.lsmul (Acoef i) (Acoef i) (2 : Acoef i))) where
  toFun x := fun j => ⟨x.1 j, by
    have := congrFun (show (2 : Acoef i) • x.1 = 0 by
      rw [← mulVecLin_two_one]; exact x.2) j
    simpa [LinearMap.mem_ker] using this⟩
  invFun y := ⟨fun j => (y j).1, by
    rw [LinearMap.mem_ker, mulVecLin_two_one]
    ext j
    show (2 : Acoef i) • (y j).1 = 0
    exact (y j).2⟩
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl
  left_inv x := rfl
  right_inv y := rfl

end Two

section TwoPresentation

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {i : ℕ} {α : GKS K S →* (Acoef i)ˣ} [IsOpenKer α]
  {v : Places K S} {s : KS K S} {h : K} {hs : s ^ 2 = algebraMap K (KS K S) h} {hs0 : s ≠ 0}
  {hFull : FullTorsion K S W (2 ^ i)} {hα : IsLocallyQuadAt i α (quadChar s hs hs0) v.1}

/-- **A presentation by the minimal model `2 · 1_m`** from `H¹(quotient) ≃ A_i[2]^m`
(`= Tor₁((ℤ/2)^m, A_i)`) and `H²(K_v, M_i) ≃ (A_i/2)^m` (`= (ℤ/2)^m ⊗ A_i`). PROVED. -/
def presentsTwoOfEquiv {m : ℕ}
    (E1 : quotH1 W i α v s hs hs0 hFull hα ≃ₗ[Acoef i]
      (Fin m → LinearMap.ker (LinearMap.lsmul (Acoef i) (Acoef i) (2 : Acoef i))))
    (E2 : locH W i α v 2 ≃ₗ[Acoef i] (Fin m → Acoef i ⧸ Ideal.span {(2 : Acoef i)})) :
    PresentsLocalQuotient W i α v s hs hs0 hFull hα
      ((2 : ℤ_[2]) • (1 : Matrix (Fin m) (Fin m) ℤ_[2])) where
  eH1 := (kerTwoPi i m).trans E1.symm
  eH2 := (cokerTwoEquiv i m).trans E2.symm

end TwoPresentation

end ZInQ.Contrib.OneProof.Ms2Calibration.Disk
