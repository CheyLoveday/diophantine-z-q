import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.Transport

/-!
# The local presentations of the calibration from printed local computations

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4029–4034, 4062–4078).

The integral presentations `presMov`, `presMov'`, `presAct` of `GenuineLocalBlockModel` are
derived here from

* **`UnramifiedQuotientPrint`** (PRINT leaf, UNREAD; the unramified computation at a place of good
  reduction prime to `2`: Milne, *Arithmetic Duality Theorems*, I.2.6 and the discussion before
  it, with the Kummer image of good reduction at `v ∤ 2` equal to the unramified classes, Milne
  ADT I.3.8; Serre, *Local Fields*, Ch. XIII §1): for an arithmetic Frobenius `σ` at `v` and
  `q = |k_v|`, the quotient of `H¹(K_v, M_i)` by the Kummer image is `ker(σ − q)` on `M_i` and
  `H²(K_v, M_i)` is `coker(σ − q)` (`M_i(−1)^{Fr}` and `M_i(−1)_{Fr}`, up to the unit `q`);
* **`FrobMatrixModel`** (the tie of the integral central Frobenius to the curve): an
  `A_i`-linear isomorphism `M_i ≃ A_i²` carrying the action of `σ` to `χ · Fr_ℤ`;
* **`ActiveQuotientPrint`** (the local computation at an active place, tex 4029–4034, 4076–4078):
  `H²(K_v, M_i) ≃ (A_i/2)²` and the Kummer quotient of `H¹` `≃ A_i[2]²`.

Results (PROVED, from these): `presentsMov_of_print` (the moving block `χ Fr_ℤ − r` presents the
quotient at a place above the moving prime), `presentsAct_of_print` (the minimal model `2 · 1₂`
at an active place), `presentsZero` (precision zero is vacuous: `A_0 = 0`).

The arithmetic Frobenius is the genuine one: `IsArithFrobenius v σ q` says that `σ` acts on the
integral elements of `K̄_v` as `x ↦ x^q` modulo the maximal ideal (integrality and the maximal
ideal of `K̄_v` read through monic polynomials over `K_v`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Disk

open NumberField IsDedekindDomain Matrix Polynomial
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.RC53Assist.Calibration
open scoped Classical

/-! ### Local notions: integrality in `K̄_v`, arithmetic Frobenius, good reduction -/

section LocalNotions

variable {F : Type} [Field F] [Valued F (WithZero (Multiplicative ℤ))]

/-- `x ∈ K̄_v` is integral: a root of a monic polynomial over `K_v` with integral coefficients. -/
def IntegralV (x : AlgebraicClosure F) : Prop :=
  ∃ p : F[X], p.Monic ∧ (∀ j, Valued.v (p.coeff j) ≤ 1) ∧ aeval x p = 0

/-- `x ∈ K̄_v` lies in the maximal ideal: a root of a monic polynomial over `K_v` whose lower
coefficients lie in the maximal ideal of `K_v`. -/
def MaxIdealV (x : AlgebraicClosure F) : Prop :=
  ∃ p : F[X], p.Monic ∧ (∀ j < p.natDegree, Valued.v (p.coeff j) < 1) ∧ aeval x p = 0

/-- **`σ` is an arithmetic Frobenius element** for residue cardinality `q`: `σ x ≡ x^q` modulo
the maximal ideal for every integral `x ∈ K̄_v`. -/
def IsArithFrobenius (σ : Field.absoluteGaloisGroup F) (q : ℕ) : Prop :=
  ∀ x : AlgebraicClosure F, IntegralV x →
    MaxIdealV ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from σ) x - x ^ q)

/-- **Good reduction** of a Weierstrass curve over `K_v`: an integral model with unit
discriminant after a change of variables. -/
def GoodReductionV (E : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F,
    Valued.v (C • E).a₁ ≤ 1 ∧ Valued.v (C • E).a₂ ≤ 1 ∧ Valued.v (C • E).a₃ ≤ 1 ∧
      Valued.v (C • E).a₄ ≤ 1 ∧ Valued.v (C • E).a₆ ≤ 1 ∧ Valued.v (C • E).Δ = 1

end LocalNotions

/-! ### The printed local computations -/

section Prints

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α]
  (v : Places K S) (s : KS K S) {h : K} (hs : s ^ 2 = algebraMap K (KS K S) h) (hs0 : s ≠ 0)
  (hFull : FullTorsion K S W (2 ^ i)) (hα : IsLocallyQuadAt i α (quadChar s hs hs0) v.1)

/-- The action of a local Galois element `σ ∈ G_{K_v}` on `M_i` (through `G_{K_v} → G_{K,S}`),
minus `q`. -/
def frobMinus (σ : Gloc K v.1) (q : ℕ) : Mcoef K S W i α →ₗ[Acoef i] Mcoef K S W i α :=
  CoefMod.act (Acoef i) α (TorsS K S W ((2 ^ i : ℕ) : ℤ)) (locMap K S v.1 σ) -
    (q : Acoef i) • LinearMap.id

/-- **PRINT leaf (UNREAD): the unramified local computation** (Milne, *Arithmetic Duality
Theorems*, Ch. I, Thm 2.6 and the computation `H¹(K_v, M)/H¹_ur = H¹(I_v, M)^{G/I} = M(−1)^{Fr}`,
`H²(K_v, M) = M(−1)_{Fr}` for unramified `M` of order prime to the residue characteristic; Milne
ADT I.3.8 for the Kummer image of a curve of good reduction at `v ∤ 2` being the unramified
classes; Serre, *Local Fields*, Ch. XIII §1). At a place `v ∤ 2` where the local twist `E^{(h)}`
has good reduction, for an arithmetic Frobenius `σ` and `q = |k_v|`: the quotient of
`H¹(K_v, M_i)` by the genuine Kummer image is `ker(σ − q)` and `H²(K_v, M_i)` is
`coker(σ − q)`, as `A_i`-modules. -/
def UnramifiedQuotientPrint : Prop :=
  ∀ (σ : Gloc K v.1) (q : ℕ),
    (2 : 𝓞 K) ∉ v.1.asIdeal →
    GoodReductionV (localTwist W h v.1) →
    Nat.card (𝓞 K ⧸ v.1.asIdeal) = q →
    IsArithFrobenius σ q →
    Nonempty (quotH1 W i α v s hs hs0 hFull hα ≃ₗ[Acoef i]
        LinearMap.ker (frobMinus W i α v σ q)) ∧
      Nonempty (locH W i α v 2 ≃ₗ[Acoef i]
        (Mcoef K S W i α ⧸ LinearMap.range (frobMinus W i α v σ q)))

/-- **The integral central Frobenius is the Frobenius of the curve** (the tie missing from
`GenuineLocalBlockModel`, whose fields fix only `tr Fr_ℤ = a_r` and `det Fr_ℤ = r`): an
`A_i`-linear isomorphism `M_i ≃ A_i²` carrying the action of `σ` to `χ · Fr_ℤ`. -/
structure FrobMatrixModel (σ : Gloc K v.1) (chimov : ℤ) (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    Type where
  /-- the coordinates of `M_i` -/
  f : Mcoef K S W i α ≃ₗ[Acoef i] (Fin 2 → Acoef i)
  /-- they carry the action of `σ` to `χ · Fr_ℤ` -/
  hf : ∀ x, f (CoefMod.act (Acoef i) α (TorsS K S W ((2 ^ i : ℕ) : ℤ)) (locMap K S v.1 σ) x) =
    Matrix.mulVecLin ((chimov • FrZ).map (constRed i)) (f x)

/-- **PRINT leaf (UNREAD): the local computation at an active place** (tex 4029–4034,
4076–4078; Milne ADT I.2.3 local duality, I.2.8 Euler characteristic, I.3.4 maximal isotropy of
the Kummer image; Edixhoven, *Néron models and tame ramification*, Compositio Math. 81 (1992),
Thm 5.3 and Rem. 5.4.1, for the component group `Φ(E^{(h)}) ≅ Ẽ[2]` of the ramified twist). At a
place `v ∤ 2` where `E` has good reduction, all of `E[2]` is rational and `h` has valuation one:
`H²(K_v, M_i) ≃ (A_i/2)²` (`E[2] ⊗ A_i` in degree two) and the quotient of `H¹(K_v, M_i)` by the
Kummer image `≃ A_i[2]²` (the finite-level shadow `Tor₁(E[2], A_i)`), for `i ≠ 0`. -/
def ActiveQuotientPrint : Prop :=
  i ≠ 0 →
    (2 : 𝓞 K) ∉ v.1.asIdeal →
    GoodReductionV (W.baseChange (v.1.adicCompletion K)) →
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) = 4 →
    (∃ hO : 𝓞 K, algebraMap (𝓞 K) K hO = h ∧ hO ∈ v.1.asIdeal ∧ hO ∉ v.1.asIdeal ^ 2) →
    Nonempty (quotH1 W i α v s hs hs0 hFull hα ≃ₗ[Acoef i]
        (Fin 2 → LinearMap.ker (LinearMap.lsmul (Acoef i) (Acoef i) (2 : Acoef i)))) ∧
      Nonempty (locH W i α v 2 ≃ₗ[Acoef i] (Fin 2 → Acoef i ⧸ Ideal.span {(2 : Acoef i)}))

end Prints

/-! ### The presentations -/

section Presentations

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {i : ℕ} {α : GKS K S →* (Acoef i)ˣ} [IsOpenKer α]
  {v : Places K S} {s : KS K S} {h : K} {hs : s ^ 2 = algebraMap K (KS K S) h} {hs0 : s ≠ 0}
  {hFull : FullTorsion K S W (2 ^ i)} {hα : IsLocallyQuadAt i α (quadChar s hs hs0) v.1}

/-- **The moving block presents the central quotient** at a place `v ∤ 2` of good reduction of
the twist, with residue cardinality `r`: from the unramified computation and the Frobenius
matrix model. PROVED. -/
theorem presentsMov_of_print (σ : Gloc K v.1) (rmov : ℕ) (chimov : ℤ)
    (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hP : UnramifiedQuotientPrint W i α v s hs hs0 hFull hα)
    (h2 : (2 : 𝓞 K) ∉ v.1.asIdeal) (hgood : GoodReductionV (localTwist W h v.1))
    (hq : Nat.card (𝓞 K ⧸ v.1.asIdeal) = rmov) (hσ : IsArithFrobenius σ rmov)
    (F : FrobMatrixModel W i α v σ chimov FrZ) :
    Nonempty (PresentsLocalQuotient W i α v s hs hs0 hFull hα
      (chimov • FrZ - (rmov : ℤ_[2]) • 1)) := by
  obtain ⟨⟨E1⟩, ⟨E2⟩⟩ := hP σ rmov h2 hgood hq hσ
  refine ⟨presentsOfEndo _ (frobMinus W i α v σ rmov) F.f 1 (fun x => ?_) E1 E2⟩
  rw [Units.val_one, one_smul, frobMinus, LinearMap.sub_apply, map_sub, F.hf x,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  simp only [Matrix.mulVecLin_apply]
  rw [Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.sub_mulVec]
  congr 1
  have : ((rmov : ℤ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2])).map (constRed i) =
      (rmov : Acoef i) • (1 : Matrix (Fin 2) (Fin 2) (Acoef i)) := by
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  rw [this, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **The minimal model `2 · 1₂` presents the central quotient at an active place.** PROVED,
from the active local computation. -/
theorem presentsAct_of_print (hP : ActiveQuotientPrint W i α v s hs hs0 hFull hα) (hi : i ≠ 0)
    (h2 : (2 : 𝓞 K) ∉ v.1.asIdeal) (hgood : GoodReductionV (W.baseChange (v.1.adicCompletion K)))
    (hE2 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) = 4)
    (hval : ∃ hO : 𝓞 K, algebraMap (𝓞 K) K hO = h ∧ hO ∈ v.1.asIdeal ∧ hO ∉ v.1.asIdeal ^ 2) :
    Nonempty (PresentsLocalQuotient W i α v s hs hs0 hFull hα
      ((2 : ℤ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]))) := by
  obtain ⟨⟨E1⟩, ⟨E2⟩⟩ := hP hi h2 hgood hE2 hval
  exact ⟨presentsTwoOfEquiv E1 E2⟩

/-- `A_0` is the zero ring. PROVED. -/
instance acoef_zero_subsingleton : Subsingleton (Acoef 0) := by
  have : Subsingleton (ZMod (2 ^ 0)) := by
    rw [pow_zero]; exact inferInstanceAs (Subsingleton (ZMod 1))
  have h01 : (0 : Acoef 0) = 1 := by
    have h := AdjoinRoot.mk_self (f := (X ^ 0 : (ZMod (2 ^ 0))[X]))
    rw [map_pow, pow_zero] at h
    exact h.symm
  exact subsingleton_of_zero_eq_one h01

/-- **At precision zero every square matrix presents the quotient** (`A_0 = 0`, all modules are
zero). PROVED. -/
def presentsZero {S : Set (HeightOneSpectrum (𝓞 K))} {W : WeierstrassCurve K} [W.IsElliptic]
    {α : GKS K S →* (Acoef 0)ˣ} [IsOpenKer α] {v : Places K S} {s : KS K S} {h : K}
    {hs : s ^ 2 = algebraMap K (KS K S) h} {hs0 : s ≠ 0} {hFull : FullTorsion K S W (2 ^ 0)}
    {hα : IsLocallyQuadAt 0 α (quadChar s hs hs0) v.1} {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ_[2]) :
    PresentsLocalQuotient W 0 α v s hs hs0 hFull hα B :=
  haveI : Subsingleton (quotH1 W 0 α v s hs hs0 hFull hα) := Module.subsingleton (Acoef 0) _
  haveI : Subsingleton (locH W 0 α v 2) := Module.subsingleton (Acoef 0) _
  haveI : Subsingleton (LinearMap.ker (Matrix.mulVecLin (B.map (constRed 0)))) :=
    Module.subsingleton (Acoef 0) _
  haveI : Subsingleton ((Fin m → Acoef 0) ⧸
      LinearMap.range (Matrix.mulVecLin (B.map (constRed 0)))) :=
    Module.subsingleton (Acoef 0) _
  { eH1 := LinearEquiv.ofSubsingleton _ _
    eH2 := LinearEquiv.ofSubsingleton _ _ }

end Presentations

end ZInQ.Contrib.OneProof.Ms2Calibration.Disk
