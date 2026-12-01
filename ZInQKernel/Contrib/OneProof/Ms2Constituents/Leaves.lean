import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeJoint
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Modular Galois representations: the shared printed leaves of the three constituent models

Manuscript `diophantine_zq.tex`, App F–G (tex 9524–9548, 9618–9668, 9754–9873, 10288–10441).
The even model (`MsEvenModel`), the odd constituent package (`MsOddModel`) and the `K`-split
packet cores (`MsKSplit`) all need the Galois representations attached to the weight-two
constituents of the forms `θ B_U`, `θ Θ_J`, `θ H_U`. The classical published theorems behind
them enter here as ONE bundle `ModularGaloisLeaves`, each field a statement in its printed form.

Every field is UNREAD: its wording, theorem numbers and page locators were not checked against a
copy of the printed text in this lane.

* `coeffFinite` — `K_f` is a number field: Shimura, *Introduction to the Arithmetic Theory of
  Automorphic Functions* (1971), Thm 3.52 with §3.5; Diamond–Shurman, GTM 228, Thm 6.5.1 for
  weight two. This is the existing leaf `DSCoeffExt.EigenformCoeffFieldFinite`, reused.
* `eichlerShimura` — existence of `ρ_{f,λ}` for a weight-two normalized eigenform with
  nebentypus: Shimura (1971), Thm 7.14 (Eichler–Shimura); Diamond–Shurman, Thm 9.5.4. Printed
  form: unramified outside `Nℓ`, and the characteristic polynomial of an arithmetic Frobenius at
  `p ∤ Nℓ` is `X² − a_p X + χ(p) p` (`EichlerShimuraWt2`).
* `carayol` — local structure at the bad primes: Carayol 1986, Théorème A, the existing joint
  leaf `BridgeB.CarayolThmAJointDet`, reused.
* `thetaProduct` — Shimura, *On modular forms of half integral weight*, Ann. of Math. 97 (1973),
  §1: with `θ(z) = ∑_{n ∈ ℤ} e(n² z)` and `j(γ, z) = θ(γz)/θ(z)` on `Γ₀(4)`, a form `f` of weight
  `3/2`, level `4N` and character `ψ` (`ThreeHalvesForm`) times `θ` is a form of weight two on
  `Γ₀(4N)` with character `ψ` (`ShimuraThetaProduct`).
* `newformBasis` — Atkin–Lehner, Math. Ann. 185 (1970); Li, Math. Ann. 212 (1975): the
  degeneracies `f(dz)` of the newforms `f` of level `M ∣ N` whose character induces `χ`, with
  `d ∣ N/M`, form a basis of `S_2(N, χ)`. Coefficient form (`AtkinLehnerLiBasis`).
* `eisensteinBasis` — the Eisenstein basis in weight two: Diamond–Shurman, Thm 4.6.2 (with
  §4.5–4.6 for the series `E_2^{ψ,φ,t}`): `M_2(N, χ) = S_2(N, χ) ⊕ E_2(N, χ)`, the series
  `E_2^{ψ,φ,t}` (`ψ`, `φ` primitive, `ψφ = χ`, `tuv ∣ N`, not both trivial) and
  `E_2 − t E_2(t ·)` (`1 < t ∣ N`, `χ` trivial) being a basis of `E_2(N, χ)`. Coefficient form
  at the positive indices (`EisensteinBasisWt2`).

PROVED here: a Tau Ceti newform is a normalized eigenform in Diamond–Shurman's sense
(`isNormalizedEigenformDS_newform`), and the existing determinant leaf
`Leaves.CarayolThmADeterminant`, used by `MsEvenModel.BridgeA`, follows from the bundle
through Eichler–Shimura alone (`carayolThmADeterminant_of_eichlerShimura`,
`ModularGaloisLeaves.carayolThmADeterminant`), so the representation of a cuspidal constituent
is the `ρ_{f,λ}` of the printed theorem and not a free choice.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents

open ZInQ.Contrib.G9.PkgI4 HeckeRing.GL2 NumberField IsDedekindDomain
open Polynomial (X C coeff_C coeff_X_pow)
open scoped Manifold
open UpperHalfPlane CongruenceSubgroup
open ZInQ.Manuscript.RC.EvenDensity
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA (degen chiF natCast_mul_chiF)

/-! ## Weight-two normalized eigenforms and Eichler–Shimura -/

/-- **LEAF (Eichler–Shimura in weight two; Shimura 1971, Thm 7.14; Diamond–Shurman, GTM 228,
Thm 9.5.4; UNREAD).** Let `f ∈ S_2(N, χ)` be a normalized eigenform (Diamond–Shurman Def. 5.8.1,
`DSCoeffExt.IsNormalizedEigenformDS`) whose coefficient field `K_f` is a number field, `ℓ` a
prime and `λ` a maximal ideal of `𝓞_{K_f}` over `ℓ`. There is a continuous
`ρ_{f,λ} : G_ℚ → GL₂(K_{f,λ})`, unramified at every prime `p ∤ Nℓ`, such that for every place
of `ℚ̄` over such a `p` the characteristic polynomial of an arithmetic Frobenius is
`X² − a_p(f) X + χ(p) p` (the constant term being any element of `K_f` equal to `χ(p) p`). -/
def EichlerShimuraWt2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (f : CF N 2),
    DSCoeffExt.IsNormalizedEigenformDS f χ → ∀ [NumberField (DSCoeffExt.coeffField f)]
    (ℓ : ℕ) [Fact ℓ.Prime] (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField f))),
    (ℓ : 𝓞 (DSCoeffExt.coeffField f)) ∈ lam.asIdeal →
    ∃ ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField f)), Continuous ρ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N * ℓ →
        (∀ v : ValuationSubring Qbar, LiesOver v p →
          ∀ σ ∈ v.inertiaSubgroup ℚ, ρ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
        ∀ b : DSCoeffExt.coeffField f, (b : ℂ) = χ (p : ZMod N) * (p : ℂ) →
        ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
          (ρ σ : Matrix (Fin 2) (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField f))).charpoly =
            X ^ 2 - C (algebraMap (DSCoeffExt.coeffField f)
                (lam.adicCompletion (DSCoeffExt.coeffField f))
                ⟨ZInQ.Contrib.G9.PkgI4.coeff f p, DSCoeffExt.coeff_mem_coeffField f p⟩) * X +
              C (algebraMap (DSCoeffExt.coeffField f)
                (lam.adicCompletion (DSCoeffExt.coeffField f)) b)

/-- **A newform is a normalized eigenform** in Diamond–Shurman's sense, with the Dirichlet
character of its nebentypus (PROVED: Tau Ceti's `Newform.toEigenform` and `a₁ = 1`). -/
theorem isNormalizedEigenformDS_newform {N : ℕ} [NeZero N] (f : Newform N 2) :
    DSCoeffExt.IsNormalizedEigenformDS (f.toCuspForm : CF N 2) (MulChar.ofUnitHom f.χ) :=
  ⟨f.toEigenform, rfl, by
    change f.χ = MulChar.toUnitHom (MulChar.ofUnitHom f.χ)
    rw [MulChar.ofUnitHom_eq, MulChar.toUnitHom_eq]
    exact (MulChar.equivToUnitHom.apply_symm_apply f.χ).symm, f.qExpansion_coeff_one⟩

/-- Trace and determinant of a `2 × 2` matrix from its characteristic polynomial (PROVED). -/
theorem trace_det_of_charpoly {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (a b : R)
    (h : M.charpoly = X ^ 2 - C a * X + C b) : M.trace = a ∧ M.det = b := by
  have h1 : M.charpoly.coeff 1 = -a := by
    rw [h]; simp [coeff_C, coeff_X_pow]
  have h0 : M.charpoly.coeff 0 = b := by
    rw [h]; simp [coeff_C, coeff_X_pow]
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_eq_neg_charpoly_coeff]
    simp [h1]
  · rw [Matrix.det_eq_sign_charpoly_coeff, h0]
    simp

/-- **The determinant leaf from Eichler–Shimura** (PROVED): `Leaves.CarayolThmADeterminant`
(continuity, unramifiedness at `p ∤ Nℓ`, Frobenius trace `a_p` and determinant `p χ(p)`) holds
with the representation `ρ_{f,λ}` of `EichlerShimuraWt2`, applied to the newform `f` with the
character `χ = f.χ`; the determinant `p χ(p)` is the element `p · (a_p² − a_{p²})/p` of `K_f`. -/
theorem carayolThmADeterminant_of_eichlerShimura (hES : EichlerShimuraWt2) :
    Leaves.CarayolThmADeterminant := by
  intro N _ f _ ℓ _ lam hl
  obtain ⟨ρ, hρ, hloc⟩ := hES N (MulChar.ofUnitHom f.χ) (f.toCuspForm : CF N 2)
    (isNormalizedEigenformDS_newform f) ℓ lam hl
  refine ⟨ρ, hρ, fun p hp hpN hpℓ => ?_⟩
  have hpNℓ : ¬ p ∣ N * ℓ := fun h =>
    (hp.dvd_mul.1 h).elim (fun h' => (Nat.Prime.coprime_iff_not_dvd hp).1 hpN h') hpℓ
  obtain ⟨hun, hfr⟩ := hloc p hp hpNℓ
  refine ⟨hun, fun v σ hv hσ => ?_⟩
  let c : DSCoeffExt.coeffField (f.toCuspForm : CF N 2) := (p : _) * chiF f p
  have hc : (c : ℂ) = (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) :=
    natCast_mul_chiF f hp hpN
  have hb : (c : ℂ) = (MulChar.ofUnitHom f.χ) (p : ZMod N) * (p : ℂ) := by
    rw [hc, ← ZMod.coe_unitOfCoprime p hpN, MulChar.ofUnitHom_coe, mul_comm]
  have htd := trace_det_of_charpoly _ _ _ (hfr c hb v σ hv hσ)
  exact ⟨htd.1, c, hc, htd.2⟩

/-! ## Weight `3/2` in Shimura's sense and the theta product -/

/-- Shimura's theta series `θ(z) = ∑_{n ∈ ℤ} e(n² z)`, i.e. Mathlib's `jacobiTheta (2z)`. -/
def theta (z : ℍ) : ℂ := jacobiTheta (2 * (z : ℂ))

/-- The automorphy denominator `cz + d` of `γ ∈ SL₂(ℤ)` at `z`. -/
def cd (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)

/-- **Forms of weight `3/2`, level `4N` and character `ψ` mod `4N`, in Shimura's sense**
(Shimura 1973, §1): holomorphic functions `f` on `ℍ` with `f(γz) = ψ(d) j(γ, z)³ f(z)` for
`γ ∈ Γ₀(4N)`, where `j(γ, z) = θ(γz)/θ(z)`, written without division as
`f(γz) θ(z)³ = ψ(d) θ(γz)³ f(z)`, and holomorphic at every cusp: `(cz+d)^{-3/2} f(γz)` is
bounded for `Im z` large, for every `γ ∈ SL₂(ℤ)`. -/
structure ThreeHalvesForm (N : ℕ) (ψ : DirichletCharacter ℂ (4 * N)) where
  toFun : ℍ → ℂ
  holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  transform : ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ ∈ Gamma0 (4 * N) → ∀ z : ℍ,
    toFun (γ • z) * theta z ^ 3 = ψ (γ 1 1 : ZMod (4 * N)) * theta (γ • z) ^ 3 * toFun z
  cusp : ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ c A : ℝ, ∀ z : ℍ, A ≤ z.im →
    ‖toFun (γ • z)‖ ≤ c * ‖cd γ z‖ ^ ((3 : ℝ) / 2)

/-- A weight-two form on `Γ₁(M)` has character `χ` on `Γ₀(M)`:
`F(γz) = χ(d) (cz+d)² F(z)`. -/
def HasCharWt2 {M : ℕ} (χ : DirichletCharacter ℂ M)
    (F : ModularForm (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) 2) : Prop :=
  ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ ∈ Gamma0 M → ∀ z : ℍ,
    F (γ • z) = χ (γ 1 1 : ZMod M) * cd γ z ^ 2 * F z

/-- **LEAF (Shimura, Ann. of Math. 97 (1973), §1; UNREAD).** `θ` has weight `1/2` on `Γ₀(4)`
with `j(γ, z) = θ(γz)/θ(z)`, and a product of forms of half-integral weights `k/2` and `l/2`
with characters `ψ`, `ψ'` has weight `(k + l)/2` and character `ψψ'`; for `k + l = 4` this is
the usual integral weight two (`j⁴ = (cz+d)²`). Hence for `f` of weight `3/2`, level `4N`,
character `ψ`, the product `θ f` is a modular form of weight two on `Γ₁(4N)` with character `ψ`
on `Γ₀(4N)`. -/
def ShimuraThetaProduct : Prop :=
  ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ (4 * N)) (f : ThreeHalvesForm N ψ),
    ∃ F : ModularForm (Gamma1 (4 * N) : Subgroup (GL (Fin 2) ℝ)) 2,
      (∀ z : ℍ, F z = theta z * f.toFun z) ∧ HasCharWt2 ψ F

/-! ## Newforms, oldforms and the Eisenstein space in weight two (coefficient form) -/

/-- The Fourier coefficient `a_n` of a function `F` on `ℍ` of period one (the `q`-expansion). -/
def fourierCoeff (F : ℍ → ℂ) (n : ℕ) : ℂ := PowerSeries.coeff n (qExpansion 1 F)

/-- A sequence restricted to the positive indices. -/
def pos (s : ℕ → ℂ) : {n : ℕ // n ≠ 0} → ℂ := fun n => s n

/-- The index set of the Atkin–Lehner–Li basis of `S_2(N, χ)`: a level `M ∣ N`, a newform `f`
of level `M` whose character induces `χ`, and a degeneracy `d ∣ N/M`. -/
structure ALLIndex (N : ℕ) (χ : DirichletCharacter ℂ N) where
  M : ℕ
  hM : M ∣ N
  [neM : NeZero M]
  f : Newform M 2
  induces : ∀ u : (ZMod N)ˣ, ((f.χ (ZMod.unitsMap hM u) : ℂˣ) : ℂ) = χ u
  d : ℕ
  hd : d ∣ N / M

attribute [instance] ALLIndex.neM

/-- The coefficient sequence of the degeneracy `f(dz)`: `n ↦ a_{n/d}(f)` (zero if `d ∤ n`). -/
def ALLIndex.seq {N : ℕ} {χ : DirichletCharacter ℂ N} (i : ALLIndex N χ) : ℕ → ℂ :=
  degen (coeff (i.f.toCuspForm : CF i.M 2)) i.d

/-- **LEAF (Atkin–Lehner, Math. Ann. 185 (1970), Thm 5 (trivial character); Li, Math. Ann. 212
(1975), Thm 3 (with character); UNREAD).** The coefficient sequences of the degeneracies
`f(dz)` of the newforms of level `M ∣ N` whose character induces `χ`, `d ∣ N/M`, are
coefficient sequences of cusp forms of `S_2(N, χ)`, are linearly independent at the positive
indices, and the positive part of the coefficient sequence of every cusp form of `S_2(N, χ)`
lies in their span. -/
def AtkinLehnerLiBasis : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    (∀ i : ALLIndex N χ, ∃ g : CF N 2, g ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ) ∧
      coeff g = i.seq) ∧
    LinearIndependent ℂ (fun i : ALLIndex N χ => pos i.seq) ∧
    ∀ g : CF N 2, g ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ) →
      pos (coeff g) ∈ Submodule.span ℂ (Set.range fun i : ALLIndex N χ => pos i.seq)

/-- The divisor sum `σ^{ψ,φ}(n) = ∑_{m ∣ n} ψ(n/m) φ(m) m` (Diamond–Shurman §4.5–4.6). -/
def sigmaPsiPhi {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors, ψ ((n / m : ℕ) : ZMod u) * φ (m : ZMod v) * (m : ℂ)

/-- The index set of the series `E_2^{ψ,φ,t}` of `E_2(N, χ)`: primitive `ψ` mod `u`, `φ` mod
`v`, with `ψφ = χ` at level `N`, `(ψφ)(−1) = 1`, `tuv ∣ N`, and `(ψ, φ)` not both trivial. -/
structure EisIndex (N : ℕ) (χ : DirichletCharacter ℂ N) where
  u : ℕ
  v : ℕ
  t : ℕ
  ψ : DirichletCharacter ℂ u
  φ : DirichletCharacter ℂ v
  primψ : ψ.IsPrimitive
  primφ : φ.IsPrimitive
  hu : u ∣ N
  hv : v ∣ N
  ht : 0 < t
  hdiv : t * u * v ∣ N
  parity : ψ (-1) * φ (-1) = 1
  char : DirichletCharacter.changeLevel hu ψ * DirichletCharacter.changeLevel hv φ = χ
  nontrivial : ¬ (u = 1 ∧ v = 1)

/-- The positive coefficients of `E_2^{ψ,φ,t}` up to the normalizing factor two:
`n ↦ σ^{ψ,φ}(n/t)` (zero if `t ∤ n`). -/
def EisIndex.seq {N : ℕ} {χ : DirichletCharacter ℂ N} (i : EisIndex N χ) : ℕ → ℂ :=
  degen (sigmaPsiPhi i.ψ i.φ) i.t

/-- The positive coefficients of `E_2(z) − t E_2(tz)` up to the factor `−24`:
`n ↦ σ(n) − t σ(n/t)`. -/
def trivialEisSeq (t : ℕ) : ℕ → ℂ :=
  fun n => ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) -
    (t : ℂ) * degen (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)) t n

/-- The index set of the series `E_2 − t E_2(t ·)` of `E_2(N, χ)`: `1 < t ∣ N`, for trivial `χ`. -/
def TrivEisIndex (N : ℕ) (χ : DirichletCharacter ℂ N) : Type :=
  {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1}

/-- The index set of the Eisenstein basis of `E_2(N, χ)` (Diamond–Shurman Thm 4.6.2): the
triples `(ψ, φ, t)` and, for trivial `χ`, the `t` of `E_2 − t E_2(t ·)`. -/
abbrev EisKey (N : ℕ) (χ : DirichletCharacter ℂ N) : Type := EisIndex N χ ⊕ TrivEisIndex N χ

/-- The positive coefficients of the Eisenstein basis element of a key (up to its normalizing
factor `2` or `−24`). -/
def eisFamily {N : ℕ} {χ : DirichletCharacter ℂ N} : EisKey N χ → ({n : ℕ // n ≠ 0} → ℂ) :=
  Sum.elim (fun i => pos i.seq) (fun t => pos (trivialEisSeq t.1))

/-- **LEAF (the Eisenstein basis in weight two; Diamond–Shurman, GTM 228, Thm 4.6.2, with the
series of §4.5–4.6; UNREAD).** `M_2(N, χ) = S_2(N, χ) ⊕ E_2(N, χ)`, and the series
`E_2^{ψ,φ,t}` together with (for trivial `χ`) `E_2 − t E_2(t ·)`, `1 < t ∣ N`, indexed by their
data, form a basis of `E_2(N, χ)`. Coefficient form at the positive indices: each basis element
is the positive part of the coefficients of a weight-two form on `Γ₁(N)` with character `χ` (the
series, divided by its normalizing factor); the indexed family is linearly independent; none of
its nonzero combinations is the coefficient sequence of a cusp form of `S_2(N, χ)`; and every
weight-two form on `Γ₁(N)` with character `χ` has positive coefficients equal to those of a cusp
form of `S_2(N, χ)` plus a combination of the family. -/
def EisensteinBasisWt2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    (∀ k : EisKey N χ, ∃ F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2,
      HasCharWt2 χ F ∧ pos (fourierCoeff F) = eisFamily k) ∧
    LinearIndependent ℂ (eisFamily (N := N) (χ := χ)) ∧
    (∀ g : CF N 2, g ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ) →
      pos (coeff g) ∈ Submodule.span ℂ (Set.range (eisFamily (N := N) (χ := χ))) →
        pos (coeff g) = 0) ∧
    ∀ F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2, HasCharWt2 χ F →
      ∃ g : CF N 2, g ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ) ∧
        pos (fourierCoeff F) - pos (coeff g) ∈
          Submodule.span ℂ (Set.range (eisFamily (N := N) (χ := χ)))

/-! ## The bundle -/

/-- **The shared printed leaves of the three constituent models** (each field UNREAD; see the
module docstring for the printed sources). -/
structure ModularGaloisLeaves : Prop where
  coeffFinite : DSCoeffExt.EigenformCoeffFieldFinite
  eichlerShimura : EichlerShimuraWt2
  carayol : BridgeB.CarayolThmAJointDet
  thetaProduct : ShimuraThetaProduct
  newformBasis : AtkinLehnerLiBasis
  eisensteinBasis : EisensteinBasisWt2

namespace ModularGaloisLeaves

variable (h : ModularGaloisLeaves)
include h

/-- The determinant leaf used by `MsEvenModel.BridgeA`, from Eichler–Shimura (PROVED). -/
theorem carayolThmADeterminant : Leaves.CarayolThmADeterminant :=
  carayolThmADeterminant_of_eichlerShimura h.eichlerShimura

/-- The coefficient field of a newform of weight two is a number field (PROVED from
`coeffFinite`). -/
theorem numberField_newform {N : ℕ} [NeZero N] (f : Newform N 2) :
    NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) :=
  haveI := h.coeffFinite N 2 (MulChar.ofUnitHom f.χ) _ le_rfl (isNormalizedEigenformDS_newform f)
  ⟨⟩

end ModularGaloisLeaves

end ZInQ.Manuscript.RC.Ms2Constituents
