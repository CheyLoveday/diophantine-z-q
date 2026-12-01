import ZInQKernel.Contrib.RC53Assist.IntegralDuality.IntegralTraceLocality
import ZInQKernel.Contrib.RC53Assist.IntegralDuality.IntegralCoefficientLimit
import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge

/-!
# Finite cyclotomic levels of the integral cyclotomic line

For a number field `K`, a finite set `S` of finite places containing those above `2`, and the
`2`-adic cyclotomic line `ℤ₂(1)` of `G_{K,S}`, this file records the vanishing of continuous
cohomology above degree two, at every finite level `ℤ/2^k(1)` and for `ℤ₂(1)` itself, globally
and at each place of `S`, from the cited finiteness and dimension statements (Milne,
*Arithmetic Duality Theorems*, 2nd ed., I.2.1, I.2.3, I.4.10(c), I.4.15).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R8

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.RC53Assist.IntegralDuality ZInQ.Contrib.RC53Assist.InnerLimitArith
open ZInQ.Contrib.RC53Assist.CalibrationShape ZInQ.Contrib.RC53Assist.Finiteness

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  [HasTwoPowerRoots K S]

/-- The finite level `ℤ/2^k(1)` has `2^k` elements. -/
theorem natCard_level (k : ℕ) : Nat.card (FiniteCyclotomicLine K S k) = 2 ^ k := by
  change Nat.card (ZMod (2 ^ k)) = 2 ^ k
  rw [Nat.card_zmod]

/-- The order of a finite level is invertible outside `S`. -/
theorem natCard_level_mem (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (k : ℕ) (v : HeightOneSpectrum (𝓞 K))
    (hv : ((Nat.card (FiniteCyclotomicLine K S k) : ℕ) : 𝓞 K) ∈ v.asIdeal) : v ∈ S := by
  apply h2 v
  rw [natCard_level, Nat.cast_pow] at hv
  exact v.isPrime.mem_of_pow_mem k (by exact_mod_cast hv)

/-- Equivariance of the level projections for a decomposition group. -/
theorem isEquivariantLevels_res (v : HeightOneSpectrum (𝓞 K)) :
    IsEquivariantLevels (Gloc K v) (T := ResMod (locMap K S v) (IntegralTate1 K S))
      (L := fun k => ResMod (locMap K S v) (FiniteCyclotomicLine K S k))
      (integralCoefficientProj K S) :=
  fun k g t => integralCoefficient_isEquivariantLevels K S k (locMap K S v g) t

/-- The level projections for a decomposition group form a two-adic limit. -/
theorem isTwoAdicLimit_res (v : HeightOneSpectrum (𝓞 K)) :
    IsTwoAdicLimit (T := ResMod (locMap K S v) (IntegralTate1 K S))
      (L := fun k => ResMod (locMap K S v) (FiniteCyclotomicLine K S k))
      (integralCoefficientProj K S) :=
  integralCoefficient_isTwoAdicLimit K S

/-- Global finite-level vanishing above degree two. -/
theorem global_level_subsingleton (hGD : MilneGlobalDimensionTwo) (hK : IsTotallyComplex K)
    (hS : S.Finite) (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (k : ℕ) (n : ℤ) (hn : 2 < n) :
    Subsingleton ((natCx (contCochains ℤ (GKS K S) (FiniteCyclotomicLine K S k))).toCC.homology
      n) :=
  hGD K hK S hS (FiniteCyclotomicLine K S k) inferInstance (natCard_level_mem h2 k) n hn

/-- Local finite-level vanishing above degree two. -/
theorem local_level_subsingleton (hLD : MilneLocalDimensionTwo) (v : HeightOneSpectrum (𝓞 K))
    (k : ℕ) (n : ℤ) (hn : 2 < n) :
    Subsingleton ((natCx (contCochains ℤ (Gloc K v)
      (ResMod (locMap K S v) (FiniteCyclotomicLine K S k)))).toCC.homology n) :=
  hLD K v (ResMod (locMap K S v) (FiniteCyclotomicLine K S k))
    (inferInstanceAs (Finite (FiniteCyclotomicLine K S k))) n hn

/-- Global finite-level finiteness. -/
theorem global_level_finite (hglob : MilneGlobalFiniteness) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (k : ℕ) (n : ℤ) :
    Finite ((natCx (contCochains ℤ (GKS K S) (FiniteCyclotomicLine K S k))).toCC.homology n) :=
  hglob K S hS ℤ (FiniteCyclotomicLine K S k) inferInstance (natCard_level_mem h2 k) n

/-- Local finite-level finiteness. -/
theorem local_level_finite (hloc : MilneLocalFiniteness) (v : HeightOneSpectrum (𝓞 K))
    (k : ℕ) (n : ℤ) :
    Finite ((natCx (contCochains ℤ (Gloc K v)
      (ResMod (locMap K S v) (FiniteCyclotomicLine K S k)))).toCC.homology n) :=
  hloc K v ℤ (ResMod (locMap K S v) (FiniteCyclotomicLine K S k))
    (inferInstanceAs (Finite (FiniteCyclotomicLine K S k))) n

/-- `H^n(G_{K,S}, ℤ₂(1)) = 0` for `n > 2`. -/
theorem global_tate1_subsingleton (hglob : MilneGlobalFiniteness) (hGD : MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (n : ℤ) (hn : 2 < n) :
    Subsingleton ((natCx (contCochains ℤ_[2] (GKS K S) (IntegralTate1 K S))).toCC.homology n) :=
  twoAdic_homology_subsingleton (integralCoefficient_isTwoAdicLimit K S)
    (integralCoefficient_isEquivariantLevels K S)
    (fun k m => global_level_finite hglob hS h2 k m) n
    (fun k => global_level_subsingleton hGD hK hS h2 k n hn)

/-- `H^n(G_{K_v}, ℤ₂(1)) = 0` for `n > 2`. -/
theorem local_tate1_subsingleton (hloc : MilneLocalFiniteness) (hLD : MilneLocalDimensionTwo)
    (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) (hn : 2 < n) :
    Subsingleton ((natCx (contCochains ℤ_[2] (Gloc K v)
      (ResMod (locMap K S v) (IntegralTate1 K S)))).toCC.homology n) :=
  twoAdic_homology_subsingleton (isTwoAdicLimit_res v)
    (isEquivariantLevels_res v)
    (fun k m => local_level_finite hloc v k m) n
    (fun k => local_level_subsingleton hLD v k n hn)

/-- `H^n(G_{K_v}, ℤ₂(1))` is finitely generated. -/
theorem local_tate1_moduleFinite (hloc : MilneLocalFiniteness) (v : HeightOneSpectrum (𝓞 K))
    (n : ℤ) :
    Module.Finite ℤ_[2] ((natCx (contCochains ℤ_[2] (Gloc K v)
      (ResMod (locMap K S v) (IntegralTate1 K S)))).toCC.homology n) :=
  moduleFinite_homology_of_twoAdicLimit (isTwoAdicLimit_res v)
    (isEquivariantLevels_res v) (fun k m => local_level_finite hloc v k m) n

end ZInQ.Contrib.OneProof.Ms7Mx.R8
