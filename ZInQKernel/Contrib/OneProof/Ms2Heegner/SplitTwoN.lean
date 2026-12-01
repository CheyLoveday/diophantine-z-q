import ZInQKernel.Contrib.OneProof.Ms2Heegner.BaseZeroAssembly
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.CompanionSeven

/-!
# The primes of `2N` split in `K = ℚ(√k)`

Manuscript `diophantine_zq.tex`, tex 2595–2603 (the companion `k`: `k < 0` squarefree,
`k ≡ 1 mod 4`, and `k` a unit square at every prime of `2N`) and tex 2720–2722 (the primes of the
level split in `K`). In `K = ℚ(r)`, `r² = k`, `k ≡ 1 (mod 4)`, the integer `θ = (1 + r)/2` has
minimal polynomial `X² − X + (1 − k)/4` of discriminant `k`; a prime `p ∤ k` at which this
polynomial has two distinct roots modulo `p` splits (the library's `splitsIn_of_factor`, the
Dedekind–Kummer factorization in its printed form). For odd `p` the roots are `(1 ± c)/2` with
`c² ≡ k`; for `p = 2` and `k ≡ 1 mod 8` they are `0, 1`.

* **`splitsIn_of_unitSquareAt`** (PROVED): `UnitSquareAt p k` gives `SplitsIn K p`;
* **`splitsIn_twoN_of_companion`** (PROVED): from the seven companion conjuncts, every prime of
  `2N` splits in `K`;
* **`BaseZeroInputsN10C`**, **`baseZeroLeafGS_of_N10C`** (PROVED): the inputs of base zero after
  N10 with the splitting of `2N` derived from the companion conjuncts.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open Polynomial NumberField

variable {K : Type} [Field K] [NumberField K]

/-- `X² − X + v` has no rational root when `1 − 4v < 0` (PROVED: a root `q` gives
`(2q − 1)² = 1 − 4v`). -/
theorem no_rat_root {k v : ℤ} (hv : 4 * v = 1 - k) (hk0 : k < 0) (q : ℚ) :
    ¬ (X ^ 2 + C (-1 : ℚ) * X + C (v : ℚ)).IsRoot q := by
  intro h
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] at h
  have h1 : (2 * q - 1) ^ 2 = (k : ℚ) := by
    have hv' : (4 : ℚ) * v = 1 - k := by exact_mod_cast hv
    nlinarith [h, hv']
  have h2 : (0 : ℚ) ≤ (2 * q - 1) ^ 2 := sq_nonneg _
  rw [h1] at h2
  have : (0 : ℤ) ≤ k := by exact_mod_cast h2
  omega

/-- **A unit square at `p` splits in `ℚ(√k)`** (PROVED; tex 2595–2603, 2720–2722). -/
theorem splitsIn_of_unitSquareAt {r : K} {k : ℤ} (hr : r ^ 2 = (k : K))
    (hgen : Algebra.adjoin ℚ {r} = ⊤) (hk0 : k < 0) (hk4 : k % 4 = 1) {p : ℕ} (hp : p.Prime)
    (hsq : ZInQ.Manuscript.RC.UnitSquareAt p k) : ZInQ.Contrib.CloudB3RC53.CST.SplitsIn K p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpk, h2, hodd⟩ := hsq
  have hK2 : Module.finrank ℚ K = 2 := ZInQ.Manuscript.RC.Wiring.finrank_of_sqrt hr hgen hk0
  -- `v = (1 − k)/4`
  obtain ⟨v, hv⟩ : ∃ v : ℤ, 4 * v = 1 - k := ⟨(1 - k) / 4, by omega⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ = (1 + r) / 2 := ⟨_, rfl⟩
  have hθeq : θ ^ 2 - θ + (v : K) = 0 := by
    have hv' : (4 : K) * v = 1 - k := by exact_mod_cast hv
    have h2K : (2 : K) ≠ 0 := two_ne_zero
    rw [hθ]
    field_simp
    linear_combination hr + hv'
  have hint : IsIntegral ℤ θ := by
    refine ⟨X ^ 2 + C (-1 : ℤ) * X + C v, ?_, ?_⟩
    · monicity!
    · simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
      push_cast
      linear_combination hθeq
  obtain ⟨θ', hθ'⟩ : ∃ θ' : 𝓞 K, (θ' : K) = θ := ⟨⟨θ, hint⟩, rfl⟩
  have hmin : minpoly ℚ (θ' : K) = X ^ 2 + C ((-1 : ℤ) : ℚ) * X + C ((v : ℤ) : ℚ) := by
    rw [hθ']
    symm
    apply minpoly.eq_of_irreducible_of_monic
    · apply irreducible_of_degree_le_three_of_not_isRoot
      · have : (X ^ 2 + C ((-1 : ℤ) : ℚ) * X + C ((v : ℤ) : ℚ)).natDegree = 2 := by
          compute_degree!
        rw [this]; decide
      · intro q
        have := no_rat_root hv hk0 q
        push_cast at this ⊢
        exact this
    · simp only [map_add, map_pow, aeval_X, map_mul, aeval_C]
      change θ ^ 2 + algebraMap ℚ K ((-1 : ℤ) : ℚ) * θ + algebraMap ℚ K ((v : ℤ) : ℚ) = 0
      rw [map_intCast, map_intCast]
      push_cast
      linear_combination hθeq
    · monicity!
  have hdisc : (-1 : ℤ) ^ 2 - 4 * v = k := by omega
  by_cases hp2 : p = 2
  · subst hp2
    have hk8 := h2 rfl
    obtain ⟨w, hw⟩ : ∃ w : ℤ, v = 2 * w := ⟨v / 2, by omega⟩
    refine ZInQ.Contrib.CloudB3RC53.Splitting.splitsIn_of_factor hK2 hmin (u := -1) (v := v)
      (by rw [hdisc]; exact hpk) 0 1 ?_ ?_ ?_
    · simp
    · rw [hw]; exact ⟨w, by ring⟩
    · intro h
      simp at h
  · obtain ⟨c, hc⟩ := hodd hp2
    -- integers lifting `c` and `1/2` modulo `p`
    obtain ⟨c', hcc⟩ : ∃ c' : ℤ, ((c' : ℤ) : ZMod p) = c := ⟨(c.val : ℤ), by simp⟩
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ((2 * m : ℤ) : ZMod p) = 1 := by
      refine ⟨(((p + 1) / 2 : ℕ) : ℤ), ?_⟩
      have e : 2 * ((p + 1) / 2) = p + 1 := by omega
      have e' : ((2 * ((p + 1) / 2) : ℕ) : ZMod p) = 1 := by
        rw [e, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
      rw [show (2 * (((p + 1) / 2 : ℕ) : ℤ)) = ((2 * ((p + 1) / 2) : ℕ) : ℤ) by push_cast; ring,
        Int.cast_natCast]
      exact e'
    obtain ⟨a, ha2⟩ : ∃ a : ℤ, ((2 * a : ℤ) : ZMod p) = 1 + c := by
      refine ⟨(1 + c') * m, ?_⟩
      have : ((2 * ((1 + c') * m) : ℤ) : ZMod p) =
          ((2 * m : ℤ) : ZMod p) * ((1 + c' : ℤ) : ZMod p) := by
        push_cast; ring
      rw [this, hm, one_mul]
      push_cast
      rw [hcc]
    have hkc : ((k : ℤ) : ZMod p) = c * c := hc
    refine ZInQ.Contrib.CloudB3RC53.Splitting.splitsIn_of_factor hK2 hmin (u := -1) (v := v)
      (by rw [hdisc]; exact hpk) a (1 - a) ?_ ?_ ?_
    · simp
    · -- `4 (v − a(1 − a)) = (2a − 1)² − k ≡ 0`
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      have h4 : ((4 : ℤ) : ZMod p) ≠ 0 := by
        intro h
        have : (p : ℤ) ∣ 4 := (ZMod.intCast_zmod_eq_zero_iff_dvd 4 p).mp h
        have hp4 : p ∣ 4 := by exact_mod_cast this
        have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hp4
        interval_cases p <;> simp_all
      have key : ((4 : ℤ) : ZMod p) * ((v - a * (1 - a) : ℤ) : ZMod p) = 0 := by
        have e : ((4 : ℤ) : ZMod p) * ((v - a * (1 - a) : ℤ) : ZMod p) =
            ((2 * a : ℤ) : ZMod p) ^ 2 - 2 * ((2 * a : ℤ) : ZMod p) + ((4 * v : ℤ) : ZMod p) := by
          push_cast; ring
        rw [e, ha2, hv]
        push_cast
        rw [hkc]
        ring
      rcases mul_eq_zero.mp key with h | h
      · exact absurd h h4
      · exact h
    · -- `b − a = 1 − 2a ≡ −c ≢ 0`
      intro h
      have h0 : (((1 - a) - a : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
      have e : (((1 - a) - a : ℤ) : ZMod p) = 1 - ((2 * a : ℤ) : ZMod p) := by push_cast; ring
      rw [e, ha2] at h0
      have hc0 : c = 0 := by linear_combination -h0
      apply hpk
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp
      rw [hkc, hc0, mul_zero]

/-! ### From the companion conjuncts, and the inputs of base zero -/

section Package

open Matrix Filter IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The primes of `2N` split in the package's field** (PROVED from the seven companion conjuncts
and `K = ℚ(√k)` of the address-`0` presentation; tex 2595–2603, 2720–2722). -/
theorem pkg_splitsIn_twoN (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hcomp : CompanionFactSeven W.toRCData) {q : ℕ}
    (hq : q.Prime) (hqN : q ∣ 2 * CST.newformLevel (Ecurve ℓ)) :
    CST.SplitsIn pkg.C.K q :=
  splitsIn_of_unitSquareAt (pkg.toGenuineSelmerPackage.at_ hF 0).P.hr
    (pkg.toGenuineSelmerPackage.at_ hF 0).P.hgen hcomp.1 hcomp.2.2.2.2.2.1 hq
    (hcomp.2.2.2.2.2.2 q hq hqN)

/-- **The inputs of base zero after N10, with the splitting of `2N` derived** (tex 4330–4376):
the fields of `BaseZeroInputsN10` without `hsplitN`, `hsplit2`. Kind: definition (data). -/
structure BaseZeroInputsN10C (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Type 1 where
  cp : CSTParam (Ecurve ℓ)
  emb : Qbar →ₐ[ℚ] ℂ
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)
  hr6 : ∀ s, ¬ (pkg.fam Co Ce F hF).Ψ.r s ∣ 6 * CST.newformLevel (Ecurve ℓ) * (discr pkg.C.K).natAbs
  hrs : ∀ s, jacobiSym (discr pkg.C.K) ((pkg.fam Co Ce F hF).Ψ.r s) = 1
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  central : CentralKummerDims (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)
    (kummerK0 ‹_› pkg.C.K S hFull)
  iota : kummerH1Q ‹_› pkg.C.K S hFull →ₗ[ℚ_[2]]
    (cD1 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m1 0 → ℚ_[2])
  hcyc : ∀ x, (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1 *ᵥ iota x = 0
  hiota : ∀ x, (∃ w, iota x = (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w) →
    x = 0
  L : ℤ
  hL : L ≠ 0
  fibre : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    FibreStageInputs (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF))) L
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs
  hS : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    (fibre s hs).S = anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF) hr6
      hrs s
  hkappa : ∃ w : Fin (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0 → ℚ_[2],
    toQ (ulimVec (pkg.fam Co Ce F hF).U
      (PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
        (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG L hL
        (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF) hr6 hrs) fibre
        hS).jay) =
      iota (ratKummer ‹_› pkg.C.K S hFull hdiv
        (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF)))) +
        (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w

/-- The inputs with the splitting supplied by the companion conjuncts (definition). -/
def BaseZeroInputsN10C.toN10 {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} (hcomp : CompanionFactSeven W.toRCData)
    (M : BaseZeroInputsN10C pkg hF) : BaseZeroInputsN10 pkg hF where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  print := M.print
  hsplitN _ hq hqN := pkg_splitsIn_twoN pkg hF hcomp hq (dvd_mul_of_dvd_right hqN 2)
  hsplit2 := pkg_splitsIn_twoN pkg hF hcomp Nat.prime_two (dvd_mul_right 2 _)
  hr6 := M.hr6
  hrs := M.hrs
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  L := M.L
  hL := M.hL
  fibre := M.fibre
  hS := M.hS
  hkappa := M.hkappa

/-- **The base-zero leaf from the companion conjuncts and the inputs after N10** (PROVED). -/
theorem baseZeroLeafGS_of_N10C {pkg : GenuineSelmerPackageK W}
    (hcomp : CompanionFactSeven W.toRCData)
    (h : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
        Nonempty (BaseZeroInputsN10C pkg hF)) :
    BaseZeroLeafGS pkg :=
  baseZeroLeafGS_of_N10 fun hSel hk Co Ce F hF =>
    (h hSel hk Co Ce F hF).map (BaseZeroInputsN10C.toN10 hcomp)

end Package

end ZInQ.Contrib.OneProof.Ms2Heegner
