import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteAWire
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteA
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoChoice
import ZInQKernel.Contrib.OneProof.RC.Even.EllPlaces
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilne81All
import ZInQKernel.Contrib.OneProof.RC.Even.GaussSqrtCyc
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1
import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharConductor
import ZInQKernel.Contrib.OneProof.K16KatoE1EllFinal
import ZInQKernel.Contrib.OneProof.K16KatoDyadic

/-!
# Elementary witnesses of the per-constituent Kato data

The per-constituent structure `EllKatoCoreNTR` carries, besides Kato's readings, elementary
witnesses: the smoothing integers `c = d` with their arithmetic conditions and the bound `Bs`, a
square root of `h` in `ℚ(ζ_{4|h|})`, the complex embedding sending the chosen root of unity to
`e^{2πi/m}`, the squarefree decomposition of `ℓ h`, and the Milne 8.1 instance for the twist. This
file constructs them.

* `k5e`, `k5Nodd`, `k5Val`: an explicit smoothing integer `1 + 2^e · (3 · N_odd · F)` whose exponent
  `e = max 2 (v₂ N)` depends on the level only; `k5Shape_val` proves the shape `K5Shape`.
* `familyF_odd`: the family conductor `F` is odd.
* `ellChiM`, `isOpen_ker_ellChiM`, `ellChiM_apply`: the product character `χ_O · χ_4` of a
  constituent, with open kernel and its factorization (by definition).
* `exists_csq_m`: the squarefree decomposition `ℓ h = c · m²`.
* `EllKatoCoreKato`: the structure without these witnesses (the smoothing integers of its node are
  tied to `K5Shape`, and `Bs = 2 (e + 1)`; the continuation of `L(E^h, s)` is an existence
  statement), and `EllKatoCoreNTR.ofKato`, which builds the full
  structure from it and the leaf `MilneEC2Prop81All`. The arithmetic conditions come from `k5_fields`,
  the square root from `gaussSqrt_exists_cyclotomicField` and the embedding from
  `ZD.routeA_exists_iota`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

section K5

/-- The exponent used for the smoothing integers; it depends on the level only. -/
def k5e (N : ℕ) : ℕ := max 2 (N.factorization 2)

/-- The odd part of `N`. -/
def k5Nodd (N : ℕ) : ℕ := N / 2 ^ N.factorization 2

/-- The smoothing integer `1 + 2^e · (3 · N_odd · F)`. -/
def k5Val (N F : ℕ) : ℕ := 1 + 2 ^ k5e N * (3 * k5Nodd N * F)

/-- The explicit smoothing integers have the shape `K5Shape`. -/
theorem k5Shape_val {N F : ℕ} (hN : N ≠ 0) (hF : Odd F) :
    K5Shape N F (k5e N) (k5Val N F) (k5Val N F) := by
  refine ⟨le_max_left _ _, k5Nodd N, ?_, ?_, rfl, rfl⟩
  · have h1 : 2 ^ N.factorization 2 * k5Nodd N = N := Nat.ordProj_mul_ordCompl_eq_self N 2
    calc N = 2 ^ N.factorization 2 * k5Nodd N := h1.symm
      _ ∣ 2 ^ k5e N * k5Nodd N :=
          Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (le_max_right _ _)) _
  · refine Nat.odd_mul.mpr ⟨?_, hF⟩
    have h2 : ¬ 2 ∣ k5Nodd N := Nat.not_dvd_ordCompl Nat.prime_two hN
    exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2)

end K5

section Family

variable {N : ℕ}

/-- The family conductor `F = lcm |h(x)|` is odd. -/
theorem familyF_odd (fam : BinaryFamily N) : Odd (familyF fam) := by
  have hprod : Nat.Coprime 2 (∏ x ∈ (Finset.univ : Finset (Fin fam.b → ZMod 2)), (fam.h x).natAbs) :=
    Nat.Coprime.prod_right fun x _ => Nat.coprime_two_left.mpr (Int.natAbs_odd.mpr (fam.odd x))
  have hdvd := Finset.lcm_dvd_prod (Finset.univ : Finset (Fin fam.b → ZMod 2))
    (fun x => (fam.h x).natAbs)
  exact Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_right hdvd hprod)

end Family

section Character

variable {N₀ : ℕ}

/-- The product character `χ_O · χ_4` of a constituent (the character of the family reading). -/
def ellChiM (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ :=
  katoEllChiO fam x (Assembled.ellψ fam x) * katoDyChar chi4Unit

theorem ellChiM_apply (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ellChiM fam x σ = katoEllChiO fam x (Assembled.ellψ fam x) σ * katoDyChar chi4Unit σ :=
  rfl

/-- The product character has open kernel. -/
theorem isOpen_ker_ellChiM (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2) :
    IsOpen ((ellChiM fam x).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) := by
  refine Subgroup.isOpen_mono (H₁ := (katoEllChiO fam x (Assembled.ellψ fam x)).ker ⊓
    (katoDyChar chi4Unit).ker) ?_ ?_
  · intro σ hσ
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hσ
    rw [MonoidHom.mem_ker, ellChiM_apply, hσ.1, hσ.2, one_mul]
  · rw [Subgroup.coe_inf]
    exact (isOpen_ker_katoEllChiO fam x _).inter (isOpen_ker_katoDyChar _)

end Character

/-- The squarefree decomposition `ℓ h = c · m²` with `c` squarefree and `m ≠ 0`. -/
theorem exists_csq_m {ℓ : ℕ} (hℓ : ℓ ≠ 0) {h : ℤ} (hh : h ≠ 0) :
    ∃ csq m : ℤ, Squarefree csq ∧ m ≠ 0 ∧ (ℓ : ℤ) * h = csq * m ^ 2 := by
  obtain ⟨e, d, hed, hsq⟩ := exists_sq_mul_squarefree ((ℓ : ℤ) * h)
  refine ⟨d, e, hsq, ?_, by rw [← hed]; ring⟩
  rintro rfl
  have h0 : (ℓ : ℤ) * h = 0 := by rw [← hed]; ring
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact hℓ (by exact_mod_cast h1)
  · exact hh h1

section Reduced

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- The per-constituent Kato data without the elementary witnesses constructed in this file. The
smoothing integers of the node have the shape `K5Shape` with exponent `e`, the uniform bound `Bs`
equals `2 (e + 1)`, and the continuation of the twisted `L`-function is stated as an existence
statement. All other fields are those of `EllKatoCoreNTR`, with the same statements. -/
structure EllKatoCoreKato (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) [(ellE ℓ (fam.h x)).IsElliptic]
    (invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS)
    (hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal)
    (C : CentralLengthGalois)
    (eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L) where
  /-- Kato's native data node of the family -/
  Zl₀ : KatoZetaDataLocPre K.W K.Mk K.Pd
  /-- the per-coordinate local classes -/
  zl : (katoNodeOf K Zl₀).ZlocCoord
  /-- Kato §6.3, pp. 161–162 -/
  hDR2 : ZD.KatoDeRhamFacts2 ((katoNodeOf K Zl₀).toZetaDataWith zl)
  /-- Kato, Theorem 9.7, p. 189, at the level `m = 4D′` -/
  h97 : ZD.KatoThm9_7Lvl (katoNodeOf K Zl₀)
  /-- Kato, Theorem 6.6, p. 163 -/
  h66 : ZD.KatoThm6_6 ((katoNodeOf K Zl₀).toZetaDataWith zl)
  /-- the exponent of the smoothing integers -/
  e : ℕ
  /-- the smoothing integers of the node have the shape `K5Shape` -/
  hK5 : K5Shape K.W.N (familyF fam) e ((katoNodeOf K Zl₀).toZetaDataWith zl).c
    ((katoNodeOf K Zl₀).toZetaDataWith zl).ds
  /-- the uniform bound is `2 (e + 1)` -/
  hBsK : K.Bs = 2 * ((e : ℤ) + 1)
  /-- the period component (as in `EllKatoCoreNTR.hper`) -/
  hper : (ZD.pmPart ((katoNodeOf K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1))
      (((katoNodeOf K Zl₀).toZetaDataWith zl).perf ((katoNodeOf K Zl₀).toZetaDataWith zl).f₀) =
    ((katoNodeOf K Zl₀).toZetaDataWith zl).Ωper (decide (0 < fam.h x)) •
      1 ⊗ₜ[ℚ] ((katoNodeOf K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x))
  /-- the `δ` component (as in `EllKatoCoreNTR.hδ`) -/
  hδ : (ZD.pmPart ((katoNodeOf K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1))
      (1 ⊗ₜ[ℚ] deltaXiZD ((katoNodeOf K Zl₀).toZetaDataWith zl)) =
    ↑(K.bε (decide (0 < fam.h x))) •
      1 ⊗ₜ[ℚ] ((katoNodeOf K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x))
  /-- the eigenvector is nonzero -/
  heB : ((katoNodeOf K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)) ≠ 0
  /-- the twisted `L`-function has an entire continuation (an existence statement) -/
  hF : ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) ↑(fam.h x)) F
  /-- the constant term -/
  FE0 : ℚ_[2]
  /-- the constant term is nonzero -/
  hFE0 : FE0 ≠ 0
  /-- the constant term is bounded -/
  hBF : |FE0.valuation| ≤ K.BF
  /-- a generator of `C.Tp` -/
  t₀ : C.Tp
  /-- `t₀` generates -/
  ht₀ : ℤ_[2] ∙ t₀ = ⊤
  /-- first basis vector of `C.P` modulo torsion -/
  e₁ : C.P
  /-- second basis vector of `C.P` modulo torsion -/
  e₂ : C.P
  /-- `e₁, e₂` span modulo torsion -/
  hbasis : ∀ (v : C.P), ∃ (c₁ : ℤ_[2]) (c₂ : ℤ_[2]),
    v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] C.P
  /-- the alternating form -/
  Dv : C.P →ₗ[ℤ_[2]] C.P →ₗ[ℤ_[2]] ℤ_[2]
  /-- `Dv` is alternating -/
  hDalt : ∀ (v : C.P), (Dv v) v = 0
  /-- `Dv` kills torsion in the first slot -/
  hDtors : ∀ (v w : C.P), v ∈ Submodule.torsion ℤ_[2] C.P → (Dv v) w = 0
  /-- `Dv e₁ e₂ = 1` -/
  hDe : (Dv e₁) e₂ = 1
  /-- `C.M` is cyclic modulo torsion -/
  hcyc : ∃ (g : C.M), ∀ (y : C.M), ∃ (c : ℤ_[2]), y - c • g ∈ Submodule.torsion ℤ_[2] C.M

variable {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal} {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- The full constituent structure, from the reduced one and the leaf `MilneEC2Prop81All`. -/
def EllKatoCoreNTR.ofKato (P : EllKatoCoreKato K fam x invv invR h1 hloc C eM)
    (hM81 : MilneEC2Prop81All) : EllKatoCoreNTR K fam x invv invR h1 hloc C eM :=
  let hcd := k5_fields (D := 4 * (fam.h x).natAbs) (hpar := fam.h x) P.hK5 P.hBsK
    (dvd_refl _) (natAbs_dvd_familyF fam x)
  let hS := gaussSqrt_exists_cyclotomicField (fam.odd x) (fam.sqfree x)
  let hI := ZD.routeA_exists_iota (4 * (fam.h x).natAbs)
  let hQ := exists_csq_m hℓ (fam.sqfree x).ne_zero
  { Zl₀ := P.Zl₀
    zl := P.zl
    hDR2 := P.hDR2
    h97 := P.h97
    h66 := P.h66
    hcd6 := hcd.1
    hdN := hcd.2.1
    hcN := hcd.2.2.1
    hdN' := hcd.2.2.2.1
    hc2 := hcd.2.2.2.2.1
    hd2 := hcd.2.2.2.2.2.1
    hBs := hcd.2.2.2.2.2.2.1
    hper := P.hper
    hδ := P.hδ
    heB := P.heB
    s := hS.choose
    hs := hS.choose_spec.1
    hs2 := hS.choose_spec.2
    ι := hI.choose
    hι := hI.choose_spec
    hcdS := hcd.2.2.2.2.2.2.2
    F := P.hF.choose
    hF := P.hF.choose_spec
    csq := hQ.choose
    m := hQ.choose_spec.choose
    hcsq := hQ.choose_spec.choose_spec.1
    hm := hQ.choose_spec.choose_spec.2.1
    hℓh := hQ.choose_spec.choose_spec.2.2
    FE0 := P.FE0
    hFE0 := P.hFE0
    hBF := P.hBF
    hM := hM81 _ _
    t₀ := P.t₀
    ht₀ := P.ht₀
    e₁ := P.e₁
    e₂ := P.e₂
    hbasis := P.hbasis
    Dv := P.Dv
    hDalt := P.hDalt
    hDtors := P.hDtors
    hDe := P.hDe
    hcyc := P.hcyc }

end Reduced

end ZInQ.Manuscript.RC.Even.ExpStar
