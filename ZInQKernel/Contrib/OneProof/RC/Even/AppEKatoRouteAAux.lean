import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteAWire

/-!
# Route A through the auxiliary twist

The Route A period comparison uses the leaves `BFHTwistNonvanishing` and `AtkinLiTwistSign` only through
`routeA_exists_twist`: an odd squarefree quadratic twist `h₀` of `E_ℓ`, of the sign of a given `h` and prime
to a given `A`, with a continuation of `L(E_ℓ^{(h₀)}, s)` nonvanishing at `s = 1`. `RouteATwistExists ℓ` is that
conclusion for all admissible inputs. It follows from the curve leaves (`routeATwistExists_of_curve`); the
assembly derives it from the newform rows.

The Route A lemmas and the constituent core are restated with `RouteATwistExists ℓ` in place of the two leaves
(`…_ra`); the proofs are those of the originals.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

/-- **Route A's auxiliary twist**: for `3 ∥ N`, a root number `w = ±1` of `E_ℓ` at level `N`, `A ≠ 0` and
`h ≠ 0`, an odd squarefree `h₀` of the sign of `h`, prime to `A`, whose twist has an `L`-continuation
nonvanishing at `1`. -/
def RouteATwistExists (ℓ : ℕ) : Prop :=
  ∀ {N : ℕ}, (3 ∣ N ∧ ¬ 9 ∣ N) → ∀ {w : ℤ}, (w = 1 ∨ w = -1) → RootNumberAt (Ecurve ℓ) N w →
    ∀ {A : ℕ}, A ≠ 0 → ∀ {h : ℤ}, h ≠ 0 →
      ∃ h₀ : ℤ, (0 < h₀ ↔ 0 < h) ∧ Odd h₀ ∧ Squarefree h₀ ∧ Nat.Coprime A h₀.natAbs ∧
        ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h₀ : ℚ)) F ∧ F 1 ≠ 0

/-- The auxiliary twist from the curve leaves (PROVED, by `routeA_exists_twist`). -/
theorem routeATwistExists_of_curve {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (hBFH : BFHTwistNonvanishing)
    (hAL : AtkinLiTwistSign) : RouteATwistExists ℓ := by
  intro N h3 w hw hFE A hA h hh
  exact routeA_exists_twist h3 hw hFE hBFH hAL hA hh

section Uniform

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- `EllKatoUniform.routeA_period_node` with the auxiliary twist in place of the two leaves (PROVED). -/
theorem EllKatoUniform.routeA_period_node_ra (K : EllKatoUniform ℓ N hℓ hNp L cE)
    (hFE : EllFunctionalEquation ℓ K.W) (hRA : RouteATwistExists ℓ)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hread : K.KatoLSReadingAll)
    {M : ℕ} [NeZero M] (Zl : KatoZetaDataLoc K.W M K.Pd) (zl : Zl.ZlocCoord)
    (hDR2 : ZD.KatoDeRhamFacts2 (Zl.toZetaDataWith zl))
    (h66 : ZD.KatoThm6_6 (Zl.toZetaDataWith zl))
    (hcd6 : Int.gcd (((Zl.toZetaDataWith zl).c : ℤ) * ((Zl.toZetaDataWith zl).ds : ℤ)) 6 = 1)
    (hdN : Int.gcd ((Zl.toZetaDataWith zl).ds : ℤ) K.W.N = 1)
    (hcN : ((Zl.toZetaDataWith zl).c : ℤ) ≡ 1 [ZMOD K.W.N])
    (hdN' : ((Zl.toZetaDataWith zl).ds : ℤ) ≡ 1 [ZMOD K.W.N])
    (hc2 : ((Zl.toZetaDataWith zl).c : ℤ) ^ 2 ≠ 1)
    (hd2 : ((Zl.toZetaDataWith zl).ds : ℤ) ^ 2 ≠ 1)
    (h : ℤ) (hh : h ≠ 0)
    (hper : ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
      ((Zl.toZetaDataWith zl).perf (Zl.toZetaDataWith zl).f₀) =
        (Zl.toZetaDataWith zl).Ωper (decide (0 < h)) •
          ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))))
    (hδ : ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
      ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD (Zl.toZetaDataWith zl)) =
        (K.bε (decide (0 < h)) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))))
    (heB : (Zl.toZetaDataWith zl).eB (decide (0 < h)) ≠ 0) :
    ∃ r : ℚ, r ≠ 0 ∧ K.Pd.Ωper (decide (0 < h)) =
      (r : ℂ) * (((if 0 < h then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if 0 < h then 1 else Complex.I) := by
  obtain ⟨w, hw, hFEw⟩ := hFE
  have h3 := (ZInQ.Contrib.EcurveMultThree.three_exact_katoLevel_and_mult K.hAdm K.W hMult).1
  have hc0 : (Zl.toZetaDataWith zl).c ≠ 0 := by
    intro h0
    rw [h0] at hcd6
    norm_num at hcd6
  have hd0 : (Zl.toZetaDataWith zl).ds ≠ 0 := by
    intro h0
    rw [h0] at hcd6
    norm_num at hcd6
  have hA : (Zl.toZetaDataWith zl).c * (Zl.toZetaDataWith zl).ds * ℓ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc0 hd0) hℓ
  obtain ⟨h₀, hsgn, hodd, hsq, hcop, F, hF, hF1⟩ := hRA h3 hw hFEw hA hh
  exact ZD.routeA_period_of_twist K.hAdm K.hLev (Zl.toZetaDataWith zl) hDR2 h66
    (fun D _ χ => K.katoLSReading_of_all hread Zl zl D χ) L _ _ hcd6 hdN hcN hdN' hc2 hd2 h
    (K.bε (decide (0 < h))) (ne_zero_of_pmPart_deltaXi Zl zl K.hxi h _ hδ) hper hδ heB
    h₀ hsgn hodd hsq
    (Nat.Coprime.coprime_mul_right hcop) (Nat.Coprime.coprime_mul_left hcop) F hF hF1

/-- `EllKatoUniform.routeA_compatAt` with the auxiliary twist in place of the two leaves (PROVED). -/
theorem EllKatoUniform.routeA_compatAt_ra (K : EllKatoUniform ℓ N hℓ hNp L cE)
    (hFE : EllFunctionalEquation ℓ K.W) (hRA : RouteATwistExists ℓ)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hread : K.KatoLSReadingAll)
    {M : ℕ} [NeZero M] (Zl : KatoZetaDataLoc K.W M K.Pd) (zl : Zl.ZlocCoord)
    (hDR2 : ZD.KatoDeRhamFacts2 (Zl.toZetaDataWith zl))
    (h66 : ZD.KatoThm6_6 (Zl.toZetaDataWith zl))
    (hcd6 : Int.gcd (((Zl.toZetaDataWith zl).c : ℤ) * ((Zl.toZetaDataWith zl).ds : ℤ)) 6 = 1)
    (hdN : Int.gcd ((Zl.toZetaDataWith zl).ds : ℤ) K.W.N = 1)
    (hcN : ((Zl.toZetaDataWith zl).c : ℤ) ≡ 1 [ZMOD K.W.N])
    (hdN' : ((Zl.toZetaDataWith zl).ds : ℤ) ≡ 1 [ZMOD K.W.N])
    (hc2 : ((Zl.toZetaDataWith zl).c : ℤ) ^ 2 ≠ 1)
    (hd2 : ((Zl.toZetaDataWith zl).ds : ℤ) ^ 2 ≠ 1)
    (h : ℤ) (hh : h ≠ 0)
    (hper : ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
      ((Zl.toZetaDataWith zl).perf (Zl.toZetaDataWith zl).f₀) =
        (Zl.toZetaDataWith zl).Ωper (decide (0 < h)) •
          ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))))
    (hδ : ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
      ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD (Zl.toZetaDataWith zl)) =
        (K.bε (decide (0 < h)) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))))
    (heB : (Zl.toZetaDataWith zl).eB (decide (0 < h)) ≠ 0) :
    KatoPeriodCompatAt (Zl.toZetaDataWith zl) L.Ωp L.Ωm (K.routeRat true) (K.routeRat false) h := by
  have hex := K.routeA_period_node_ra hFE hRA hMult hread Zl zl hDR2 h66 hcd6 hdN hcN hdN' hc2
    hd2 h hh hper hδ heB
  by_cases hpos : 0 < h
  · have hσ : decide (0 < h) = true := decide_eq_true hpos
    rw [hσ] at hex
    simp only [ite_eq_left hpos] at hex
    have hs := K.routeRat_spec true (by simpa using hex)
    simp only [ite_true] at hs
    refine ⟨?_, ?_⟩
    · rw [ite_eq_left hpos]
      exact hs.1
    · rw [hσ, ite_eq_left hpos, ite_eq_left hpos, ite_eq_left hpos]
      exact hs.2
  · have hσ : decide (0 < h) = false := decide_eq_false hpos
    rw [hσ] at hex
    simp only [ite_eq_right hpos] at hex
    have hs := K.routeRat_spec false (by simpa using hex)
    simp only [Bool.false_eq_true, ite_false] at hs
    refine ⟨?_, ?_⟩
    · rw [ite_eq_right hpos]
      exact hs.1
    · rw [hσ, ite_eq_right hpos, ite_eq_right hpos, ite_eq_right hpos]
      exact hs.2

end Uniform

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

section Build

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- `EllKatoCoreNTR.hcompat` with the auxiliary twist in place of the two leaves (PROVED). -/
theorem EllKatoCoreNTR.hcompat_ra (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hRA : RouteATwistExists ℓ)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    ZD.KatoPeriodCompatAt (P.Zl.toZetaDataWith P.zl) L.Ωp L.Ωm K.rp K.rm (fam.h x) := by
  have h := K.routeA_compatAt_ra hFE hRA hMult hLSA P.Zl P.zl P.hDR2 P.h66 P.hcd6 P.hdN P.hcN P.hdN'
    P.hc2 P.hd2 (fam.h x) (fam.sqfree x).ne_zero P.hper P.hδ P.heB
  rw [hrp, hrm]
  exact h

/-- `EllKatoCoreNTR.toNT` with the auxiliary twist in place of the two leaves (a definition). -/
def EllKatoCoreNTR.toNT_ra (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hRA : RouteATwistExists ℓ)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    EllKatoCoreNT K fam x invv invR h1 hloc C eM where
  Zl₀ := P.Zl₀
  zl := P.zl
  hDR2 := P.hDR2
  h97 := P.h97
  h66 := P.h66
  hcd6 := P.hcd6
  hdN := P.hdN
  hcN := P.hcN
  hdN' := P.hdN'
  hc2 := P.hc2
  hd2 := P.hd2
  hBs := P.hBs
  hper := P.hper
  hδ := P.hδ
  heB := P.heB
  s := P.s
  hs := P.hs
  hs2 := P.hs2
  ι := P.ι
  hι := P.hι
  hcdS := P.hcdS
  F := P.F
  hF := P.hF
  csq := P.csq
  m := P.m
  hcsq := P.hcsq
  hm := P.hm
  hℓh := P.hℓh
  FE0 := P.FE0
  hFE0 := P.hFE0
  hBF := P.hBF
  hM := P.hM
  t₀ := P.t₀
  ht₀ := P.ht₀
  e₁ := P.e₁
  e₂ := P.e₂
  hbasis := P.hbasis
  Dv := P.Dv
  hDalt := P.hDalt
  hDtors := P.hDtors
  hDe := P.hDe
  hcyc := P.hcyc
  hcompat := P.hcompat_ra hFE hRA hMult hLSA hrp hrm
  hread := P.hread hLSA

theorem EllKatoCoreNTR.toNT_ra_Zl (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hRA : RouteATwistExists ℓ)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    (P.toNT_ra hFE hRA hMult hLSA hrp hrm).Zl = P.Zl :=
  rfl

theorem EllKatoCoreNTR.toNT_ra_zl (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hRA : RouteATwistExists ℓ)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    (P.toNT_ra hFE hRA hMult hLSA hrp hrm).zl = P.zl :=
  rfl

theorem EllKatoCoreNTR.toNT_ra_FE0 (P : EllKatoCoreNTR K fam x invv invR h1 hloc C eM)
    (hFE : EllFunctionalEquation ℓ K.W) (hRA : RouteATwistExists ℓ)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hLSA : K.KatoLSReadingAll)
    (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false) :
    (P.toNT_ra hFE hRA hMult hLSA hrp hrm).FE0 = P.FE0 :=
  rfl

end Build

end ZInQ.Manuscript.RC.Even.ExpStar
