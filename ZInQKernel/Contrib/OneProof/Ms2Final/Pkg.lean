import ZInQKernel.Contrib.OneProof.MsRetarget.FinalGS
import ZInQKernel.Contrib.OneProof.MsProp96.Summary
import ZInQKernel.Contrib.OneProof.RC.LambdaCoef.FullTorsionGood
import ZInQKernel.Contrib.OneProof.Ms2Final.PkgBaseZero
import ZInQKernel.Contrib.OneProof.Ms2Final.PkgClearing

/-!
# Lane N11, group D2: the package fields of `PostLeavesMSGS`

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603); Proposition 9.6
(tex 4915–4918, 4976–5197).

Adapters for the package fields of `MsRetarget.PostLeavesMSGS`, at the package
`genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
hS2N serre cmj hℓ frobTrace milne iwasawa S addr`.

* `pkg2_prim_regular_of_switchPrimesRegular`, `pkg2_prim_regular` (PROVED): the field
  `prim_regular` from the regularity leaf at the switch-needed primes (`SwitchPrimesRegular`,
  equivalently the right side of `primRegularG_iff_finite_switchPrimes`: a finite set of
  height-one primes per address);
* `pkg2_elliptic` (PROVED): the field `elliptic` from `0 < ℓ`;
* `pkg2_baseChange_eq`, `pkg2_full` (PROVED): the field `full` (`E[2^∞]` rational over `K_S`)
  for any support `S` containing the places above `6ℓ` (good reduction of
  `y² = x(x − ℓ)(x + 3ℓ)` outside `6ℓ`, then `hasFullTwoTorsion_of_goodReduction`);
* `pkg2_fieldInputs_of_seven` (PROVED): the arithmetic of the final `k` asked by the base-zero
  adapter (`Pkg2FieldInputs`) from the seven companion conjuncts;
* `pkg2Pkg` (abbreviation): the package of `PostLeavesMSGS` at its binders;
* `pkg2_prim_regular_finalGS`, `pkg2_prim_regular_finalGS'`, `pkg2_base_zero_finalGS`,
  `pkg2_clearing_finalGS` (PROVED): the adapters at the binders of `PostLeavesMSGS`.

The base-zero adapters are in `Ms2Final.PkgBaseZero`, the clearing adapters in
`Ms2Final.PkgClearing`.

Kinds: an abbreviation and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.UniformSwitch
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.MsProp96

/-! ## Primitive regularity on a general package -/

section General

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **`prim_regular` from the regularity leaf at the switch-needed primes** (Proposition 9.6,
tex 4976–5194): the package leaf `PrimRegularG pkg` from `SwitchPrimesRegular pkg`, regularity of
the primitive coordinate at the height-one primes `𝔭 ≠ (2)` where the actual start stage has fibre
dimension different from one. Exact adapter (`primRegularG_iff_switchPrimesRegular`).
Kind: PROVED. -/
theorem pkg2_prim_regular_of_switchPrimesRegular (pkg : GenuineSelmerPackage W)
    (h : SwitchPrimesRegular pkg) : PrimRegularG pkg :=
  (primRegularG_iff_switchPrimesRegular pkg).2 h

/-- **`prim_regular` from the regularity leaf at finitely many primes per address** (tex 4934,
5157–5158): the right side of `primRegularG_iff_finite_switchPrimes`. Exact adapter.
Kind: PROVED. -/
theorem pkg2_prim_regular (pkg : GenuineSelmerPackage W)
    (h : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
        ∀ hne : (pkg.at_ hF x).uPrimG ≠ 0,
          ∃ E : Set (Ideal Lambda), E.Finite ∧
            (∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1),
              (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1 → P ∈ E) ∧
            ∀ P ∈ E, ∀ [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
              RegularAt P (pkg.at_ hF x).uPrimG) :
    PrimRegularG pkg :=
  (primRegularG_iff_finite_switchPrimes pkg).2 h

end General

/-! ## The fields `elliptic` and `full` -/

/-- **The field `elliptic`** (PROVED): `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` is elliptic for `0 < ℓ`
(`ecurve_isElliptic`). -/
theorem pkg2_elliptic {ℓ : ℕ} (hℓ : 0 < ℓ) : (Ecurve ℓ).IsElliptic :=
  ZInQ.Manuscript.RC.PrintsArith.ecurve_isElliptic hℓ

/-- The base change of `E_ℓ` to a number field is `y² = x(x − ℓ)(x + 3ℓ)` (PROVED). -/
theorem pkg2_baseChange_eq (ℓ : ℕ) (K : Type) [Field K] [NumberField K] :
    (Ecurve ℓ).baseChange K = ZInQ.Manuscript.RC.CoefModules.curveEll (ℓ : K) := by
  ext <;> simp [ZInQ.Manuscript.RC.CoefModules.curveEll, ZInQ.Manuscript.RC.CoefModules.cubicCurve,
    ZInQ.Manuscript.curve] <;> ring

/-- **The field `full`: `E[2^∞]` is rational over `K_S`** (tex 2747–2781) for every support `S`
containing the places above `6ℓ`: `E_ℓ` has good reduction at every other place
(`hasGoodReductionAt_curveEll`), and `hasFullTwoTorsion_of_goodReduction` (Néron–Ogg–Shafarevich
direction, proved in the tree). Kind: PROVED. -/
theorem pkg2_full {ℓ : ℕ} {K : Type} [Field K] [NumberField K] [(Ecurve ℓ).IsElliptic]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), ((6 * ℓ : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion K S ((Ecurve ℓ).baseChange K) := by
  refine ZInQ.Manuscript.RC.LambdaCoef.hasFullTwoTorsion_of_goodReduction
    (fun v hv => hS v ?_) (fun v hv => ?_)
  · have : ((6 * ℓ : ℕ) : 𝓞 K) = 2 * ((3 * ℓ : ℕ) : 𝓞 K) := by push_cast; ring
    rw [this]
    exact Ideal.mul_mem_right _ _ hv
  · have h6 : ((6 * ℓ : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => hv (hS v h)
    rw [pkg2_baseChange_eq]
    refine ZInQ.Manuscript.RC.DivisionPoints.hasGoodReductionAt_curveEll v ?_
      (fun h => h6 ?_) (fun h => h6 ?_)
    · have hl : ((ℓ : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => h6 (by
        rw [Nat.cast_mul]; exact Ideal.mul_mem_left _ _ h)
      exact_mod_cast ZInQ.Manuscript.RC.DivisionPoints.valuation_natCast_eq_one v hl
    · have : ((6 * ℓ : ℕ) : 𝓞 K) = 2 * ((3 * ℓ : ℕ) : 𝓞 K) := by push_cast; ring
      rw [this]; exact Ideal.mul_mem_right _ _ h
    · have : ((6 * ℓ : ℕ) : 𝓞 K) = 3 * ((2 * ℓ : ℕ) : 𝓞 K) := by push_cast; ring
      rw [this]; exact Ideal.mul_mem_right _ _ h

/-! ## The arithmetic of the final `k` from the companion conjuncts -/

/-- **`Pkg2FieldInputs` from the seven companion conjuncts** (tex 2595–2603): `k < 0`,
squarefree, `k ≡ 1 (mod 4)` and a unit square at the primes of `2N` are among them.
Kind: PROVED. -/
theorem pkg2_fieldInputs_of_seven {ℓ : ℕ} {W : WData ℓ}
    (hcomp : ZInQ.Contrib.OneProof.GenuineSelmerW.CompanionFactSeven W.toRCData) :
    Pkg2FieldInputs W :=
  ⟨hcomp.1, hcomp.2.1, hcomp.2.2.2.2.2.1, hcomp.2.2.2.2.2.2⟩

/-! ## At the binders of `PostLeavesMSGS` -/

section FinalGS

open ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}

/-- **The package of `PostLeavesMSGS`** at its binders: `genuineSelmerPackageK_of_companionSeven`
at the seven conjuncts of the companion leaf. Kind: abbreviation. -/
abbrev pkg2Pkg [(Ecurve ℓ).IsElliptic] (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (serre : SerreThm3) (cmj : CMjInteger) (frobTrace : FrobeniusTrace (Ecurve ℓ))
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))]
    (addr : CompanionAddressDataSeven ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S) :
    GenuineSelmerPackageK ((canonDataK D kSel ℓ h).withChoices h δ) :=
  genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
    hS2N serre cmj hℓ frobTrace milne iwasawa S addr

variable [(Ecurve ℓ).IsElliptic] (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    {serre : SerreThm3} {cmj : CMjInteger} {frobTrace : FrobeniusTrace (Ecurve ℓ)}
    {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))))}
    [HasFullTwoTorsion ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))]
    {addr : CompanionAddressDataSeven ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S}

/-- **The field `prim_regular` of `PostLeavesMSGS`** from `SwitchPrimesRegular` over the package.
`hℓ`, `hodd` and `companion` are explicit: they enter the package only through proofs.
Kind: PROVED. -/
theorem pkg2_prim_regular_finalGS
    (hsw : SwitchPrimesRegular (genuineSelmerPackageK_of_companionSeven
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S addr).toGenuineSelmerPackage) :
    PrimRegularG (genuineSelmerPackageK_of_companionSeven
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S addr).toGenuineSelmerPackage :=
  pkg2_prim_regular_of_switchPrimesRegular _ hsw

/-- The same through the abbreviation `pkg2Pkg` (PROVED; the conclusion is the field's type up to
unfolding the abbreviation). -/
theorem pkg2_prim_regular_finalGS'
    (hsw : SwitchPrimesRegular
      (pkg2Pkg hℓ hodd hS2N companion serre cmj frobTrace milne iwasawa S
        addr).toGenuineSelmerPackage) :
    PrimRegularG
      (pkg2Pkg hℓ hodd hS2N companion serre cmj frobTrace milne iwasawa S
        addr).toGenuineSelmerPackage :=
  pkg2_prim_regular_of_switchPrimesRegular _ hsw

/-- **The field `base_zero` of `PostLeavesMSGS`** (tex 4330–4376) from the splitting bridge and
the anchored inputs at every final family; the arithmetic of `k` comes from the companion leaf
(`pkg2_fieldInputs_of_seven`). Kind: PROVED. -/
theorem pkg2_base_zero_finalGS
    (split : pkg2Gap_split (genuineSelmerPackageK_of_companionSeven
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S addr))
    (anchored : SelmerCorankOneOverK ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin →
      AnalyticRank (Etw ℓ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family,
        ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
          Nonempty (Pkg2AnchoredInputs (genuineSelmerPackageK_of_companionSeven
            (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace
            milne iwasawa S addr) hF
            (pkg2_hu _ (pkg2_fieldInputs_of_seven
              (companionFactSeven_of_companionLeaf companion hodd))))) :
    ZInQ.Contrib.OneProof.MsHeegnerStages.BaseZeroLeafGS
      (genuineSelmerPackageK_of_companionSeven
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
        iwasawa S addr) :=
  pkg2_base_zero ⟨pkg2_fieldInputs_of_seven (companionFactSeven_of_companionLeaf companion hodd),
    split, anchored⟩

/-- **The field `clearing` of `PostLeavesMSGS`** (tex 5208–5645) from the stagewise data at every
final family (`Pkg2ClearingInputs`); Lemma 8.10 comes from the package. Kind: PROVED. -/
theorem pkg2_clearing_finalGS {cE : ℕ}
    (hclr : Pkg2ClearingInputs (genuineSelmerPackageK_of_companionSeven
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S addr) cE) :
    ZInQ.Contrib.OneProof.MsRetarget.ClearingLeafS
      (genuineSelmerPackageK_of_companionSeven
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
        iwasawa S addr) cE :=
  pkg2_clearing hclr

end FinalGS

end ZInQ.Contrib.OneProof.Ms2Final
