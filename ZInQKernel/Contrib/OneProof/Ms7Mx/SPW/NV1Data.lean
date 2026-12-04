import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StagePin
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Tie
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Pres

/-!
# NV1 at the headline's data: the hypotheses of the counted Galois rows, discharged

Non-vacuity (integrator rule 7) for `SPF.StagePin`. `SPW.stagePin_one_nonempty` (lanes a1-T + a1-I)
needs, besides the counted `hPT`, `hGD`, `hML`, two hypotheses of the counted Galois rows:
`hK : IsTotallyComplex C.K` and `hfin : ∀ s, (N.S₀ s).Finite`. Both hold at every no-chain
presentation coming from the headline's no-chain inputs, so NV1 there depends on counted binders
only:

* `level_ne_zero` (PROVED): `N(E_ℓ) ≠ 0`, from any moving character (a moving prime does not divide
  `2N`; as `Ms7Mx.E9.nc_level_ne_zero`);
* `noChainPres_h_ne_zero` (PROVED): `h_x ≠ 0`, from the presentation's square root of `h_x`;
* **`noChainPres_S₀_finite'`** (PROVED): `S₀(s)` is finite at every stage, for every no-chain
  presentation (main's `Ms7E9.noChainPres_S₀_finite`);
* `noChainPres_isTotallyComplex` (PROVED): `K` is totally complex when `k_fin < 0` (`r² = k_fin`);
* **`stagePin_one_nonempty_headline`** (PROVED, NV1): `Nonempty (StagePin (noChainPresOf I) 1)` for
  the headline's no-chain inputs `I` (`I.htc`, `noChainPres_S₀_finite'`), from the counted `hPT`,
  `hGD`, `hML` alone; `stagePin_one_nonempty_of_neg`: the same for any presentation with
  `k_fin < 0`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel ZInQ.Contrib.OneProof.Ms7Mx.E6

section Discharge

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q}

/-- **`N(E_ℓ) ≠ 0`**, from a moving character: its primes do not divide `2N`. PROVED. -/
theorem level_ne_zero (Φ : FamilyMovingCharacter C.K ℓ F.Q) :
    CST.newformLevel (Ecurve ℓ) ≠ 0 := fun h =>
  Φ.r_not_twoN 0 (by rw [h, mul_zero]; exact dvd_zero _)

/-- **`h_x ≠ 0`**: the presentation carries a nonzero square root of `h_x`. PROVED. -/
theorem noChainPres_h_ne_zero (N : NoChainPres C D F x Ψ) : F.h x ≠ 0 := fun h0 =>
  ne_zero_of_sqrt (N.sh 0) (N.hs 0) (N.hs0 0) (by rw [h0, Int.cast_zero])

/-- **`S₀(s)` is finite at every stage**, for every no-chain presentation (`{v ∣ 2N} ∪ {v ∣ h_x} ∪
`Sr(s)`; main's `noChainPres_S₀_finite`). PROVED. -/
theorem noChainPres_S₀_finite' (N : NoChainPres C D F x Ψ) : ∀ s, (N.S₀ s).Finite :=
  noChainPres_S₀_finite N (level_ne_zero Ψ) (noChainPres_h_ne_zero N)

/-- **`K` is totally complex when `k_fin < 0`** (`K = ℚ(r)`, `r² = k_fin`). PROVED. -/
theorem noChainPres_isTotallyComplex (N : NoChainPres C D F x Ψ) (hk0 : D.kfin < 0) :
    IsTotallyComplex C.K :=
  isTotallyComplex_of_sqrt N.hr hk0

end Discharge

section Headline

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b}

/-- **NV1 for any no-chain presentation with `k_fin < 0`**: `StagePin N 1` is inhabited from the
counted `hPT`, `hGD`, `hML`. PROVED. -/
theorem stagePin_one_nonempty_of_neg {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
    (N : NoChainPres C D F x Ψ) (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign) (hk0 : D.kfin < 0) :
    Nonempty (StagePin N 1) :=
  stagePin_one_nonempty N hPT hGD hML (noChainPres_isTotallyComplex N hk0)
    (noChainPres_S₀_finite' N)

/-- **NV1 at the headline's data**: for the headline's no-chain inputs `I` (the presentation of
`StartPin0F I`), `StagePin (noChainPresOf I) 1` is inhabited, from the counted `hPT`, `hGD`, `hML`
alone (total complexity is the field `I.htc`, finiteness `noChainPres_S₀_finite'`). PROVED. -/
theorem stagePin_one_nonempty_headline {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : Ms7Mx.E9.NoChainInputs (D := D) (x := x) G) (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign) :
    Nonempty (StagePin (Ms7Mx.E9.noChainPresOf I) 1) :=
  stagePin_one_nonempty _ hPT hGD hML I.htc (noChainPres_S₀_finite' _)

end Headline

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
