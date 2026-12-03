import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.NoChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.StageIota

/-!
# Q2′, part 14: the stage comparisons of the no-chain slots (piece D of CP4)

The stage comparisons `ιₛ` of `StageIota.lean`, instantiated at the no-chain presentation `N` of
an address. The ingredients at the stage `s = s' + 1`:
* the stage complex `cx0 N s` (Ms7E9: genuine support complex over `G_{K,S₀(s)}` with the old
  Kummer/full conditions and no chain place);
* the compact Kummer complex `C_K` of `W = E^{(h_x)}` over a support `S ⊆ S₀(s)` containing the
  places above `2N`;
* `ψ = (1 + t)^{(·)}` (`N.hψf`), so the constant coefficient of `α_s` is `χ_h`
  (`acoefConst_alphaStage_expU`).

At `s = 0` the map is zero: base change to `Rz 0 = 0`.

* `acoefConst_expU`, `acoefConst_alphaStage_expU` (PROVED).
* `ncIota` (definition): the `StageMaps` input of `nc_centralKummerDims`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex (GKS Places)
open ZInQ.Manuscript.RC.CoefModules (KS quadChar FullTorsion onePlusT intUnitsTo charMul_apply)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef tA)
open ZInQ.Manuscript.RC.KummerMaps (acoefConst)
open ZInQ.Manuscript.RC.Wiring (StageRing expU placesTwoN TateCoef)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 placeE famXE famEUE)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (zeroGHom)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped PowerSeries.WithPiTopology

/-- **The constant coefficient of `(1 + t)^k` is `1`.** PROVED. -/
theorem acoefConst_expU (s : ℕ) (hs : s ≠ 0) (k : Multiplicative (ZMod (2 ^ (2 * s)))) :
    acoefConst s hs ((expU s k : (Acoef s)ˣ) : Acoef s) = 1 := by
  have h1 : acoefConst s hs ((onePlusT s : (Acoef s)ˣ) : Acoef s) = 1 := by
    change acoefConst s hs (1 + tA s) = 1
    rw [map_add, map_one]
    change 1 + Polynomial.constantCoeff (Polynomial.X : Polynomial (ZMod (2 ^ s))) = 1
    rw [Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero, add_zero]
  change acoefConst s hs (((onePlusT s ^ (Multiplicative.toAdd k).val : (Acoef s)ˣ)) :
    Acoef s) = 1
  rw [Units.val_pow_eq_pow_val, map_pow, h1, one_pow]

/-- **The constant coefficient of `α_s = χ_h (1 + t)^ξ` is `χ_h`** (the hypothesis `hα` of the
stage comparison). PROVED. -/
theorem acoefConst_alphaStage_expU {K : Type} [Field K] [NumberField K]
    {S₀ : Set (HeightOneSpectrum (𝓞 K))} (s : ℕ) (hs : s ≠ 0) (sh : KS K S₀) {h : K}
    (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0)
    (π : GKS K S₀ →* Multiplicative (ZMod (2 ^ (2 * s)))) (g : GKS K S₀) :
    acoefConst s hs (alphaStage s sh hsh hsh0 π (expU s) g) =
      ((quadChar sh hsh hsh0 g : ℤˣ) : ℤ) := by
  rw [alphaStage, charMul_apply, Units.val_mul, map_mul, MonoidHom.comp_apply,
    MonoidHom.comp_apply, acoefConst_expU, mul_one]
  change acoefConst s hs (((quadChar sh hsh hsh0 g : ℤˣ) : ℤ) : Acoef s) = _
  rw [map_intCast]

section NoChainIota

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {D : ZInQ.Manuscript.RC.RCData ℓ} {F : ZInQ.Manuscript.RC.Family}
  {x : ZInQ.Manuscript.RC.Addr F.b}
  {Ψ : ZInQ.Manuscript.RC.Wiring.FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **The stage comparisons of the no-chain slots**: `ιₛ` at `s = s' + 1`, instantiated at the
presentation `N` (support `S ⊆ S₀(s)` containing the places above `2N`, `W = E^{(h_x)}`); zero at
`s = 0`. Definition. -/
def ncIota (hfin : ∀ s, Fintype (Places C.K (N.S₀ s))) {S : Set (HeightOneSpectrum (𝓞 C.K))}
    [(twistK ((Ecurve ℓ).baseChange C.K) (F.h x : C.K)).IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion C.K S (twistK ((Ecurve ℓ).baseChange C.K) (F.h x : C.K)) (2 ^ n))
    (hS : ∀ s, S ⊆ N.S₀ s) (hPS : placesTwoN C.K ℓ ⊆ S) (v₀ : HeightOneSpectrum (𝓞 C.K))
    (Gs : Set ℕ) :
    StageMaps S (twistK ((Ecurve ℓ).baseChange C.K) (F.h x : C.K)) hFull (fun s => cx0 N s) Gs where
  ι s _ := match s with
    | 0 => zeroGHom _ _
    | s' + 1 =>
      letI := ZInQ.Manuscript.RC.CoefModules.acoefTop (s' + 1)
      haveI := ZInQ.Manuscript.RC.CoefModules.acoefTop_discrete (s' + 1)
      haveI := hfin (s' + 1)
      iotaStage (hS (s' + 1)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh (s' + 1)) (N.hs (s' + 1))
        (N.hs0 (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) (N.ξ (s' + 1)) (N.ψf (s' + 1) (s' + 1))
        (placesTwoN C.K ℓ) (N.hΨ (s' + 1) (s' + 1)) hFull v₀
        (fun g => by
          rw [N.hψf (s' + 1)]
          exact acoefConst_alphaStage_expU (s' + 1) _ (N.sh (s' + 1)) (N.hs (s' + 1))
            (N.hs0 (s' + 1)) (N.ξ (s' + 1)) g)
        (placeE N (s' + 1)) (famXE N (s' + 1) (s' + 1)) (famEUE N (s' + 1) (s' + 1)) hPS

end NoChainIota

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
