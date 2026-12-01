import ZInQKernel.Contrib.OneProof.RC.Even.AppEWedgeHalf
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfKrullNative
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamHalf

/-!
# Theorem 5.3, Lane RC11-even: (E.5) from the height-one inputs

`outer_lamHalf` (AppEOuterLamHalf) needs two facts about every constituent:
* bounded denominators, `InLamHalf (u_x)`;
* a power-series representative of each scalar, `hrep`.

The manuscript derives the first from (E.4a) at every height-one prime of `A` and Krull's
intersection (tex 7591–7592, "u_x ∈ A"). In the receivers this is the field `inputs` of
`EvenFamilyOutputK16`. Lane (c)'s `EvenWedgeModel.inLamHalf_ux_of_rest_all` proves it from exactly
that data and a Krull intersection hypothesis. This file discharges that hypothesis with the native
`krullIntersection`, so `outer` can be supplied from the same `inputs` term that fills the field
`inputs`. Both results are PROVED:
* `hhalf_of_inputs`: lane (c)'s lemma at `hK := krullIntersection`.
* `outer_lamHalf_of_inputs`: the receivers' field `outer` for `M.u`, from the outer model, the
  `inputs` and `hrep`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Outer

open PowerSeries ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] Nat.fact_prime_two

/-- **`hhalf` from the height-one inputs** (PROVED: lane (c)'s `inLamHalf_ux_of_rest_all` with the
native Krull intersection). The binders match the field `inputs` of `EvenFamilyOutputK16`. -/
theorem hhalf_of_inputs {nb cE : ℕ} {M : EvenWedgeModel lamHalf nb cE} (hD : HeightOneDVR)
    (cone : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭))
    (inputs : ∀ (x : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
      @E4aRestInputs 𝔭 _ (hD 𝔭 h) (charEval M.u x) (cone x 𝔭)) :
    ∀ x, InLamHalf (M.ux x) :=
  M.inLamHalf_ux_of_rest_all hD krullIntersection cone inputs

/-- **(E.5) from the height-one inputs: the receivers' field `outer` for `M.u`** (PROVED:
`outer_lamHalf` with `hhalf := hhalf_of_inputs …`). The `inputs` are the same term that fills
the field `inputs` of `EvenFamilyOutputK16`. -/
theorem outer_lamHalf_of_inputs {nb cE : ℕ} {M : EvenWedgeModel lamHalf nb cE}
    (O : EvenOuterModel M coeLam_mem_lamHalf) (hD : HeightOneDVR)
    (cone : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭))
    (inputs : ∀ (x : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
      @E4aRestInputs 𝔭 _ (hD 𝔭 h) (charEval M.u x) (cone x 𝔭))
    (hrep : ∀ x, ∃ v, IsPowerSeriesRep lamHalf (M.scalar x) v) :
    ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
      ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • M.u g) :=
  O.outer_lamHalf (hhalf_of_inputs hD cone inputs) hrep

end ZInQ.Manuscript.RC.Even.Outer
