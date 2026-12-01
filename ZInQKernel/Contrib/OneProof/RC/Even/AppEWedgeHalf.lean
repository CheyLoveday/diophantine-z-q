import ZInQKernel.Contrib.OneProof.RC.Even.AppEWedgeRest

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `u_x ∈ A` for the wedge scalar (the `hhalf` of `outer`)

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7591–7592: "The intersection of the
height-one valuation rings of the normal domain `A` gives `u_x^{ev} ∈ A` for every `x`."

Lane (e)'s `EvenOuterModel.outer_lamHalf` needs `hhalf : ∀ x, InLamHalf (M.ux x)`. The receivers
already derive this membership from their height-one inputs and Krull's intersection
(`EvenFamilyOutputH1.charEval_mem`). This file states the same derivation for the wedge model's
scalar, from the same `E4aRestInputs` that the receivers' `inputs` field carries.

* `EvenWedgeModel.inLamHalf_ux_of_rest` (PROVED): if `KrullIntersection` holds, every height-one
  localization is a DVR (`hD`), and the receivers' `E4aRestInputs (charEval M.u x) (cone 𝔭)` are
  given at every height-one prime `𝔭`, then `InLamHalf (M.ux x)`. The proof is (E.4a) at every
  height-one prime (`E4aPrimeData.mem` of `E4aPrimeData.ofCone`) followed by Krull's intersection,
  using `charEval_u : charEval M.u x = M.ux x`.
* `EvenWedgeModel.inLamHalf_ux_of_rest_all` (PROVED): the same for every `x`, which is the `hhalf`
  of `outer_lamHalf`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even

/-- **`u_x ∈ A` from the height-one inputs and Krull's intersection** (PROVED; tex 7591–7592). -/
theorem EvenWedgeModel.inLamHalf_ux_of_rest {nb cE : ℕ} (M : EvenWedgeModel lamHalf nb cE)
    (hD : HeightOneDVR) (hK : KrullIntersection) (x : Fin nb → ZMod 2)
    (cone : ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime], K16ConeData (Localization.AtPrime 𝔭))
    (inputs : ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
      @E4aRestInputs 𝔭 _ (hD 𝔭 h) (charEval M.u x) (cone 𝔭)) :
    InLamHalf (M.ux x) := by
  rw [← M.charEval_u x]
  exact hK _ fun 𝔭 _ h => @E4aPrimeData.mem 𝔭 _ (hD 𝔭 h) _
    (@E4aPrimeData.ofCone 𝔭 _ (hD 𝔭 h) _ (cone 𝔭)
      (@E4aRestInputs.toRest 𝔭 _ (hD 𝔭 h) _ _ (inputs 𝔭 h)))

/-- **`hhalf` for `outer_lamHalf`** (PROVED): `u_x ∈ A` for every constituent. -/
theorem EvenWedgeModel.inLamHalf_ux_of_rest_all {nb cE : ℕ} (M : EvenWedgeModel lamHalf nb cE)
    (hD : HeightOneDVR) (hK : KrullIntersection)
    (cone : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭))
    (inputs : ∀ (x : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
      @E4aRestInputs 𝔭 _ (hD 𝔭 h) (charEval M.u x) (cone x 𝔭)) :
    ∀ x, InLamHalf (M.ux x) := fun x =>
  M.inLamHalf_ux_of_rest hD hK x (cone x) (inputs x)

end ZInQ.Manuscript.RC.Even.AppE
