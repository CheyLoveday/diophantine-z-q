import ZInQKernel.Contrib.OneProof.RC.EvenBudget.Realization
import ZInQKernel.Contrib.OneProof.RC.O12.Inputs

/-!
# The even density models: theta data from an exact source

Manuscript `diophantine_zq.tex`, App F (tex 9638–9704, 9905–9918): the reduced forms are
`F_U = θ H_U` with `H_U` the divided (O.11) form of the source, and the two ELLIOT inputs of the
constituent model (the reading of a fresh vertex and (O.12) at coefficient one) follow from the
theta comparison and the local structure at the added primes.

For a source with exact divisions at every truncation (`∀ t, SourceHyp t δ …`, the even case:
tex 9450–9452, 9570–9573, 9916), this file builds the theta data of `O12.ThetaData` on any
constituent model whose forms have the Fourier coefficients of `θ H_U`, for any source
(generalizing `EvenBudget.thetaDataOfEven`, which is tied to the fixed negative source):

* `evenHOf`: the divided coefficients `H_U[n]` (zero off the good sets);
* `evenHOf_off`: off the unary shells, `H_U[n]` is the scaled undivided coefficient (PROVED);
* `thetaDataOf`: the theta data, from the source, the residue field, the phase condition, the
  good Hecke formula on the forms, the identification of the forms' coefficients with `θ H_U`,
  and the source symbol (PROVED, definition);
* `inputs_of_exactSource`: `GaloisConstituentModel.Inputs` from these data and the local
  structure at the added primes (`O12.LocalInput`) (PROVED: `O12.inputs_of_theta`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity

open AddressGenuine PrintsArith Symbols O12 EvenBudget
open ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
variable {T : TypeData L ε} {R : Finset ℕ → ZMod 2} {ap : ℕ → ℤ} {B : ℕ}
variable {chiType : GalQ →* Multiplicative L}
variable {X : GaloisConstituentModel T R ap B chiType}
variable {δ : ℤ} {η : ℕ → X.O} {adm : ℕ → Prop} {a : ℕ → X.O}

section Ring

variable {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K]
variable {good : ℕ → Prop} {δ' : ℤ} {η' : ℕ → O} {adm' : ℕ → Prop} {ap' : ℕ → ℤ} {a' : ℕ → O}

/-- **The divided form `H_U`** of an exact source (tex 9672, (O.11)): the divided coefficient at
the good set `U` (in the order of `U.toList`), zero when `U` is not a set of good primes. -/
def evenHOf (Hs : ∀ t, SourceHyp t δ' η' good adm' ap' a') (i : Fin 2) (U : Finset ℕ)
    (n : ℕ) : O := by
  classical
  exact if hU : ∀ p ∈ U, good p then
    dividedCoeff Hs i U.toList U.nodup_toList (fun p hp => hU p (Finset.mem_toList.mp hp)) n
  else 0

/-- **Off the unary shells `H_U[n]` is the scaled undivided coefficient** (PROVED; as
`EvenBudget.evenH_off`). -/
theorem evenHOf_off (inj : Function.Injective (algebraMap O K))
    (Hs : ∀ t, SourceHyp t δ' η' good adm' ap' a') (i : Fin 2) {U : Finset ℕ}
    (hU : ∀ p ∈ U, good p) (J : List ℕ) (hJ : J.Nodup) (he : J.toFinset = U) {n : ℕ}
    (hn : ¬ oddPart n ⊆ U) :
    algebraMap O K (evenHOf Hs i U n) =
      scale K δ' U * algebraMap O K (TL η' J a' n) := by
  classical
  have hprime : ∀ p ∈ U, p.Prime := fun p hp => ((Hs 0).prime p (hU p hp))
  have hperm : U.toList.Perm J :=
    List.perm_of_nodup_nodup_toFinset_eq U.nodup_toList hJ
      ((Finset.toList_toFinset U).trans he.symm)
  have _ := inj
  unfold evenHOf
  rw [dite_eq_left hU, dividedCoeff_spec, rawNumerator_off _ _
    (fun p hp => hprime p (Finset.mem_toList.mp hp))
    (by simpa only [Finset.toList_toFinset] using hn),
    TL_perm_primes _ _ hperm U.nodup_toList (fun p hp => hprime p (Finset.mem_toList.mp hp)),
    Finset.length_toList]
  rfl

/-- **Two fresh primes outside the index make the theta coefficient even** (PROVED; as
`EvenBudget.evenH_two_fresh`, from `normalized_double`): the input of the two-fresh test,
tex 9712–9717, 9741–9745. -/
theorem evenHOf_two_fresh (inj : Function.Injective (algebraMap O K))
    (Hs : ∀ t, SourceHyp t δ' η' good adm' ap' a') (i : Fin 2) {U : Finset ℕ}
    (hU : ∀ p ∈ U, good p)
    {n q r : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (hqn : ¬ q ∣ n) (hrn : ¬ r ∣ n) (hqU : q ∉ U) (hrU : r ∉ U) :
    (2 : O) ∣ ThetaCoeff.timesTheta (evenHOf Hs i U) (r * (q * n)) := by
  have hw := two_fresh_weight hn hq hr hqr hqn hrn hqU hrU
  have hoff : ¬ oddPart (r * (q * n)) ⊆ U := by
    intro h
    rw [Finset.sdiff_eq_empty_iff_subset.mpr h, Finset.card_empty] at hw
    omega
  obtain ⟨y, hy⟩ := normalized_double (K := K) Hs U.toList U.nodup_toList
    (fun p hp => hU p (Finset.mem_toList.mp hp)) (n := r * (q * n))
    (by simpa only [Finset.toList_toFinset] using hw)
  have hh : (2 : O) ∣ evenHOf Hs i U (r * (q * n)) := by
    refine ⟨y, inj ?_⟩
    rw [evenHOf_off inj Hs i hU U.toList U.nodup_toList (Finset.toList_toFinset U) hoff,
      map_mul, map_ofNat]
    simpa only [scale, Finset.length_toList] using hy
  have hθ := timesTheta_congr (evenHOf Hs i U) (r * (q * n))
  simpa only [sub_add_cancel] using dvd_add hθ hh

end Ring

variable (A : FourierData X)

/-- The ratio `ψ(p)/η(p) = ±1` of the recurrence at a good prime, read off the source. -/
def ratioOf (Hs : ∀ t, SourceHyp t δ η T.Good adm ap a) (p : ℕ) : ℤ := by
  classical
  exact if hp : T.Good p then ((Hs 0).recur p hp).choose else 1

theorem ratioOf_sign (Hs : ∀ t, SourceHyp t δ η T.Good adm ap a) {p : ℕ} (hp : T.Good p) :
    ratioOf Hs p = 1 ∨ ratioOf Hs p = -1 := by
  classical
  unfold ratioOf
  simp only [hp, ↓reduceDIte]
  exact ((Hs 0).recur p hp).choose_spec.1

theorem ratioOf_recur (Hs : ∀ t, SourceHyp t δ η T.Good adm ap a) {p : ℕ} (hp : T.Good p) :
    @RecAt X.O _ p ⟨hp.1⟩ (η p) (ratioOf Hs p) (ap p) a := by
  classical
  have h := ((Hs 0).recur p hp).choose_spec.2
  unfold ratioOf
  simp only [hp, ↓reduceDIte]
  exact h

/-- **The theta data of an exact source on a constituent model** (definition; the generic form
of `EvenBudget.thetaDataOfEven`). Inputs: the source with exact divisions at every truncation,
the residue field (`m` maximal), the phase condition at the good primes, the good Hecke formula
on the forms (`FormwiseHecke`), the identification of the Fourier coefficients of `F_U` with those
of `θ H_U` within the budget, and the meaning of the reading on the scaled source coefficients
(`hsym`, the source symbol). -/
def thetaDataOf [CharZero X.K] (Hs : ∀ t, SourceHyp t δ η T.Good adm ap a) (i : Fin 2)
    (hm : X.m.IsMaximal) (hphase : ∀ p, T.Good p → ∃ t : ℕ, η p ^ (2 ^ t) = 1)
    (hHecke : A.FormwiseHecke)
    (hF : ∀ U : Finset ℕ, (∀ p ∈ U, T.Good p) → U.card + 1 ≤ B →
      ∀ n, n ≠ 0 → A.coeff n (X.F U) = ThetaCoeff.timesTheta (evenHOf Hs i U) n)
    (hsym : ∀ (U : Finset ℕ) (q : ℕ), (∀ s ∈ U, T.Good s) → T.Good q → q ∉ U →
      (insert q U).card ≤ B → ∀ b : X.O,
      algebraMap X.O X.K b = scale X.K δ U * algebraMap X.O X.K (a ((∏ s ∈ U, s) * q)) →
        Ideal.Quotient.mk X.m b = if R (insert q U) = 0 then 0 else 1) :
    ThetaData A where
  δ := δ
  truncation := (δ + (B : ℤ) + 2).toNat
  admissible := adm
  a := a
  η := η
  ratio := ratioOf Hs
  H := evenHOf Hs i
  residue_maximal := hm
  source := Hs _
  ratio_sign := fun _ hp => ratioOf_sign Hs hp
  signed_recur := fun _ hp => ratioOf_recur Hs hp
  eta_phase := hphase
  good_hecke := hHecke
  theta_mod_two := fun U hU hB n hn => hF U hU hB n hn ▸ timesTheta_congr (evenHOf Hs i U) n
  H_off_unary := fun _ hU _ J hd hJ n hn =>
    ⟨evenHOf Hs i _ n, evenHOf_off A.integral_inclusion Hs i hU J hd hJ hn, by simp⟩
  source_symbol := hsym

/-- **Both inputs of the constituent model from an exact source** (PROVED:
`O12.inputs_of_theta` on `thetaDataOf`). -/
theorem inputs_of_exactSource [CharZero X.K] (Hs : ∀ t, SourceHyp t δ η T.Good adm ap a)
    (i : Fin 2) (hm : X.m.IsMaximal) (hphase : ∀ p, T.Good p → ∃ t : ℕ, η p ^ (2 ^ t) = 1)
    (hHecke : A.FormwiseHecke)
    (hF : ∀ U : Finset ℕ, (∀ p ∈ U, T.Good p) → U.card + 1 ≤ B →
      ∀ n, n ≠ 0 → A.coeff n (X.F U) = ThetaCoeff.timesTheta (evenHOf Hs i U) n)
    (hsym : ∀ (U : Finset ℕ) (q : ℕ), (∀ s ∈ U, T.Good s) → T.Good q → q ∉ U →
      (insert q U).card ≤ B → ∀ b : X.O,
      algebraMap X.O X.K b = scale X.K δ U * algebraMap X.O X.K (a ((∏ s ∈ U, s) * q)) →
        Ideal.Quotient.mk X.m b = if R (insert q U) = 0 then 0 else 1)
    (localData : LocalInput A) (htyp : IsTypeChar T chiType) : X.Inputs :=
  inputs_of_theta (thetaDataOf A Hs i hm hphase hHecke hF hsym) localData htyp

end ZInQ.Manuscript.RC.EvenDensity
