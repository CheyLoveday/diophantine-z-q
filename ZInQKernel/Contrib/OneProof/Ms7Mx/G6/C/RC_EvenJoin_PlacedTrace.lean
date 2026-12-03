import ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_PlacedDiamond
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_PlacedFreshCoefficients

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedTrace` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs BlocksPerU EvenBudget EvenExpansion
open IsDedekindDomain NumberField O12 PrintsArith ThetaCoeff TraceLimits Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped MatrixGroups
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvdNC (P := P)) v)
variable (C₀ : SourceAtPlaceNC P (FixedRing v) (FixedField v))
variable (hκ : D.κ.comp (D.fieldMapNC.comp C₀.eK) = C₀.eC)
variable (hLi : OldNewIndependenceWeightTwo)
variable (hB : IsMovingCharacterNC P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacterNC P i j.val (A (some j)).χ)
variable (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
local notation "τT" => evenTypes W.S hS.1
local notation "κK" => FixedField D.w
local notation "οO" => FixedRing D.w
local notation "ιY" => D.inventory τT hLi
local notation "b₀" => D.evenBasisNC hU hLi
local notation "z₀" => D.seedNC hU hLi C₀ hκ
/-- There is one attachment per newform, shared by its dilations. -/
abbrev PlacedCuspLists.sourceAttachmentsNC :=
  ∀ s, SourceAttachment ((ιY).sourceLevel s) (chooseFrob frobeniusExists) ((ιY).source s)

abbrev PlacedCuspLists.evenAttachmentNC (H : D.sourceAttachmentsNC (hS := hS) hLi) :=
  (ιY).attachment (movingLevel_test_coprimeNC (P := P) (hS := hS) hU) H
    (fun _ hq => chooseFrob_spec frobeniusExists hq.1)

include hB hJ hodd in
theorem PlacedCuspLists.integral_diamondsNC :
    ∀ u n, (b₀).eval n ((b₀).diamond u z₀) ∈ integralRange (O := οO) := by
  intro u n
  obtain ⟨ψ, c, _, he⟩ := placed_diamond_evalNC hU D C₀ hκ hLi hB hJ u hodd
  refine ⟨ψ * D.ringMapNC (timesTheta (fixedHNC (hS := hS) C₀ i U hU) n) +
    ∑ j : ↥(subscripts U), c j * D.ringMapNC
      (timesTheta (unaryCoeff (τT).Good C₀.η i j.val) n), ?_⟩
  exact (he n).symm

variable (H : D.sourceAttachmentsNC (hS := hS) hLi)
variable {m : Ideal (FixedRing D.w)} (h2 : (2 : FixedRing D.w) ∈ m)
local notation "ρ₀" => D.evenAttachmentNC hU hLi H
local notation "i₀" => (Subtype.val_injective : Function.Injective (algebraMap οO κK))
local notation "h₀" => D.integral_diamondsNC hU C₀ hκ hLi hB hJ hodd
local notation "c₀" => oneCoeff b₀ z₀ i₀ h₀
local notation "op₀" => oneOps b₀ z₀ ρ₀ (O := οO)
local notation "zΛ" => oneLatSeed b₀ (O := οO) z₀ U
include hB hJ in
theorem PlacedCuspLists.lattice_seed_coeffNC (n : ℕ) :
    c₀ n zΛ = D.ringMapNC (timesTheta (fixedHNC (hS := hS) C₀ i U hU) n) := by
  have hc := (b₀).coeff_spec (oneSeed (U := U) z₀) i₀ (oneSeed_integral b₀ z₀ h₀) n zΛ
  have hseed : (zΛ).val = z₀ := oneSeed_same z₀
  rw [hseed] at hc
  exact i₀ (hc.trans (D.seed_integralNC hU hLi C₀ hκ hodd n))

include D C₀ hU hκ hLi hB hJ hodd h2 in
theorem PlacedCuspLists.fresh_coeff_memNC (q r n : ℕ) (hn : n ≠ 0)
    (hq : (τT).Good q) (hr : (τT).Good r) (hqU : q ∉ U) (hrU : r ∉ U)
    (hqr : q ≠ r) (hqn : ¬ q ∣ n) (hrn : ¬ r ∣ n) :
    c₀ (r * (q * n)) zΛ ∈ m := by
  obtain ⟨x, hx⟩ := fixedH_two_freshNC (hS := hS) (i := i) hU C₀ hn hq hr hqU hrU hqr hqn hrn
  let k := r * (q * n)
  have hmem (x : FixedRing v) : D.ringMapNC (2 * x) ∈ m := by
    let f : FixedRing v →+* οO := D.ringMapNC
    change f (2 * x) ∈ m
    rw [map_mul f, map_ofNat f]
    exact m.mul_mem_right _ h2
  have e : c₀ k zΛ = D.ringMapNC (2 * x) :=
    (D.lattice_seed_coeffNC hU C₀ hκ hLi hB hJ hodd k).trans
      (congrArg (fun y : FixedRing v => D.ringMapNC y) hx)
  rw [e]
  exact hmem x

end ZInQ.Manuscript.RC.EvenJoin
