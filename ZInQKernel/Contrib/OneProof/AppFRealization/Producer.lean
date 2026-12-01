import ZInQKernel.Contrib.OneProof.AppFRealization.Origin
import ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedRamifiedFactor
import ZInQKernel.Contrib.OneProof.RC.EvenJoin.OldNewConsumers

/-!
# The per-set realizations from the placed rows

`EvenJoin.BudgetRealizationScoped` asks, at every tested set `U` of the
budget, for one model `X`, Fourier data `A`, an extension of the fixed
place, the coordinate comparison (`hcoord`), the good Hecke formula on the
seed of `U` (`HeckeAt`, the per-set form of `FormwiseHecke`) and the local
stages at the members of `U` (`LocalAt`, the per-set form of
`localBlocks`). For the row built from the actual moving and unary lists
(`PlacedCuspLists.model`) the repository proves the first two outright
(`model_coordinates`, `model_hecke`) and reduces the third to the local
data at the tested primes (`placedGaloisInput_of_carayol_of_principalInputs`).

This file assembles that chain for one source with scoped data:

* the actual lists `A` exist with their characters
  (`exists_actual_cuspidal_inventory`), a placed field containing them and
  the square roots of the tested primes exists
  (`exists_placedCuspLists`, `exists_with_local_square_roots`), and the
  old/new independence is proved (`oldNewIndependenceWeightTwo_proved`);
* the realization at every budget then needs only Carayol's leaf
  `CarayolThmAFrob` and the ramified principal-series inputs at the tested
  primes (`PrincipalInputsLeaf`), on the attachments that leaf supplies.

`placed_formwiseHecke` also proves the whole-budget `FormwiseHecke` for the
placed row: off its own set the seed of the row is zero. The whole-budget
coordinate premise of `budgetRealization_of_joined` is not available from
this row (its seeds vanish off `U`), which is why the scoped interface is
used.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppFRealization

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff ModularForm ModularFormClass UpperHalfPlane EvenPlace
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}

/-! ## The coordinate and Hecke premises on the placed row -/

section Row

variable {P : EvenSource W C τ} {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel P b)
  (evenBlockSeries P hS i b)}
variable [NeZero (movingLevel P U)] [NeZero (conductor W.S)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvd (P := P)) v)
variable (C₀ : SourceAtPlace P (FixedRing v) (FixedField v))
variable (hκ : D.κ.comp (D.fieldMap.comp C₀.eK) = C₀.eC)
variable (hLi : OldNewIndependenceWeightTwo)
variable (hB : IsMovingCharacter P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter P i j.val (A (some j)).χ)
variable (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
variable (H : D.sourceAttachments (hS := hS) hLi)
variable (horder : ∃ e : ℕ, P.phaseData.η ^ (2 ^ e) = 1)
variable (htwo : (2 : 𝓞 F) ∈ v.asIdeal)

/-- **`hcoord` at the set of the row**: the coordinate comparison of
`budgetRealization_of_joined`, for this set, on the placed row. -/
theorem placed_hcoord (B : ℕ) :
    ∀ n, n ≠ 0 →
      D.κ (algebraMap (D.model hU C₀ hκ hLi hB hJ hodd H horder htwo B).1.O
        (D.model hU C₀ hκ hLi hB hJ hodd H horder htwo B).1.K
        ((D.model hU C₀ hκ hLi hB hJ hodd H horder htwo B).2.coeff n
          ((D.model hU C₀ hκ hLi hB hJ hodd H horder htwo B).1.F U))) =
      (qExpansion 1 (joinedForm hS i U hU hodd)).coeff n :=
  fun n hn => D.model_coordinates hU C₀ hκ hLi hB hJ hodd H horder htwo B n hn

/-- The seed of the placed row at a set other than its own is zero. -/
theorem placed_seed_other (B : ℕ) {V : Finset ℕ} (hV : V ≠ U) :
    (D.model hU C₀ hκ hLi hB hJ hodd H horder htwo B).1.F V = 0 :=
  Subtype.ext (oneSeed_other _ hV)

/-- **`FormwiseHecke` on the placed row**, at every set of the budget: at
its own set this is `model_hecke`; elsewhere the seed is zero. -/
theorem placed_formwiseHecke (B : ℕ) :
    (D.model hU C₀ hκ hLi hB hJ hodd H horder htwo B).2.FormwiseHecke := by
  intro V q _ hq hqV _
  rcases eq_or_ne V U with rfl | hV
  · exact D.model_hecke hU C₀ hκ hLi hB hJ hodd H horder htwo B q hq hqV
  · refine ⟨0, fun n => ?_⟩
    rw [placed_seed_other hU D C₀ hκ hLi hB hJ hodd H horder htwo B hV]
    simp

end Row

/-! ## The realization at every budget -/

variable (hS : SupportSpec W)

/-- **The ramified principal-series inputs at the tested primes** (GLUE,
tex 9773–9840, 9855–9861), for one source with scoped data: on every placed
row of the actual lists of a tested set whose field contains the square
roots of the tested primes, at every tested prime, every local pair and
every square root of the prime in the receiving completion, the local
principal-series data of every source at that prime, compared through the
attachments of `CarayolThmAFrob`. -/
def PrincipalInputsLeaf (Q : EvenSource W C τ) (S : ScopedSource Q)
    (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal) (hCarayol : CarayolRefold.CarayolThmAFrob) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b)),
      IsMovingCharacter Q U (A none).χ →
      (∀ j : ↥(subscripts U), IsUnaryCharacter Q S.i j.val (A (some j)).χ) →
      ∀ D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v,
        (∀ q ∈ U, ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ∈ D.E) →
        ∀ (q : ℕ) (hq : q ∈ U) (Qp : LocalPair q),
          letI : Fact q.Prime := ⟨(hU q hq).1⟩
          ∀ r : (FixedField D.w)ˣ, D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ) →
            D.RamifiedPrincipalInputsAt oldNewIndependenceWeightTwo_proved
              (D.attachmentsOfCarayol oldNewIndependenceWeightTwo_proved htwo hCarayol)
              (localWeilReciprocity Qp) (halfModulusOfRoot q r)

/-- **The scoped realization of one source at every budget**, from
Carayol's leaf and the ramified principal-series inputs. -/
theorem budgetRealization_of_principal (Q : EvenSource W C τ) (S : ScopedSource Q)
    (j : S.C₀.K₀ →+* S.F) (hK : (FinitePlace.embedding S.v).comp j = S.C₀.eK)
    (hC : S.F.subtype.comp j = S.C₀.eC) (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal)
    (horder : ∃ e : ℕ, Q.phaseData.η ^ (2 ^ e) = 1)
    (hCarayol : CarayolRefold.CarayolThmAFrob) (hR : PrincipalInputsLeaf hS Q S htwo hCarayol)
    (B : ℕ) :
    letI : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
    BudgetRealizationScoped (hS := hS) S.C₀ S.i B := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  refine budgetRealization_of_placed S.C₀ j hK hC htwo S.sign horder
    oldNewIndependenceWeightTwo_proved B ?_
  intro U hU _
  let : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
  obtain ⟨A, hB, hJ⟩ := exists_actual_cuspidal_inventory (P := Q) hS S.i U hU S.sign
  obtain ⟨D₀⟩ := exists_placedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v
  obtain ⟨D, -, hroot⟩ := D₀.exists_with_local_square_roots U
  exact D.placedGaloisInput_of_carayol_of_principalInputs oldNewIndependenceWeightTwo_proved
    hU hB hJ S.C₀ S.sign horder htwo j hK hC hCarayol B hroot
    (fun q hq Qp r hr => hR U hU A hB hJ D hroot q hq Qp r hr)

/-- **`ScopedRealizations` for the scoped data constructed from the orders**,
from Carayol's leaf and the ramified principal-series inputs at every
reference source. -/
theorem scopedRealizations_of_principal (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (hR : ∀ τ h, PrincipalInputsLeaf hS (P τ h) (scopedOfOrigin hS P hO τ h)
      (origin_two hS (P τ h) (hO τ h)) hCarayol) :
    ScopedRealizations hS (scopedOfOrigin hS P hO) := fun τ h B =>
  budgetRealization_of_principal hS (P τ h) (scopedOfOrigin hS P hO τ h)
    (originField hS (P τ h) (hO τ h)) (origin_hK hS (P τ h) (hO τ h))
    (origin_hC hS (P τ h) (hO τ h)) (origin_two hS (P τ h) (hO τ h)) (hO τ h).eta_order
    hCarayol (hR τ h) B

/-- **`PreparedScopedRealizations` for the narrowed table**, with the
principal-series inputs only at the prepared reference sources. -/
theorem preparedScopedRealizations_of_principal (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (hR : ∀ τ h, PreparedType W (evenTypes W.S hS.1) τ →
      PrincipalInputsLeaf hS (P τ h) (scopedOfOrigin hS P hO τ h)
        (origin_two hS (P τ h) (hO τ h)) hCarayol) :
    PreparedScopedRealizations hS ((scopedOfOrigin hS P hO).toPrepared hS) :=
  fun τ h hp B =>
    budgetRealization_of_principal hS (P τ h) (scopedOfOrigin hS P hO τ h)
      (originField hS (P τ h) (hO τ h)) (origin_hK hS (P τ h) (hO τ h))
      (origin_hC hS (P τ h) (hO τ h)) (origin_two hS (P τ h) (hO τ h)) (hO τ h).eta_order
      hCarayol (hR τ h hp) B

end ZInQ.Manuscript.RC.AppFRealization
