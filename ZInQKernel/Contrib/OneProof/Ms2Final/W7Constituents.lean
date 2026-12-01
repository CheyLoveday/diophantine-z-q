import ZInQKernel.Contrib.OneProof.Ms2Final.EvenPacket
import ZInQKernel.Contrib.OneProof.Ms2Final.W4OddSide
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Main
import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.PacketLB
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Leaves

/-!
# Lane W7: the constituent models from the modular Galois representations

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976) and App G (tex 10288–10441).

The three constituent models of `Ms2Constituents` are wired into the binders of the final
post leaves (`PostLeavesMS2`) and of the odd App F inputs (`W4OAppF`).

* Even (`place`): `W7cEvenInputs` (the inputs of `Even.evenDensityModels_of_leaves` at one
  place); `w7c_placeData` (definition) gives `Even2PlaceData` from them and the shared leaves
  `ModularGaloisLeaves`; `w7c_place` (definition) is the field `place` at the exact binders;
  `w7c_models` (PROVED) the field `models`.
* `K`-split (`seeds`): `W7cHalfBlocks` (the input `HalfIntegralBlocks` at every fresh `K`-split
  prime); `w7c_kSplitSeed` (PROVED) gives the `K`-split seed at every genuine even source at the
  exact binders, through `PacketCoreLBAt` over `coefO`. The field `seeds` asks for
  `SeedInputs`, whose packets are `PacketInputs` with an automorphic `Stage`; that mismatch is
  isolated as `w7cGap_packetInputs`, and `w7c_seeds_of_gap` (PROVED) gives the field `seeds`
  (at `Bp = 0`) from it.
* Odd (`hdata`): `w7c_oddModels_of_stages` (PROVED) is `odd2_oddModels_of_stages` with
  `OddPackage` in place of `ConstituentPackage`; `W7cOddAppF` is `W4OAppF` with that
  replacement; `w7c_oddModels` (PROVED) gives the conclusion of `w4o_oddModels`. The
  `ConstituentPackage` itself is isolated as `w7cGap_constituentPackage`, and
  `W7cOddAppF.toW4O` (definition) gives `W4OAppF` from it.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressLeaf (CoordInputs)
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels LabelData KSplitSeed)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs PacketInputs)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization S0Filter omegaN)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.MsOddModel (ConstituentPackage OddFilterCoeff StageSideInputs)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove UnitSieveAt)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open Filter

/-! ## The even constituent model -/

section Even

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0}
  {S : Finset ℕ}

/-- **The inputs of `Even.evenDensityModels_of_leaves` at one place**: a number field with a
place carrying the phase scalars of the source, the coefficient field `CoeffRealization` (INFRA),
the parity `i`, the order provenance `phase`, and the weight-`3/2` statements `BUForm`,
`ThetaJForm` (MANUSCRIPT, tex 9470–9554, 9606–9625). Kind: definition (data). -/
structure W7cEvenInputs (D : LabelData W) (G : GenuineEvenSource L hk S)
    (hS : D.m₂.primeFactors = S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)) :
    Type 1 where
  /-- the field of the place -/
  F : IntermediateField ℚ ℂ
  [nf : NumberField F]
  /-- the place -/
  V : Place F
  /-- the phase scalars of the source at the place -/
  H : PhaseScalarsAt G.P V
  /-- INFRA: the coefficient field of the constituents -/
  R : Ms2Constituents.Even.CoeffRealization V
  /-- the parity of the unary series -/
  i : Fin 2
  /-- the order provenance of the App E witness -/
  phase : PhaseOrigin G.P
  /-- MANUSCRIPT: `B_U` is a form of weight `3/2` (tex 9470–9548, 9606–9613) -/
  hB : Ms2Constituents.Even.BUForm D G V H hS hlow
  /-- MANUSCRIPT: `Θ_J` is a form of weight `3/2` (tex 9549–9554, 9618–9625) -/
  hJ : Ms2Constituents.Even.ThetaJForm D G V H i

/-- **The constituent data at one place from the leaves** (definition): `MsCoordData` and
`MsLocalData` by `msCoordData_of_leaves`, `msLocalData_of_leaves`. -/
def w7c_placeData (mgl : ModularGaloisLeaves) {D : LabelData W} {G : GenuineEvenSource L hk S}
    {hS : D.m₂.primeFactors = S}
    {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
    (E : W7cEvenInputs D G hS hlow) : Even2PlaceData D G hS hlow :=
  haveI := E.nf
  { F := E.F
    V := E.V
    H := E.H
    M := Ms2Constituents.Even.msCoordData_of_leaves D G E.V E.H hS hlow E.R mgl E.i E.hB E.hJ
      E.phase
    Lc := Ms2Constituents.Even.msLocalData_of_leaves D G E.V E.H hS hlow E.R mgl E.i E.hB E.hJ
      E.phase }

/-- Fit check (PROVED): the models of `w7c_placeData` are those of the earlier endpoint
`Even.evenDensityModels_of_leaves`. -/
theorem w7c_evenDensityModels (mgl : ModularGaloisLeaves) {D : LabelData W}
    {G : GenuineEvenSource L hk S} {hS : D.m₂.primeFactors = S}
    {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
    (E : W7cEvenInputs D G hS hlow) : EvenDensityModels W D (RevGen S G.r) :=
  haveI := E.nf
  Ms2Constituents.Even.evenDensityModels_of_leaves D G E.V E.H hS hlow E.R mgl E.i E.hB E.hJ
    E.phase

end Even

/-! ## The `K`-split packets -/

section KSplit

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0}
  {S : Finset ℕ}

/-- **MANUSCRIPT (tex 9500–9548, 9618–9625, 9757–9760, 10336–10366)**: the weight-`3/2` blocks
`HalfIntegralBlocks` at every fresh `K`-split prime. Kind: definition (Prop). -/
def W7cHalfBlocks (D : LabelData W) (G : GenuineEvenSource L hk S) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
    Nonempty (Ms2Constituents.KSplit.HalfIntegralBlocks G D.m₂ p)

/-- **Isolated (packet interface)**: the field `seeds` asks for `SeedInputs`, whose packets are
`PacketInputs` carrying an `O12Local.Stage` (automorphic `RamifiedFactor` and
`WhittakerComparison` data) together with `faithful` and `oldSpan`; the `K`-split lane produces
`PacketCoreLBAt`, which carries exactly what the consumer reads (local blocks, `UpAtOne`,
active stability, the old cubic, the shift). This is the passage from one to the other at every
fresh prime. Kind: definition (Prop). -/
def w7cGap_packetInputs (D : LabelData W) (G : GenuineEvenSource L hk S) (O : Subring ℂ)
    (B : ℕ) : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
      Ms2Constituents.KSplit.PacketCoreLBAt D G O B p → Nonempty (PacketInputs D G O B p)

/-- **The seed inputs over `coefO` from the leaves and the isolated packet interface**
(definition): the ring conditions and `hint` over `coefO` (PROVED in the lane), the packets
from `packetCoresLBAt_of_leaves` through `w7cGap_packetInputs`. -/
def w7c_seedInputs (mgl : ModularGaloisLeaves) (D : LabelData W)
    (G : GenuineEvenSource L hk S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (hSp : ∀ q ∈ S, q.Prime) (hM : ∀ q, q.Prime → (q ∣ D.m₂ ↔ q ∈ S))
    (hgap : W7cHalfBlocks D G)
    (hpi : w7cGap_packetInputs D G Ms2Constituents.KSplit.coefO.toSubring 0) :
    SeedInputs D G 0 where
  O := Ms2Constituents.KSplit.coefO.toSubring
  hodd := Ms2Constituents.KSplit.coefO_odd_inv
  hz := Ms2Constituents.KSplit.hz_of_sourceO G
  hhalf := Ms2Constituents.KSplit.coefO_half_not_mem
  hηO := Ms2Constituents.KSplit.hηO_of_sourceO G
  hint := fun p hp hpS _ _ n => Ms2Constituents.KSplit.Hp_mem_of_sourceO G hlow hSp hM
    (Ms2Constituents.KSplit.hap_of_labels D hM) p hp hpS n
  packets := by
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    intro hpS hpM hkp
    obtain ⟨Q⟩ := Ms2Constituents.KSplit.packetCoresLBAt_of_leaves D G mgl hlow hSp hM hgap p
      hp hpS hpM hkp
    exact hpi p hp hpS hpM hkp Q

end KSplit

/-! ## The fields `place`, `models`, `seeds` at the binders of `PostLeavesMS2` -/

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The field `place` of `PostLeavesMS2` from the leaves** (definition): `w7c_placeData` at
every genuine even source. -/
def w7c_place (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (E : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      W7cEvenInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
        (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      Even2PlaceData (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
        (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G) :=
  fun hk G => w7c_placeData mgl (E hk G)

/-- **The field `models` from the leaves** (PROVED, `even2_models` at `w7c_place`). -/
theorem w7c_models (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (E : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      W7cEvenInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
        (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
        EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
          (RevGen (canonCoordInputsK D hK hℓ companion hodd J hJB).T G.r) :=
  even2_models hK hℓ hodd companion J hJB A hkA hS
    (w7c_place hK mgl hℓ hodd companion J hJB A hkA hS E)

/-- **The `K`-split seed at every genuine even source from the leaves** (PROVED,
`kSplitSeed_of_leavesLBAt`; the support conditions from the coordinated inputs). This is what
the consumer of the field `seeds` uses (`kSplitSeed_at_selection` in
`w3t_postLeavesT_of_package`). -/
theorem w7c_kSplitSeed (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hgap : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      W7cHalfBlocks (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
        KSplitSeed ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
          (RevGen (canonCoordInputsK D hK hℓ companion hodd J hJB).T G.r) :=
  fun hk G => Ms2Constituents.KSplit.kSplitSeed_of_leavesLBAt
    (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G A hkA rfl hS
    (coord_support_prime (canonCoordInputsK D hK hℓ companion hodd J hJB))
    (coord_m₂_primes (canonCoordInputsK D hK hℓ companion hodd J hJB) (two_mem_support G))
    mgl (hgap hk G)

/-- **The field `seeds` from the leaves and the isolated packet interface** (PROVED, at
`Bp = 0`): `w7c_seedInputs` with the support conditions from the coordinated inputs. -/
theorem w7c_seeds_of_gap (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hgap : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      W7cHalfBlocks (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G)
    (hpi : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      w7cGap_packetInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
        Ms2Constituents.KSplit.coefO.toSubring 0) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
        Nonempty (SeedInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G 0) :=
  fun hk G => ⟨w7c_seedInputs mgl _ G
    (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)
    (coord_support_prime (canonCoordInputsK D hK hℓ companion hodd J hJB))
    (coord_m₂_primes (canonCoordInputsK D hK hℓ companion hodd J hJB) (two_mem_support G))
    (hgap hk G) (hpi hk G)⟩

end Post

/-! ## The odd constituent model -/

section OddGeneric

/-- **The odd density models from stage-side inputs and corrected packages** (PROVED):
`odd2_oddModels_of_stages` with `OddPackage` in place of `ConstituentPackage`, through
`oddDensityModels_of_oddStageModels` and `oddStageModel_of`. -/
theorem w7c_oddModels_of_stages {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
    (J : OddStagedInstance W) {N : ℕ} {hN : 0 < N}
    (st : ∀ θ, O7Actual.StageAt J.O N (W.Mθ θ) hN (-W.hstar))
    (hS : ∀ θ x, Visibility.thetaCoeff (J.T.S θ) x = Visibility.thetaCoeff (st θ).visibility x)
    (hζ : ∀ θ (n : ℕ), Squarefree n → W.admissible θ n → ∃ k : ℕ, J.T.ζ θ n ^ (2 ^ k : ℕ) = 1)
    (C : ℚ)
    (hF5 : ∀ j (n : ℤ), D.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min (W.Mθ j : ℚ) (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ (W.aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet W.stages W.Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ (W.aθ j n)) D.oddAdmissible) W.δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (W.stages : Filter ℕ),
      StageSideInputs W D J.T θ (st θ) ∧
        Nonempty (Ms2Constituents.OddPkg.OddPackage W D Wc θ (st θ))) :
    OddDensityModels W D := by
  have hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop := by
    rw [J.hstages.Mθ_eq, J.hstages.stages_eq]
    have h1 : Tendsto (fun i : ℕ => J.a + 1 + 1 + i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i _) tendsto_id
    exact h1.mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  exact Ms2Constituents.OddPkg.oddDensityModels_of_oddStageModels D J.T hM C hF5 hmin fun Wc =>
    (hdata Wc).mono fun θ ⟨Si, ⟨Pk⟩⟩ =>
      ⟨Ms2Constituents.OddPkg.oddStageModel_of (hS θ) (hζ θ) Si Pk⟩

/-- **Isolated (odd package interface)**: a corrected package `OddPackage` gives a
`ConstituentPackage` at the same stage and budget. It is proved that the global Hecke
formula of `ConstituentPackage` fails on a ramified line
(`OddPkg.not_globalHeckeFormulaAt_of_ramifiedLine`), so this is not expected to hold for the
genuine expansion; it is recorded as the exact passage. Kind: definition (Prop). -/
def w7cGap_constituentPackage {ℓ : ℕ} (W : WData ℓ) (D : LabelData W) {O : Type} [CommRing O]
    {N : ℕ} {hN : 0 < N} (st : ∀ θ, O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar)) : Prop :=
  ∀ Wc θ : ℕ, Ms2Constituents.OddPkg.OddPackage W D Wc θ (st θ) →
    Nonempty (ConstituentPackage W D Wc θ (st θ))

end OddGeneric

section OddCanonical

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- **The reduced App F inputs with the corrected odd packages**: the fields of `W4OAppF` with
`OddPackage` (tex 9638–9976) in place of `ConstituentPackage`. Kind: definition (data). -/
structure W7cOddAppF (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)) :
    Type where
  /-- the constant of (F.5) -/
  C : ℚ
  /-- (F.5) on the intrinsic odd filter -/
  hF5 : ∀ j (n : ℤ), (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
      j n →
    ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
      (min (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ j : ℚ)
        (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
      (ZInQ.Manuscript.RC.vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
          (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
  /-- the depths along the extra indices of the odd filter stay above `δ` -/
  hx : ExtraDepthAbove ((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
    (fun j n => ZInQ.Manuscript.RC.vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).admissible
    (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible δ
  /-- the unit-squareclass statement, `ext` and the corrected packages at the actual stages -/
  hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
    @UnitSieveAt ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
        (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h) θ ∧
    OddFilterCoeff (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ ∧
    Nonempty (Ms2Constituents.OddPkg.OddPackage ((dataM (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData Wc θ
      (odd2_stage (X ℓ hadm hSel h hG) θ))

/-- **The odd density models from the corrected App F inputs** (PROVED): the conclusion of
`w4o_oddModels`, by `w7c_oddModels_of_stages` with `hmin` from `w4o_hmin` and the stage-side
inputs from `w4o_stageSide` (with `hap` from `odd2_stage_ap`). -/
theorem w7c_oddModels (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (o : W7cOddAppF (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :
    OddDensityModels
      ((canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ
        h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData :=
  w7c_oddModels_of_stages _
    (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
    (fun θ => odd2_stage (X ℓ hadm hSel h hG) θ)
    (fun _ _ => rfl)
    (fun θ n _ hD => odd2_hζ (X ℓ hadm hSel h hG) θ n hD) o.C o.hF5
    (w4o_hmin hK X hB hadm hSel hG hodd hℓ c hδ o.hx)
    fun Wc => (o.hdata Wc).mono fun θ ⟨hu, hext, hP⟩ =>
      ⟨odd2_stageSideInputs (odd2_stage_ap (X ℓ hadm hSel h hG) θ)
        (w4o_stageSide hK X hB hadm hSel hG hodd hℓ c θ hu hext), hP⟩

/-- **`W4OAppF` from the corrected inputs and the isolated package interface** (definition):
the `ConstituentPackage` part of `W4OAppF.hdata` by `w7cGap_constituentPackage`, the other
fields copied. -/
def W7cOddAppF.toW4O {hK : KSpec (kSelection C₀ T)}
    {X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h)}
    {hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B}
    {ℓ : ℕ} {hadm : Adm ℓ} {hSel : SelmerCorankOne (Ecurve ℓ)} {h : ℤ}
    {hG : IsGenusPartner ℓ h} {δ : ℤ}
    {hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)}
    (hg : w7cGap_constituentPackage
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (fun θ => odd2_stage (X ℓ hadm hSel h hG) θ))
    (o : W7cOddAppF (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :
    W4OAppF (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c where
  C := o.C
  hF5 := o.hF5
  hx := o.hx
  hdata := fun Wc => (o.hdata Wc).mono fun θ ⟨hu, hext, ⟨Pk⟩⟩ => ⟨hu, hext, hg Wc θ Pk⟩

end OddCanonical

end ZInQ.Contrib.OneProof.Ms2Final
