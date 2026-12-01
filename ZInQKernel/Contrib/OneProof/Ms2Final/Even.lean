import ZInQKernel.Contrib.OneProof.MsRetarget.FinalGS
import ZInQKernel.Contrib.OneProof.MsEvenModel.Main
import ZInQKernel.Contrib.OneProof.MsKSplit.Packet

/-!
# Lane N11, group B: the even side of `PostLeavesMSGS` (models and `K`-split seeds)

Adapters for the fields `models` and `seeds` of `MsRetarget.PostLeavesMSGS`, at exactly the
binders of that structure (the canonical coordinated inputs `canonCoordInputsK`, a genuine even
source `G` at the selection's normalization `C₀`).

* `even2_m₂_primeFactors` (PROVED): the label support of coordinated inputs is `I.T`
  (the hypothesis `hS` of `evenDensityModels_of_msData`).
* `even2_hlow` (PROVED): the transported lower bound `hlow` at a genuine even source of the
  selected companion, from the selection and `finalSupport ⊆ I.T`
  (`hlow_of_selection_final`); this is the extra hypothesis `hS` of
  `PostLeavesMSGS.toPostLeavesT`.
* `Even2PlaceData`: the manuscript's constituent data of `θ H_U` (App F–G, tex 9618–9873) at one
  place carrying the phases (`MsCoordData`, `MsLocalData`).
* `even2_models` (PROVED): the field `models` from `Even2PlaceData` at every source;
  `even2_models_allPlaces` (PROVED): the same from the constituent data at every place carrying
  the phases and the order provenance, the place chosen by `common_phase_scalars`.
* `even2_seeds` (PROVED): the field `seeds` from the packet cores at every fresh `K`-split prime
  (`PacketCores`, App G, tex 10288–10441); `even2_seeds_of_packetModels` (PROVED): the same from
  `PacketModels`.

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
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels AddressDensityLeaf
  LabelData)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs hlow_of_selection_final)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization S0Filter omegaN)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.EvenDensity
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Manuscript.RC.MsKSplit

/-! ## The hypotheses that follow from the coordinated inputs and the selection -/

section Generic

variable {ℓ : ℕ} {W : WData ℓ}

/-- **The label support of coordinated inputs** (PROVED): `D.m₂.primeFactors = T`. -/
theorem even2_m₂_primeFactors (I : CoordInputs W) : I.labelData.m₂.primeFactors = I.T :=
  I.m₂_primeFactors

/-- **The transported lower bound at a source of the selected companion** (PROVED,
`hlow_of_selection_final` with the source's normalization equal to the selection's). -/
theorem even2_hlow (I : CoordInputs W) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ I.T) (hk : W.kfin < 0)
    (G : GenuineEvenSource C₀ hk I.T) :
    ∀ n, S0Filter I.T 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n) :=
  hlow_of_selection_final A hk hkA G rfl hS

variable {L : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}

/-- **The manuscript's constituent data of `θ H_U` at one place carrying the phases**
(App F–G, tex 9618–9873): a number field `F`, a place `V` of it with the phase scalars of the
source, the constituent data `MsCoordData` and the local structure `MsLocalData` at the added
primes. Kind: definition (data). -/
structure Even2PlaceData (D : LabelData W) (G : GenuineEvenSource L hk S)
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
  /-- the constituent data of `θ H_U` (tex 9618–9668, 9705–9729) -/
  M : MsCoordData D G V H hS hlow
  /-- the local structure at the added primes (tex 9754–9873) -/
  Lc : MsLocalData M

/-- **`EvenDensityModels` from the constituent data at one place** (PROVED,
`evenDensityModels_of_msData`). -/
theorem even2_evenDensityModels_of_placeData {D : LabelData W} {G : GenuineEvenSource L hk S}
    {hS : D.m₂.primeFactors = S}
    {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
    (P : Even2PlaceData D G hS hlow) : EvenDensityModels W D (RevGen S G.r) :=
  haveI := P.nf
  evenDensityModels_of_msData D G P.V P.H hS hlow P.M P.Lc

/-- **The constituent data at every place carrying the phases, with the order provenance**
(App E–G): the input of `evenDensityModels_of_coords_oldUnit` with the lower bound given.
Kind: definition (data). -/
structure Even2AllPlaces (D : LabelData W) (G : GenuineEvenSource L hk S)
    (hS : D.m₂.primeFactors = S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)) :
    Type 1 where
  /-- the order provenance of the App E witness -/
  phase : PhaseOrigin G.P
  /-- the constituent data at every place carrying the phases -/
  M : ∀ (e : ℕ) (V : Place (PhaseField e)) (H : PhaseScalarsAt G.P V),
    MsCoordData D G V H hS hlow
  /-- the local structure at the added primes at every such place -/
  Lc : ∀ (e : ℕ) (V : Place (PhaseField e)) (H : PhaseScalarsAt G.P V), MsLocalData (M e V H)

/-- **`EvenDensityModels` from the constituent data at every place carrying the phases**
(PROVED): the place is chosen by `common_phase_scalars`, as in
`evenDensityModels_of_coords_oldUnit`. -/
theorem even2_evenDensityModels_of_allPlaces {D : LabelData W} {G : GenuineEvenSource L hk S}
    {hS : D.m₂.primeFactors = S}
    {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
    (P : Even2AllPlaces D G hS hlow) : EvenDensityModels W D (RevGen S G.r) := by
  obtain ⟨e, V, H, -⟩ := common_phase_scalars P.phase P.phase
  exact evenDensityModels_of_coords P.phase (exists_coords_local (P.M e V H) (P.Lc e V H))

end Generic

/-! ## The fields `models` and `seeds` at the binders of `PostLeavesMSGS` -/

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The field `models` of `PostLeavesMSGS`** (PROVED): from the constituent data at one place
for every genuine even source; `hS` and `hlow` are discharged (`even2_m₂_primeFactors`,
`even2_hlow`). The hypothesis `hS` is the one of `PostLeavesMSGS.toPostLeavesT`. -/
theorem even2_models (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (P : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      Even2PlaceData (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
        (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
        EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
          (RevGen (canonCoordInputsK D hK hℓ companion hodd J hJB).T G.r) :=
  fun hk G => even2_evenDensityModels_of_placeData (P hk G)

/-- **The field `models` of `PostLeavesMSGS` from the constituent data at every place carrying
the phases** (PROVED). -/
theorem even2_models_allPlaces (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (P : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      Even2AllPlaces (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
        (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
        EvenDensityModels ((canonDataK D kSel ℓ h).withChoices h δ)
          (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
          (RevGen (canonCoordInputsK D hK hℓ companion hodd J hJB).T G.r) :=
  fun hk G => even2_evenDensityModels_of_allPlaces (P hk G)

/-- **The field `seeds` of `PostLeavesMSGS` from the packet models** (PROVED,
`seedInputs_of_packetModels`): the ring, its conditions and `hint` are discharged there; `hlow`,
the primality of the support and the support of `m₂` are discharged here. -/
theorem even2_seeds_of_packetModels (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h) (Bp : ℕ)
    (hpk : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      PacketModels (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G Bp) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
        Nonempty (SeedInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G Bp) :=
  fun hk G =>
    ⟨seedInputs_of_packetModels (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
      (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G)
      (coord_support_prime (canonCoordInputsK D hK hℓ companion hodd J hJB))
      (coord_m₂_primes (canonCoordInputsK D hK hℓ companion hodd J hJB) (two_mem_support G))
      (hpk hk G)⟩

/-- **The field `seeds` of `PostLeavesMSGS` from the packet cores** (PROVED,
`packetModels_of_cores`; `χ_mem` holds over the coefficient ring). -/
theorem even2_seeds (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h) (Bp : ℕ)
    (hpc : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      PacketCores (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G Bp) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
        Nonempty (SeedInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G Bp) :=
  even2_seeds_of_packetModels hK hℓ hodd companion J hJB A hkA hS Bp fun hk G =>
    packetModels_of_cores _ G (hpc hk G)

end Post

end ZInQ.Contrib.OneProof.Ms2Final
