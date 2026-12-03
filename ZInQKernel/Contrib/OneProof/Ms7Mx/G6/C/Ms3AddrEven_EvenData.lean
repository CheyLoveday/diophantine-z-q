import ZInQKernel.Contrib.OneProof.Ms3AddrEven.EvenData
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_W7Constituents

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3AddrEven.EvenData` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms3AddrEven

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Even (EvenPhaseDataNC S0Filter CentralNormalizationNC omegaN)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC)
open ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.AddressGenuine (LabelData)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.Wiring (WData)
variable {ℓ : ℕ} {C : CentralNormalizationNC (Ecurve ℓ)} {k : ℤ} {hk : k < 0} {S : Finset ℕ}
/-- The level of the source is not zero: its prime divisors lie in the finite set `S`. PROVED. -/
theorem source_level_ne_zeroNC (G : GenuineEvenSourceNC C hk S) : G.P.N ≠ 0 := by
  intro h0
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have hpS := G.P.hNS p hp (by rw [h0]; exact dvd_zero p)
  have := Finset.le_sup (f := id) hpS
  simp only [id] at this
  omega

/-- **`ψ` has two-power order** (tex 7929–7944): from `ψ(D) = z_D²` with `z_D` a two-power root of
unity on the retained filter, and Dirichlet's theorem. PROVED. -/
theorem source_psi_orderNC (G : GenuineEvenSourceNC C hk S) : ∃ e : ℕ, G.P.ψ ^ (2 ^ e) = 1 := by
  have : NeZero G.P.N := ⟨source_level_ne_zeroNC G⟩
  refine dirichlet_twoPower_of_filter G.P.ψ S G.P.hS₀ G.P.hNS ?_
  intro D hD0 hsq hS hsq2
  have hmem : D ∈ G.P.retained := by
    rw [G.retained_eq]
    exact ⟨hD0, hsq, hS, hsq2⟩
  obtain ⟨j, hj⟩ := G.P.z_root D hmem
  refine ⟨j, ?_⟩
  have h2 := G.P.z_sq D hmem
  rw [Nat.cast_one, map_one, inv_one, mul_one] at h2
  rw [← h2, ← pow_mul, mul_comm, pow_mul, hj, one_pow]

/-- **`η` has two-power order** (tex 7943–7944). PROVED. -/
theorem source_eta_orderNC (G : GenuineEvenSourceNC C hk S) : ∃ e : ℕ, G.P.η ^ (2 ^ e) = 1 := by
  have : NeZero G.P.N := ⟨source_level_ne_zeroNC G⟩
  obtain ⟨e, he⟩ := source_psi_orderNC G
  exact ⟨e + 1, AppE.eta_pow_two_pow_eq_one G.P.hN G.P.ψ G.P.η (Or.inl rfl) G.P.hψη he⟩

/-- **The order provenance of the source** (tex 7929–7944). PROVED. -/
theorem sourcePhaseOriginNC (G : GenuineEvenSourceNC C hk S) : PhaseOriginNC G.P :=
  ⟨G.retained_eq, G.phase_eq, source_psi_orderNC G, source_eta_orderNC G⟩

/-- The exponent bounding both character orders. Definition. -/
def sourceExpNC (G : GenuineEvenSourceNC C hk S) : ℕ :=
  max (Classical.choose (source_psi_orderNC G)) (Classical.choose (source_eta_orderNC G))

/-- The field of the phases: the `2^e`-th roots of unity (tex 9649–9654). Definition. -/
abbrev sourceFieldNC (G : GenuineEvenSourceNC C hk S) : IntermediateField ℚ ℂ :=
  PhaseField (sourceExpNC G)

/-- A prime of the phase field above `2` (the text fixes one; tex 9649–9654). Definition. -/
def sourcePlaceNC (G : GenuineEvenSourceNC C hk S) : Place (sourceFieldNC G) :=
  Classical.choice (place_exists _)

/-- **The phase scalars of the source lie in the integers at the place** (tex 9649–9654).
PROVED. -/
theorem sourceScalarsNC (G : GenuineEvenSourceNC C hk S) : PhaseScalarsAtNC G.P (sourcePlaceNC G) :=
  phaseScalarsAt_of_orderNC (sourcePlaceNC G) (sourcePhaseOriginNC G)
    (Classical.choose_spec (source_psi_orderNC G)) (Classical.choose_spec (source_eta_orderNC G))
    (le_max_left _ _) (le_max_right _ _)

/-- **The parity of the unary series** (tex 9606: "choose `i ∈ {0,1}` with `η χ_{-4}^i` odd"):
`i = 0` when `η` is odd, `i = 1` when it is even. Definition. -/
def sourceParityNC (G : GenuineEvenSourceNC C hk S) : Fin 2 :=
  if G.P.η (-1) = -1 then 0 else 1

/-- **The coefficient field at the place of the source.** Definition. -/
def sourceCoeffNC (G : GenuineEvenSourceNC C hk S) :
    Ms2Constituents.Even.CoeffRealization (sourcePlaceNC G) :=
  coeffRealization (sourcePlaceNC G)

/-- **`W7cEvenInputs` from the weight-`3/2` statements at the derived data**
(tex 9470–9554, 9606–9625): `F`, `V`, `H`, `R`, `i` and `phase` are the derived ones; `hB` and `hJ`
remain the manuscript statements, at exactly these data. Kind: definition. -/
def w7cEvenInputs_of_formsNC {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0}
    (D : LabelData W) (G : GenuineEvenSourceNC L hk S) (hS : D.m₂.primeFactors = S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (hB : Ms2Constituents.Even.BUFormNC D G (sourcePlaceNC G) (sourceScalarsNC G) hS hlow)
    (hJ : Ms2Constituents.Even.ThetaJFormNC D G (sourcePlaceNC G) (sourceScalarsNC G)
      (sourceParityNC G)) :
    Ms2Final.W7cEvenInputsNC D G hS hlow where
  F := sourceFieldNC G
  V := sourcePlaceNC G
  H := sourceScalarsNC G
  R := sourceCoeffNC G
  i := sourceParityNC G
  phase := sourcePhaseOriginNC G
  hB := hB
  hJ := hJ

end ZInQ.Contrib.OneProof.Ms3AddrEven
