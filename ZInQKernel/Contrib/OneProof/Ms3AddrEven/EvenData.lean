import ZInQKernel.Contrib.OneProof.Ms2Final.W7Constituents
import ZInQKernel.Contrib.OneProof.Ms3AddrEven.CoeffField
import ZInQKernel.Contrib.OneProof.Ms3AddrEven.TwoPower
import ZInQKernel.Contrib.OneProof.Ms3AddrEven.PlaceEmbedding

/-!
# The phase data of the genuine even source

Manuscript `diophantine_zq.tex`, App E (tex 7929–7944: the characters of the App E witness have
two-power order, and its phases `z_D = η(√(D/D₀))`), App F (tex 9446–9554: the place of the phase
scalars, the coefficient field, and "choose `i ∈ {0,1}` with `η χ_{-4}^i` odd", tex 9606–9613).

For **every** genuine even source `G` (the consumer quantifies over all of them):

* **`sourcePhaseOrigin`** (PROVED): `PhaseOrigin G.P`. The retained set and the phase equation are
  fields of the source. The two-power order of `ψ` follows from the source itself: on the retained
  filter `ψ(D) = z_D²` and `z_D` is a two-power root of unity (fields `z_sq`, `z_root`), and every
  unit class modulo the level contains such a `D` up to a square (Dirichlet's theorem on primes in
  progressions, through `dirichlet_twoPower_of_filter`). The order of `η` follows from that of `ψ`
  (`AppE.eta_pow_two_pow_eq_one`).
* `sourceField G` = `PhaseField e` (the field of the `2^e`-th roots of unity, `e` the larger of the
  two character exponents), `sourcePlace G` a prime of it above `2`, **`sourceScalars`** (PROVED:
  `PhaseScalarsAt G.P (sourcePlace G)`).
* `sourceParity G` (definition): `i = 0` if `η(-1) = -1`, else `i = 1`, so that `η χ_{-4}^i` is
  odd (tex 9606).
* **`sourceCoeff`** (definition): `CoeffRealization (sourcePlace G)`, from an embedding
  `F → ℚ̄₂` at the place (`exists_embedding_padicAlgCl_place`) and `coeffRealization_of_embedding`.
* **`w7cEvenInputs_of_forms`** (definition): `W7cEvenInputs` from the two weight-`3/2` statements
  `BUForm`, `ThetaJForm` at these data (they stay inputs: MANUSCRIPT, tex 9470–9554, 9606–9625).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AddrEven

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Even (EvenPhaseData S0Filter CentralNormalization omegaN)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource)
open ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.AddressGenuine (LabelData)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.Wiring (WData)

/-! ### Every coefficient realization from an embedding at the place -/

/-- **The coefficient field at any place above `2`** (tex 9649–9654, 9762–9765): `ℚ̄₂` with an
embedding of `F` whose place is `V`. Kind: definition. -/
def coeffRealization {F : IntermediateField ℚ ℂ} [NumberField F] (V : Place F) :
    Ms2Constituents.Even.CoeffRealization V :=
  coeffRealization_of_embedding V
    (Classical.choose (exists_embedding_padicAlgCl_place F V.v V.aboveTwo))
    (Classical.choose_spec (exists_embedding_padicAlgCl_place F V.v V.aboveTwo))

variable {ℓ : ℕ} {C : CentralNormalization (Ecurve ℓ)} {k : ℤ} {hk : k < 0} {S : Finset ℕ}

/-! ### The order provenance of every genuine even source -/

/-- The level of the source is not zero: its prime divisors lie in the finite set `S`. PROVED. -/
theorem source_level_ne_zero (G : GenuineEvenSource C hk S) : G.P.N ≠ 0 := by
  intro h0
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have hpS := G.P.hNS p hp (by rw [h0]; exact dvd_zero p)
  have := Finset.le_sup (f := id) hpS
  simp only [id] at this
  omega

/-- **`ψ` has two-power order** (tex 7929–7944): from `ψ(D) = z_D²` with `z_D` a two-power root of
unity on the retained filter, and Dirichlet's theorem. PROVED. -/
theorem source_psi_order (G : GenuineEvenSource C hk S) : ∃ e : ℕ, G.P.ψ ^ (2 ^ e) = 1 := by
  have : NeZero G.P.N := ⟨source_level_ne_zero G⟩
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
theorem source_eta_order (G : GenuineEvenSource C hk S) : ∃ e : ℕ, G.P.η ^ (2 ^ e) = 1 := by
  have : NeZero G.P.N := ⟨source_level_ne_zero G⟩
  obtain ⟨e, he⟩ := source_psi_order G
  exact ⟨e + 1, AppE.eta_pow_two_pow_eq_one G.P.hN G.P.ψ G.P.η (Or.inl rfl) G.P.hψη he⟩

/-- **The order provenance of the source** (tex 7929–7944). PROVED. -/
theorem sourcePhaseOrigin (G : GenuineEvenSource C hk S) : PhaseOrigin G.P :=
  ⟨G.retained_eq, G.phase_eq, source_psi_order G, source_eta_order G⟩

/-! ### The place of the phase scalars -/

/-- The exponent bounding both character orders. Definition. -/
def sourceExp (G : GenuineEvenSource C hk S) : ℕ :=
  max (Classical.choose (source_psi_order G)) (Classical.choose (source_eta_order G))

/-- The field of the phases: the `2^e`-th roots of unity (tex 9649–9654). Definition. -/
abbrev sourceField (G : GenuineEvenSource C hk S) : IntermediateField ℚ ℂ :=
  PhaseField (sourceExp G)

/-- A prime of the phase field above `2` (the text fixes one; tex 9649–9654). Definition. -/
def sourcePlace (G : GenuineEvenSource C hk S) : Place (sourceField G) :=
  Classical.choice (place_exists _)

/-- **The phase scalars of the source lie in the integers at the place** (tex 9649–9654).
PROVED. -/
theorem sourceScalars (G : GenuineEvenSource C hk S) : PhaseScalarsAt G.P (sourcePlace G) :=
  phaseScalarsAt_of_order (sourcePlace G) (sourcePhaseOrigin G)
    (Classical.choose_spec (source_psi_order G)) (Classical.choose_spec (source_eta_order G))
    (le_max_left _ _) (le_max_right _ _)

/-- **The parity of the unary series** (tex 9606: "choose `i ∈ {0,1}` with `η χ_{-4}^i` odd"):
`i = 0` when `η` is odd, `i = 1` when it is even. Definition. -/
def sourceParity (G : GenuineEvenSource C hk S) : Fin 2 :=
  if G.P.η (-1) = -1 then 0 else 1

/-- **The coefficient field at the place of the source.** Definition. -/
def sourceCoeff (G : GenuineEvenSource C hk S) :
    Ms2Constituents.Even.CoeffRealization (sourcePlace G) :=
  coeffRealization (sourcePlace G)

/-! ### The even inputs from the two weight-`3/2` statements -/

/-- **`W7cEvenInputs` from the weight-`3/2` statements at the derived data**
(tex 9470–9554, 9606–9625): `F`, `V`, `H`, `R`, `i` and `phase` are the derived ones; `hB` and `hJ`
remain the manuscript statements, at exactly these data. Kind: definition. -/
def w7cEvenInputs_of_forms {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0}
    (D : LabelData W) (G : GenuineEvenSource L hk S) (hS : D.m₂.primeFactors = S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (hB : Ms2Constituents.Even.BUForm D G (sourcePlace G) (sourceScalars G) hS hlow)
    (hJ : Ms2Constituents.Even.ThetaJForm D G (sourcePlace G) (sourceScalars G)
      (sourceParity G)) :
    Ms2Final.W7cEvenInputs D G hS hlow where
  F := sourceField G
  V := sourcePlace G
  H := sourceScalars G
  R := sourceCoeff G
  i := sourceParity G
  phase := sourcePhaseOrigin G
  hB := hB
  hJ := hJ

end ZInQ.Contrib.OneProof.Ms3AddrEven
