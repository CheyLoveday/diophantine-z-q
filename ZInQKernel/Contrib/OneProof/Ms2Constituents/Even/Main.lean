import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.LocalData

/-!
# `MsLocalData` and `EvenDensityModels` from the leaves

Lane N4-EVEN. Manuscript App F (tex 9754–9873), App G (tex 10288–10318).

* `msLocalData_of_leaves` (PROVED from the leaves, `CoeffRealization`, `BUForm`, `ThetaJForm`): the local structure at the added primes for the constituent data
  `msCoordData_of_leaves`. The ramified constituents at `p ∈ U` are those with `p` in their
  conductor part; `U_p^{(2)}` acts diagonally by the eigenvalues `λ_k` (`a_p(f)`, `ψ(p) + p φ(p)`,
  `1 + p`), which is the Fourier operator at coefficient one on the actual sum because every
  constituent of `F_U` has degeneracy prime to `p` (`ctx_cases`: the constituents of `θ B_U` and of
  `θ Θ_J`, `p ∣ J`, are new at `p` with ramified quadratic character; those of `θ Θ_J`, `p ∤ J`,
  have level prime to `p`, tex 9754–9760); the ramified eigenline is `ramified_of_ctx`.
* `evenDensityModels_of_leaves` (PROVED): `EvenDensityModels` at a place, through
  `MsEvenModel.evenDensityModels_of_msData`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.KSplit
open ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

theorem level_eq_cond_mul_deg : ∀ k : GDatum, k.level = GDatum.cond k * GDatum.deg k
  | .inl _ => rfl
  | .inr (.inl e) => by change e.t * e.u * e.v = e.u * e.v * e.t; ring
  | .inr (.inr t) => by change t.t = 1 * t.t; ring

theorem unramified_of_ctx {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (x : ALLIndex N ψ ⊕ EisKey N ψ) {p : ℕ} (hpN : ¬ p ∣ N) :
    ¬ p ∣ GDatum.cond (GDatum.forget x) ∧ ¬ p ∣ GDatum.deg (GDatum.forget x) := by
  have h1 := forget_level_dvd x
  rw [level_eq_cond_mul_deg] at h1
  exact ⟨fun hd => hpN (dvd_trans hd (dvd_trans (dvd_mul_right _ _) h1)),
    fun hd => hpN (dvd_trans hd (dvd_trans (dvd_mul_left _ _) h1))⟩

theorem not_mem_level {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
    {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F} (R : CoeffRealization V)
    (h : ModularGaloisLeaves) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : GDatum)
    (hc : ¬ p ∣ GDatum.cond k) (hd : ¬ p ∣ GDatum.deg k) : p ∉ (gConst R T h k).level := by
  rw [gConst_level, Nat.mem_primeFactors, level_eq_cond_mul_deg]
  rintro ⟨-, hdvd, -⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h2 | h2
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
  · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
    · exact hc h3
    · exact hd h3

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSource L hk S} {V : Place F}
  {H : PhaseScalarsAt G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
variable (R : CoeffRealization V) (h : ModularGaloisLeaves) (i : Fin 2)

/-- The ramified case at `p`. -/
def RamOK (p : ℕ) (k : GDatum) : Prop :=
  (p ∣ GDatum.cond k ∧ ¬ p ∣ GDatum.deg k) ∧
    BridgeB.LineLocal ((eigenSystem R D.T₂ h).ρ k) p (lamK h R p k)

/-- **Every constituent of `F_U` is ramified-new or unramified at an added prime** (PROVED). -/
theorem ctx_cases (hB : BUForm D G V H hS hlow)
    (hJ : ThetaJForm D G V H i) {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) {p : ℕ}
    (hpU : p ∈ U) {k : GDatum} (hk : k ∈ sUQ D G V H hS hlow h i hB hJ U) :
    RamOK (D := D) R h p k ∨ (¬ p ∣ GDatum.cond k ∧ ¬ p ∣ GDatum.deg k) := by
  have hpg := hU p hpU
  have hp2 : p ≠ 2 := good_odd D.T₂ hpg
  rcases mem_sUQ_cases h i hB hJ hk with hkB | ⟨J, hJs, hkJ⟩
  · rw [cBQ_eq h hB hU] at hkB
    obtain ⟨x, rfl⟩ := (bD D G V H hS hlow h hB U hU).hsupp k hkB
    have lc := (bD D G V H hS hlow h hB U hU).lc
    exact Or.inl (ramified_of_ctx h R D.T₂ x hpg.1 hp2 (lc.exact p hpU).1 (lc.exact p hpU).2
      (lc.quad p hpU))
  · obtain ⟨hJo, hJU⟩ := subscript_spec hU hJs
    rw [cJQ_eq h i hJ hJo] at hkJ
    obtain ⟨x, rfl⟩ := (jD D G V H h i hJ J hJo).hsupp k hkJ
    have lc := (jD D G V H h i hJ J hJo).lc
    by_cases hpJ : p ∈ J.primeFactors
    · exact Or.inl (ramified_of_ctx h R D.T₂ x hpg.1 hp2 (lc.exact p hpJ).1
        (lc.exact p hpJ).2 (lc.quad p hpJ))
    · exact Or.inr (unramified_of_ctx x fun hd => hpJ (lc.good p hpg.1 hd hpg))

/-! ## The fields of `MsLocalData` -/

theorem up_one_aux (hB : BUForm D G V H hS hlow)
    (hJ : ThetaJForm D G V H i) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) (p : ℕ)
    (hpU : p ∈ U) (v : GDatum → R.K) :
    MsEvenModel.fourier (eigenSystem R D.T₂ h).e (sUQ D G V H hS hlow h i hB hJ U)
        (scalarOp (lamK h R p) v) 1 =
      MsEvenModel.fourier (eigenSystem R D.T₂ h).e (sUQ D G V H hS hlow h i hB hJ U) v p := by
  change ∑ k ∈ sUQ D G V H hS hlow h i hB hJ U, scalarOp (lamK h R p) v k * (gConst R D.T₂ h k).e 1 =
    ∑ k ∈ sUQ D G V H hS hlow h i hB hJ U, v k * (gConst R D.T₂ h k).e p
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpd : ¬ p ∣ GDatum.deg k := by
    rcases ctx_cases R h i hB hJ hU hpU hk with hr | hu
    · exact hr.1.2
    · exact hu.2
  rw [scalarOp_apply, e_p_eq h R D.T₂ (hU p hpU).1 k hpd]
  ring

theorem up_ram_aux (p : ℕ) (Sx : Set GDatum) (v : GDatum → R.K) (hv : ∀ j, j ∉ Sx → v j = 0) :
    ∀ j, j ∉ Sx → scalarOp (lamK h R p) v j = 0 := fun j hj => by
  rw [scalarOp_apply, hv j hj, mul_zero]

theorem old_aux (hB : BUForm D G V H hS hlow)
    (hJ : ThetaJForm D G V H i) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) (p : ℕ)
    (hpU : p ∈ U) (k : GDatum) (hk : k ∈ sUQ D G V H hS hlow h i hB hJ U)
    (hram : ¬ p ∣ GDatum.cond k) : p ∉ (gConst R D.T₂ h k).level := by
  have hpg := hU p hpU
  rcases ctx_cases R h i hB hJ hU hpU hk with hr | hu
  · exact absurd hr.1.1 hram
  · exact not_mem_level D.T₂ R h hpg.1 (good_odd D.T₂ hpg) k hu.1 hu.2

theorem line_aux (hB : BUForm D G V H hS hlow)
    (hJ : ThetaJForm D G V H i) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) (p : ℕ)
    (hpU : p ∈ U) (k : GDatum) (hk : k ∈ sUQ D G V H hS hlow h i hB hJ U)
    (hram : p ∣ GDatum.cond k) :
    BridgeB.LineLocal ((eigenSystem R D.T₂ h).ρ k) p (lamK h R p k) := by
  rcases ctx_cases R h i hB hJ hU hpU hk with hr | hu
  · exact hr.2
  · exact absurd hram hu.1

variable (D G V H hS hlow) in
/-- **The manuscript's local structure at the added primes** (PROVED from the leaves, the
coefficient field, `BUForm` and `ThetaJForm`). -/
def msLocalData_of_leaves (hB : BUForm D G V H hS hlow)
    (hJ : ThetaJForm D G V H i) (phase : PhaseOrigin G.P) :
    MsLocalData (msCoordData_of_leaves D G V H hS hlow R h i hB hJ phase) :=
  bridgeB_msLocalData (msCoordData_of_leaves D G V H hS hlow R h i hB hJ phase)
    (fun _ p => {k : GDatum | p ∣ GDatum.cond k})
    (fun _ p => scalarOp (lamK h R p))
    (fun _ _ _ _ _ hv => scalarOp_mem_supp _ hv)
    (fun U hU p hpU v _ => up_one_aux R h i hB hJ U hU p hpU v)
    (fun _ _ p _ v hv => up_ram_aux R h p _ v hv)
    (fun U hU p hpU k hk hram => old_aux R h i hB hJ U hU p hpU k hk hram)
    (fun U hU p hpU k hk => ⟨lamK h R p k, fun _ _ => scalarOp_apply _ _ _,
      line_aux R h i hB hJ U hU p hpU k hk.1 hk.2⟩)

include R h i in
variable (D G V H hS hlow) in
/-- **`EvenDensityModels` at a place from the leaves** (PROVED from the printed leaves
`ModularGaloisLeaves`, the coefficient field `CoeffRealization` (INFRA), the manuscript
inputs `BUForm`, `ThetaJForm` (tex 9470–9554, 9606–9625), and the inputs of `MsCoordData`: the order provenance `PhaseOrigin G.P` and the parity `i`). -/
theorem evenDensityModels_of_leaves (hB : BUForm D G V H hS hlow)
    (hJ : ThetaJForm D G V H i) (phase : PhaseOrigin G.P) :
    EvenDensityModels W D (RevGen S G.r) :=
  evenDensityModels_of_msData D G V H hS hlow
    (msCoordData_of_leaves D G V H hS hlow R h i hB hJ phase)
    (msLocalData_of_leaves D G V H hS hlow R h i hB hJ phase)

/-- **`EvenDensityModels` with the lower bound from the old unit, from the leaves** (PROVED):
the inputs of `evenDensityModels_of_leaves` at every place `V` of every phase field carrying
the phases, as in `MsEvenModel.evenDensityModels_of_msData_oldUnit`. -/
theorem evenDensityModels_of_leaves_oldUnit (h : ModularGaloisLeaves) (D : LabelData W)
    (G : GenuineEvenSource L hk S) (hS : D.m₂.primeFactors = S) {S₀ B₀ : Finset ℕ} {D₀ : ℕ}
    (O : KSplitOldUnit.OldSource L S₀ B₀ D₀)
    (hS₀ : S₀ ⊆ S) (hB₀ : B₀ ⊆ S) (hkS : W.kfin.natAbs.primeFactors ⊆ S)
    (hunit : KSplitOldUnit.CompanionOldUnit O W.kfin) (hG : PhaseOrigin G.P)
    (R : ∀ (e : ℕ) (V : Place (PhaseField e)), CoeffRealization V)
    (i : ∀ (e : ℕ) (V : Place (PhaseField e)), PhaseScalarsAt G.P V → Fin 2)
    (hB : ∀ (e : ℕ) (V : Place (PhaseField e)) (H : PhaseScalarsAt G.P V),
      BUForm D G V H hS (KSplitOldUnit.transported_lower_of_companion_old_unit O G hS₀ hB₀ hkS hunit))
    (hJ : ∀ (e : ℕ) (V : Place (PhaseField e)) (H : PhaseScalarsAt G.P V),
      ThetaJForm D G V H (i e V H)) :
    EvenDensityModels W D (RevGen S G.r) :=
  evenDensityModels_of_msData_oldUnit D G hS O hS₀ hB₀ hkS hunit hG
    (fun e V H => msCoordData_of_leaves D G V H hS _ (R e V) h (i e V H) (hB e V H) (hJ e V H) hG)
    (fun e V H => msLocalData_of_leaves D G V H hS _ (R e V) h (i e V H) (hB e V H) (hJ e V H) hG)

end ZInQ.Manuscript.RC.Ms2Constituents.Even
