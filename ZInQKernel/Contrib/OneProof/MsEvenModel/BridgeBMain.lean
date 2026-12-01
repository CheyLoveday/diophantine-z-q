import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBLine
import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBPlace

/-!
# Bridge B: the ramified eigenline without the place comparison hypothesis

`placeOfIdeal` discharges `BridgeB.PlaceOfIdeal` by `BridgeB.exists_place` (PROVED), and the
bridges of `BridgeBLine` are restated without it (all PROVED from the remaining hypotheses: the
printed clauses of Carayol's Théorème A, the quadratic nebentypus on inertia, the identification
of the constituent with the newform, and `λ = a_p(f)`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.BridgeB

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine

/-- **The comparison of the maximal ideals of `ℤ̄` with the places of `ℚ̄`** (PROVED). -/
theorem placeOfIdeal : PlaceOfIdeal := fun hQ _ hp hpQ => exists_place hQ hp hpQ

/-- **From the place-level ramified line to the `line` form** (PROVED). -/
theorem lineLocal_of_ramLineAt' {K : Type*} [Field K] (ρ : GalQ →* GL (Fin 2) K) {p : ℕ}
    (hp : p.Prime) {a : K} (h : RamLineAt ρ p a) (hd : DetFlip ρ p) : LineLocal ρ p a :=
  lineLocal_of_ramLineAt placeOfIdeal ρ hp h hd

/-- **`DetFlip` from the determinant on inertia and the quadratic nebentypus** (PROVED). -/
theorem detFlip_of_inertiaDet' {N : ℕ} [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] {ℓ : ℕ} [Fact ℓ.Prime]
    {lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}
    {ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}
    (hI : InertiaDetClause f ℓ lam ρ) {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (hq : QuadOnInertia f p) : DetFlip ρ p :=
  detFlip_of_inertiaDet placeOfIdeal f hI hp hpℓ hq

/-- **The ramified eigenline of a constituent from Carayol's clauses** (PROVED from the stated
hypotheses; `lineLocal_of_carayol` without the place comparison). -/
theorem lineLocal_of_carayol' {K : Type*} [Field K]
    (ρi : GalQ →* GL (Fin 2) K) {N : ℕ} [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] {ℓ : ℕ} [Fact ℓ.Prime]
    {lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}
    {ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}
    (hR : RamLineClause f ℓ lam ρ) (hI : InertiaDetClause f ℓ lam ρ)
    (ι : lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) →+* K)
    (c : GL (Fin 2) K) (hc : ∀ g, ρi g = c * GeneralLinearGroup.map ι (ρ g) * c⁻¹)
    {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ) (hpN : p ∣ N) (hp2 : ¬ p ^ 2 ∣ N)
    (hram : ∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧ f.χ u ≠ 1)
    (hq : QuadOnInertia f p) : LineLocal ρi p (ι (apAt f lam p)) :=
  lineLocal_of_carayol placeOfIdeal ρi f hR hI ι c hc hp hpℓ hpN hp2 hram hq

/-- **The ramified eigenline from the joint leaf** (PROVED from the stated hypotheses): the
representation is the one given by `CarayolThmAJointDet`, and the constituent is identified with
it (`hc`) for that choice. -/
theorem lineLocal_of_jointDet (h : CarayolThmAJointDet) {K : Type*} [Field K]
    (ρi : GalQ →* GL (Fin 2) K) {N : ℕ} [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] {ℓ : ℕ} [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
    (hl : (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈ lam.asIdeal)
    (ι : lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) →+* K)
    (hc : ∀ ρ : GQ →* GL (Fin 2)
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
      Continuous ρ → DetClause f ℓ lam ρ → RamLineClause f ℓ lam ρ →
        InertiaDetClause f ℓ lam ρ →
        ∃ c : GL (Fin 2) K, ∀ g, ρi g = c * GeneralLinearGroup.map ι (ρ g) * c⁻¹)
    {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ) (hpN : p ∣ N) (hp2 : ¬ p ^ 2 ∣ N)
    (hram : ∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧ f.χ u ≠ 1)
    (hq : QuadOnInertia f p) : LineLocal ρi p (ι (apAt f lam p)) := by
  obtain ⟨ρ, hcont, hd, hr, hi⟩ := h N f ℓ lam hl
  obtain ⟨c, hc'⟩ := hc ρ hcont hd hr hi
  exact lineLocal_of_carayol' ρi f hr hi ι c hc' hp hpℓ hpN hp2 hram hq

end ZInQ.Manuscript.RC.EvenDensity.BridgeB
