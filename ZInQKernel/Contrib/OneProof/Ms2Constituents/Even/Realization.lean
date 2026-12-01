import ZInQKernel.Contrib.OneProof.Ms2Constituents.Cyclotomic
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Algebraic
import ZInQKernel.Contrib.OneProof.MsEvenModel.Main

/-!
# The coefficient field of the even model and the cyclotomic characters

Lane N4-EVEN.

* `CoeffRealization V` (INFRA: standard, not manuscript content, not formalized; tex 9649–9654, 9762–9765: "choose a finite
  complete coefficient-field extension containing all constituents"): a topological field `K` of
  characteristic zero receiving the algebraic numbers `ℚ̄ ⊆ ℂ` by `σ`, with a subring `O ⊆ K`
  (residue characteristic two, the integers at `V` mapping into a compact Noetherian subring
  `R` with finite residue ring by `ι = σ` on them), for every number field `E ⊆ ℂ` a place
  `λ ∣ 2` of `E` and a continuous extension `E_λ → K` of `σ|_E`, and a continuous `ℤ₂ → K`.
  An instance is an algebraic closure of `ℚ₂` (or `ℂ₂`) with its valuation ring, an embedding of
  `ℚ̄` inducing `V`, the closure of the `V`-integers, the places induced by the embedding, and
  `ℤ₂ ⊆ ℚ₂`. It contains no modular form and no Galois representation.
* PROVED: the mod-`m` cyclotomic character is locally constant (`continuous_comp_cycChar`) and
  trivial on inertia at primes prime to `m` (`cycChar_of_mem_inertia`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.TraceLimits
open NumberField IsDedekindDomain

/-- The integers at `V` are algebraic numbers. -/
theorem complexIntegers_mem_QbarC {F : IntermediateField ℚ ℂ} [NumberField F] (V : Place F)
    (x : V.complexIntegers) : (x : ℂ) ∈ QbarC := by
  obtain ⟨y, -, hy⟩ := Subring.mem_map.mp x.2
  rw [← hy]
  exact mem_QbarC_of_mem (E := F) y.2

/-- **INFRA (standard, not formalized): the coefficient field of all constituents** (see the module
docstring). -/
structure CoeffRealization {F : IntermediateField ℚ ℂ} [NumberField F] (V : Place F) where
  K : Type
  [instK : Field K]
  [topK : TopologicalSpace K]
  [trK : IsTopologicalRing K]
  [t2K : T2Space K]
  [czK : CharZero K]
  O : Type
  [instO : CommRing O]
  [algO : Algebra O K]
  [topO : TopologicalSpace O]
  [trO : IsTopologicalRing O]
  [smulO : ContinuousSMul O K]
  m : Ideal O
  maximal : m.IsMaximal
  two_mem : (2 : O) ∈ m
  inj : Function.Injective (algebraMap O K)
  σ : QbarC →+* K
  ι : V.complexIntegers →+* O
  ι_spec : ∀ x : V.complexIntegers,
    algebraMap O K (ι x) = σ ⟨(x : ℂ), complexIntegers_mem_QbarC V x⟩
  R : Subring O
  compact : CompactSpace R
  noetherian : IsNoetherianRing R
  finRes : Finite (R ⧸ m.comap R.subtype)
  ι_mem : ∀ x, ι x ∈ R
  place : ∀ (E : IntermediateField ℚ ℂ) [NumberField E],
    ∃ (lam : HeightOneSpectrum (𝓞 E)) (φ : lam.adicCompletion E →+* K),
      ((2 : ℕ) : 𝓞 E) ∈ lam.asIdeal ∧ Continuous φ ∧
        ∀ x : E, φ (algebraMap E (lam.adicCompletion E) x) = σ ⟨(x : ℂ), mem_QbarC_of_mem x.2⟩
  cyc : ℤ_[2] →+* K
  cyc_cont : Continuous cyc

attribute [instance] CoeffRealization.instK CoeffRealization.topK CoeffRealization.trK
  CoeffRealization.t2K CoeffRealization.czK CoeffRealization.instO CoeffRealization.algO
  CoeffRealization.topO CoeffRealization.trO CoeffRealization.smulO

/-! ## The mod-`m` cyclotomic character -/

theorem cycChar_eq_one_of_fix (m : ℕ) [NeZero m] {ζ : Qbar} (hζ : IsPrimitiveRoot ζ m) (σ : GalQ)
    (hfix : σ ζ = ζ) : cycChar m σ = 1 := by
  have hspec := cycChar_spec m σ ζ hζ.pow_eq_one
  rw [hfix] at hspec
  have hmod : ((cycChar m σ : (ZMod m)ˣ) : ZMod m).val ≡ 1 [MOD m] := by
    let u := (hζ.isUnit (NeZero.ne m)).unit
    have hu : u ^ ((cycChar m σ : (ZMod m)ˣ) : ZMod m).val = u ^ 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec, pow_one]
      exact hspec.symm
    have h := (pow_eq_pow_iff_modEq (x := u)).mp hu
    rwa [← orderOf_units, IsUnit.unit_spec, ← hζ.eq_orderOf] at h
  apply Units.ext
  rw [Units.val_one, ← ZMod.natCast_zmod_val ((cycChar m σ : (ZMod m)ˣ) : ZMod m),
    ← Nat.cast_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

theorem isOpen_ker_cycChar (m : ℕ) [NeZero m] : IsOpen ((cycChar m).ker : Set GalQ) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar m
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral (NeZero.pos m)).tower_top
  refine (subgroup_isOpen_iff _).2 ⟨IntermediateField.adjoin ℚ {ζ},
    IntermediateField.adjoin.finiteDimensional hint, fun σ hσ => ?_⟩
  exact cycChar_eq_one_of_fix m hζ σ (hσ ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩)

/-- **Functions of the mod-`m` cyclotomic character are continuous** (PROVED: the kernel is open). -/
theorem continuous_comp_cycChar {Y : Type*} [TopologicalSpace Y] (m : ℕ) [NeZero m]
    (Fn : (ZMod m)ˣ → Y) : Continuous fun g => Fn (cycChar m g) := by
  refine IsLocallyConstant.continuous ?_
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨{h | g⁻¹ * h ∈ (cycChar m).ker},
    (isOpen_ker_cycChar m).preimage (continuous_const.mul continuous_id), by simp, fun h hh => ?_⟩
  have e : cycChar m (g⁻¹ * h) = 1 := hh
  rw [map_mul, map_inv, inv_mul_eq_one] at e
  rw [← e]

/-- **The mod-`m` cyclotomic character is trivial on inertia at primes prime to `m`** (PROVED). -/
theorem cycChar_of_mem_inertia (m : ℕ) [NeZero m] {Q : Ideal Zbar} (hQ : Q.IsMaximal) {q : ℕ}
    (hq : q.Prime) (hqm : q.Coprime m) (hqQ : ((q : ℤ) : Zbar) ∈ Q) {τ : GalQ}
    (hτ : τ ∈ Q.inertia GalQ) : cycChar m τ = 1 := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt hQ hq hqQ
  have h1 := cycChar_of_isFrobAt m hq hqm ⟨Q, hQ, hqQ, hσ⟩
  have h2 := cycChar_of_isFrobAt m hq hqm ⟨Q, hQ, hqQ, isArithFrobAt_mul_of_mem_inertia hτ hσ⟩
  have h3 : cycChar m (τ * σ) = cycChar m σ := Units.ext (by rw [h1, h2])
  rw [map_mul] at h3
  exact mul_eq_right.1 h3

end ZInQ.Manuscript.RC.Ms2Constituents.Even
