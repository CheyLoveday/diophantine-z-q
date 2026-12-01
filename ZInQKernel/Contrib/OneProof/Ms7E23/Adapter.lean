import ZInQKernel.Contrib.OneProof.RC.Local.TameLocalPlace
import ZInQKernel.Contrib.OneProof.Ms7E23.Leaves
import ZInQKernel.Contrib.OneProof.Ms7E23.Nsw752

/-!
# Adapter: `IwasawaGenerators` from the print row `JannsenWingbergThm2` and NSW (7.5.1)–(7.5.2)

`exists_triple_of_JW` runs the bridge at a `p`-adic field `K` with `p ≠ 2`:

* the print `JannsenWingbergThm2` gives `X = P ⋊ 𝒢` and an abstract isomorphism `e : X ≃ₜ* G_K`;
  its data are transported along `e` (`IsProPQuot.map_equiv`, `IsTameQuotient.map_equiv`);
* the cross-check leaf `TameQuotientNSW` gives the wild inertia `V`, a Frobenius lift `f₀` and a
  tame inertia element `i₀` with `G_K ⧸ V ≅ 𝒢`;
* `exact_tame_pair` (steps (i)–(iii)) identifies `e(P)` with `V` and returns `φ, σ` in the
  complement `e(𝒢)` with the exact relation, `φ` a Frobenius lift and `σ` in inertia.

`iwasawa_of_JW` takes the leaf `TameStructureNSW752` (NSW (7.5.1)–(7.5.2) shape), turns it into
`TameQuotientNSW` by the Lean proof `tameQuotientNSW_of_752`, and specializes to the
completions `K_w`, `w ∤ 2`, of number fields, giving exactly `IwasawaGenerators`.
-/

namespace ZInQ.Contrib.OneProof.Ms7E23

open TauCeti ValuativeRel NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Local

/-- Residue characteristic and residue cardinality of a nonarchimedean local field: `p` is prime,
`p ∣ q`, `q ≠ 0`. -/
theorem residue_char_data (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (ringChar 𝓀[K]).Prime ∧ ringChar 𝓀[K] ∣ Nat.card 𝓀[K] ∧ Nat.card 𝓀[K] ≠ 0 := by
  let _ := Fintype.ofFinite 𝓀[K]
  obtain ⟨n, hp, hn⟩ := FiniteField.card 𝓀[K] (ringChar 𝓀[K])
  rw [Nat.card_eq_fintype_card, hn]
  exact ⟨hp, dvd_pow_self _ n.ne_zero, pow_ne_zero _ hp.ne_zero⟩

/-- **The bridge at a `p`-adic field, `p ≠ 2`**: from the print row `JannsenWingbergThm2` and the
tame-structure leaf, an arithmetic Frobenius lift `φ` and an inertia element `σ` with the EXACT
relation `φ σ φ⁻¹ = σ ^ q`, and a closed normal pro-`p` subgroup `P ≤ I_K` with
`I_K = closure(⟨σ⟩ P)`. -/
theorem exists_triple_of_JW (hJW : JannsenWingbergThm2) (hT : TameQuotientNSW)
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CharZero K] (h2 : ringChar 𝓀[K] ≠ 2) :
    ∃ (φ σ : Field.absoluteGaloisGroup K) (P : Subgroup (Field.absoluteGaloisGroup K)),
      IsArithFrobeniusLift K φ ∧ σ ∈ inertiaSubgroup K ∧ φ * σ * φ⁻¹ = σ ^ Nat.card 𝓀[K] ∧
      P.Normal ∧ IsClosed (P : Set (Field.absoluteGaloisGroup K)) ∧
      IsProP (ringChar 𝓀[K]) P ∧ P ≤ inertiaSubgroup K ∧
      (Subgroup.zpowers σ ⊔ P).topologicalClosure = inertiaSubgroup K := by
  obtain ⟨X, P, σ, τ, hPn, hPc, hPp, -, hinf, hsup, hTq, ⟨e⟩⟩ := hJW K h2
  obtain ⟨V, f₀, i₀, hVn, hVc, hVp, hVI, hf₀, hi₀, hIeq, hTV⟩ := hT K
  obtain ⟨hp, hpq, hq0⟩ := residue_char_data K
  set Hx : Subgroup X := (Subgroup.closure {σ, τ}).topologicalClosure
  have hNn : (P.map (e : X →* Field.absoluteGaloisGroup K)).Normal := hPn.map _ e.surjective
  have hNc : IsClosed ((P.map (e : X →* Field.absoluteGaloisGroup K)) :
      Set (Field.absoluteGaloisGroup K)) := by
    rw [Subgroup.coe_map]
    exact e.toHomeomorph.isClosedMap _ hPc
  have hNH : P.map (e : X →* Field.absoluteGaloisGroup K) ⊓
      Hx.map (e : X →* Field.absoluteGaloisGroup K) = ⊥ := by
    rw [← Subgroup.map_inf_eq _ _ _ e.injective, hinf, Subgroup.map_bot]
  have hNH' : P.map (e : X →* Field.absoluteGaloisGroup K) ⊔
      Hx.map (e : X →* Field.absoluteGaloisGroup K) = ⊤ := by
    rw [← Subgroup.map_sup, hsup, Subgroup.map_top_of_surjective _ e.surjective]
  obtain ⟨-, φ, σ', -, -, hφ, hσ', hrel', hcl⟩ :=
    exact_tame_pair hp hpq hq0 (inertiaSubgroup K) (isClosed_inertiaSubgroup K)
      (IsArithFrobeniusLift K) (fun _ _ hx hxy => (hx.isArithFrobeniusLift_iff_inv_mul_mem).2 hxy)
      hVn hVc (isProPQuot_of_isProP hVp) hVI hf₀ hi₀ hIeq.ge hTV hNn hNc
      ((isProPQuot_of_isProP hPp).map_equiv e) hNH hNH' (hTq.map_equiv e)
  exact ⟨φ, σ', V, hφ, hσ', hrel', hVn, hVc, hVp, hVI, hcl⟩

/-- **Adapter**: the print row `JannsenWingbergThm2` (NSW Ch. VII §5) and the
NSW (7.5.1)–(7.5.2) leaf give the restricted-converse input `IwasawaGenerators`, by the Lean
bridge. -/
theorem iwasawa_of_JW (hJW : JannsenWingbergThm2) (hT : TameStructureNSW752) :
    IwasawaGenerators := by
  intro K _ _ w h2
  obtain ⟨φ, σ, P, h1, h2', h3, h4, h5, h6, h7, h8⟩ :=
    exists_triple_of_JW hJW (tameQuotientNSW_of_752 hT) (w.adicCompletion K)
      (ringChar_residueField_ne_two h2)
  exact ⟨φ, σ, P, ⟨h1, h2', h3, h4, h5, h6, h7, h8⟩⟩

end ZInQ.Contrib.OneProof.Ms7E23
