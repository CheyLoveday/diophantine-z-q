import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Realization
import ZInQKernel.Contrib.OneProof.DSCoeffExt

/-!
# The coefficient field of the even constituents, realized over the algebraic closure of `ℚ₂`

Manuscript `diophantine_zq.tex`, App F (tex 9649–9654, 9762–9765: "choose a finite complete
coefficient-field extension containing all constituents").

`CoeffRealization V` asks for a coefficient field receiving the algebraic numbers, a subring with a
maximal ideal containing `2`, the integers at `V` landing in a compact Noetherian subring with
finite residue ring, for every number field a place above `2` with a continuous map of its
completion extending the embedding, and a continuous map from `ℤ₂`. Here it is realized by `K = ℚ̄₂`
(the algebraic closure of `ℚ₂` with its spectral norm) from one embedding `τ : F → ℚ̄₂` whose place
is `V`:

* `O` is the closed unit ball of `ℚ̄₂`, `m` its open unit ball;
* `σ` extends `τ` to the algebraic numbers (they are algebraic over `F`, and `ℚ̄₂` is algebraically
  closed);
* `R` is the image of the integers of the completion `F_V` under the continuous extension of `τ`;
  it is compact (image of a compact ring), Noetherian (isomorphic to a discrete valuation ring),
  and its residue ring by the open ideal `m ∩ R` is finite (an open subgroup of a compact group has
  finite index);
* for a number field `E`, the place is the place of `σ|_E` and the map is the continuous extension
  of `σ|_E` to that completion;
* `ℤ₂ → ℚ₂ → ℚ̄₂` for the cyclotomic coordinate.

Main definition: **`coeffRealization_of_embedding`**. Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AddrEven

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.EvenPlace (Place)
open ZInQ.Manuscript.RC.Ms2Constituents.Even (CoeffRealization complexIntegers_mem_QbarC)
open ZInQ.Manuscript.RC.Ms2Constituents.Global (QbarC mem_QbarC_of_mem)

/-! ### The closed unit ball of `ℚ̄₂` and its maximal ideal -/

/-- The closed unit ball of `ℚ̄₂`, a subring (the norm is ultrametric). -/
def ballO : Subring (PadicAlgCl 2) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    calc ‖a‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mem_ballO {x : PadicAlgCl 2} : x ∈ ballO ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- The open unit ball, an ideal of the closed unit ball. -/
def ballM : Ideal ballO where
  carrier := {x | ‖(x : PadicAlgCl 2)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    calc ‖(c : PadicAlgCl 2)‖ * ‖(x : PadicAlgCl 2)‖ ≤ 1 * ‖(x : PadicAlgCl 2)‖ :=
          mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem mem_ballM {x : ballO} : x ∈ ballM ↔ ‖(x : PadicAlgCl 2)‖ < 1 := Iff.rfl

theorem ballM_isMaximal : ballM.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_ballM], fun J x hMJ hx hxJ => ?_⟩
  have hx1 : ‖(x : PadicAlgCl 2)‖ = 1 := le_antisymm x.2 (not_lt.mp hx)
  have hx0 : (x : PadicAlgCl 2) ≠ 0 := by
    intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
  have hinv : (x : PadicAlgCl 2)⁻¹ ∈ ballO := by
    rw [mem_ballO, norm_inv, hx1, inv_one]
  have h1 : (⟨_, hinv⟩ : ballO) * x = 1 := Subtype.ext (by simp [hx0])
  rw [← h1]
  exact J.mul_mem_left _ hxJ

theorem norm_two_padicAlgCl : ‖(2 : PadicAlgCl 2)‖ = 2⁻¹ := by
  have h := PadicAlgCl.norm_extends 2 ((2 : ℕ) : ℚ_[2])
  rw [map_natCast, Padic.norm_p] at h
  simpa using h

theorem two_mem_ballM : (2 : ballO) ∈ ballM := by
  rw [mem_ballM]
  have : ((2 : ballO) : PadicAlgCl 2) = 2 := rfl
  rw [this, norm_two_padicAlgCl]
  norm_num

instance : ContinuousSMul ballO (PadicAlgCl 2) :=
  ⟨by
    have : (fun p : ballO × PadicAlgCl 2 => p.1 • p.2) =
        fun p => (p.1 : PadicAlgCl 2) * p.2 := by
      funext p; rfl
    rw [this]
    exact (continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩

/-! ### The embedding `τ` and its place -/

section Embedding

variable {F : Type} [Field F] [NumberField F]

/-- The place of `τ` is the prescribed prime, when `τ`'s open unit ball cuts it out. -/
theorem place_eq_of_iff (v : HeightOneSpectrum (𝓞 F)) (τ : F →+* PadicAlgCl 2)
    (hτ : ∀ a : 𝓞 F, a ∈ v.asIdeal ↔ ‖τ (a : F)‖ < 1) : DSCoeffExt.place τ = v := by
  apply HeightOneSpectrum.ext
  ext a
  change a ∈ DSCoeffExt.placeIdeal τ ↔ _
  rw [DSCoeffExt.mem_placeIdeal, hτ]

/-- `τ` maps elements integral at its place into the closed unit ball. -/
theorem norm_le_one_of_valuation (τ : F →+* PadicAlgCl 2) {y : F}
    (hy : (DSCoeffExt.place τ).valuation F y ≤ 1) : ‖τ y‖ ≤ 1 := by
  have h := DSCoeffExt.norm_le_of_valuation_le τ (x := y) (y := 1) one_ne_zero (by simpa using hy)
  simpa using h

/-- The continuous extension of `τ` maps the integers of the completion into the closed unit
ball (density of `F` and openness of the integers). -/
theorem norm_τhat_le_one (τ : F →+* PadicAlgCl 2) {z : (DSCoeffExt.place τ).adicCompletion F}
    (hz : z ∈ (DSCoeffExt.place τ).adicCompletionIntegers F) : ‖DSCoeffExt.τhat τ z‖ ≤ 1 := by
  set v := DSCoeffExt.place τ
  have hT : IsClosed {w : v.adicCompletion F | ‖DSCoeffExt.τhat τ w‖ ≤ 1} :=
    isClosed_le (continuous_norm.comp (DSCoeffExt.continuous_τhat τ)) continuous_const
  have hZ : IsOpen ((v.adicCompletionIntegers F : ValuationSubring _) : Set (v.adicCompletion F)) :=
    Valued.isOpen_valuationSubring _
  have hdense : Dense (Set.range (algebraMap F (v.adicCompletion F))) := by
    have h1 : DenseRange (fun w : WithVal (v.valuation F) =>
        (HeightOneSpectrum.adicCompletion.equiv F v).symm
          (w : (v.valuation F).Completion)) :=
      DenseRange.comp (HeightOneSpectrum.adicCompletion.equiv F v).symm.surjective.denseRange
        UniformSpace.Completion.denseRange_coe
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion F v)
    refine h1.mono ?_
    rintro _ ⟨w, rfl⟩
    refine ⟨WithVal.ofVal w, ?_⟩
    rw [RingEquiv.eq_symm_apply]
    rfl
  have hsub := hdense.open_subset_closure_inter hZ
  refine closure_minimal ?_ hT (hsub hz)
  rintro w ⟨hw, y, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [DSCoeffExt.τhat_algebraMap]
  apply norm_le_one_of_valuation τ
  have : Valued.v (algebraMap F (v.adicCompletion F) y) ≤ 1 := hw
  rw [← v.valuedAdicCompletion_eq_valuation' (K := F) y]
  exact this

/-- The continuous extension of `τ` on the integers of the completion, into the closed unit
ball. -/
def τhatO (τ : F →+* PadicAlgCl 2) :
    (DSCoeffExt.place τ).adicCompletionIntegers F →+* ballO :=
  ((DSCoeffExt.τhat τ).comp ((DSCoeffExt.place τ).adicCompletionIntegers F).subtype).codRestrict
    ballO (fun z => norm_τhat_le_one τ z.2)

theorem τhatO_injective (τ : F →+* PadicAlgCl 2) : Function.Injective (τhatO τ) := by
  intro a b h
  have h' := congrArg Subtype.val h
  exact Subtype.ext ((DSCoeffExt.τhat τ).injective h')

theorem continuous_τhatO (τ : F →+* PadicAlgCl 2) : Continuous (τhatO τ) :=
  Continuous.subtype_mk ((DSCoeffExt.continuous_τhat τ).comp continuous_subtype_val) _

end Embedding

/-! ### The compact Noetherian subring -/

section Ring

variable {F : Type} [Field F] [NumberField F] (τ : F →+* PadicAlgCl 2)

/-- The image of the integers of the completion. -/
abbrev ringR : Subring ballO := (τhatO τ).range

theorem ringR_compact : CompactSpace (ringR τ) := by
  have h : IsCompact (Set.range (τhatO τ)) := isCompact_range (continuous_τhatO τ)
  rw [← RingHom.coe_range] at h
  exact isCompact_iff_compactSpace.mp h

/-- The integers of the completion are isomorphic to the image. -/
def ringREquiv : (DSCoeffExt.place τ).adicCompletionIntegers F ≃+* ringR τ :=
  RingEquiv.ofBijective (τhatO τ).rangeRestrict
    ⟨fun a b h => τhatO_injective τ (by
      have h' := congrArg Subtype.val h
      simpa only [RingHom.coe_rangeRestrict] using h'), (τhatO τ).rangeRestrict_surjective⟩

theorem ringR_noetherian : IsNoetherianRing (ringR τ) :=
  isNoetherianRing_of_ringEquiv _ (ringREquiv τ)

theorem ringR_finRes : Finite (ringR τ ⧸ ballM.comap (ringR τ).subtype) := by
  have := ringR_compact τ
  have hopen : IsOpen ((ballM.comap (ringR τ).subtype : Ideal (ringR τ)) : Set (ringR τ)) := by
    have : ((ballM.comap (ringR τ).subtype : Ideal (ringR τ)) : Set (ringR τ)) =
        {x : ringR τ | ‖((x : ballO) : PadicAlgCl 2)‖ < 1} := rfl
    rw [this]
    exact isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_const
  exact AddSubgroup.quotient_finite_of_isOpen
    (ballM.comap (ringR τ).subtype : Ideal (ringR τ)).toAddSubgroup hopen

end Ring

/-! ### Extending `τ` to the algebraic numbers -/

section Extension

variable {F : IntermediateField ℚ ℂ} [NumberField F]

theorem le_QbarC : F ≤ QbarC := fun _ hx => mem_QbarC_of_mem hx

/-- An extension of `τ : F → ℚ̄₂` to the algebraic numbers in `ℂ`. -/
theorem exists_extension (τ : F →+* PadicAlgCl 2) :
    ∃ σ : QbarC →+* PadicAlgCl 2, ∀ x : F, σ (IntermediateField.inclusion le_QbarC x) = τ x := by
  let _ : Algebra F (PadicAlgCl 2) := τ.toAlgebra
  let _ : Algebra F QbarC := (IntermediateField.inclusion (le_QbarC (F := F))).toRingHom.toAlgebra
  have : IsScalarTower ℚ F QbarC := IsScalarTower.of_algebraMap_eq (fun q => by
    change (algebraMap ℚ QbarC) q =
      IntermediateField.inclusion le_QbarC (algebraMap ℚ F q)
    rw [AlgHom.commutes])
  have : Algebra.IsAlgebraic ℚ QbarC := by
    have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := inferInstance
    exact this
  have : Algebra.IsAlgebraic F QbarC := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  refine ⟨(IsAlgClosed.lift (M := PadicAlgCl 2) (R := F) (S := QbarC)).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift (M := PadicAlgCl 2) (R := F) (S := QbarC)).commutes x

end Extension

/-! ### The realization -/

variable {F : IntermediateField ℚ ℂ} [NumberField F]

/-- **The coefficient realization from an embedding at the place** (tex 9649–9654, 9762–9765):
`K = ℚ̄₂`, `O` its closed unit ball, `σ` an extension of `τ`, `R` the image of the integers of
`F_V`. Kind: definition. -/
def coeffRealization_of_embedding (V : Place F) (τ : F →+* PadicAlgCl 2)
    (hτ : ∀ a : 𝓞 F, a ∈ V.v.asIdeal ↔ ‖τ (a : F)‖ < 1) : CoeffRealization V :=
  let σ := Classical.choose (exists_extension τ)
  have hσ : ∀ x : F, σ (IntermediateField.inclusion le_QbarC x) = τ x :=
    Classical.choose_spec (exists_extension τ)
  have hpl : DSCoeffExt.place τ = V.v := place_eq_of_iff V.v τ hτ
  -- the integers at `V`, through `τ`
  have hint : ∀ x : V.complexIntegers, ∃ y : F, (y : ℂ) = x ∧
      (DSCoeffExt.place τ).valuation F y ≤ 1 := by
    intro x
    obtain ⟨y, hy, hyx⟩ := Subring.mem_map.mp x.2
    refine ⟨y, hyx, ?_⟩
    rw [hpl]
    exact hy
  have hσy : ∀ x : V.complexIntegers, ∀ y : F, (y : ℂ) = x →
      σ ⟨(x : ℂ), complexIntegers_mem_QbarC V x⟩ = τ y := by
    intro x y hyx
    rw [← hσ y]
    congr 1
    exact Subtype.ext hyx.symm
  have hball : ∀ x : V.complexIntegers, σ ⟨(x : ℂ), complexIntegers_mem_QbarC V x⟩ ∈ ballO := by
    intro x
    obtain ⟨y, hyx, hy⟩ := hint x
    rw [hσy x y hyx, mem_ballO]
    exact norm_le_one_of_valuation τ hy
  { K := PadicAlgCl 2
    O := ballO
    m := ballM
    maximal := ballM_isMaximal
    two_mem := two_mem_ballM
    inj := Subtype.val_injective
    σ := σ
    ι := (σ.comp (Subring.inclusion (fun x hx => complexIntegers_mem_QbarC V ⟨x, hx⟩) :
        V.complexIntegers →+* QbarC.toSubring)).codRestrict ballO (fun x => hball x)
    ι_spec := fun x => rfl
    R := ringR τ
    compact := ringR_compact τ
    noetherian := ringR_noetherian τ
    finRes := ringR_finRes τ
    ι_mem := by
      intro x
      obtain ⟨y, hyx, hy⟩ := hint x
      have hyint : algebraMap F ((DSCoeffExt.place τ).adicCompletion F) y ∈
          (DSCoeffExt.place τ).adicCompletionIntegers F := by
        show Valued.v (algebraMap F ((DSCoeffExt.place τ).adicCompletion F) y) ≤ 1
        have e := (DSCoeffExt.place τ).valuedAdicCompletion_eq_valuation' (K := F) y
        exact e.trans_le hy
      refine ⟨⟨_, hyint⟩, Subtype.ext ?_⟩
      change DSCoeffExt.τhat τ (algebraMap F _ y) = σ ⟨(x : ℂ), complexIntegers_mem_QbarC V x⟩
      rw [DSCoeffExt.τhat_algebraMap, hσy x y hyx]
    place := by
      intro E _
      let τE : E →+* PadicAlgCl 2 := σ.comp (IntermediateField.inclusion (le_QbarC (F := E)))
      refine ⟨DSCoeffExt.place τE, DSCoeffExt.τhat τE, DSCoeffExt.natCast_mem_placeIdeal τE,
        DSCoeffExt.continuous_τhat τE, fun x => ?_⟩
      rw [DSCoeffExt.τhat_algebraMap]
      rfl
    cyc := (algebraMap ℚ_[2] (PadicAlgCl 2)).comp (PadicInt.Coe.ringHom (p := 2))
    cyc_cont := (continuous_algebraMap ℚ_[2] (PadicAlgCl 2)).comp continuous_subtype_val }

end ZInQ.Contrib.OneProof.Ms3AddrEven
