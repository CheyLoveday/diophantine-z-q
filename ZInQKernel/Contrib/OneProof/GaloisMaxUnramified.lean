import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrainedDefs
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The maximal extension of `ℚ` unramified outside `S`, its Galois group, and the local maps

Let `ℚ̄ = AlgebraicClosure ℚ` and let `S` be a finite set of (rational) primes.

* `KS S` is the compositum `K_S ⊆ ℚ̄` of all finite normal subextensions `L/ℚ` of `ℚ̄` that are
  unramified at every prime `p ∉ S`. "Unramified at `p`" is the notion used by the curve
  literature nodes (`ellUnramifiedOutsideField`): every prime of `𝓞_L` over `p` has ramification
  index `1`. A compositum of normal extensions is normal, so `K_S/ℚ` is normal (and Galois).
* `GS S = Gal(K_S/ℚ)` with its Krull topology: a compact, Hausdorff, totally disconnected
  topological group, i.e. a profinite group (`GSProfinite`).
* `resKS S : Gal(ℚ̄/ℚ) →* G_S` is restriction; it is continuous and surjective.
* **Torsion.** For an elliptic curve `E/ℚ` with an integral model whose discriminant is a unit at
  every prime outside `S`, and `2 ∈ S`, Milne's Proposition 8.1 (in the constrained form
  `MilneEC2Prop81C`) says every `ℚ(E[2ⁿ])` is unramified outside `S`. Hence all coordinates of
  all `2ⁿ`-torsion points lie in `K_S` (`ellTorsion_coord_mem_KS`).
* **Roots of unity.** If `2 ∈ S`, every `2ⁿ`-th root of unity of `ℚ̄` lies in `K_S`
  (`rootOfUnity_two_pow_mem_KS`). This is proved: `ℚ(ζ_{2ⁿ})/ℚ` is cyclotomic, hence Galois, and
  every odd prime is unramified in it (the ramification index of `p` in `ℚ(ζ_m)` is `1` when
  `p ∤ m`).
* **Local maps.** For an algebraically closed field `Ω` of characteristic zero over a field `F`
  (here `Ω = ℚ̄_p ⊇ ℚ_p`, or `Ω = ℂ ⊇ ℝ`), restriction to the algebraic closure of `ℚ` in `Ω`,
  transport along a chosen `ℚ`-isomorphism of that field with `ℚ̄` (uniqueness of algebraic
  closures), and restriction to `K_S` give a continuous homomorphism `Gal(Ω/F) →* G_S`
  (`locMapGen`). The specializations are `locMap S p : Gal(ℚ̄_p/ℚ_p) →* G_S` and
  `locMapR S : Gal(ℂ/ℝ) →* G_S`. With the embedding `ι = qbarEmb Ω : ℚ̄ → Ω`, the image `σ'` of
  `σ` is characterized by `ι (σ' x) = σ (ι x)` for `x ∈ K_S` (`qbarEmb_locMapGen`).
* **Complex conjugation.** If `2 ∈ S`, the image of complex conjugation in `G_S` is nontrivial
  (`locMapR_conj_ne_one`): `i ∈ K_S` and conjugation sends `i` to `-i`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open ZInQ.Manuscript.RC.Even

/-- `ℚ̄`, the algebraic closure of `ℚ`. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-! ## The field `K_S` -/

/-- A subextension `L` of `ℚ̄/ℚ` is *admissible for `S`* if it is finite and normal over `ℚ` and
unramified at every prime `p ∉ S`, in the sense of `ellUnramifiedOutsideField`: every prime of
`𝓞_L` lying over `p` has ramification index `1`. -/
def IsUnramOutside (S : Finset ℕ) (L : IntermediateField ℚ Qbar) : Prop :=
  ∃ _ : FiniteDimensional ℚ L, Normal ℚ L ∧ ellUnramifiedOutsideField L S

/-- **`K_S`**: the compositum in `ℚ̄` of all finite normal subextensions unramified outside `S`,
i.e. the maximal (normal) subextension of `ℚ̄/ℚ` unramified outside `S`. -/
def KS (S : Finset ℕ) : IntermediateField ℚ Qbar :=
  ⨆ L : {L : IntermediateField ℚ Qbar // IsUnramOutside S L}, (L : IntermediateField ℚ Qbar)

/-- Every admissible subextension lies in `K_S`. -/
theorem le_KS {S : Finset ℕ} {L : IntermediateField ℚ Qbar} (h : IsUnramOutside S L) :
    L ≤ KS S :=
  le_iSup (fun L : {L : IntermediateField ℚ Qbar // IsUnramOutside S L} =>
    (L : IntermediateField ℚ Qbar)) ⟨L, h⟩

/-- Unramified outside `S` implies unramified outside any larger `S'`. -/
theorem isUnramOutside_mono {S S' : Finset ℕ} (hSS : S ⊆ S') {L : IntermediateField ℚ Qbar}
    (h : IsUnramOutside S L) : IsUnramOutside S' L := by
  obtain ⟨hfd, hn, hu⟩ := h
  exact ⟨hfd, hn, fun p hp hpS' => hu p hp (fun hpS => hpS' (hSS hpS))⟩

/-- `K_S ⊆ K_{S'}` for `S ⊆ S'`. -/
theorem KS_mono {S S' : Finset ℕ} (hSS : S ⊆ S') : KS S ≤ KS S' :=
  iSup_le fun L => le_KS (isUnramOutside_mono hSS L.2)

/-- **`K_S/ℚ` is normal**: a compositum of normal extensions is normal. -/
instance normal_KS (S : Finset ℕ) : Normal ℚ (KS S) := by
  have : ∀ L : {L : IntermediateField ℚ Qbar // IsUnramOutside S L},
      Normal ℚ (L : IntermediateField ℚ Qbar) := fun L => by
    obtain ⟨_, h, _⟩ := L.2
    exact h
  exact IntermediateField.normal_iSup ℚ Qbar _

/-- `K_S/ℚ` is Galois (normal, and separable since `ℚ` has characteristic zero). -/
instance isGalois_KS (S : Finset ℕ) : IsGalois ℚ (KS S) := ⟨⟩

/-! ## The group `G_S` -/

/-- **`G_S = Gal(K_S/ℚ)`**, with the Krull topology. -/
abbrev GS (S : Finset ℕ) : Type := KS S ≃ₐ[ℚ] KS S

/-- `G_S` is a topological group. -/
theorem GS_isTopologicalGroup (S : Finset ℕ) : IsTopologicalGroup (GS S) := inferInstance

/-- `G_S` is compact (Galois group of a Galois extension). -/
theorem GS_compactSpace (S : Finset ℕ) : CompactSpace (GS S) := inferInstance

/-- `G_S` is Hausdorff. -/
theorem GS_t2Space (S : Finset ℕ) : T2Space (GS S) := krullTopology_t2

/-- `G_S` is totally disconnected. -/
theorem GS_totallyDisconnectedSpace (S : Finset ℕ) : TotallyDisconnectedSpace (GS S) :=
  inferInstance

/-- `G_S` as a profinite group. -/
def GSProfinite (S : Finset ℕ) : ProfiniteGrp := InfiniteGalois.profiniteGalGrp ℚ (KS S)

/-! ## Restriction from `G_ℚ` -/

/-- **Restriction** `Gal(ℚ̄/ℚ) →* G_S`, `σ ↦ σ|_{K_S}`. -/
def resKS (S : Finset ℕ) : Gal(Qbar/ℚ) →* GS S :=
  AlgEquiv.restrictNormalHom (KS S)

/-- `σ|_{K_S}` agrees with `σ` on `K_S`. -/
theorem coe_resKS_apply (S : Finset ℕ) (σ : Gal(Qbar/ℚ)) (x : KS S) :
    ((resKS S σ x : KS S) : Qbar) = σ x :=
  AlgEquiv.restrictNormal_commutes σ (KS S) x

/-- Restriction to `K_S` is continuous. -/
theorem continuous_resKS (S : Finset ℕ) : Continuous (resKS S) :=
  InfiniteGalois.restrictNormalHom_continuous (KS S)

/-- Restriction to `K_S` is surjective. -/
theorem surjective_resKS (S : Finset ℕ) : Function.Surjective (resKS S) :=
  AlgEquiv.restrictNormalHom_surjective Qbar

/-! ## Torsion points and roots of unity in `K_S` -/

/-- **`ℚ(E[2ⁿ]) ⊆ K_S`**, from Milne's Proposition 8.1 in the constrained form `MilneEC2Prop81C`:
for an integral model `W` of `E` whose discriminant has valuation `0` at every prime outside `S`,
with `2 ∈ S`, the field `ℚ(E[2ⁿ])` is finite, normal and unramified outside `S`. -/
theorem ellTorsionField_le_KS (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Finset ℕ)
    (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E)
    (h2 : 2 ∈ S) (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ) :
    ellTorsionField E Qbar n ≤ KS S :=
  le_KS ⟨inferInstance, inferInstance, hM W hW h2 hgood n⟩

/-- **Every coordinate of every `2ⁿ`-torsion point of `E(ℚ̄)` lies in `K_S`** (under the
hypotheses of `MilneEC2Prop81C`). -/
theorem ellTorsion_coord_mem_KS (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Finset ℕ)
    (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E)
    (h2 : 2 ∈ S) (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ)
    (P : ellTorsion E Qbar n) {z : Qbar} (hz : z ∈ ellPointCoords E Qbar P) : z ∈ KS S :=
  ellTorsionField_le_KS E S hM W hW h2 hgood n (mem_ellTorsionField E Qbar P hz)

/-- **`ℚ(ζ_{2ⁿ})` is unramified outside `S` when `2 ∈ S`.** It is a cyclotomic extension of
`ℚ`, hence finite and Galois, and for an odd prime `p` (so `p ∤ 2ⁿ`) every prime of its ring of
integers over `p` has ramification index `1`. -/
theorem isUnramOutside_adjoin_zeta (S : Finset ℕ) (h2 : 2 ∈ S) (n : ℕ) {ζ : Qbar}
    (hζ : IsPrimitiveRoot ζ (2 ^ n)) : IsUnramOutside S (IntermediateField.adjoin ℚ {ζ}) := by
  have hcyc : IsCyclotomicExtension {2 ^ n} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IsCyclotomicExtension.finiteDimensional {2 ^ n} ℚ _
  have hnf : NumberField (IntermediateField.adjoin ℚ {ζ}) := ⟨⟩
  refine ⟨hfd, (IsCyclotomicExtension.isGalois {2 ^ n} ℚ _).to_normal, ?_⟩
  intro p hp hpS P hP hPo
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : ¬ p ∣ 2 ^ n := fun h => by
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
    exact hpS (hp2 ▸ h2)
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p _ P hdvd

/-- **`μ_{2ⁿ}(ℚ̄) ⊆ K_S` when `2 ∈ S`.** -/
theorem rootOfUnity_two_pow_mem_KS (S : Finset ℕ) (h2 : 2 ∈ S) (n : ℕ) {z : Qbar}
    (hz : z ^ 2 ^ n = 1) : z ∈ KS S := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar (2 ^ n)
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  exact pow_mem (le_KS (isUnramOutside_adjoin_zeta S h2 n hζ)
    (IntermediateField.mem_adjoin_simple_self ℚ ζ)) i

/-! ## Transport along isomorphisms and the local maps -/

/-- Conjugation by a `k`-isomorphism `e : A ≃ A'`, `Gal(A/k) → Gal(A'/k)`, `σ ↦ e σ e⁻¹`, is
continuous for the Krull topologies: the fixing subgroup of a finite subextension `K` of `A'`
contains the image of the fixing subgroup of the finite subextension `e⁻¹(K)` of `A`. -/
theorem continuous_autCongr {k A A' : Type*} [Field k] [Field A] [Field A'] [Algebra k A]
    [Algebra k A'] (e : A ≃ₐ[k] A') : Continuous (AlgEquiv.autCongr e).toMonoidHom := by
  refine continuous_of_continuousAt_one _ (continuousAt_def.mpr fun N hN => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨K, hK, hKN⟩ := hN
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨K.map e.symm.toAlgHom,
    (IntermediateField.equivMap K e.symm.toAlgHom).toLinearEquiv.finiteDimensional, fun σ hσ => hKN ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hmem : e.symm x ∈ K.map e.symm.toAlgHom := ⟨x, hx, rfl⟩
  have hfix : σ (e.symm x) = e.symm x :=
    (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ _ hmem
  change e (σ (e.symm x)) = x
  rw [hfix, AlgEquiv.apply_symm_apply]

section Local

variable (F : Type u) [Field F] [CharZero F] (Ω : Type u) [Field Ω] [CharZero Ω] [Algebra F Ω]
  [IsAlgClosed Ω]

/-- A chosen `ℚ`-isomorphism from the algebraic closure of `ℚ` in `Ω` to `ℚ̄` (both are algebraic
closures of `ℚ`). -/
def qbarEquiv : algebraicClosure ℚ Ω ≃ₐ[ℚ] Qbar :=
  IsAlgClosure.equiv ℚ (algebraicClosure ℚ Ω) Qbar

/-- `Gal(Ω/F) →* Gal(ℚ̄/ℚ)`: restriction to the algebraic closure of `ℚ` in `Ω`, transported to
`ℚ̄` along `qbarEquiv Ω`. -/
def galToQbar : (Ω ≃ₐ[F] Ω) →* Gal(Qbar/ℚ) :=
  (AlgEquiv.autCongr (qbarEquiv Ω)).toMonoidHom.comp (galRestrictQbar F Ω)

theorem galToQbar_apply (σ : Ω ≃ₐ[F] Ω) (x : Qbar) :
    galToQbar F Ω σ x = qbarEquiv Ω (galRestrictQbar F Ω σ ((qbarEquiv Ω).symm x)) :=
  rfl

/-- `galToQbar` is continuous. -/
theorem continuous_galToQbar : Continuous (galToQbar F Ω) :=
  (continuous_autCongr (qbarEquiv Ω)).comp (continuous_galRestrictQbar F Ω)

/-- **The local map** `Gal(Ω/F) →* G_S`: `galToQbar` followed by restriction to `K_S`. -/
def locMapGen (S : Finset ℕ) : (Ω ≃ₐ[F] Ω) →* GS S :=
  (resKS S).comp (galToQbar F Ω)

/-- The local map is continuous. -/
theorem continuous_locMapGen (S : Finset ℕ) : Continuous (locMapGen F Ω S) :=
  (continuous_resKS S).comp (continuous_galToQbar F Ω)

theorem coe_locMapGen_apply (S : Finset ℕ) (σ : Ω ≃ₐ[F] Ω) (x : KS S) :
    ((locMapGen F Ω S σ x : KS S) : Qbar) =
      qbarEquiv Ω (galRestrictQbar F Ω σ ((qbarEquiv Ω).symm x)) :=
  coe_resKS_apply S (galToQbar F Ω σ) x

/-- The `ℚ`-embedding `ℚ̄ → Ω` inverse to `qbarEquiv Ω`, followed by the inclusion. -/
def qbarEmb : Qbar →ₐ[ℚ] Ω :=
  (algebraicClosure ℚ Ω).val.comp (qbarEquiv Ω).symm.toAlgHom

/-- **Characterization of the local map**: with `ι = qbarEmb Ω : ℚ̄ → Ω`, the element
`locMapGen F Ω S σ` of `G_S` is the unique automorphism of `K_S` with `ι (σ' x) = σ (ι x)`. -/
theorem qbarEmb_locMapGen (S : Finset ℕ) (σ : Ω ≃ₐ[F] Ω) (x : KS S) :
    qbarEmb Ω ((locMapGen F Ω S σ x : KS S) : Qbar) = σ (qbarEmb Ω (x : Qbar)) := by
  change (((qbarEquiv Ω).symm ((locMapGen F Ω S σ x : KS S) : Qbar) : algebraicClosure ℚ Ω) : Ω) =
    σ (((qbarEquiv Ω).symm (x : Qbar) : algebraicClosure ℚ Ω) : Ω)
  rw [coe_locMapGen_apply, AlgEquiv.symm_apply_apply, coe_galRestrictQbar_apply]

end Local

/-- `Ω_p`, an algebraic closure of `ℚ_p`. -/
abbrev Ωp (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure ℚ_[p]

/-- `G_p = Gal(Ω_p/ℚ_p)`, with the Krull topology. -/
abbrev Gp (p : ℕ) [Fact p.Prime] : Type := Ωp p ≃ₐ[ℚ_[p]] Ωp p

/-- **The local map at a prime `p`**, `G_p →* G_S`: restrict to the algebraic closure of `ℚ` in
`Ω_p`, transport to `ℚ̄`, restrict to `K_S`. -/
def locMap (S : Finset ℕ) (p : ℕ) [Fact p.Prime] : Gp p →* GS S :=
  locMapGen ℚ_[p] (Ωp p) S

/-- The local map at `p` is continuous. -/
theorem continuous_locMap (S : Finset ℕ) (p : ℕ) [Fact p.Prime] : Continuous (locMap S p) :=
  continuous_locMapGen ℚ_[p] (Ωp p) S

/-- `G_ℝ = Gal(ℂ/ℝ)`, with the Krull topology (which is discrete, `GR_discreteTopology`). -/
abbrev GR : Type := ℂ ≃ₐ[ℝ] ℂ

/-- The Krull topology on the finite group `Gal(ℂ/ℝ)` is discrete. -/
theorem GR_discreteTopology : DiscreteTopology GR := inferInstance

/-- **The local map at the real place**, `G_ℝ →* G_S`: restrict to the algebraic closure of `ℚ`
in `ℂ`, transport to `ℚ̄`, restrict to `K_S`. -/
def locMapR (S : Finset ℕ) : GR →* GS S :=
  locMapGen ℝ ℂ S

/-- The local map at the real place is continuous. -/
theorem continuous_locMapR (S : Finset ℕ) : Continuous (locMapR S) :=
  continuous_locMapGen ℝ ℂ S

/-! ## Complex conjugation -/

/-- `i` is algebraic over `ℚ`. -/
theorem I_mem_algebraicClosure : Complex.I ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff']
  exact IsIntegral.of_pow (show 0 < 4 by norm_num)
    (by rw [Complex.I_pow_four]; exact isIntegral_one)

/-- **Complex conjugation has nontrivial image in `G_S` when `2 ∈ S`.** The element
`x ∈ ℚ̄` corresponding to `i` satisfies `x⁴ = 1`, so `x ∈ K_S`, and the image of conjugation sends
`x` to `-x ≠ x`. -/
theorem locMapR_conj_ne_one (S : Finset ℕ) (h2 : 2 ∈ S) : locMapR S Complex.conjAe ≠ 1 := by
  intro h
  set e := qbarEquiv ℂ
  set i0 : algebraicClosure ℚ ℂ := ⟨Complex.I, I_mem_algebraicClosure⟩ with hi0
  have hi4 : i0 ^ 2 ^ 2 = 1 := Subtype.ext (by simp [hi0, Complex.I_pow_four])
  have hx : e i0 ∈ KS S := rootOfUnity_two_pow_mem_KS S h2 2 (by rw [← map_pow, hi4, map_one])
  have key := congrArg (fun g : GS S => ((g ⟨e i0, hx⟩ : KS S) : Qbar)) h
  rw [locMapR, coe_locMapGen_apply, AlgEquiv.symm_apply_apply] at key
  have hconj : galRestrictQbar ℝ ℂ Complex.conjAe i0 = -i0 :=
    Subtype.ext (by rw [coe_galRestrictQbar_apply]; simp [hi0])
  rw [hconj, map_neg, AlgEquiv.one_apply] at key
  have h0 : e i0 = 0 := by
    have h2x : (2 : Qbar) * e i0 = 0 := by linear_combination -key
    exact (mul_eq_zero.1 h2x).resolve_left two_ne_zero
  have hI : (i0 : ℂ) = 0 := by
    rw [(map_eq_zero_iff e e.injective).1 h0]
    rfl
  exact Complex.I_ne_zero hI

end ZInQ.Contrib.GaloisPT
