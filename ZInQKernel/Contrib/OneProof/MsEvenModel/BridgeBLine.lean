import ZInQKernel.Contrib.OneProof.MsEvenModel.Local
import ZInQKernel.Contrib.OneProof.EvenDensity.Leaves

/-!
# Bridge B: the ramified eigenline from Carayol's local–global compatibility

Manuscript `diophantine_zq.tex`, App F (tex 9799–9873). The field `line` of `MsLocalData` asks,
on a ramified constituent `i` at `p` with `U_p`-eigenvalue `λ`, for every maximal ideal `Q` of
`ℤ̄` above `p`, every `τ ∈ I_Q` with `χ_p(τ) = −1` (`bitChar p τ = ofAdd 1`) and every arithmetic
Frobenius `φ` at `Q`, for a basis in which `ρ_i(τ) = diag(1, −1)` and `ρ_i(φ) = diag(λ, μ)`.
Its local Galois part is `LineLocal (ρ_i) p λ` below (`msLine_iff`: PROVED, definitional).

This file proves (all PROVED from the stated hypotheses):

* `diag_line`: the matrix step. If `b ρ(σ) b⁻¹ = diag(μ₁ σ, μ₂ σ)` at `τ` and `φ`, `μ₁ τ = 1`,
  `det ρ(τ) = −1` and `μ₁ φ = λ`, then the `line` conclusion holds (with `μ = μ₂ φ`), since
  `μ₂ τ = det ρ(τ)` (tex 9810–9811: on inertia the ramified character is the quadratic one).
* `ramLineAt_map`, `detFlip_map`: transport along a field embedding and a conjugation.
* `lineLocal_of_ramLineAt`: from the place-level form (`RamLineAt`, the conclusion of
  `Leaves.CarayolThmARamifiedLine` at `p`) and the determinant on inertia (`DetFlip`) to
  `LineLocal`, through the comparison `PlaceOfIdeal` of the maximal ideals of `ℤ̄` with the places
  of `ℚ̄` (inertia and arithmetic Frobenius). `PlaceOfIdeal` is a hypothesis here; it is
  PROVED in `BridgeBMain` (`placeOfIdeal`, from `BridgeBPlace.exists_place`).
* `detFlip_of_inertiaDet`: `DetFlip` from the determinant on inertia (`InertiaDetClause`) and the
  quadratic identity `QuadOnInertia` for the nebentypus.
* `carayolThmADeterminant_of_joint`, `carayolThmARamifiedLine_of_joint`: the joint leaf
  `CarayolThmAJoint` implies both existing leaves (which are separate `∃ ρ` statements).
* `lineLocal_of_carayol`: the bridge for a constituent whose representation is conjugate to the
  extension of scalars of a representation satisfying the ramified-line and inertia-determinant
  clauses, with `λ = a_p(f)` carried along the embedding.

LEAVES (statements, not proved here):

* `CarayolThmAJoint`: one `ρ` with the determinant and the ramified-line clauses;
* `CarayolThmAJointDet`: the same with the determinant on inertia at `p ≠ ℓ` added.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.BridgeB

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine

/-! ## The matrix step -/

theorem det_conj {K : Type*} [Field K] (b g : GL (Fin 2) K) :
    (↑(b * g * b⁻¹) : Matrix (Fin 2) (Fin 2) K).det = (↑g : Matrix (Fin 2) (Fin 2) K).det := by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, one_mul]

/-- **The matrix step** (PROVED). -/
theorem diag_line {K G : Type*} [Field K] [Group G] (ρ : G →* GL (Fin 2) K) (τ φ : G)
    (b : GL (Fin 2) K) (μ₁ μ₂ : G → K)
    (hτ : (↑(b * ρ τ * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![μ₁ τ, μ₂ τ])
    (hφ : (↑(b * ρ φ * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![μ₁ φ, μ₂ φ])
    (h1 : μ₁ τ = 1) (hdet : (↑(ρ τ) : Matrix (Fin 2) (Fin 2) K).det = -1) (a : K)
    (ha : μ₁ φ = a) :
    ∃ (b : GL (Fin 2) K) (mu : K),
      (↑(b * ρ τ * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![1, -1] ∧
      (↑(b * ρ φ * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![a, mu] := by
  have h2 : μ₂ τ = -1 := by
    have e := det_conj b (ρ τ)
    rw [hτ, hdet, det_diagonal, Fin.prod_univ_two] at e
    simpa [h1] using e
  exact ⟨b, μ₂ φ, by rw [hτ, h1, h2], by rw [hφ, ha]⟩

/-! ## The local statements -/

/-- The place-level ramified line at `p` with Frobenius value `a`: the conclusion of
`Leaves.CarayolThmARamifiedLine` at `p`, for a representation over any field. -/
def RamLineAt {K : Type*} [Field K] (ρ : GQ →* GL (Fin 2) K) (p : ℕ) (a : K) : Prop :=
  ∀ v : ValuationSubring PkgI4.Qbar, LiesOver v p →
    ∃ (b : GL (Fin 2) K) (μ₁ μ₂ : GQ → K),
      (∀ σ : v.decompositionSubgroup ℚ,
        (↑(b * ρ (σ : GQ) * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![μ₁ σ, μ₂ σ]) ∧
      (∀ σ ∈ v.inertiaSubgroup ℚ, μ₁ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
      ∀ σ : GQ, IsArithFrob σ v p → μ₁ σ = a

/-- The local Galois part of the field `line` of `MsLocalData`. -/
def LineLocal {K : Type*} [Field K] (ρ : GalQ →* GL (Fin 2) K) (p : ℕ) (lam : K) : Prop :=
  ∀ Q : Ideal Zbar, Q.IsMaximal → ((p : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ,
    bitChar p τ = Multiplicative.ofAdd 1 → ∀ φ : GalQ, IsArithFrobAt ℤ φ Q →
    ∃ (b : GL (Fin 2) K) (mu : K),
      (↑(b * ρ τ * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![1, -1] ∧
      (↑(b * ρ φ * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![lam, mu]

/-- The determinant on inertia at `p` is the quadratic character `χ_p` (tex 9810–9811), at the
elements where `χ_p = −1`. -/
def DetFlip {K : Type*} [Field K] (ρ : GalQ →* GL (Fin 2) K) (p : ℕ) : Prop :=
  ∀ Q : Ideal Zbar, Q.IsMaximal → ((p : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ,
    bitChar p τ = Multiplicative.ofAdd 1 → (↑(ρ τ) : Matrix (Fin 2) (Fin 2) K).det = -1

/-- **The comparison of the maximal ideals of `ℤ̄` with the places of `ℚ̄`**: above a maximal
ideal `Q ∋ p` there is a place `v` above `p` whose decomposition and inertia groups contain the
inertia group of `Q`, and at which every arithmetic Frobenius at `Q` is an arithmetic Frobenius.
(Standard; the valuation ring of `ℚ̄` dominating `ℤ̄_Q`.) -/
def PlaceOfIdeal : Prop :=
  ∀ {Q : Ideal Zbar}, Q.IsMaximal → ∀ {p : ℕ}, p.Prime → ((p : ℤ) : Zbar) ∈ Q →
    ∃ v : ValuationSubring PkgI4.Qbar, LiesOver v p ∧
      (∀ τ ∈ Q.inertia GalQ, ∃ h : τ ∈ v.decompositionSubgroup ℚ,
        (⟨τ, h⟩ : v.decompositionSubgroup ℚ) ∈ v.inertiaSubgroup ℚ) ∧
      ∀ φ : GalQ, IsArithFrobAt ℤ φ Q → IsArithFrob φ v p

/-- **From the place-level ramified line to the `line` form** (PROVED). -/
theorem lineLocal_of_ramLineAt (hP : PlaceOfIdeal) {K : Type*} [Field K]
    (ρ : GalQ →* GL (Fin 2) K) {p : ℕ} (hp : p.Prime) {a : K} (h : RamLineAt ρ p a)
    (hd : DetFlip ρ p) : LineLocal ρ p a := by
  intro Q hQ hpQ τ hτ hflip φ hφ
  obtain ⟨v, hv, hin, hfr⟩ := hP hQ hp hpQ
  obtain ⟨b, μ₁, μ₂, hdiag, hI, hF⟩ := h v hv
  obtain ⟨hτD, hτI⟩ := hin τ hτ
  have hφv := hfr φ hφ
  exact diag_line ρ τ φ b μ₁ μ₂ (hdiag ⟨τ, hτD⟩) (hdiag ⟨φ, hφv.1⟩) (hI _ hτI)
    (hd Q hQ hpQ τ hτ hflip) a (hF φ hφv)

/-! ## Transport along an embedding and a conjugation -/

section Transport

variable {K' K : Type*} [Field K'] [Field K] (ι : K' →+* K)

theorem coe_map_conj (c : GL (Fin 2) K) (b g : GL (Fin 2) K') :
    (↑(GeneralLinearGroup.map ι b * c⁻¹ * (c * GeneralLinearGroup.map ι g * c⁻¹) *
      (GeneralLinearGroup.map ι b * c⁻¹)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      (↑(b * g * b⁻¹) : Matrix (Fin 2) (Fin 2) K').map ι := by
  have e : GeneralLinearGroup.map ι b * c⁻¹ * (c * GeneralLinearGroup.map ι g * c⁻¹) *
      (GeneralLinearGroup.map ι b * c⁻¹)⁻¹ = GeneralLinearGroup.map ι (b * g * b⁻¹) := by
    simp only [map_mul, map_inv, _root_.mul_inv_rev, inv_inv]
    group
  rw [e]
  rfl

theorem diagonal_map_two (x y : K') :
    (diagonal ![x, y] : Matrix (Fin 2) (Fin 2) K').map ι = diagonal ![ι x, ι y] := by
  rw [diagonal_map (map_zero ι)]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- **Transport of the place-level ramified line** (PROVED). -/
theorem ramLineAt_map (ρ' : GQ →* GL (Fin 2) K') (ρ : GQ →* GL (Fin 2) K) (c : GL (Fin 2) K)
    (hc : ∀ g, ρ g = c * GeneralLinearGroup.map ι (ρ' g) * c⁻¹) {p : ℕ} {a : K'}
    (h : RamLineAt ρ' p a) : RamLineAt ρ p (ι a) := by
  intro v hv
  obtain ⟨b, μ₁, μ₂, hdiag, hI, hF⟩ := h v hv
  refine ⟨GeneralLinearGroup.map ι b * c⁻¹, fun g => ι (μ₁ g), fun g => ι (μ₂ g), ?_, ?_, ?_⟩
  · intro σ
    rw [hc, coe_map_conj, hdiag σ, diagonal_map_two]
  · intro σ hσ
    exact (congrArg ι (hI σ hσ)).trans (map_one ι)
  · intro σ hσ
    exact congrArg ι (hF σ hσ)

theorem det_map_conj (ρ' : GQ →* GL (Fin 2) K') (ρ : GQ →* GL (Fin 2) K) (c : GL (Fin 2) K)
    (hc : ∀ g, ρ g = c * GeneralLinearGroup.map ι (ρ' g) * c⁻¹) (g : GQ) :
    (↑(ρ g) : Matrix (Fin 2) (Fin 2) K).det = ι (↑(ρ' g) : Matrix (Fin 2) (Fin 2) K').det := by
  rw [hc, det_conj, RingHom.map_det]
  rfl

/-- **Transport of the determinant on inertia** (PROVED). -/
theorem detFlip_map (ρ' : GQ →* GL (Fin 2) K') (ρ : GQ →* GL (Fin 2) K) (c : GL (Fin 2) K)
    (hc : ∀ g, ρ g = c * GeneralLinearGroup.map ι (ρ' g) * c⁻¹) {p : ℕ} (h : DetFlip ρ' p) :
    DetFlip ρ p := by
  intro Q hQ hpQ τ hτ hflip
  rw [det_map_conj ι ρ' ρ c hc τ, h Q hQ hpQ τ hτ hflip, map_neg, map_one]

end Transport

/-! ## The clauses of Carayol's Théorème A and the joint leaf -/

section Clauses

variable {N : ℕ} [NeZero N] (f : Newform N 2)
  [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] (ℓ : ℕ) [Fact ℓ.Prime]
  (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))

/-- The determinant clause of `Leaves.CarayolThmADeterminant`, for a given `ρ`. -/
def DetClause
    (ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
    Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (hpN : p.Coprime N), ¬ p ∣ ℓ →
    (∀ v : ValuationSubring PkgI4.Qbar, LiesOver v p →
      ∀ σ ∈ v.inertiaSubgroup ℚ, ρ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
    ∀ (v : ValuationSubring PkgI4.Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
      (ρ σ : Matrix (Fin 2) (Fin 2)
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).trace =
        algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
          ⟨coeff (f.toCuspForm : CF N 2) p, DSCoeffExt.coeff_mem_coeffField _ p⟩ ∧
      ∃ c : DSCoeffExt.coeffField (f.toCuspForm : CF N 2),
        (c : ℂ) = (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) ∧
        (ρ σ : Matrix (Fin 2) (Fin 2)
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).det =
          algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
            (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) c

/-- The coefficient `a_p(f)` in `K_{f,λ}`. -/
def apAt (p : ℕ) : lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) :=
  algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
    (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
    ⟨coeff (f.toCuspForm : CF N 2) p, DSCoeffExt.coeff_mem_coeffField _ p⟩

/-- The ramified-line clause of `Leaves.CarayolThmARamifiedLine`, for a given `ρ`. -/
def RamLineClause
    (ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
    Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ ℓ → p ∣ N → ¬ p ^ 2 ∣ N →
    (∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧ f.χ u ≠ 1) →
    RamLineAt ρ p (apAt f lam p)

/-- The determinant on inertia at `p ≠ ℓ`: `det ρ(σ) = χ(σ)` for `σ` in an inertia group above
`p`, with `χ` read through the mod-`N` cyclotomic character (Carayol 1986, Théorème A, the
determinant `det ρ = χ ε_ℓ` of `ρ_{f,λ}`, restricted to inertia at `p ≠ ℓ` where `ε_ℓ` is
unramified; UNREAD). -/
def InertiaDetClause
    (ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
    Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ ℓ → ∀ v : ValuationSubring PkgI4.Qbar, LiesOver v p →
    ∀ σ ∈ v.inertiaSubgroup ℚ,
      ∃ c : DSCoeffExt.coeffField (f.toCuspForm : CF N 2),
        (c : ℂ) = ((f.χ (cycChar N ((σ : v.decompositionSubgroup ℚ) : GQ)) : ℂˣ) : ℂ) ∧
        (ρ ((σ : v.decompositionSubgroup ℚ) : GQ) : Matrix (Fin 2) (Fin 2)
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).det =
          algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
            (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) c

/-- The nebentypus is the quadratic character at `p` on inertia: at an inertia element above `p`
moving `√p*`, `χ` (read through the mod-`N` cyclotomic character) is `−1` (tex 9755–9757: the
ramified blocks have primitive quadratic character at `p`). -/
def QuadOnInertia (p : ℕ) : Prop :=
  ∀ Q : Ideal Zbar, Q.IsMaximal → ((p : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ,
    bitChar p τ = Multiplicative.ofAdd 1 → ((f.χ (cycChar N τ) : ℂˣ) : ℂ) = -1

end Clauses

/-- **LEAF (Carayol 1986, Théorème A, §§0.3–0.7, pp. 409–411, at `F = ℚ`, weight 2, nebentypus
case; with Casselman 1973, Theorem 1 and Corollary p. 306, for the eigenvalue; UNREAD).** One
continuous `ρ_{f,λ}` with both the determinant clause at `p ∤ Nℓ` and the ramified-line clause
at `p ∥ N`, `p ≠ ℓ`, ramified `p`-part of the nebentypus. -/
def CarayolThmAJoint : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))),
    (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈ lam.asIdeal →
    ∃ ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
      Continuous ρ ∧ DetClause f ℓ lam ρ ∧ RamLineClause f ℓ lam ρ

/-- **LEAF (Carayol 1986, Théorème A, §§0.3–0.7, pp. 409–411, as in `CarayolThmAJoint`, together
with the determinant `det ρ_{f,λ} = χ ε_ℓ` restricted to inertia at `p ≠ ℓ`; UNREAD).** -/
def CarayolThmAJointDet : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))),
    (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈ lam.asIdeal →
    ∃ ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
      Continuous ρ ∧ DetClause f ℓ lam ρ ∧ RamLineClause f ℓ lam ρ ∧
        InertiaDetClause f ℓ lam ρ

/-- The joint leaf implies the determinant leaf (PROVED). -/
theorem carayolThmADeterminant_of_joint (h : CarayolThmAJoint) :
    Leaves.CarayolThmADeterminant := by
  intro N _ f _ ℓ _ lam hl
  obtain ⟨ρ, hc, hd, -⟩ := h N f ℓ lam hl
  exact ⟨ρ, hc, hd⟩

/-- The joint leaf implies the ramified-line leaf (PROVED). -/
theorem carayolThmARamifiedLine_of_joint (h : CarayolThmAJoint) :
    Leaves.CarayolThmARamifiedLine := by
  intro N _ f _ ℓ _ lam hl
  obtain ⟨ρ, hc, -, hr⟩ := h N f ℓ lam hl
  exact ⟨ρ, hc, hr⟩

/-- The stronger joint leaf implies the joint leaf (PROVED). -/
theorem carayolThmAJoint_of_det (h : CarayolThmAJointDet) : CarayolThmAJoint := by
  intro N _ f _ ℓ _ lam hl
  obtain ⟨ρ, hc, hd, hr, -⟩ := h N f ℓ lam hl
  exact ⟨ρ, hc, hd, hr⟩

/-! ## The determinant on inertia -/

/-- **`DetFlip` from the determinant on inertia and the quadratic nebentypus** (PROVED). -/
theorem detFlip_of_inertiaDet (hP : PlaceOfIdeal) {N : ℕ} [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] {ℓ : ℕ} [Fact ℓ.Prime]
    {lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}
    {ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}
    (hI : InertiaDetClause f ℓ lam ρ) {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (hq : QuadOnInertia f p) : DetFlip ρ p := by
  intro Q hQ hpQ τ hτ hflip
  obtain ⟨v, hv, hin, -⟩ := hP hQ hp hpQ
  obtain ⟨hτD, hτI⟩ := hin τ hτ
  obtain ⟨c, hc, hdet⟩ := hI p hp hpℓ v hv _ hτI
  have hχ : ((f.χ (cycChar N τ) : ℂˣ) : ℂ) = -1 := hq Q hQ hpQ τ hτ hflip
  have hc' : (c : ℂ) = -1 := hc.trans hχ
  have hc1 : c = -1 := by
    apply Subtype.ext
    rw [hc']
    simp
  have e : ρ τ = ρ (((⟨τ, hτD⟩ : v.decompositionSubgroup ℚ) : GQ)) := rfl
  rw [e, hdet, hc1, map_neg, map_one]

/-! ## The bridge for a constituent -/

/-- **The ramified eigenline of a constituent from Carayol's clauses** (PROVED from the stated
hypotheses): if `ρ_i` is conjugate to the extension of scalars along `ι : K_{f,λ} → K` of a `ρ`
with the ramified-line and inertia-determinant clauses, at `p ∥ N`, `p ≠ ℓ`, with ramified
`p`-part of the nebentypus which is quadratic on inertia, then `LineLocal (ρ_i) p (ι a_p(f))`. -/
theorem lineLocal_of_carayol (hP : PlaceOfIdeal) {K : Type*} [Field K]
    (ρi : GalQ →* GL (Fin 2) K) {N : ℕ} [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] {ℓ : ℕ} [Fact ℓ.Prime]
    {lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}
    {ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}
    (hR : RamLineClause f ℓ lam ρ) (hI : InertiaDetClause f ℓ lam ρ)
    (ι : lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) →+* K)
    (c : GL (Fin 2) K) (hc : ∀ g, ρi g = c * GeneralLinearGroup.map ι (ρ g) * c⁻¹)
    {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ) (hpN : p ∣ N) (hp2 : ¬ p ^ 2 ∣ N)
    (hram : ∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧ f.χ u ≠ 1)
    (hq : QuadOnInertia f p) : LineLocal ρi p (ι (apAt f lam p)) := by
  have h1 : RamLineAt ρ p (apAt f lam p) := hR p hp hpℓ hpN hp2 hram
  have h2 : RamLineAt ρi p (ι (apAt f lam p)) := ramLineAt_map ι ρ ρi c hc h1
  have h3 : DetFlip ρ p := detFlip_of_inertiaDet hP f hI hp hpℓ hq
  have h4 : DetFlip ρi p := detFlip_map ι ρ ρi c hc h3
  exact lineLocal_of_ramLineAt hP ρi hp h2 h4

end ZInQ.Manuscript.RC.EvenDensity.BridgeB

/-! ## The field `line` of `MsLocalData` -/

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.PrintsArith
open NumberField Matrix

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSource L hk S} {V : Place F}
  {H : PhaseScalarsAt G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}

/-- **The field `line` of `MsLocalData` is the `U_p`-eigenvalue clause together with
`BridgeB.LineLocal`** (PROVED, definitional): its type is exactly the statement below with the
local Galois part written as `LineLocal (ρ_i) p λ`. -/
theorem bridgeB_line_of (M : MsCoordData D G V H hS hlow) (ram : Finset ℕ → ℕ → Set M.sys.I)
    (Up : Finset ℕ → ℕ → (M.sys.I → M.K) →ₗ[M.K] (M.sys.I → M.K))
    (h : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I) ∩ ram U p,
      ∃ lam : M.K, (∀ v ∈ supp (M.sU U : Set M.sys.I), Up U p v i = lam * v i) ∧
        BridgeB.LineLocal (M.sys.ρ i) p lam) :
    ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I) ∩ ram U p,
    ∃ lam : M.K, (∀ v ∈ supp (M.sU U : Set M.sys.I), Up U p v i = lam * v i) ∧
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((p : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ,
        bitChar p τ = Multiplicative.ofAdd 1 → ∀ φ : GalQ, IsArithFrobAt ℤ φ Q →
        ∃ (b : GL (Fin 2) M.K) (mu : M.K),
          (↑(b * M.sys.ρ i τ * b⁻¹) : Matrix (Fin 2) (Fin 2) M.K) = diagonal ![1, -1] ∧
          (↑(b * M.sys.ρ i φ * b⁻¹) : Matrix (Fin 2) (Fin 2) M.K) = diagonal ![lam, mu] :=
  h

/-- **`MsLocalData` from its other fields and the bridged `line`** (PROVED). -/
def bridgeB_msLocalData (M : MsCoordData D G V H hS hlow) (ram : Finset ℕ → ℕ → Set M.sys.I)
    (Up : Finset ℕ → ℕ → (M.sys.I → M.K) →ₗ[M.K] (M.sys.I → M.K))
    (Up_supp : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ v ∈ supp (M.sU U : Set M.sys.I),
      Up U p v ∈ supp (M.sU U : Set M.sys.I))
    (Up_one : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ v ∈ supp (M.sU U : Set M.sys.I),
      M.sys.Φ (M.sU U) (Up U p v) 1 = M.sys.Φ (M.sU U) v p)
    (Up_ram : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ v : M.sys.I → M.K,
      (∀ i, i ∉ (M.sU U : Set M.sys.I) ∩ ram U p → v i = 0) →
        ∀ i, i ∉ (M.sU U : Set M.sys.I) ∩ ram U p → Up U p v i = 0)
    (old : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I),
      i ∉ ram U p → p ∉ M.sys.level i)
    (h : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I) ∩ ram U p,
      ∃ lam : M.K, (∀ v ∈ supp (M.sU U : Set M.sys.I), Up U p v i = lam * v i) ∧
        BridgeB.LineLocal (M.sys.ρ i) p lam) : MsLocalData M where
  ram := ram
  Up := Up
  Up_supp := Up_supp
  Up_one := Up_one
  Up_ram := Up_ram
  old := old
  line := bridgeB_line_of M ram Up h

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
