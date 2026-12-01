import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBLine

/-!
# Carayol's Théorème (A): normalization, coefficient field, and the descent step

Carayol, *Sur les représentations ℓ-adiques associées aux formes modulaires de Hilbert*,
Ann. Sci. ÉNS (4) 19 (1986). §0.4 (p. 409): class field theory is normalized so that
**geometric** Frobenius elements correspond to uniformizers. §0.5 (p. 410): the "Hecke"
correspondence `σ(π_p)` differs from Langlands' by the twist `ω_p^{1/2}` followed by passage to the
contragredient, and `det σ(π_p) = χ_{π_p}^{-1} ω_p^{-1}`. Théorème (A) (pp. 410–411): there are a
finite extension `E` of `ℚ(π)` and `E_λ`-adic representations `σ^λ` with `σ^λ_p ≅ σ^λ(π_p)` at every
finite place `p` of residue characteristic different from that of `λ`. For `F = ℚ`, weight two,
§0.8 identifies `σ^ℓ` with the natural Galois representation on `H¹(E_f ⊗ ℚ̄, ℚ_ℓ)`.

The repository's `BridgeB.CarayolThmAJointDet` is phrased with *arithmetic* Frobenius elements
(trace `a_p`, determinant `p χ(p)`, determinant `χ` on inertia at `p ≠ ℓ`, unramified eigenline
with arithmetic Frobenius value `a_p`), over `K_{f,λ}` itself.

* **Normalization.** `CarayolThmAJointDetGeom` states the same clauses in Carayol's geometric
  normalization (every clause read at the inverse of an arithmetic Frobenius, determinant `χ^{-1}`
  on inertia). `carayolThmAJointDet_of_geom` and `carayolThmAJointDetGeom_of_arith` prove the two
  equivalent through the contragredient `g ↦ ρ(g⁻¹)ᵀ` (`contra`, an involution on continuous
  two-dimensional representations): the Lean leaf is true exactly when Carayol's statement is, with
  `ρ = (σ^λ)^∨`, and needs no correction.
* **Coefficient field.** `CarayolThmAJointDetE` is the print's coefficient form: a representation
  over the completion `E_w` of a number field `E ⊇ K_f` at a place `w ∣ λ`, with the clauses read
  along the completed inclusion `K_{f,λ} → E_w`. It is implied by the Lean leaf
  (`carayolThmAJointDetE_of_jointDet`). The consumers on the path
  (`Ms2AppFLocal.jointAttachment`, `MsEvenModel.BridgeA.exists_constituent_with_line`) extend
  scalars from `K_{f,λ}` along a map fixed before the leaf is invoked, so they use the
  `K_{f,λ}`-rational form; the descent is isolated as `CarayolDescentWt2` (weight two: Shimura 1971,
  Thm 7.14), implied by the Lean leaf (`carayolDescentWt2_of_jointDet`), and
  `carayolThmAJointDet_of_E` proves the Lean leaf from the coefficient form and the descent.

All declarations other than the `Prop` definitions are proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E14

open Matrix

section Contra

variable {G K : Type*} [Group G] [Field K]

/-- The contragredient `g ↦ ρ(g⁻¹)ᵀ` of a two-dimensional representation. -/
def contra (ρ : G →* GL (Fin 2) K) : G →* GL (Fin 2) K where
  toFun g := ⟨(↑(ρ g⁻¹) : Matrix (Fin 2) (Fin 2) K)ᵀ, (↑(ρ g) : Matrix (Fin 2) (Fin 2) K)ᵀ,
    by rw [← transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      transpose_one],
    by rw [← transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      transpose_one]⟩
  map_one' := by
    apply Units.ext
    simp
  map_mul' g h := by
    apply Units.ext
    simp [_root_.mul_inv_rev, transpose_mul]

theorem contra_val (ρ : G →* GL (Fin 2) K) (g : G) :
    (↑(contra ρ g) : Matrix (Fin 2) (Fin 2) K) = (↑(ρ g⁻¹) : Matrix (Fin 2) (Fin 2) K)ᵀ := rfl

theorem contra_contra (ρ : G →* GL (Fin 2) K) : contra (contra ρ) = ρ := by
  ext g : 2
  change ((↑(contra ρ g⁻¹) : Matrix (Fin 2) (Fin 2) K)ᵀ) = _
  rw [contra_val, inv_inv, transpose_transpose]

theorem trace_contra (ρ : G →* GL (Fin 2) K) (g : G) :
    (↑(contra ρ g) : Matrix (Fin 2) (Fin 2) K).trace =
      (↑(ρ g⁻¹) : Matrix (Fin 2) (Fin 2) K).trace := by
  rw [contra_val, trace_transpose]

theorem det_contra (ρ : G →* GL (Fin 2) K) (g : G) :
    (↑(contra ρ g) : Matrix (Fin 2) (Fin 2) K).det =
      (↑(ρ g⁻¹) : Matrix (Fin 2) (Fin 2) K).det := by
  rw [contra_val, det_transpose]

theorem contra_eq_one_iff (ρ : G →* GL (Fin 2) K) (g : G) : contra ρ g = 1 ↔ ρ g⁻¹ = 1 := by
  constructor
  · intro h
    apply Units.ext
    have := congrArg (fun u : GL (Fin 2) K => ((u : Matrix (Fin 2) (Fin 2) K))ᵀ) h
    simpa [contra_val] using this
  · intro h
    apply Units.ext
    simp [contra_val, h]

theorem continuous_contra [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace K]
    [IsTopologicalRing K] (ρ : G →* GL (Fin 2) K) (hρ : Continuous ρ) :
    Continuous (contra ρ) := by
  rw [Units.continuous_iff]
  constructor
  · exact (Units.continuous_val.comp (hρ.comp continuous_inv)).matrix_transpose
  · exact (Units.continuous_val.comp hρ).matrix_transpose

/-- The transpose of an invertible matrix. -/
def gT (b : GL (Fin 2) K) : GL (Fin 2) K :=
  ⟨(↑b : Matrix (Fin 2) (Fin 2) K)ᵀ, (↑b⁻¹ : Matrix (Fin 2) (Fin 2) K)ᵀ,
    by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one],
    by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]⟩

theorem gT_val (b : GL (Fin 2) K) : (↑(gT b) : Matrix (Fin 2) (Fin 2) K) = (↑b)ᵀ := rfl

theorem gT_inv_val (b : GL (Fin 2) K) :
    (↑(gT b)⁻¹ : Matrix (Fin 2) (Fin 2) K) = (↑b⁻¹ : Matrix (Fin 2) (Fin 2) K)ᵀ := rfl

/-- A diagonal form at `g⁻¹` transports to the contragredient at `g`. -/
theorem contra_conj_diag (ρ : G →* GL (Fin 2) K) (b : GL (Fin 2) K) (g : G) (x y : K)
    (h : (↑(b * ρ g⁻¹ * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![x, y]) :
    (↑(gT b⁻¹ * contra ρ g * (gT b⁻¹)⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![x, y] := by
  rw [Units.val_mul, Units.val_mul, gT_val, contra_val, gT_inv_val, inv_inv, ← transpose_mul,
    ← transpose_mul, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, h, diagonal_transpose]

end Contra


/-! ### The clauses in Carayol's geometric normalization -/

section Geom

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenDensity.BridgeB

variable {N : ℕ} [NeZero N] (f : Newform N 2)
  [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] (ℓ : ℕ) [Fact ℓ.Prime]
  (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))

/-- The determinant clause at `p ∤ Nℓ` with every value read at the inverse `σ⁻¹` of an
arithmetic Frobenius `σ`, i.e. at a geometric Frobenius (Carayol §0.4): trace `a_p`, determinant
`p χ(p)`. -/
def DetClauseGeom
    (ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
    Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (hpN : p.Coprime N), ¬ p ∣ ℓ →
    (∀ v : ValuationSubring PkgI4.Qbar, LiesOver v p →
      ∀ σ ∈ v.inertiaSubgroup ℚ, ρ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
    ∀ (v : ValuationSubring PkgI4.Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
      (ρ σ⁻¹ : Matrix (Fin 2) (Fin 2)
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).trace =
        algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
          ⟨coeff (f.toCuspForm : CF N 2) p, DSCoeffExt.coeff_mem_coeffField _ p⟩ ∧
      ∃ c : DSCoeffExt.coeffField (f.toCuspForm : CF N 2),
        (c : ℂ) = (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) ∧
        (ρ σ⁻¹ : Matrix (Fin 2) (Fin 2)
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).det =
          algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
            (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) c

/-- The place-level ramified line, the unramified character evaluated at geometric Frobenius
elements `σ⁻¹`. -/
def RamLineAtGeom {K : Type*} [Field K] (ρ : GQ →* GL (Fin 2) K) (p : ℕ) (a : K) : Prop :=
  ∀ v : ValuationSubring PkgI4.Qbar, LiesOver v p →
    ∃ (b : GL (Fin 2) K) (μ₁ μ₂ : GQ → K),
      (∀ σ : v.decompositionSubgroup ℚ,
        (↑(b * ρ (σ : GQ) * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![μ₁ σ, μ₂ σ]) ∧
      (∀ σ ∈ v.inertiaSubgroup ℚ, μ₁ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
      ∀ σ : GQ, IsArithFrob σ v p → μ₁ σ⁻¹ = a

/-- The ramified-line clause in the geometric normalization. -/
def RamLineClauseGeom
    (ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
    Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ ℓ → p ∣ N → ¬ p ^ 2 ∣ N →
    (∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧ f.χ u ≠ 1) →
    RamLineAtGeom ρ p (apAt f lam p)

/-- The determinant on inertia at `p ≠ ℓ` in the geometric normalization:
`det ρ(σ⁻¹) = χ(σ)`, i.e. `det ρ = χ^{-1}` on inertia (Carayol §0.5(a):
`det σ(π_p) = χ_{π_p}^{-1} ω_p^{-1}`, and `ω_p` is unramified). -/
def InertiaDetClauseGeom
    (ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
    Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ ℓ → ∀ v : ValuationSubring PkgI4.Qbar, LiesOver v p →
    ∀ σ ∈ v.inertiaSubgroup ℚ,
      ∃ c : DSCoeffExt.coeffField (f.toCuspForm : CF N 2),
        (c : ℂ) = ((f.χ (cycChar N ((σ : v.decompositionSubgroup ℚ) : GQ)) : ℂˣ) : ℂ) ∧
        (ρ ((σ : v.decompositionSubgroup ℚ) : GQ)⁻¹ : Matrix (Fin 2) (Fin 2)
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).det =
          algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
            (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) c

end Geom

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain in
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine in
open ZInQ.Manuscript.RC.EvenDensity.BridgeB in
/-- **Carayol, Théorème (A), at `F = ℚ`, weight two, in his geometric-Frobenius normalization**
(§§0.4–0.7, pp. 409–411): the clauses of `CarayolThmAJointDet` with every Frobenius value read at
a geometric Frobenius and the determinant `χ^{-1}` on inertia. -/
def CarayolThmAJointDetGeom : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))),
    (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈ lam.asIdeal →
    ∃ ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
      Continuous ρ ∧ DetClauseGeom f ℓ lam ρ ∧ RamLineClauseGeom f ℓ lam ρ ∧
        InertiaDetClauseGeom f ℓ lam ρ

section Transfer

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenDensity.BridgeB

variable {N : ℕ} [NeZero N] {f : Newform N 2}
  [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] {ℓ : ℕ} [Fact ℓ.Prime]
  {lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}

theorem coe_inv_dec {v : ValuationSubring PkgI4.Qbar} (σ : v.decompositionSubgroup ℚ) :
    ((σ⁻¹ : v.decompositionSubgroup ℚ) : GQ) = (σ : GQ)⁻¹ := rfl

/-- The ramified line transports to the contragredient, arithmetic to geometric. -/
theorem ramLineAtGeom_contra {K : Type*} [Field K] (ρ : GQ →* GL (Fin 2) K) {p : ℕ} {a : K}
    (h : RamLineAt ρ p a) : RamLineAtGeom (contra ρ) p a := by
  intro v hv
  obtain ⟨b, μ₁, μ₂, hdiag, hI, hF⟩ := h v hv
  refine ⟨gT b⁻¹, fun g => μ₁ g⁻¹, fun g => μ₂ g⁻¹, fun σ => ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · apply contra_conj_diag
    have := hdiag σ⁻¹
    rwa [coe_inv_dec] at this
  · have := hI σ⁻¹ (Subgroup.inv_mem _ hσ)
    simpa [coe_inv_dec] using this
  · simpa using hF σ hσ

/-- The ramified line transports to the contragredient, geometric to arithmetic. -/
theorem ramLineAt_contra {K : Type*} [Field K] (ρ : GQ →* GL (Fin 2) K) {p : ℕ} {a : K}
    (h : RamLineAtGeom ρ p a) : RamLineAt (contra ρ) p a := by
  intro v hv
  obtain ⟨b, μ₁, μ₂, hdiag, hI, hF⟩ := h v hv
  refine ⟨gT b⁻¹, fun g => μ₁ g⁻¹, fun g => μ₂ g⁻¹, fun σ => ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · apply contra_conj_diag
    have := hdiag σ⁻¹
    rwa [coe_inv_dec] at this
  · have := hI σ⁻¹ (Subgroup.inv_mem _ hσ)
    simpa [coe_inv_dec] using this
  · exact hF σ hσ

theorem unram_contra {K : Type*} [Field K] (ρ : GQ →* GL (Fin 2) K) {v : ValuationSubring PkgI4.Qbar}
    (h : ∀ σ ∈ v.inertiaSubgroup ℚ, ρ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) :
    ∀ σ ∈ v.inertiaSubgroup ℚ, contra ρ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1 := by
  intro σ hσ
  rw [contra_eq_one_iff, ← coe_inv_dec]
  exact h σ⁻¹ (Subgroup.inv_mem _ hσ)

end Transfer

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain in
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine in
open ZInQ.Manuscript.RC.EvenDensity.BridgeB in
/-- **Adapter: the repository's arithmetic-normalized leaf from Carayol's normalization**, by the
contragredient. -/
theorem carayolThmAJointDet_of_geom (h : CarayolThmAJointDetGeom) : CarayolThmAJointDet := by
  intro N _ f _ ℓ _ lam hl
  obtain ⟨σ, hc, hdet, hram, hin⟩ := h N f ℓ lam hl
  refine ⟨contra σ, continuous_contra σ hc, fun p hp hpN hpℓ => ?_, fun p hp hpℓ hpN hp2 hu => ?_,
    fun p hp hpℓ v hv s hs => ?_⟩
  · obtain ⟨hI, hF⟩ := hdet p hp hpN hpℓ
    refine ⟨fun v hv => unram_contra σ (hI v hv), fun v s hv hs => ?_⟩
    obtain ⟨htr, c, hc1, hc2⟩ := hF v s hv hs
    exact ⟨by rw [trace_contra]; exact htr, c, hc1, by rw [det_contra]; exact hc2⟩
  · exact ramLineAt_contra σ (hram p hp hpℓ hpN hp2 hu)
  · obtain ⟨c, hc1, hc2⟩ := hin p hp hpℓ v hv s hs
    exact ⟨c, hc1, by rw [det_contra]; exact hc2⟩

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain in
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine in
open ZInQ.Manuscript.RC.EvenDensity.BridgeB in
/-- **Converse adapter**: Carayol's normalization from the repository's leaf. The two leaves are
equivalent; the Lean statement is true exactly when Carayol's is (`ρ = (σ^λ)^∨`). -/
theorem carayolThmAJointDetGeom_of_arith (h : CarayolThmAJointDet) : CarayolThmAJointDetGeom := by
  intro N _ f _ ℓ _ lam hl
  obtain ⟨ρ, hc, hdet, hram, hin⟩ := h N f ℓ lam hl
  refine ⟨contra ρ, continuous_contra ρ hc, fun p hp hpN hpℓ => ?_, fun p hp hpℓ hpN hp2 hu => ?_,
    fun p hp hpℓ v hv s hs => ?_⟩
  · obtain ⟨hI, hF⟩ := hdet p hp hpN hpℓ
    refine ⟨fun v hv => unram_contra ρ (hI v hv), fun v s hv hs => ?_⟩
    obtain ⟨htr, c, hc1, hc2⟩ := hF v s hv hs
    exact ⟨by rw [trace_contra, inv_inv]; exact htr, c, hc1, by rw [det_contra, inv_inv]; exact hc2⟩
  · exact ramLineAtGeom_contra ρ (hram p hp hpℓ hpN hp2 hu)
  · obtain ⟨c, hc1, hc2⟩ := hin p hp hpℓ v hv s hs
    exact ⟨c, hc1, by rw [det_contra, inv_inv]; exact hc2⟩


/-! ### Carayol's coefficient field `E_λ` and the descent to `K_{f,λ}` -/

section Via

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenDensity.BridgeB

variable {N : ℕ} [NeZero N] (f : Newform N 2)
  [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] (ℓ : ℕ) [Fact ℓ.Prime]
  (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
  {F : Type*} [Field F]
  (e : lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) →+* F)

/-- `DetClause` for a representation over a field `F` receiving `K_{f,λ}` along `e`. -/
def DetClauseVia (ρ : GQ →* GL (Fin 2) F) : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (hpN : p.Coprime N), ¬ p ∣ ℓ →
    (∀ v : ValuationSubring PkgI4.Qbar, LiesOver v p →
      ∀ σ ∈ v.inertiaSubgroup ℚ, ρ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
    ∀ (v : ValuationSubring PkgI4.Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
      (ρ σ : Matrix (Fin 2) (Fin 2) F).trace =
        e (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
          ⟨coeff (f.toCuspForm : CF N 2) p, DSCoeffExt.coeff_mem_coeffField _ p⟩) ∧
      ∃ c : DSCoeffExt.coeffField (f.toCuspForm : CF N 2),
        (c : ℂ) = (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) ∧
        (ρ σ : Matrix (Fin 2) (Fin 2) F).det =
          e (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
            (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) c)

/-- `RamLineClause` over a field receiving `K_{f,λ}` along `e`. -/
def RamLineClauseVia (ρ : GQ →* GL (Fin 2) F) : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ ℓ → p ∣ N → ¬ p ^ 2 ∣ N →
    (∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧ f.χ u ≠ 1) →
    RamLineAt ρ p (e (apAt f lam p))

/-- `InertiaDetClause` over a field receiving `K_{f,λ}` along `e`. -/
def InertiaDetClauseVia (ρ : GQ →* GL (Fin 2) F) : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ ℓ → ∀ v : ValuationSubring PkgI4.Qbar, LiesOver v p →
    ∀ σ ∈ v.inertiaSubgroup ℚ,
      ∃ c : DSCoeffExt.coeffField (f.toCuspForm : CF N 2),
        (c : ℂ) = ((f.χ (cycChar N ((σ : v.decompositionSubgroup ℚ) : GQ)) : ℂˣ) : ℂ) ∧
        (ρ ((σ : v.decompositionSubgroup ℚ) : GQ) : Matrix (Fin 2) (Fin 2) F).det =
          e (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
            (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) c)

end Via

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain in
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine in
open ZInQ.Manuscript.RC.EvenDensity.BridgeB in
/-- **Carayol, Théorème (A), in the coefficient form of the print** (p. 410: "Il existe alors une
extension finie `E` de `ℚ(π)` et un système … de représentations continues `E_λ`-adiques"), at
`F = ℚ`, weight two, arithmetic normalization (the contragredient, `CarayolThmAJointDetGeom`, is
the geometric one): there are a number field `E ⊇ K_f` and a place `w ∣ λ` of `E` with a continuous
`σ : G_ℚ → GL₂(E_w)` satisfying the clauses of `CarayolThmAJointDet`, the values read in `E_w`
along the completed inclusion `K_{f,λ} → E_w`. Weaker than `CarayolThmAJointDet`, whose codomain is
`GL₂(K_{f,λ})` itself. -/
def CarayolThmAJointDetE : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))),
    (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈ lam.asIdeal →
    ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E)
      (hKE : DSCoeffExt.coeffField (f.toCuspForm : CF N 2) ≤ E) (w : HeightOneSpectrum (𝓞 E)),
      letI : Algebra (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) E :=
        (IntermediateField.inclusion hKE).toAlgebra
      ∃ (hw : w.asIdeal.LiesOver lam.asIdeal),
        haveI := hw
        ∃ σ : GQ →* GL (Fin 2) (w.adicCompletion E),
          Continuous σ ∧
            DetClauseVia f ℓ lam (lam.adicCompletionExtension _ E w) σ ∧
            RamLineClauseVia f ℓ lam (lam.adicCompletionExtension _ E w) σ ∧
            InertiaDetClauseVia f ℓ lam (lam.adicCompletionExtension _ E w) σ

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain in
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine in
open ZInQ.Manuscript.RC.EvenDensity.BridgeB in
/-- **The descent step, isolated (GLUE input; weight two: Shimura, *Introduction to the arithmetic
theory of automorphic functions* (1971), Thm 7.14, the rational ℓ-adic module of the abelian
variety `A_f` is free of rank two over `K_f ⊗ ℚ_ℓ`)**: a representation over a completion `E_w`
of a number field `E ⊇ K_f`, `w ∣ λ`, satisfying the clauses of `CarayolThmAJointDet` with values
read along `K_{f,λ} → E_w`, has a realization over `K_{f,λ}` itself with the same clauses. The
consumers of `CarayolThmAJointDet` (`Ms2AppFLocal.jointAttachment`,
`MsEvenModel.BridgeA.exists_constituent_with_line`) extend scalars from `K_{f,λ}` along a map
chosen before the leaf is invoked, so they need the `K_{f,λ}`-rational form. -/
def CarayolDescentWt2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))),
    (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈ lam.asIdeal →
    ∀ (E : IntermediateField ℚ ℂ) (_ : NumberField E)
      (hKE : DSCoeffExt.coeffField (f.toCuspForm : CF N 2) ≤ E) (w : HeightOneSpectrum (𝓞 E)),
      letI : Algebra (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) E :=
        (IntermediateField.inclusion hKE).toAlgebra
      ∀ (hw : w.asIdeal.LiesOver lam.asIdeal),
        haveI := hw
        ∀ σ : GQ →* GL (Fin 2) (w.adicCompletion E),
          Continuous σ →
            DetClauseVia f ℓ lam (lam.adicCompletionExtension _ E w) σ →
            RamLineClauseVia f ℓ lam (lam.adicCompletionExtension _ E w) σ →
            InertiaDetClauseVia f ℓ lam (lam.adicCompletionExtension _ E w) σ →
            ∃ ρ : GQ →* GL (Fin 2)
                (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
              Continuous ρ ∧ DetClause f ℓ lam ρ ∧ RamLineClause f ℓ lam ρ ∧
                InertiaDetClause f ℓ lam ρ

open ZInQ.Manuscript.RC.EvenDensity.BridgeB in
/-- **Adapter**: Carayol's coefficient form and the descent give the repository's leaf. -/
theorem carayolThmAJointDet_of_E (hE : CarayolThmAJointDetE) (hD : CarayolDescentWt2) :
    CarayolThmAJointDet := by
  intro N _ f _ ℓ _ lam hl
  obtain ⟨E, hNE, hKE, w, hw, σ, hc, h1, h2, h3⟩ := hE N f ℓ lam hl
  exact hD N f ℓ lam hl E hNE hKE w hw σ hc h1 h2 h3

open ZInQ.Manuscript.RC.EvenDensity.BridgeB in
/-- The descent input is implied by the repository's leaf (so it is not stronger than it). -/
theorem carayolDescentWt2_of_jointDet (h : CarayolThmAJointDet) : CarayolDescentWt2 := by
  intro N _ f _ ℓ _ lam hl E _ hKE w hw σ _ _ _ _
  exact h N f ℓ lam hl


section ViaMap

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenDensity.BridgeB

variable {N : ℕ} [NeZero N] {f : Newform N 2}
  [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] {ℓ : ℕ}
  {lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))}
  {F : Type*} [Field F]
  (e : lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) →+* F)
  (ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))

theorem map_comp_apply_val (g : GQ) :
    ((Matrix.GeneralLinearGroup.map e).comp ρ g : Matrix (Fin 2) (Fin 2) F) =
      (ρ g : Matrix (Fin 2) (Fin 2) _).map e := rfl

/-- The clauses transport along an extension of scalars. -/
theorem detClauseVia_map (h : DetClause f ℓ lam ρ) :
    DetClauseVia f ℓ lam e ((Matrix.GeneralLinearGroup.map e).comp ρ) := by
  intro p hp hpN hpℓ
  obtain ⟨hI, hF⟩ := h p hp hpN hpℓ
  refine ⟨fun v hv s hs => ?_, fun v s hv hs => ?_⟩
  · change Matrix.GeneralLinearGroup.map e (ρ _) = 1
    rw [hI v hv s hs, map_one]
  · obtain ⟨htr, c, hc1, hc2⟩ := hF v s hv hs
    refine ⟨?_, c, hc1, ?_⟩
    · rw [map_comp_apply_val, ← AddMonoidHom.map_trace e, htr]
    · rw [map_comp_apply_val, ← RingHom.mapMatrix_apply, ← RingHom.map_det e, hc2]

theorem ramLineClauseVia_map (h : RamLineClause f ℓ lam ρ) :
    RamLineClauseVia f ℓ lam e ((Matrix.GeneralLinearGroup.map e).comp ρ) := by
  intro p hp hpℓ hpN hp2 hu
  exact ramLineAt_map e ρ _ 1 (fun g => by rw [inv_one, mul_one, one_mul]; rfl)
    (h p hp hpℓ hpN hp2 hu)

theorem inertiaDetClauseVia_map (h : InertiaDetClause f ℓ lam ρ) :
    InertiaDetClauseVia f ℓ lam e ((Matrix.GeneralLinearGroup.map e).comp ρ) := by
  intro p hp hpℓ v hv s hs
  obtain ⟨c, hc1, hc2⟩ := h p hp hpℓ v hv s hs
  refine ⟨c, hc1, ?_⟩
  rw [map_comp_apply_val, ← RingHom.mapMatrix_apply, ← RingHom.map_det e, hc2]

end ViaMap

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain in
/-- The completed inclusion `K_{f,λ} → E_w` is continuous (stated in the shape of the leaves). -/
theorem continuous_completedInclusion {N : ℕ} [NeZero N] (f : Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
    (E : IntermediateField ℚ ℂ) (_ : NumberField E)
    (hKE : DSCoeffExt.coeffField (f.toCuspForm : CF N 2) ≤ E) (w : HeightOneSpectrum (𝓞 E)) :
    letI : Algebra (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) E :=
      (IntermediateField.inclusion hKE).toAlgebra
    ∀ (hw : w.asIdeal.LiesOver lam.asIdeal),
      haveI := hw
      Continuous (lam.adicCompletionExtension (B := 𝓞 E)
        (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) E w) := by
  let : Algebra (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) E :=
    (IntermediateField.inclusion hKE).toAlgebra
  intro hw
  exact IsDedekindDomain.HeightOneSpectrum.continuous_adicCompletionExtension (B := 𝓞 E)
    (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) E lam w

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain in
open ZInQ.Manuscript.RC.EvenDensity.BridgeB in
/-- Carayol's coefficient form is implied by the repository's leaf (take `E = K_f`, `w = λ`), so
it is weaker. -/
theorem carayolThmAJointDetE_of_jointDet (h : CarayolThmAJointDet) : CarayolThmAJointDetE := by
  intro N _ f _ ℓ _ lam hl
  obtain ⟨ρ, hc, h1, h2, h3⟩ := h N f ℓ lam hl
  refine ⟨DSCoeffExt.coeffField (f.toCuspForm : CF N 2), inferInstance, le_rfl, lam, ?_⟩
  let : Algebra (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
      (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) :=
    (IntermediateField.inclusion le_rfl).toAlgebra
  have hw : lam.asIdeal.LiesOver lam.asIdeal := ⟨by ext x; rfl⟩
  refine ⟨hw, ?_⟩
  have := hw
  refine ⟨(Matrix.GeneralLinearGroup.map _).comp ρ, ?_, detClauseVia_map _ ρ h1,
    ramLineClauseVia_map _ ρ h2, inertiaDetClauseVia_map _ ρ h3⟩
  rw [Units.continuous_iff]
  constructor
  · refine (Units.continuous_val.comp hc).matrix_map ?_
    exact continuous_completedInclusion f lam _ inferInstance le_rfl lam hw
  · refine (Units.continuous_val.comp (continuous_inv.comp hc)).matrix_map ?_
    exact continuous_completedInclusion f lam _ inferInstance le_rfl lam hw

end ZInQ.Contrib.OneProof.Ms7E14
