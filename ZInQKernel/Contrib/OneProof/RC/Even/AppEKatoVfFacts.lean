import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoVfRep
import ZInQKernel.Contrib.OneProof.K16KatoDSCons

/-!
# Kato's `V(f)` from Kato's quoted facts, with irreducibility derived

`KatoVfFacts Nf a` records what Kato states about `V_{F_λ}(f)` (λ = 2, `F_λ = ℚ₂`) for a weight-2 newform of
level `Nf` with coefficients `a`: the space and its Galois action (§6.3, pp. 161–162; §8.3, p. 181), its
dimension (p. 162), the Frobenius polynomials at primes `ℓ ∤ 2Nf` ((14.10.3), p. 240), continuity, and the
lattice `V_{O_λ}(f)` (§8.3, p. 181). Irreducibility is not assumed: `KatoVfFacts.irred` derives it from the
Deligne–Serre lemma and the open image of the `2`-adic representation of an elliptic curve `E'` whose
Frobenius traces at good primes are the `a_p`. `KatoVfRep.ofKatoFacts` then gives the `KatoVfRep`.
-/

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Polynomial ZInQ.Contrib.K16KatoDS
open ZInQ.Manuscript.RC.KatoSupport (katoGTOmega)

/-- Kato's quoted facts about `V_{F_λ}(f)` (λ = 2, `F_λ = ℚ₂`) for a weight-2 newform of level `Nf` with
coefficients `a`: the space and its Galois action (Kato §6.3, pp. 161–162; §8.3, p. 181), its dimension
(p. 162), the Frobenius polynomials at `ℓ ∤ 2Nf` (Kato (14.10.3), p. 240), continuity, and Kato's lattice
`V_{O_λ}(f)` (§8.3, p. 181). -/
structure KatoVfFacts (Nf : ℕ) (a : ℕ → ℤ) : Type 1 where
  V : Type
  [acg : AddCommGroup V]
  [modQ : Module ℚ_[2] V]
  [modZ : Module ℤ_[2] V]
  [tower : IsScalarTower ℤ_[2] ℚ_[2] V]
  [fin : FiniteDimensional ℚ_[2] V]
  finrank_eq : Module.finrank ℚ_[2] V = 2
  ρ : KatoGal →* V →ₗ[ℚ_[2]] V
  frob₀ : ∀ (q : ℕ) (hq : Nat.Prime q), ¬ q ∣ 2 * Nf →
    ∀ (σ : KatoGal) (𝔓 : Ideal KatoOk) (hσ : IsGalArithFrobAtP σ 𝔓 q),
      katoDetOneMinus (katoFrobOnInv ρ hq.pos hσ) =
        1 - C ((a q : ℤ) : ℚ_[2]) * X + C (katoEps Nf q * (q : ℚ_[2])) * X ^ 2
  continuous_ρ : KatoRepContinuous ρ
  T : Submodule ℤ_[2] V
  T_fg : T.FG
  T_span : Submodule.span ℚ_[2] (T : Set V) = ⊤
  T_stable : ∀ (σ : KatoGal), ∀ v ∈ T, ρ σ v ∈ T

namespace KatoVfFacts

attribute [local instance] acg modQ modZ tower fin

variable {Nf : ℕ} {a : ℕ → ℤ} (F : KatoVfFacts Nf a)

theorem eps_eq_one {ℓ : ℕ} (h2N : ¬ ℓ ∣ 2 * Nf) : katoEps Nf ℓ = 1 := by
  have h : ¬ ℓ ∣ Nf := fun h => h2N (dvd_mul_of_dvd_right h 2)
  simp [katoEps, h]

theorem ne_two_of_not_dvd {ℓ : ℕ} (h2N : ¬ ℓ ∣ 2 * Nf) : ℓ ≠ 2 := by
  rintro rfl
  exact h2N (dvd_mul_right 2 _)

/-- For `ℓ ∤ 2Nf`, `H⁰(ℚ_ℓ^{ur}, V) = V` (the degree of the Frobenius polynomial). -/
theorem inertiaInv_eq_top {ℓ : ℕ} (hℓ : ℓ.Prime) (h2N : ¬ ℓ ∣ 2 * Nf) {σ : KatoGal}
    {𝔓 : Ideal KatoOk} (hσ : IsGalArithFrobAtP σ 𝔓 ℓ) : katoInertiaInv F.ρ 𝔓 = ⊤ := by
  have h := F.frob₀ ℓ hℓ h2N σ 𝔓 hσ
  rw [katoDetOneMinus_eq, eps_eq_one h2N, one_mul] at h
  have hc : ((ℓ : ℕ) : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hle := (reverse_natDegree_le (katoFrobOnInv F.ρ hℓ.pos hσ).charpoly).trans
    (LinearMap.charpoly_natDegree _).le
  rw [h, KatoNewformRep₀.natDegree_frobPoly _ _ hc] at hle
  apply Submodule.eq_top_of_finrank_eq
  have := Submodule.finrank_le (katoInertiaInv F.ρ 𝔓)
  rw [F.finrank_eq] at this ⊢
  omega

/-- `ρ` is unramified at every `ℓ ∤ 2Nf` carrying an arithmetic Frobenius. -/
theorem rho_inertia {ℓ : ℕ} (hℓ : ℓ.Prime) (h2N : ¬ ℓ ∣ 2 * Nf) {σ : KatoGal}
    {𝔓 : Ideal KatoOk} (hσ : IsGalArithFrobAtP σ 𝔓 ℓ) {τ : KatoGal} (hτ : IsGalInertiaAt τ 𝔓) :
    F.ρ τ = 1 := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ katoInertiaInv F.ρ 𝔓 := by
    rw [F.inertiaInv_eq_top hℓ h2N hσ]
    exact Submodule.mem_top
  exact hv τ hτ

/-- `charpoly ρ(σ)⁻¹ = X² − a_ℓX + ℓ` for `ℓ ∤ 2Nf`. -/
theorem frob (ℓ : ℕ) (hℓ : ℓ.Prime) (h2N : ¬ ℓ ∣ 2 * Nf) (σ : KatoGal)
    (hσ : IsGalArithFrobAt katoGTOmega σ ℓ) :
    (F.ρ σ⁻¹).charpoly = X ^ 2 - C ((a ℓ : ℤ) : ℚ_[2]) * X + C ((ℓ : ℕ) : ℚ_[2]) := by
  obtain ⟨𝔓, hσ⟩ := hσ
  have htop := F.inertiaInv_eq_top hℓ h2N hσ
  have h := F.frob₀ ℓ hℓ h2N σ 𝔓 hσ
  rw [katoDetOneMinus_eq, eps_eq_one h2N, one_mul] at h
  set e := LinearEquiv.ofTop _ htop
  have hconj : e.conj (katoFrobOnInv F.ρ hℓ.pos hσ) = F.ρ σ⁻¹ := by
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply]
    rfl
  have hch : (katoFrobOnInv F.ρ hℓ.pos hσ).charpoly = (F.ρ σ⁻¹).charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj]
  rw [hch] at h
  set p := (F.ρ σ⁻¹).charpoly with hp
  have hmon : p.Monic := LinearMap.charpoly_monic _
  have hdeg : p.natDegree = 2 := by rw [hp, LinearMap.charpoly_natDegree, F.finrank_eq]
  have hc0 : p.coeff 0 = (ℓ : ℚ_[2]) := by
    have := congrArg (fun q => coeff q 2) h
    simp only [coeff_reverse, hdeg, revAt_le (le_refl 2), Nat.sub_self] at this
    rw [this, KatoNewformRep₀.coeff_frobPoly_two]
  have hc1 : p.coeff 1 = -((a ℓ : ℤ) : ℚ_[2]) := by
    have := congrArg (fun q => coeff q 1) h
    simp only [coeff_reverse, hdeg, revAt_le (show 1 ≤ 2 by omega)] at this
    rw [this, KatoNewformRep₀.coeff_frobPoly_one]
  have hc2 : p.coeff 2 = 1 := by
    have := hmon.coeff_natDegree
    rwa [hdeg] at this
  ext n
  rw [KatoNewformRep₀.coeff_charPoly2]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | hn
  · rw [hc0]
    simp
  · rw [hc1]
    simp
  · rw [hc2]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have h3 : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 := by omega
    simp [h3.1, h3.2.1, h3.2.2]

/-- `Tr ρ(σ) = a_ℓ / ℓ` at an arithmetic Frobenius at `ℓ ∤ 2Nf`. -/
theorem trace_rho (ℓ : ℕ) (hℓ : ℓ.Prime) (h2N : ¬ ℓ ∣ 2 * Nf) (σ : KatoGal)
    (hσ : IsGalArithFrobAt katoGTOmega σ ℓ) :
    (ℓ : ℚ_[2]) * LinearMap.trace ℚ_[2] F.V (F.ρ σ) = ((a ℓ : ℤ) : ℚ_[2]) := by
  set A := F.ρ σ⁻¹
  set B := F.ρ σ
  have hch := F.frob ℓ hℓ h2N σ hσ
  have hAB : A * B = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hCH : A * A - ((a ℓ : ℤ) : ℚ_[2]) • A + ((ℓ : ℕ) : ℚ_[2]) • (1 : Module.End ℚ_[2] F.V) = 0 := by
    have := LinearMap.aeval_self_charpoly A
    rw [hch] at this
    simpa [map_sub, map_add, aeval_X_pow, aeval_C, Algebra.algebraMap_eq_smul_one, pow_two,
      smul_eq_mul, Algebra.smul_def] using this
  have hB : ((ℓ : ℕ) : ℚ_[2]) • B = ((a ℓ : ℤ) : ℚ_[2]) • (1 : Module.End ℚ_[2] F.V) - A := by
    have h1 := congrArg (· * B) hCH
    simp only [sub_mul, add_mul, zero_mul, smul_mul_assoc, one_mul, mul_assoc, hAB, mul_one] at h1
    rw [← sub_eq_zero, ← h1]
    abel
  have htrA : LinearMap.trace ℚ_[2] F.V A = ((a ℓ : ℤ) : ℚ_[2]) := by
    have : Nonempty (Fin (Module.finrank ℚ_[2] F.V)) := ⟨⟨0, by rw [F.finrank_eq]; norm_num⟩⟩
    rw [LinearMap.trace_eq_matrix_trace ℚ_[2] (Module.finBasis ℚ_[2] F.V),
      Matrix.trace_eq_neg_charpoly_coeff, LinearMap.charpoly_toMatrix, hch, Fintype.card_fin,
      F.finrank_eq, KatoNewformRep₀.coeff_charPoly2]
    simp
  have h := congrArg (LinearMap.trace ℚ_[2] F.V) hB
  rw [map_smul, map_sub, map_smul, LinearMap.trace_one, F.finrank_eq, htrA, smul_eq_mul,
    smul_eq_mul] at h
  rw [h]
  push_cast
  ring

/-! ### Diagonal representations on `ℚ₂ × ℚ₂` -/

/-- The diagonal representation `σ ↦ diag(c₁(σ), c₂(σ))` on `ℚ₂ × ℚ₂`. -/
noncomputable def diagRep (c₁ c₂ : KatoGal →* ℚ_[2]) :
    KatoGal →* (ℚ_[2] × ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2] × ℚ_[2]) where
  toFun σ := LinearMap.prodMap (c₁ σ • LinearMap.id) (c₂ σ • LinearMap.id)
  map_one' := by
    refine LinearMap.ext fun p => ?_
    simp
  map_mul' σ τ := by
    refine LinearMap.ext fun p => ?_
    simp [mul_assoc]

theorem diagRep_apply (c₁ c₂ : KatoGal →* ℚ_[2]) (σ : KatoGal) (x y : ℚ_[2]) :
    diagRep c₁ c₂ σ (x, y) = (c₁ σ * x, c₂ σ * y) := by
  simp [diagRep]

/-- `ρ'` acts diagonally on `ℚ₂ × ℚ₂`. -/
def IsDiagRep (ρ' : KatoGal →* (ℚ_[2] × ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2] × ℚ_[2])) : Prop :=
  ∀ σ, ∃ d₁ d₂ : ℚ_[2], ∀ x y : ℚ_[2], ρ' σ (x, y) = (d₁ * x, d₂ * y)

theorem isDiagRep_kappaTwist (c₁ c₂ : KatoGal →* ℚ_[2]) :
    IsDiagRep (katoKappaTwist (diagRep c₁ c₂)) := by
  intro σ
  refine ⟨(((ZInQ.Contrib.K16KatoModular.katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * c₁ σ,
    (((ZInQ.Contrib.K16KatoModular.katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * c₂ σ, fun x y => ?_⟩
  rw [katoKappaTwist_apply, diagRep_apply, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_assoc,
    mul_assoc]

theorem trace_kappaTwist_diagRep (c₁ c₂ : KatoGal →* ℚ_[2]) (σ : KatoGal) :
    LinearMap.trace ℚ_[2] (ℚ_[2] × ℚ_[2]) (katoKappaTwist (diagRep c₁ c₂) σ) =
      (((ZInQ.Contrib.K16KatoModular.katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (c₁ σ + c₂ σ) := by
  rw [show katoKappaTwist (diagRep c₁ c₂) σ =
      (((ZInQ.Contrib.K16KatoModular.katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) • diagRep c₁ c₂ σ
      from rfl, map_smul, smul_eq_mul]
  congr 1
  show LinearMap.trace ℚ_[2] (ℚ_[2] × ℚ_[2])
      (LinearMap.prodMap (c₁ σ • LinearMap.id) (c₂ σ • LinearMap.id)) = c₁ σ + c₂ σ
  rw [LinearMap.trace_prodMap', map_smul, map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

theorem isCompl_span_inr {u : ℚ_[2] × ℚ_[2]} (hu : u.1 ≠ 0) :
    IsCompl (Submodule.span ℚ_[2] {u}) (LinearMap.range (LinearMap.inr ℚ_[2] ℚ_[2] ℚ_[2])) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨y, hy⟩ := hv'
    have h1 : c * u.1 = 0 := by
      have := congrArg Prod.fst hy
      simpa using this.symm
    rw [(mul_eq_zero.mp h1).resolve_right hu, zero_smul]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro z
    rw [Submodule.mem_sup]
    refine ⟨(z.1 / u.1) • u, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
      (0, z.2 - (z.1 / u.1) * u.2), ⟨z.2 - (z.1 / u.1) * u.2, by simp⟩, ?_⟩
    ext
    · simp [div_mul_cancel₀ _ hu]
    · simp

theorem isCompl_span_inl {u : ℚ_[2] × ℚ_[2]} (hu : u.2 ≠ 0) :
    IsCompl (Submodule.span ℚ_[2] {u}) (LinearMap.range (LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2])) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨x, hx⟩ := hv'
    have h1 : c * u.2 = 0 := by
      have := congrArg Prod.snd hx
      simpa using this.symm
    rw [(mul_eq_zero.mp h1).resolve_right hu, zero_smul]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro z
    rw [Submodule.mem_sup]
    refine ⟨(z.2 / u.2) • u, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
      (z.1 - (z.2 / u.2) * u.1, 0), ⟨z.1 - (z.2 / u.2) * u.1, by simp⟩, ?_⟩
    ext
    · simp
    · simp [div_mul_cancel₀ _ hu]

/-- A diagonal representation on `ℚ₂ × ℚ₂` is semisimple. -/
theorem semisimple_of_isDiag {ρ' : KatoGal →* (ℚ_[2] × ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2] × ℚ_[2])}
    (hρ : IsDiagRep ρ') : KatoRepSemisimple ρ' := by
  intro W hW
  have hinl : ∀ σ, ∀ v ∈ LinearMap.range (LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2]),
      ρ' σ v ∈ LinearMap.range (LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2]) := by
    rintro σ _ ⟨x, rfl⟩
    obtain ⟨d₁, d₂, hd⟩ := hρ σ
    refine ⟨d₁ * x, ?_⟩
    rw [LinearMap.inl_apply, LinearMap.inl_apply, hd, mul_zero]
  have hinr : ∀ σ, ∀ v ∈ LinearMap.range (LinearMap.inr ℚ_[2] ℚ_[2] ℚ_[2]),
      ρ' σ v ∈ LinearMap.range (LinearMap.inr ℚ_[2] ℚ_[2] ℚ_[2]) := by
    rintro σ _ ⟨y, rfl⟩
    obtain ⟨d₁, d₂, hd⟩ := hρ σ
    refine ⟨d₂ * y, ?_⟩
    rw [LinearMap.inr_apply, LinearMap.inr_apply, hd, mul_zero]
  by_cases hbot : W = ⊥
  · subst hbot
    exact ⟨⊤, isCompl_bot_top, fun _ _ _ => Submodule.mem_top⟩
  by_cases htop : W = ⊤
  · subst htop
    refine ⟨⊥, isCompl_top_bot, fun σ v hv => ?_⟩
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hWu : W = Submodule.span ℚ_[2] {u} := by
    have hle : Submodule.span ℚ_[2] {u} ≤ W := (Submodule.span_singleton_le_iff_mem u W).mpr huW
    have h1 : Module.finrank ℚ_[2] (Submodule.span ℚ_[2] {u}) = 1 := finrank_span_singleton hu0
    have hlt : Module.finrank ℚ_[2] W < 2 := by
      have h := Submodule.finrank_lt htop
      rw [Module.finrank_prod, Module.finrank_self] at h
      omega
    have hge : 1 ≤ Module.finrank ℚ_[2] W := h1 ▸ Submodule.finrank_mono hle
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  rw [hWu]
  by_cases hu1 : u.1 = 0
  · have hu2 : u.2 ≠ 0 := fun h => hu0 (Prod.ext hu1 h)
    exact ⟨_, isCompl_span_inl hu2, hinl⟩
  · exact ⟨_, isCompl_span_inr hu1, hinr⟩

theorem zsmul_padic (r : ℤ_[2]) (q : ℚ_[2]) : r • q = (r : ℚ_[2]) * q := by
  rw [← padic_smul_eq, smul_eq_mul]

theorem coe_two_padic : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
  have h := PadicInt.coe_natCast (p := 2) 2
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

/-- A diagonal representation whose characters are `2`-adically continuous at `1` is continuous. -/
theorem diagRep_continuous (c₁ c₂ : KatoGal →* ℚ_[2])
    (h₁ : ∀ m : ℕ, {σ : KatoGal | ∃ c : ℤ_[2], c₁ σ - 1 = 2 ^ m * (c : ℚ_[2])} ∈ nhds (1 : KatoGal))
    (h₂ : ∀ m : ℕ, {σ : KatoGal | ∃ c : ℤ_[2], c₂ σ - 1 = 2 ^ m * (c : ℚ_[2])} ∈ nhds (1 : KatoGal)) :
    KatoRepContinuous (diagRep c₁ c₂) := by
  set L : Submodule ℤ_[2] (ℚ_[2] × ℚ_[2]) :=
    Submodule.span ℤ_[2] {((1 : ℚ_[2]), (0 : ℚ_[2])), ((0 : ℚ_[2]), (1 : ℚ_[2]))} with hL
  have hmem : ∀ a b : ℤ_[2], ((a : ℚ_[2]), (b : ℚ_[2])) ∈ L := by
    intro a b
    have h : ((a : ℚ_[2]), (b : ℚ_[2])) =
        a • ((1 : ℚ_[2]), (0 : ℚ_[2])) + b • ((0 : ℚ_[2]), (1 : ℚ_[2])) := by
      ext <;> simp [zsmul_padic]
    rw [h]
    exact L.add_mem (L.smul_mem a (Submodule.subset_span (by simp)))
      (L.smul_mem b (Submodule.subset_span (by simp)))
  have hint : ∀ x y : ℚ_[2], ∃ (k : ℕ) (a b : ℤ_[2]),
      (a : ℚ_[2]) = 2 ^ k * x ∧ (b : ℚ_[2]) = 2 ^ k * y := by
    intro x y
    obtain ⟨k₁, a, ha⟩ := exists_two_pow_mul_mem x
    obtain ⟨k₂, b, hb⟩ := exists_two_pow_mul_mem y
    refine ⟨k₁ + k₂, 2 ^ k₂ * a, 2 ^ k₁ * b, ?_, ?_⟩
    · push_cast
      rw [ha, coe_two_padic]
      ring
    · push_cast
      rw [hb, coe_two_padic]
      ring
  refine ⟨L, Submodule.fg_span ((Set.finite_singleton _).insert _), fun v => ?_, fun v n => ?_⟩
  · obtain ⟨x, y⟩ := v
    obtain ⟨k, a, b, ha, hb⟩ := hint x y
    refine ⟨k, ?_⟩
    have h : (2 : ℤ_[2]) ^ k • (x, y) = ((a : ℚ_[2]), (b : ℚ_[2])) := by
      ext <;> simp [zsmul_padic, ha, hb, coe_two_padic]
    rw [h]
    exact hmem a b
  · obtain ⟨x, y⟩ := v
    obtain ⟨k, a, b, ha, hb⟩ := hint x y
    filter_upwards [h₁ (n + k), h₂ (n + k)] with σ hσ₁ hσ₂
    obtain ⟨d₁, hd₁⟩ := hσ₁
    obtain ⟨d₂, hd₂⟩ := hσ₂
    refine ⟨(((d₁ * a : ℤ_[2]) : ℚ_[2]), ((d₂ * b : ℤ_[2]) : ℚ_[2])), hmem _ _, ?_⟩
    rw [diagRep_apply]
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, zsmul_padic]
      push_cast
      rw [coe_two_padic]
      linear_combination x * hd₁ - (2 ^ n * (d₁ : ℚ_[2])) * ha
    · simp only [Prod.snd_sub, Prod.smul_snd, zsmul_padic]
      push_cast
      rw [coe_two_padic]
      linear_combination y * hd₂ - (2 ^ n * (d₂ : ℚ_[2])) * hb

/-! ### A stable line in `V(f)` and its two characters -/

/-- A `ℚ₂`-linear functional is bounded on a finitely generated `ℤ₂`-submodule. -/
theorem exists_two_pow_bound (φ : F.V →ₗ[ℚ_[2]] ℚ_[2]) {L : Submodule ℤ_[2] F.V} (hL : L.FG) :
    ∃ k : ℕ, ∀ u ∈ L, ∃ c : ℤ_[2], (c : ℚ_[2]) = 2 ^ k * φ u := by
  obtain ⟨s, rfl⟩ := hL
  choose kf cf hcf using fun g : F.V => exists_two_pow_mul_mem (φ g)
  refine ⟨s.sup kf, fun u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx =>
    have hle : kf x ≤ s.sup kf := Finset.le_sup (Finset.mem_coe.mp hx)
    refine ⟨2 ^ (s.sup kf - kf x) * cf x, ?_⟩
    push_cast
    rw [hcf x, ← mul_assoc, coe_two_padic, ← pow_add, Nat.sub_add_cancel hle]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [PadicInt.coe_add, hc, hd, map_add, mul_add]⟩
  | smul r x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨r * c, ?_⟩
    rw [PadicInt.coe_mul, hc, ← padic_smul_eq, map_smul, smul_eq_mul]
    ring

/-- A character read off `ρ` through a linear functional is `2`-adically continuous at `1`. -/
theorem char_nhds (φ : F.V →ₗ[ℚ_[2]] ℚ_[2]) (v : F.V) (χ : KatoGal → ℚ_[2])
    (hχ : ∀ σ, φ (F.ρ σ v - v) = χ σ - 1) (m : ℕ) :
    {σ : KatoGal | ∃ c : ℤ_[2], χ σ - 1 = 2 ^ m * (c : ℚ_[2])} ∈ nhds (1 : KatoGal) := by
  obtain ⟨L, hfg, -, hc⟩ := F.continuous_ρ
  obtain ⟨k, hk⟩ := F.exists_two_pow_bound φ hfg
  filter_upwards [hc v (m + k)] with σ hσ
  obtain ⟨u, hu, huv⟩ := hσ
  obtain ⟨c, hcu⟩ := hk u hu
  refine ⟨c, ?_⟩
  rw [← hχ σ, huv, ← padic_smul_eq, map_smul, smul_eq_mul, hcu]
  push_cast
  rw [coe_two_padic]
  ring

section Line

variable {F} {w v₀ : F.V}

theorem pair_linearIndependent (hw : w ≠ 0) (hv₀ : v₀ ∉ Submodule.span ℚ_[2] {w}) :
    LinearIndependent ℚ_[2] ![w, v₀] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right hw, rfl⟩
  · exfalso
    apply hv₀
    have h' : t • v₀ = -(s • w) := eq_neg_of_add_eq_zero_right hst
    have hv : v₀ = (-(t⁻¹ * s)) • w := by
      calc v₀ = t⁻¹ • (t • v₀) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = (-(t⁻¹ * s)) • w := by rw [h', smul_neg, smul_smul, neg_smul]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)

/-- The basis `(w, v₀)` of `V(f)`. -/
noncomputable def lineBasis (hw : w ≠ 0) (hv₀ : v₀ ∉ Submodule.span ℚ_[2] {w}) :
    Module.Basis (Fin 2) ℚ_[2] F.V :=
  basisOfLinearIndependentOfCardEqFinrank (pair_linearIndependent hw hv₀)
    (by rw [Fintype.card_fin, F.finrank_eq])

variable (hw : w ≠ 0) (hv₀ : v₀ ∉ Submodule.span ℚ_[2] {w})

theorem lineBasis_zero : lineBasis hw hv₀ 0 = w := by
  simp [lineBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

theorem lineBasis_one : lineBasis hw hv₀ 1 = v₀ := by
  simp [lineBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

theorem coord_w : (lineBasis hw hv₀).coord 0 w = 1 ∧ (lineBasis hw hv₀).coord 1 w = 0 := by
  have h := (lineBasis hw hv₀).repr_self 0
  rw [lineBasis_zero hw hv₀] at h
  simp [Module.Basis.coord_apply, h]

theorem coord_v0 : (lineBasis hw hv₀).coord 0 v₀ = 0 ∧ (lineBasis hw hv₀).coord 1 v₀ = 1 := by
  have h := (lineBasis hw hv₀).repr_self 1
  rw [lineBasis_one hw hv₀] at h
  simp [Module.Basis.coord_apply, h]

theorem rho_v0 (σ : KatoGal) :
    F.ρ σ v₀ = (lineBasis hw hv₀).coord 0 (F.ρ σ v₀) • w +
      (lineBasis hw hv₀).coord 1 (F.ρ σ v₀) • v₀ := by
  have h := (lineBasis hw hv₀).sum_repr (F.ρ σ v₀)
  rw [Fin.sum_univ_two, lineBasis_zero hw hv₀, lineBasis_one hw hv₀] at h
  simpa [Module.Basis.coord_apply] using h.symm

variable (hst : ∀ σ, F.ρ σ w ∈ Submodule.span ℚ_[2] {w})

include hst in
theorem rho_w (σ : KatoGal) : F.ρ σ w = (lineBasis hw hv₀).coord 0 (F.ρ σ w) • w := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hst σ)
  rw [← hc, map_smul, smul_eq_mul, (coord_w hw hv₀).1, mul_one]

include hst in
theorem coord_one_rho_w (σ : KatoGal) : (lineBasis hw hv₀).coord 1 (F.ρ σ w) = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hst σ)
  rw [← hc, map_smul, smul_eq_mul, (coord_w hw hv₀).2, mul_zero]

/-- The character of the stable line `ℚ₂ w`. -/
noncomputable def chi1 : KatoGal →* ℚ_[2] where
  toFun σ := (lineBasis hw hv₀).coord 0 (F.ρ σ w)
  map_one' := by
    show (lineBasis hw hv₀).coord 0 (F.ρ 1 w) = 1
    rw [map_one, Module.End.one_apply, (coord_w hw hv₀).1]
  map_mul' σ τ := by
    show (lineBasis hw hv₀).coord 0 (F.ρ (σ * τ) w) =
      (lineBasis hw hv₀).coord 0 (F.ρ σ w) * (lineBasis hw hv₀).coord 0 (F.ρ τ w)
    have hτ := rho_w hw hv₀ hst τ
    rw [map_mul, Module.End.mul_apply]
    conv_lhs => rw [hτ]
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]

/-- The character of the quotient `V(f) / ℚ₂ w`. -/
noncomputable def chi2 : KatoGal →* ℚ_[2] where
  toFun σ := (lineBasis hw hv₀).coord 1 (F.ρ σ v₀)
  map_one' := by
    show (lineBasis hw hv₀).coord 1 (F.ρ 1 v₀) = 1
    rw [map_one, Module.End.one_apply, (coord_v0 hw hv₀).2]
  map_mul' σ τ := by
    show (lineBasis hw hv₀).coord 1 (F.ρ (σ * τ) v₀) =
      (lineBasis hw hv₀).coord 1 (F.ρ σ v₀) * (lineBasis hw hv₀).coord 1 (F.ρ τ v₀)
    have hτ := rho_v0 hw hv₀ τ
    rw [map_mul, Module.End.mul_apply]
    conv_lhs => rw [hτ]
    simp only [map_add, map_smul, smul_eq_mul, coord_one_rho_w hw hv₀ hst σ, mul_zero, zero_add]
    ring

theorem trace_rho_eq (σ : KatoGal) :
    LinearMap.trace ℚ_[2] F.V (F.ρ σ) = chi1 hw hv₀ hst σ + chi2 hw hv₀ hst σ := by
  rw [LinearMap.trace_eq_matrix_trace ℚ_[2] (lineBasis hw hv₀), Matrix.trace, Fin.sum_univ_two,
    Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    lineBasis_zero hw hv₀, lineBasis_one hw hv₀]
  rfl

theorem chi1_eq_one {τ : KatoGal} (h : F.ρ τ = 1) : chi1 hw hv₀ hst τ = 1 := by
  show (lineBasis hw hv₀).coord 0 (F.ρ τ w) = 1
  rw [h, Module.End.one_apply, (coord_w hw hv₀).1]

theorem chi2_eq_one {τ : KatoGal} (h : F.ρ τ = 1) : chi2 hw hv₀ hst τ = 1 := by
  show (lineBasis hw hv₀).coord 1 (F.ρ τ v₀) = 1
  rw [h, Module.End.one_apply, (coord_v0 hw hv₀).2]

end Line

/-! ### Irreducibility -/

/-- The trace comparison at an arithmetic Frobenius at `p ∉ S`, `p ∤ 2Nf`, as in the construction of
the comparison with `T₂E'`. -/
theorem trace_katoEllQRep_eq {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    (ha : ∀ Wz : WeierstrassCurve ℤ, Wz.map (Int.castRingHom ℚ) = E' →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz.Δ → a p = ellTraceOfFrob Wz p)
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) (h2N : ¬ p ∣ 2 * Nf)
    (σ : KatoGal) (hσ : IsGalArithFrobAt katoGTOmega σ p) :
    LinearMap.trace ℚ_[2] (KatoVE E') (katoEllQRep E' σ) =
      (((ZInQ.Contrib.K16KatoModular.katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
        LinearMap.trace ℚ_[2] F.V (F.ρ σ) := by
  have hp2 : p ≠ 2 := ne_two_of_not_dvd h2N
  have : Fact p.Prime := ⟨hp⟩
  have hgood := ha Wz hWz p hp (not_dvd_disc_of_padicVal hWz (hΔ p hp hpS))
  obtain ⟨𝔓, hσP⟩ := hσ
  rw [katoEllQRep_trace, katoKappa_frob hp hp2 hσP, PadicInt.coe_natCast,
    F.trace_rho p hp h2N σ ⟨𝔓, hσP⟩, hgood]
  subst hWz
  have hΔ' : ∀ q : ℕ, q.Prime → q ∉ S → padicValRat q (Wz.map (Int.castRingHom ℚ)).Δ = 0 := hΔ
  rw [hTr h2 hΔ' p hp hpS σ ⟨𝔓, hσP⟩, PadicInt.coe_intCast]

/-- **Irreducibility of `V(f)`**, derived. A stable line would give characters `χ₁` (on the line)
and `χ₂` (on the quotient) with `Tr ρ = χ₁ + χ₂`; the diagonal representation `κ · diag(χ₁, χ₂)` is
continuous, semisimple and unramified outside a finite set, with the Frobenius traces of `ρ_{E'}`, so
the Deligne–Serre lemma makes `ρ_{E'}` reducible, against the open image of `ρ_{E'}`. -/
theorem irred (hNf : 0 < Nf) {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    (ha : ∀ Wz : WeierstrassCurve ℤ, Wz.map (Int.castRingHom ℚ) = E' →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz.Δ → a p = ellTraceOfFrob Wz p)
    (hDS : DeligneSerre32) (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E')
    (hE : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) :
    ∀ W : Submodule ℚ_[2] F.V, (∀ σ, ∀ v ∈ W, F.ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hbot, htop⟩ := hcon
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hWw : W = Submodule.span ℚ_[2] {w} := by
    have hle : Submodule.span ℚ_[2] {w} ≤ W := (Submodule.span_singleton_le_iff_mem w W).mpr hwW
    have h1 : Module.finrank ℚ_[2] (Submodule.span ℚ_[2] {w}) = 1 := finrank_span_singleton hw0
    have hlt : Module.finrank ℚ_[2] W < 2 := by
      have h := Submodule.finrank_lt htop
      rwa [F.finrank_eq] at h
    have hge : 1 ≤ Module.finrank ℚ_[2] W := h1 ▸ Submodule.finrank_mono hle
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  obtain ⟨v₀, hv₀W⟩ := SetLike.exists_notMem_of_ne_top W htop
  have hv₀ : v₀ ∉ Submodule.span ℚ_[2] {w} := hWw ▸ hv₀W
  have hst : ∀ σ, F.ρ σ w ∈ Submodule.span ℚ_[2] {w} := fun σ => hWw ▸ hW σ w hwW
  set χ₁ := chi1 hw0 hv₀ hst with hχ₁
  set χ₂ := chi2 hw0 hv₀ hst with hχ₂
  have hc₁ := F.char_nhds ((lineBasis hw0 hv₀).coord 0) w χ₁ (fun σ => by
    rw [map_sub, (coord_w hw0 hv₀).1]
    rfl)
  have hc₂ := F.char_nhds ((lineBasis hw0 hv₀).coord 1) v₀ χ₂ (fun σ => by
    rw [map_sub, (coord_v0 hw0 hv₀).2]
    rfl)
  set S' := S ∪ (2 * Nf).primeFactors with hS'
  have hS'2 : 2 ∈ S' := Finset.mem_union_left _ h2
  have hp' : ∀ p : ℕ, p.Prime → p ∉ S' → p ∉ S ∧ ¬ p ∣ 2 * Nf := by
    intro p hp hpS
    refine ⟨fun h => hpS (Finset.mem_union_left _ h), fun hd => hpS (Finset.mem_union_right _ ?_)⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
  have hU := h81 Wz hWz h2 hΔ
  obtain ⟨e, he⟩ := hDS (KatoVE E') (ℚ_[2] × ℚ_[2]) (katoEllQRep E')
    (katoKappaTwist (diagRep χ₁ χ₂)) S'
    (katoEllQRep_continuous E') (katoKappaTwist_continuous (diagRep_continuous χ₁ χ₂ hc₁ hc₂))
    (katoRepSemisimple_of_irred _ (katoEllQRep_irred E' hS hE))
    (semisimple_of_isDiag (isDiagRep_kappaTwist χ₁ χ₂))
    (fun p hp hpS σ 𝔓 hσ τ hτ => katoEllQRep_unram E' hU p hp (hp' p hp hpS).1 σ 𝔓 hσ τ hτ)
    (katoKappaTwist_unram hS'2 fun p hp hpS σ 𝔓 hσ τ hτ => by
      have h1 := F.rho_inertia hp (hp' p hp hpS).2 hσ hτ
      refine LinearMap.ext fun z => ?_
      obtain ⟨x, y⟩ := z
      rw [diagRep_apply, chi1_eq_one hw0 hv₀ hst h1, chi2_eq_one hw0 hv₀ hst h1, one_mul, one_mul,
        Module.End.one_apply])
    (fun p hp hpS σ hσ => by
      rw [F.trace_katoEllQRep_eq ha Wz hWz S h2 hΔ hTr hp (hp' p hp hpS).1 (hp' p hp hpS).2 σ hσ,
        trace_rho_eq hw0 hv₀ hst σ, trace_kappaTwist_diagRep])
  set L₁ := LinearMap.range (LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2]) with hL₁
  have hstab : ∀ σ, ∀ v ∈ L₁.comap e.toLinearMap,
      katoEllQRep E' σ v ∈ L₁.comap e.toLinearMap := by
    intro σ v hv
    rw [Submodule.mem_comap] at hv ⊢
    obtain ⟨x, hx⟩ := hv
    refine ⟨(((ZInQ.Contrib.K16KatoModular.katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (χ₁ σ * x),
      ?_⟩
    rw [LinearEquiv.coe_toLinearMap] at hx ⊢
    rw [he σ v, ← hx, LinearMap.inl_apply, LinearMap.inl_apply, katoKappaTwist_apply, diagRep_apply,
      mul_zero, Prod.smul_mk, smul_eq_mul, smul_zero]
  rcases katoEllQRep_irred E' hS hE _ hstab with h | h
  · have hmem : e.symm ((1 : ℚ_[2]), (0 : ℚ_[2])) ∈ L₁.comap e.toLinearMap := by
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact ⟨1, rfl⟩
    rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · have hmem : e.symm ((0 : ℚ_[2]), (1 : ℚ_[2])) ∈ L₁.comap e.toLinearMap := h ▸ Submodule.mem_top
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hmem
    obtain ⟨x, hx⟩ := hmem
    have h2' := congrArg Prod.snd hx
    simp at h2'

end KatoVfFacts

attribute [local instance] KatoVfFacts.acg KatoVfFacts.modQ KatoVfFacts.modZ KatoVfFacts.tower
  KatoVfFacts.fin KatoVfRep.acg KatoVfRep.modQ KatoVfRep.modZ KatoVfRep.tower KatoVfRep.fin

/-- Kato's `V(f)` as a `KatoVfRep`, from Kato's quoted facts and an irreducibility proof (for instance
`KatoVfFacts.irred`). -/
def KatoVfRep.ofKatoFacts {Nf : ℕ} {a : ℕ → ℤ} (F : KatoVfFacts Nf a)
    (hirr : ∀ W : Submodule ℚ_[2] F.V, (∀ σ, ∀ v ∈ W, F.ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    KatoVfRep Nf a where
  V := F.V
  acg := F.acg
  modQ := F.modQ
  modZ := F.modZ
  tower := F.tower
  fin := F.fin
  finrank_eq := F.finrank_eq
  ρ := F.ρ
  frob₀ := F.frob₀
  continuous_ρ := F.continuous_ρ
  irred := hirr
  T := F.T
  T_fg := F.T_fg
  T_span := F.T_span
  T_stable := F.T_stable

section ofKatoFacts

variable {Nf : ℕ} {a : ℕ → ℤ} (F : KatoVfFacts Nf a)
  (hirr : ∀ W : Submodule ℚ_[2] F.V, (∀ σ, ∀ v ∈ W, F.ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤)

theorem KatoVfRep.ofKatoFacts_V : (KatoVfRep.ofKatoFacts F hirr).V = F.V := rfl

theorem KatoVfRep.ofKatoFacts_ρ : (KatoVfRep.ofKatoFacts F hirr).ρ = F.ρ := rfl

theorem KatoVfRep.ofKatoFacts_T : (KatoVfRep.ofKatoFacts F hirr).T = F.T := rfl

end ofKatoFacts

end ZInQ.Manuscript.RC.Even.ExpStar
