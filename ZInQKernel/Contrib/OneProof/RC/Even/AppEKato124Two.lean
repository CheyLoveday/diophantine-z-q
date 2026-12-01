import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoVfFacts
import ZInQKernel.Contrib.OneProof.K16KatoEtaLattice
import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces

/-!
# Kato's Theorem 12.4 (2) for newforms, on Kato's own objects

Source: K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
(2004), Theorem 12.4 (2), p. 221: for a newform `f` and every `Gal(ℚ̄/ℚ)`-stable `O_λ`-lattice `T` of
`V_{F_λ}(f)`, `𝐇¹(T)` is `Λ`-torsion free and `𝐇¹(T) ⊗ ℚ` is free of rank one over `Λ ⊗ ℚ`. Here
weight `2`, trivial character, rational coefficients, `λ = 2` (`F_λ = ℚ₂`).

* `KatoVfFacts.latRep`: the action of `Gal(ℚ̄/ℚ)` on a stable `ℤ₂`-lattice of Kato's `V(f)`.
* `KatoThm124TwoNF` (the statement): for a newform `f` of level `Nf` with trivial character, a multiple
  `N'` of `Nf` and integers `a` equal to the Hecke eigenvalues of `f` at the primes `q ∤ 2N'`, there is
  Kato's `V_{ℚ₂}(f)` with his quoted facts (`KatoVfFacts N' a`; these facts only involve the primes
  `q ∤ 2N'`) such that (12.4.2), in the form `KatoNAProp1242Eta M`, holds at every stable lattice and
  every `M`.
* `katoNewformRep_exists_e_of_irred`, `ofDSIrr`, `KatoVfFacts.irred_of_irred` (PROVED): the comparison
  `ℚ₂ ⊗ T₂E' ≅ V` and the irreducibility of `V(f)` from the irreducibility of `ℚ₂ ⊗ T₂E'`, as in
  `KatoNewformRep.ofDS` and `KatoVfFacts.irred` (which take the open image instead).
* **`kato1242Eta_of_newform`** (PROVED): for an elliptic curve `E'` with a newform whose prime
  coefficients agree with the traces of Frobenius of `E'` outside a finite set, the statement gives
  (12.4.2) at `(T₂E', κ⁻¹ · ρ_{E'})`, given the Deligne–Serre lemma, Milne's Propositions 8.1 and 8.3
  and the irreducibility of `V₂E'`.

Local instances only.
-/

noncomputable section

open scoped TensorProduct
open Polynomial

namespace ZInQ.Manuscript.RC.Even.ExpStar.KatoVfFacts

open ZInQ.Manuscript.RC.KatoSupport (katoGTOmega)

attribute [local instance] acg modQ modZ tower fin

variable {N : ℕ} {a : ℕ → ℤ}

/-- The action of `Gal(ℚ̄/ℚ)` on a stable `ℤ₂`-lattice `T` of Kato's `V(f)`. -/
def latRep (F : KatoVfFacts N a) (T : Submodule ℤ_[2] F.V)
    (hst : ∀ (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega), ∀ v ∈ T, F.ρ σ v ∈ T) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T) where
  toFun σ := ((F.ρ σ).restrictScalars ℤ_[2]).restrict (fun v hv => hst σ v hv)
  map_one' := by
    ext v
    simp
  map_mul' σ τ := by
    ext v
    change F.ρ (σ * τ) (v : F.V) = F.ρ σ (F.ρ τ (v : F.V))
    rw [map_mul, Module.End.mul_apply]

end ZInQ.Manuscript.RC.Even.ExpStar.KatoVfFacts

namespace ZInQ.Manuscript.RC.Even.Kato124Two

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoDS ZInQ.Contrib.K16KatoModular ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] KatoVfFacts.acg KatoVfFacts.modQ KatoVfFacts.modZ KatoVfFacts.tower
  KatoVfFacts.fin KatoVfRep.acg KatoVfRep.modQ KatoVfRep.modZ KatoVfRep.tower KatoVfRep.fin
  KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower KatoNewformRep.fin

/-- **Kato, Theorem 12.4 (2), p. 221, for newforms** (weight `2`, trivial character, rational
coefficients, `λ = 2`). For a newform `f` of level `Nf`, a nonzero multiple `N'` of `Nf` and integers `a`
equal to the Hecke eigenvalues of `f` at the primes `q ∤ 2N'`, Kato's `V_{ℚ₂}(f)` with his quoted facts
(`KatoVfFacts N' a`) satisfies (12.4.2) (`KatoNAProp1242Eta M`) at every finitely generated `ℤ₂`-lattice
spanning `V(f)` and stable under `Gal(ℚ̄/ℚ)`, for every `M`. The level `N'` is nonzero: at `N' = 0` no prime
`q` satisfies `q ∤ 2N'`, so the coefficient condition and the Frobenius data of `KatoVfFacts N' a` would be
vacuous and nothing would tie `V(f)` to `f`; for `N' ≠ 0` they fix the traces of Frobenius on a set of primes
of density one. -/
def KatoThm124TwoNF : Prop :=
  ∀ (Nf : ℕ) [NeZero Nf] (f : HeckeRing.GL2.Newform Nf 2), f.χ = 1 →
    ∀ (N' : ℕ), Nf ∣ N' → N' ≠ 0 → ∀ (a : ℕ → ℤ),
      (∀ q : ℕ, q.Prime → ¬ q ∣ 2 * N' →
        ZInQ.Manuscript.PoleS12.HRankV1.coeffN f q = ((a q : ℤ) : ℂ)) →
      ∃ F : KatoVfFacts N' a,
        ∀ (M : ℕ) [NeZero M] (T : Submodule ℤ_[2] F.V), T.FG →
          Submodule.span ℚ_[2] (T : Set F.V) = ⊤ →
          ∀ hst : ∀ (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega), ∀ v ∈ T, F.ρ σ v ∈ T,
            KatoNAProp1242Eta M T (F.latRep T hst)

section Comparison

attribute [local instance] KatoNewformRep₀.acg KatoNewformRep₀.modQ KatoNewformRep₀.modZ
  KatoNewformRep₀.tower KatoNewformRep₀.fin

/-- The irreducibility of `ℚ₂ ⊗ T₂E'` under `Gal(ℚ̄/ℚ)`. -/
def EllQIrred (E' : WeierstrassCurve ℚ) : Prop :=
  ∀ W : Submodule ℚ_[2] (KatoVE E'), (∀ σ, ∀ v ∈ W, katoEllQRep E' σ v ∈ W) → W = ⊥ ∨ W = ⊤

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

/-- **The comparison `ℚ₂ ⊗ T₂E' ≅ V` from Deligne–Serre** (PROVED), with the irreducibility of
`ℚ₂ ⊗ T₂E'` as an input (as `katoNewformRep_exists_e`, which derives it from the open image). -/
theorem katoNewformRep_exists_e_of_irred (W₀ : KatoNewformRep₀ E') (hDS : DeligneSerre32)
    (hirr : EllQIrred E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) :
    ∃ e : KatoVE E' ≃ₗ[ℚ_[2]] W₀.V, ∀ σ v, e (katoEllQRep E' σ v) = katoKappaTwist W₀.ρ σ (e v) := by
  set S' := S ∪ (2 * W₀.N).primeFactors with hS'
  have hS'2 : 2 ∈ S' := Finset.mem_union_left _ h2
  have hp' : ∀ p : ℕ, p.Prime → p ∉ S' → p ∉ S ∧ ¬ p ∣ 2 * W₀.N := by
    intro p hp hpS
    refine ⟨fun h => hpS (Finset.mem_union_left _ h), fun hd => hpS (Finset.mem_union_right _ ?_)⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, by have := W₀.N_pos; omega⟩
  have hU := h81 Wz hWz h2 hΔ
  refine hDS (KatoVE E') W₀.V (katoEllQRep E') (katoKappaTwist W₀.ρ) S'
    (katoEllQRep_continuous E') (katoKappaTwist_continuous W₀.continuous_ρ)
    (katoRepSemisimple_of_irred _ hirr)
    (katoRepSemisimple_of_irred _ (katoKappaTwist_irred W₀.irred))
    (fun p hp hpS σ 𝔓 hσ τ hτ => katoEllQRep_unram E' hU p hp (hp' p hp hpS).1 σ 𝔓 hσ τ hτ)
    (katoKappaTwist_unram hS'2 fun p hp hpS σ 𝔓 hσ τ hτ =>
      W₀.rho_inertia hp (hp' p hp hpS).2 hσ hτ) ?_
  intro p hp hpS σ hσ
  have hpS0 := (hp' p hp hpS).1
  have h2N := (hp' p hp hpS).2
  have hp2 : p ≠ 2 := W₀.ne_two_of_not_dvd h2N
  have : Fact p.Prime := ⟨hp⟩
  have hgood := W₀.a_good Wz hWz p hp (not_dvd_disc_of_padicVal hWz (hΔ p hp hpS0))
  obtain ⟨𝔓, hσP⟩ := hσ
  rw [katoEllQRep_trace, show katoKappaTwist W₀.ρ σ =
    (((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) • W₀.ρ σ from rfl, LinearMap.map_smul, smul_eq_mul,
    katoKappa_frob hp hp2 hσP, PadicInt.coe_natCast, W₀.trace_rho p hp h2N σ ⟨𝔓, hσP⟩, hgood]
  subst hWz
  have hΔ' : ∀ q : ℕ, q.Prime → q ∉ S → padicValRat q (Wz.map (Int.castRingHom ℚ)).Δ = 0 := hΔ
  rw [hTr h2 hΔ' p hp hpS0 σ ⟨𝔓, hσP⟩, PadicInt.coe_intCast]

/-- **The node `KatoNewformRep E'`** from `KatoNewformRep₀ E'`, Deligne–Serre and the curve-side inputs,
with the irreducibility of `ℚ₂ ⊗ T₂E'` as an input (as `KatoNewformRep.ofDS`). -/
def ofDSIrr (W₀ : KatoNewformRep₀ E') (hDS : DeligneSerre32) (hirr : EllQIrred E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) : KatoNewformRep E' where
  V := W₀.V
  acg := W₀.acg
  modQ := W₀.modQ
  modZ := W₀.modZ
  tower := W₀.tower
  fin := W₀.fin
  finrank_eq := W₀.finrank_eq
  ρ := W₀.ρ
  e := Classical.choose (katoNewformRep_exists_e_of_irred W₀ hDS hirr Wz hWz S h2 hΔ hTr h81)
  equivariant σ t := by
    have he := Classical.choose_spec
      (katoNewformRep_exists_e_of_irred W₀ hDS hirr Wz hWz S h2 hΔ hTr h81) σ (1 ⊗ₜ t)
    rw [katoEllQRep_tmul] at he
    rw [he, katoKappaTwist_apply, smul_smul, ← PadicInt.coe_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, PadicInt.coe_one, one_smul]
  N := W₀.N
  a := W₀.a
  frob := W₀.frob
  a_good := W₀.a_good

end Comparison

end ZInQ.Manuscript.RC.Even.Kato124Two

namespace ZInQ.Manuscript.RC.Even.ExpStar.KatoVfFacts

open ZInQ.Manuscript.RC.KatoSupport (katoGTOmega)
open ZInQ.Contrib.K16KatoDS

attribute [local instance] acg modQ modZ tower fin

variable {Nf : ℕ} {a : ℕ → ℤ} (F : KatoVfFacts Nf a)

/-- **Irreducibility of `V(f)`** (PROVED), with the irreducibility of `ℚ₂ ⊗ T₂E'` as an input (as
`KatoVfFacts.irred`, which derives it from the open image of `ρ_{E'}`). -/
theorem irred_of_irred (hNf : 0 < Nf) {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    (ha : ∀ Wz : WeierstrassCurve ℤ, Wz.map (Int.castRingHom ℚ) = E' →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz.Δ → a p = ellTraceOfFrob Wz p)
    (hDS : DeligneSerre32) (hirr : ZInQ.Manuscript.RC.Even.Kato124Two.EllQIrred E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) :
    ∀ W : Submodule ℚ_[2] F.V, (∀ σ, ∀ v ∈ W, F.ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  have _ : 0 < Nf := hNf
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
    (katoRepSemisimple_of_irred _ hirr)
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
  rcases hirr _ hstab with h | h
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

end ZInQ.Manuscript.RC.Even.ExpStar.KatoVfFacts

namespace ZInQ.Manuscript.RC.Even.Kato124Two

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoDS ZInQ.Contrib.K16KatoModular ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] KatoVfFacts.acg KatoVfFacts.modQ KatoVfFacts.modZ KatoVfFacts.tower
  KatoVfFacts.fin KatoVfRep.acg KatoVfRep.modQ KatoVfRep.modZ KatoVfRep.tower KatoVfRep.fin
  KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower KatoNewformRep.fin

/-- **Kato's (12.4.2) at the Tate module of an elliptic curve with a newform** (PROVED). For `E'` with
a newform `f` (weight `2`, trivial character) whose prime coefficients agree with integers `a` outside
a finite set `Sf`, where `a` gives the traces of Frobenius of `E'` at its good primes, Kato's
Theorem 12.4 (2) for `f` gives (12.4.2) at `(T₂E', κ⁻¹ · ρ_{E'})` for every `M`, given the
Deligne–Serre lemma, Milne's Propositions 8.1 and 8.3 and the irreducibility of `ℚ₂ ⊗ T₂E'`. -/
theorem kato1242Eta_of_newform (hK : KatoThm124TwoNF) {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    (hDS : DeligneSerre32) (hirr : EllQIrred E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) (a : ℕ → ℤ)
    (ha : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = E' →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → a p = ellTraceOfFrob Wz' p)
    {Nf : ℕ} [NeZero Nf] (f : HeckeRing.GL2.Newform Nf 2) (hχ : f.χ = 1) (Sf : Finset ℕ)
    (hf : ∀ q : ℕ, q.Prime → q ∉ Sf →
      ZInQ.Manuscript.PoleS12.HRankV1.coeffN f q = ((a q : ℤ) : ℂ))
    (M : ℕ) [NeZero M] :
    KatoNAProp1242Eta M (ellTate E' Qb) (katoTwInvRep (katoRTTwistRep E' 1)) := by
  classical
  set N' := Nf * ∏ q ∈ Sf.filter Nat.Prime, q with hN'
  have hN'pos : 0 < N' :=
    Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne Nf))
      (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos)
  have hag : ∀ q : ℕ, q.Prime → ¬ q ∣ 2 * N' →
      ZInQ.Manuscript.PoleS12.HRankV1.coeffN f q = ((a q : ℤ) : ℂ) := by
    intro q hq hqN
    refine hf q hq fun hqS => hqN ?_
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hqS, hq⟩)) _) _
  obtain ⟨F, hF⟩ := hK Nf f hχ N' (dvd_mul_right _ _) hN'pos.ne' a hag
  have hirrF := F.irred_of_irred hN'pos ha hDS hirr Wz hWz S h2 hΔ hTr h81
  exact katoNAProp1242Eta_ofTate M
    (ofDSIrr ((KatoVfRep.ofKatoFacts F hirrF).toRep₀ hN'pos ha) hDS hirr Wz hWz S h2 hΔ hTr h81)
    fun Λ => hF M Λ.L Λ.fg Λ.span_eq Λ.stable

end ZInQ.Manuscript.RC.Even.Kato124Two
