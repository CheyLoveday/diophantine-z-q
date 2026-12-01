import ZInQKernel.Contrib.OneProof.Ms7E6.Stage.Adapters

/-!
# Conjugate duality narrowed to what the stage statement reads: `H³` against the dual of `C'⁰`

Manuscript `diophantine_zq.tex`: Lemma `ex:arith-conjugate-duality` (tex 2761–2831) and the
moving-prime step on the dual side (tex 4774–4777).

The input `Ms7E6.ConjDualityAt P s` asks local conditions `U'` on `τ^*M_s` whose degree-zero maps
have left inverses, and a quasi-isomorphism `φ : C_U(M_s) → Hom(C_{U'}(τ^*M_s), A_s)[−3]`. Its only
consumer, `Ms7E6.stageH3KilledT_riCx`, reads `φ` in degree `3` and the quasi-isomorphism only
through injectivity on `H³` (`Ms7E6.h3Killed_of_quasiIso` uses `hφ.inj 2 3 4`). Here:

* `H3InjDual C C' ψ` (definition, `Prop`): a linear map `ψ : C³ → Hom(C'⁰, R)` sends no
  non-boundary `3`-cycle of `C` to a transpose `y ∘ d⁰` (the map `ψ` need not descend to
  cohomology);
* `DualCondSplit0 P s U'` (definition, `Prop`; manuscript input, its own row, tex 2810–2820): the
  degree-zero maps of the dual local conditions `U'` have left inverses;
* `H3DualCore P s U'` (definition, `Prop`; the cited row, the cohomological form of conjugate
  Selmer duality in degrees `3` and `0` for given dual conditions `U'`): in the setting of the
  print (`P.K` without real places, `S₀ s` finite and containing the places over `2`), a map
  `ψ` from the degree-three cochains of the stage complex to the dual of the degree-zero
  cochains of `C_{U'}(τ^*M_s)` with `H3InjDual`;
* `H3DualAt P s` (definition, `Prop`; the input the consumer reads): in the same setting, local
  conditions `U'` with both `DualCondSplit0 P s U'` and `H3DualCore P s U'`;
* **`isComplex_of_neg`** (PROVED): a presentation with `k < 0` has no real place;
* **`h3InjDual_of_quasiIso`**, **`h3DualAt_of_conjDualityAt`** (PROVED): the old input gives the
  new one (`ψ := φ` in degree `3`);
* **`h3Killed_of_h3InjDual`**, **`stageH3KilledT_riCx_of_H3Dual`** (PROVED): the consumer on the
  narrowed input, by the argument of `Ms7E6.h3Killed_of_quasiIso`;
* **`h3DualAt_zero`** (PROVED): the narrowed input holds at `s = 0`;
* **`retainedH3_of_H3Dual`**, **`retainedH3_of_printsH3`**, **`retainedClaimsT_of_printsH3`**
  (PROVED): the claims of a ring instance on the narrowed input, as
  `Ms7E6.retainedClaimsT_of_prints`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Contrib.OneProof.Ms3Eq35 (StageH3KilledT tS RetainedClaimsT CentralFibreFacts)
open ZInQ.Contrib.OneProof.Ms2Retained (RetainedInstanceData RIPrints)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped PowerSeries.WithPiTopology

section Generic

universe u

variable {R : Type u} [CommRing R]

/-- **`ψ` detects the non-boundaries in degree three**: no `3`-cycle of `C` that is not a
boundary is sent by `ψ : C³ → Hom(C'⁰, R)` to a functional of the form `y ∘ d⁰` (`ψ` need not
descend to cohomology). Kind: definition (a proposition). -/
def H3InjDual (C C' : GCx R) (ψ : C.X 3 →ₗ[R] Module.Dual R (C'.X 0)) : Prop :=
  ∀ x : C.X 3, C.d 3 4 (by norm_num) x = 0 →
    ∀ y : Module.Dual R (C'.X 1), ψ x = y ∘ₗ C'.d 0 1 (by norm_num) →
      ∃ w : C.X 2, x = C.d 2 3 (by norm_num) w

/-- **A quasi-isomorphism to `Hom(C', R)[−3]` gives `H3InjDual`**, with `ψ` its degree-three
component. Kind: PROVED. -/
theorem h3InjDual_of_quasiIso {C C' : GCx R} (φ : GHom C (dualCx3 C')) (hφ : GQuasiIso φ) :
    H3InjDual C C' (φ.f 3 3 rfl) := by
  intro x hx y hy
  exact hφ.inj 2 3 4 (by norm_num) (by norm_num) x hx y hy

/-- **`c` kills `H³` of `C` from `H3InjDual`** (tex 2765–2772 with 4774–4777): if `d⁰` of `C'`
has a left inverse up to `c`, every degree-three cycle of `C` becomes a boundary after
multiplication by `c`. Kind: PROVED. -/
theorem h3Killed_of_h3InjDual {C C' : GCx R} (ψ : C.X 3 →ₗ[R] Module.Dual R (C'.X 0))
    (hψ : H3InjDual C C' ψ) (c : R) (E : C'.X 1 →ₗ[R] C'.X 0)
    (hE : E ∘ₗ C'.d 0 1 (by norm_num) = c • LinearMap.id) :
    ∀ x : C.X 3, C.d 3 4 (by norm_num) x = 0 → ∃ w : C.X 2, c • x = C.d 2 3 (by norm_num) w := by
  intro x hx
  have hy : ψ (c • x) = (ψ x ∘ₗ E) ∘ₗ C'.d 0 1 (by norm_num) := by
    rw [map_smul]
    refine LinearMap.ext fun a => ?_
    change c * ψ x a = ψ x (E (C'.d 0 1 _ a))
    rw [← LinearMap.comp_apply E, hE, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      smul_eq_mul]
  have hcx : C.d 3 4 (by norm_num) (c • x) = 0 := by rw [map_smul, hx, smul_zero]
  exact hψ (c • x) hcx _ hy

end Generic

/-- **A presentation with `k < 0` has no real place**: `r² = k < 0` has no real solution.
Kind: PROVED. -/
theorem isComplex_of_neg {ℓ : ℕ} {h k : ℤ} (P : RIPresentation ℓ h k) (hk : k < 0)
    (w : InfinitePlace P.K) : w.IsComplex := by
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hw
  have e := congrArg (InfinitePlace.embedding_of_isReal hw) P.hr
  rw [map_pow, map_intCast] at e
  have h0 := sq_nonneg (InfinitePlace.embedding_of_isReal hw P.r)
  rw [e] at h0
  have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
  linarith

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h k : ℤ} (P : RIPresentation ℓ h k)

/-- **The dual local conditions split in degree zero** (manuscript, tex 2810–2820: Kummer
conditions at `2N` transported, a full condition paired with the zero condition): the degree-zero
map of each condition of `U'` into the local complex of `τ^*M_s` has a left inverse.
Kind: definition (a statement; manuscript input, its own row). -/
def DualCondSplit0 (s : ℕ) (U' : LocalConditions (StageRing s) (GKS P.K (P.S₀ s))
      (fun v : Places P.K (P.S₀ s) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ s) v.1)
      (conjM P s)) : Prop :=
  ∀ v, ∃ r : (localCx (StageRing s) (GKS P.K (P.S₀ s))
      (fun v : Places P.K (P.S₀ s) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ s) v.1)
      (conjM P s) v).X 0 →ₗ[StageRing s] (U'.U v).X 0,
    ∀ x, r ((U'.i v).f 0 0 rfl x) = x

/-- **Conjugate Selmer duality at the stage `s` for the dual conditions `U'`, cohomological form
in degrees `3` and `0`** (manuscript Lemma `ex:arith-conjugate-duality`, tex 2761–2772,
2822–2829; printed form: duality of Selmer complexes, Nekovář, Selmer complexes, §6.2–6.3, read in
degrees `3` and `0` with the self-injective stage ring as dualizing module), in the setting of the
print: if `P.K` has no real place and `S₀ s` is finite and contains the places over `2`, there is a
linear map `ψ` from the degree-three cochains of `C_U(M_s)` to the dual of the degree-zero cochains
of `C_{U'}(τ^*M_s)` with `H3InjDual`. Kind: definition (a statement; manuscript input, the cited
row). -/
def H3DualCore (s : ℕ) (U' : LocalConditions (StageRing s) (GKS P.K (P.S₀ s))
      (fun v : Places P.K (P.S₀ s) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ s) v.1)
      (conjM P s)) : Prop :=
  (∀ w : InfinitePlace P.K, w.IsComplex) →
  (∀ v : HeightOneSpectrum (𝓞 P.K), (2 : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ s) →
  (P.S₀ s).Finite →
  ∃ ψ : (riCx P s).X 3 →ₗ[StageRing s] Module.Dual (StageRing s)
      ((selCx (selData (StageRing s) (GKS P.K (P.S₀ s))
        (fun v : Places P.K (P.S₀ s) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ s) v.1)
        (conjM P s) U')).X 0),
    H3InjDual (riCx P s) (selCx (selData (StageRing s) (GKS P.K (P.S₀ s))
        (fun v : Places P.K (P.S₀ s) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ s) v.1)
        (conjM P s) U')) ψ

/-- **Conjugate duality at the stage `s`, the input the consumer reads** (tex 2761–2772,
2810–2820, 2822–2829): in the setting of the print, dual local conditions `U'` on `τ^*M_s` at the
places of `S₀ s` with both `DualCondSplit0 P s U'` (its own row) and `H3DualCore P s U'` (the
cited row). Kind: definition (a statement; manuscript input, the pair of rows). -/
def H3DualAt (s : ℕ) : Prop :=
  (∀ w : InfinitePlace P.K, w.IsComplex) →
  (∀ v : HeightOneSpectrum (𝓞 P.K), (2 : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ s) →
  (P.S₀ s).Finite →
  ∃ U' : LocalConditions (StageRing s) (GKS P.K (P.S₀ s))
      (fun v : Places P.K (P.S₀ s) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ s) v.1)
      (conjM P s),
    DualCondSplit0 P s U' ∧ H3DualCore P s U'

/-- **The old input gives the narrowed one.** Kind: PROVED. -/
theorem h3DualAt_of_conjDualityAt (s : ℕ) (hD : ConjDualityAt P s) : H3DualAt P s := by
  intro _ _ _
  obtain ⟨U', hU', φ, hφ⟩ := hD
  exact ⟨U', hU', fun _ _ _ => ⟨φ.f 3 3 rfl, h3InjDual_of_quasiIso φ hφ⟩⟩

/-- **`t` kills `H³` of the stage complex from the narrowed duality** (tex 2765–2777 with
4774–4777), as `Ms7E6.stageH3KilledT_riCx`. Kind: PROVED. -/
theorem stageH3KilledT_riCx_of_H3Dual (s : ℕ) (hK : ∀ w : InfinitePlace P.K, w.IsComplex)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 P.K), (2 : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ s)
    (hfin : (P.S₀ s).Finite) (hD : H3DualAt P s) (hM : MovingScalarAt P s) :
    StageH3KilledT (riCx P s) := by
  obtain ⟨U', hU', hC⟩ := hD hK h2 hfin
  obtain ⟨ψ, hψ⟩ := hC hK h2 hfin
  obtain ⟨γ, hγ⟩ := hM
  unfold DualCondSplit0 at hU'
  choose r hr using hU'
  obtain ⟨E, hE⟩ := selData_h0Split U' ((P.Cc s).conj γ) (1 + tS s) 1 (tS s)
    (movingScalar_conj P s γ hγ) (by ring) r hr
  exact h3Killed_of_h3InjDual ψ hψ (tS s) E hE

/-- **The narrowed input at `s = 0`** (the zero ring). Kind: PROVED. -/
theorem h3DualAt_zero : H3DualAt P 0 :=
  h3DualAt_of_conjDualityAt P 0 (conjDualityAt_zero P)

section Retained

variable {W : WData ℓ} {r : RingInstance W} (D : RetainedInstanceData W r)

/-- **The `h3` field from the narrowed duality and the moving scalar at `U`-many stages**
(tex 2761–2777, 4774–4777). Kind: PROVED. -/
theorem retainedH3_of_H3Dual (hK : ∀ w : InfinitePlace D.P.K, w.IsComplex)
    (h2 : ∀ s, ∀ v : HeightOneSpectrum (𝓞 D.P.K), (2 : 𝓞 D.P.K) ∈ v.asIdeal → v ∈ D.P.S₀ s)
    (hfin : ∀ s, (D.P.S₀ s).Finite)
    (hD : ∀ᶠ s in (D.U : Filter ℕ), H3DualAt D.P s)
    (hM : ∀ᶠ s in (D.U : Filter ℕ), MovingScalarAt D.P s) :
    ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH3KilledT (riCx D.P s) :=
  (hD.and hM).mono fun s hs =>
    stageH3KilledT_riCx_of_H3Dual D.P s hK (h2 s) (hfin s) hs.1 hs.2

/-- **The `h3` field from the narrowed duality and the printed facts** (tex 2761–2777,
4774–4777). Kind: PROVED. -/
theorem retainedH3_of_printsH3 (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed)
    (hK : ∀ w : InfinitePlace D.P.K, w.IsComplex)
    (h2 : ∀ s, ∀ v : HeightOneSpectrum (𝓞 D.P.K), (2 : 𝓞 D.P.K) ∈ v.asIdeal → v ∈ D.P.S₀ s)
    (hfin : ∀ s, (D.P.S₀ s).Finite)
    (hD : ∀ᶠ s in (D.U : Filter ℕ), H3DualAt D.P s) :
    ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH3KilledT (riCx D.P s) :=
  retainedH3_of_H3Dual D hK h2 hfin hD (movingScalar_eventually D hN hQ)

/-- **`RetainedClaimsT` from the printed facts, the narrowed duality and the central fibre
facts** (tex 2761–2777, 4774–4777, 4927–4934), as `Ms7E6.retainedClaimsT_of_prints`.
Kind: PROVED. -/
theorem retainedClaimsT_of_printsH3 (pr : RIPrints) (hN : NOSInertiaTwoPower ℓ)
    (hQ : SqrtInertiaFixed) (hK : ∀ w : InfinitePlace D.P.K, w.IsComplex)
    (h2 : ∀ s, ∀ v : HeightOneSpectrum (𝓞 D.P.K), (2 : 𝓞 D.P.K) ∈ v.asIdeal → v ∈ D.P.S₀ s)
    (hfin : ∀ s, (D.P.S₀ s).Finite) (hD : ∀ᶠ s in (D.U : Filter ℕ), H3DualAt D.P s)
    (hc : CentralFibreFacts (limitModel (D.stageModel pr) D.U)) : RetainedClaimsT pr D where
  h0 := retainedH0_of_prints D hN hQ
  h3 := retainedH3_of_printsH3 D hN hQ hK h2 hfin hD
  central := hc

end Retained

end ZInQ.Contrib.OneProof.Ms7Mx.E6
