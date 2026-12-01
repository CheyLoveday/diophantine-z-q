import ZInQKernel.Contrib.OneProof.Ms2Retained.FamShape

/-!
# Retained stage models of the family stage complexes (Lemma 9.1 at the family level)

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451; at the family
level tex 4444–4448: "For one fixed active support and binary family, retain a tuple whose model
ranks are bounded over the finite coefficient stages") and tex 5394–5398 ("Let `C` be the
retained finite free family model").

The family stage complexes `famCxU P s … T` over `(StageRing s)[G]` have free terms
(`FamFree.lean`) and, through the sign specialisation `famCx ⊗_x A_s ≅ stagedCx P s T`, the
residual cohomology of the address complexes `stagedCx P s T` (the comparison `FamResidualCmp`
below). The address complexes have retained models of one rank tuple on a `U`-large set
(`exists_minimal_retainedModels_of_bound` with the pinned bounds). Hence:

* `FamResidualCmp P sq hsq hsq0 hfix T` (definition): at every positive stage `(StageRing s)[G]` is
  local with nilpotent maximal ideal and the residual cohomology of `famCxU P s … T` is finite with
  the residual ranks of `stagedCx P s T`;
* **`exists_famCxU_retained`** (PROVED from the prints and the comparison): one rank tuple `r`, a
  `U`-large set of positive stages, and at each of its stages a retained model of
  `famCxU P s … T` of ranks `r`;
* **`exists_famCxU_source`** (PROVED from the prints, the comparison, the Euler characteristic and
  the budget of the full-condition shape): a retained family source whose complexes are the
  family stage complexes (`IsFamCxUSource`), with any given cycles and closed functionals.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)
open ZInQ.Contrib.OneProof.MsFamilySelmer (famCxU SquaresFixedAbove2N)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (P : StagedPresentation C D F x Ψ)
  (sq : ∀ i, F.Q → CoefModules.KS C.K (P.S₀ i))
  (hsq : ∀ i (q : F.Q), sq i q ^ 2 =
    algebraMap C.K (CoefModules.KS C.K (P.S₀ i)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq0 : ∀ i (q : F.Q), sq i q ≠ 0) (hfix : ∀ i, SquaresFixedAbove2N P i (sq i))
  (T : Finset P.ι)

/-- **The residual comparison of the family stage complexes with the address complexes**
(tex 3430–3440, 4391–4414): at every positive stage the family stage ring is local with nilpotent
maximal ideal, and the residual cohomology of `famCxU P s … T` is finite with the residual ranks of
`stagedCx P s T` in every degree. Kind: definition (a proposition). -/
def FamResidualCmp [∀ s, DecidableEq (Places C.K (P.S₀ s))] : Prop :=
  ∀ s, 0 < s → ∃ _ : IsLocalRing (FamRing s F.b),
    IsNilpotent (maximalIdeal (FamRing s F.b)) ∧ ∀ n : ℤ,
      Module.Finite (ResidueField (FamRing s F.b))
          (residualCohomologyAt (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T) n) ∧
        Module.finrank (ResidueField (FamRing s F.b))
          (residualCohomologyAt (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T) n) =
        resRk (fun s => stagedCx P s T) s n

variable [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **Retained models of the family stage complexes** (Lemma `ex:limits-inner-limit` at the
family level, tex 4391–4451): with the support pinned, finitely many chain indices, distinct chain
places, `k < 0` and the residual comparison, for a nonprincipal ultrafilter `U` there are one rank
tuple `r` and a `U`-large set `G'` of positive stages on which the residual ranks of
`stagedCx P s T` are `r`, with a retained model of `famCxU P s … T` of ranks `r` at every
`s ∈ G'`. Kind: PROVED from the prints and the comparison. -/
theorem exists_famCxU_retained (pr : RIPrints) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (hcmp : FamResidualCmp P sq hsq hsq0 hfix T)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ (r : Fin 4 → ℕ) (G' : Set ℕ), (∀ s ∈ G', 0 < s) ∧ (∀ᶠ s in (U : Filter ℕ), s ∈ G') ∧
      (∀ s ∈ G', ∀ j : Fin 4, resRk (fun s => stagedCx P s T) s ((j : ℕ) : ℤ) = r j) ∧
      Nonempty (∀ s (_ : s ∈ G'), RetainedModel (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T)
        (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))) := by
  have hpos : ∀ s ∈ {s : ℕ | 0 < s}, 0 < s := fun s hs => hs
  have hG : ∀ᶠ s in (U : Filter ℕ), s ∈ {s : ℕ | 0 < s} := by
    have : ({0}ᶜ : Set ℕ) ∈ (U : Filter ℕ) := hU (Set.finite_singleton 0).compl_mem_cofinite
    filter_upwards [this] with s hs
    exact Nat.pos_of_ne_zero hs
  have hK2 : Module.finrank ℚ C.K = 2 := staged_finrank_eq_two P hk0
  have hcmpT := stagedRelaxedComparison_of_injective P hpl T
  obtain ⟨B, hB⟩ := stagedResidualBound_of_pinned_all P pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd
    pr.hloc pr.hglob hpl hk0 hpin T {s : ℕ | 0 < s}
  have hout : ∀ s, 0 < s → ∀ n : ℤ, n < 0 ∨ 3 < n →
      resRk (fun s => stagedCx P s T) s n = 0 := by
    intro s hs n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hs
    rw [Nat.zero_add] at hs ⊢
    have hSfin := (ncard_S_le_of_pinned P hK2 hpin (j + 1)).2
    rw [hcmpT j n]
    exact stagedRefT_range P pr.h410 pr.hlcd hk0 (j + 1) j T hSfin n hn
  obtain ⟨r, G', hG'G, hG', hrk, -⟩ := exists_minimal_retainedModels_of_bound
    (fun s => stagedCx P s T) {s : ℕ | 0 < s} U hpos hG
    (fun s _ _ m => KummerFree.stagedCx_flat_of_pinned P hpin s T m)
    (fun s _ _ m => stagedCx_finite_of_pinned P pr.hloc pr.hglob pr.hlcd hpl hk0 hpin s T m)
    (fun s hs => ⟨hout s hs (-1) (Or.inl (by norm_num)), hout s hs 4 (Or.inr (by norm_num))⟩) hB
  have hne : ∀ s ∈ G', Nonempty (RetainedModel (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T)
      (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))) := by
    intro s hs
    have hs0 : 0 < s := hG'G hs
    have : NeZero s := ⟨hs0.ne'⟩
    obtain ⟨hloc, hnil, hres⟩ := hcmp s hs0
    have hflat : ∀ n, Module.Flat (FamRing s F.b)
        ((famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T).X n) := fun n =>
      famCxU_flat_of_pinned P hpin s hnil (sq s) (hsq s) (hsq0 s) (hfix s) T n
    have hr : ∀ j : Fin 4, Module.finrank (ResidueField (FamRing s F.b))
        (residualCohomologyAt (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T) ((j : ℕ) : ℤ)) =
          r j := fun j => ((hres _).2).trans (hrk s hs j)
    exact nonempty_retainedModel_of_residual hnil _ (fun n => (hres n).1)
      (((hres (-1)).2).trans (hout s hs0 (-1) (Or.inl (by norm_num))))
      (((hres 4).2).trans (hout s hs0 4 (Or.inr (by norm_num)))) r
      (by simpa using hr 0) (by simpa using hr 1) (by simpa using hr 2) (by simpa using hr 3)
  exact ⟨r, G', fun s hs => hG'G hs, hG', hrk, ⟨fun s hs => (hne s hs).some⟩⟩

/-- **A retained family source from the family stage complexes** (tex 4391–4451, 5394–5430): with
the hypotheses of `exists_famCxU_retained`, the Euler characteristic of the address complexes
(`heul`; at `T = ∅` this is `StartShape.staged_heul`), and the budget of the full-condition shape
(`hbud`: `h⁰ + 1 + |N| ≤ h¹` on a `U`-large set; tex 5394–5430), for any cycles `x` and closed
functionals `λ` of the family stage complexes there is a retained family source whose complexes are
the family stage complexes, with these cycles and functionals and a `U`-large set of stages.
Kind: PROVED from the prints, the comparison, `heul` and `hbud`. -/
theorem exists_famCxU_source (pr : RIPrints) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (hcmp : FamResidualCmp P sq hsq hsq0 hfix T)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (N : Type) [Fintype N] [DecidableEq N]
    (heul : ∀ s, resRk (fun s => stagedCx P s T) s 0 + resRk (fun s => stagedCx P s T) s 2 =
      resRk (fun s => stagedCx P s T) s 1 + resRk (fun s => stagedCx P s T) s 3)
    (hbud : ∀ᶠ s in (U : Filter ℕ), resRk (fun s => stagedCx P s T) s 0 + 1 + Fintype.card N ≤
      resRk (fun s => stagedCx P s T) s 1)
    (z : ∀ i, ((famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).X 1 : Type))
    (hz : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).d 1 2 (by norm_num) (z i) = 0)
    (lam : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).X 2 →ₗ[FamRing i F.b]
      FamRing i F.b)
    (hlam : ∀ i, lam i ∘ₗ (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).d 1 2 rfl = 0) :
    ∃ src : RetainedFamilySource F.b N, IsFamCxUSource (C := C) (D := D) src ∧
      (∀ᶠ s in (U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) := by
  obtain ⟨r, G', hpos, hG', hrk, ⟨RM⟩⟩ := exists_famCxU_retained P sq hsq hsq0 hfix T pr hpl hk0
    hpin hcmp U hU
  obtain ⟨s, hsG, hsb⟩ := (hG'.and hbud).exists
  have h0 := hrk s hsG 0
  have h1 := hrk s hsG 1
  have h2 := hrk s hsG 2
  have h3 := hrk s hsG 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h0 h1 h2 h3
  have h3' : resRk (fun s => stagedCx P s T) s 3 = r 3 := h3
  have he := heul s
  have hN : r 0 + 1 + Fintype.card N ≤ r 1 := by omega
  have hE : r 1 + r 3 = r 0 + r 2 := by omega
  refine ⟨{ X := fun i => famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T
            G := G'
            m0 := r 0
            m1 := shapeM1 r (Fintype.card N)
            m2 := r 3
            RM := fun i hi => adaptOfRetained r N hN hE (RM i hi)
            x := z
            hx := hz
            lam := lam
            hlam := hlam }, ⟨x, Ψ, P, sq, hsq, hsq0, hfix, T, fun _ => rfl⟩, hG', hpos⟩

end ZInQ.Contrib.OneProof.Ms2Retained

namespace ZInQ.Contrib.OneProof.Ms2Retained

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)
open ZInQ.Contrib.OneProof.MsFamilySelmer (famCxU SquaresFixedAbove2N)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (P : StagedPresentation C D F x Ψ)
  (sq : ∀ i, F.Q → CoefModules.KS C.K (P.S₀ i))
  (hsq : ∀ i (q : F.Q), sq i q ^ 2 =
    algebraMap C.K (CoefModules.KS C.K (P.S₀ i)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq0 : ∀ i (q : F.Q), sq i q ≠ 0) (hfix : ∀ i, SquaresFixedAbove2N P i (sq i))
  [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The source at the support `∅`, with the Euler characteristic discharged** (tex 4519–4575):
`StartShape.staged_heul` with the residual Kummer count from Silverman VII.6.3. The remaining
inputs are the residual comparison and the budget `hbud`. Kind: PROVED from the prints, the
comparison and `hbud`. -/
theorem exists_famCxU_source_empty (pr : RIPrints) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (hcmp : FamResidualCmp P sq hsq hsq0 hfix ∅)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (N : Type) [Fintype N] [DecidableEq N]
    (hbud : ∀ᶠ s in (U : Filter ℕ), resRk (fun s => stagedCx P s ∅) s 0 + 1 + Fintype.card N ≤
      resRk (fun s => stagedCx P s ∅) s 1)
    (z : ∀ i, ((famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).X 1 : Type))
    (hz : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).d 1 2 (by norm_num) (z i) = 0)
    (lam : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).X 2 →ₗ[FamRing i F.b]
      FamRing i F.b)
    (hlam : ∀ i, lam i ∘ₗ (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).d 1 2 rfl = 0) :
    ∃ src : RetainedFamilySource F.b N, IsFamCxUSource (C := C) (D := D) src ∧
      (∀ᶠ s in (U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) :=
  exists_famCxU_source P sq hsq hsq0 hfix ∅ pr hpl hk0 hpin hcmp U hU N
    (fun s => StartShape.staged_heul P pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd pr.hloc pr.hglob hpl
      hk0 hpin (MattuckCount.stagedKummerResidualCount_of_silverman pr.hS P) s)
    hbud z hz lam hlam

end ZInQ.Contrib.OneProof.Ms2Retained
