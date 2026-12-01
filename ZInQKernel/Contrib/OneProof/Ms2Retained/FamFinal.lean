import ZInQKernel.Contrib.OneProof.Ms2Retained.FamRetained
import ZInQKernel.Contrib.OneProof.Ms2Retained.FamResidual

/-!
# Lemma 9.1 for the family stage complexes, with the residual comparison discharged

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451, at the family level
tex 4444–4448, 5394–5398) and the specialisation of the family data (tex 3430–3440).

* **`famResidualCmp`** (PROVED from the prints): `FamResidualCmp P sq hsq hsq0 hfix T`, from the
  local ring `(StageRing s)[G]` (`famRing_isLocalRing`, `famRing_isNilpotent_maximalIdeal`) and the
  comparison along the sign specialisation (`famCxU_finite`, `famCxU_finrank_eq`);
* **`exists_famCxU_retained'`** (PROVED from the prints): retained models of the family stage
  complexes of one rank tuple on a `U`-large set of positive stages;
* **`exists_famCxU_source'`** (PROVED from the prints, the Euler characteristic `heul` and the
  budget `hbud`) and **`exists_famCxU_source_empty'`** (PROVED from the prints and `hbud`): a
  retained family source whose complexes are the family stage complexes.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open Filter IsLocalRing NumberField IsDedekindDomain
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
  (T : Finset P.ι) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The residual comparison holds** (tex 3430–3440, 4391–4414). Kind: PROVED from the prints. -/
theorem famResidualCmp (pr : RIPrints) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁) :
    FamResidualCmp P sq hsq hsq0 hfix T := by
  intro s hs
  have : NeZero s := ⟨hs.ne'⟩
  refine ⟨inferInstance, famRing_isNilpotent_maximalIdeal s F.b, fun n => ⟨?_, ?_⟩⟩
  · exact famCxU_finite P pr.hloc pr.hglob pr.hlcd hpl hk0 hpin s (sq s) (hsq s) (hsq0 s)
      (hfix s) T n
  · rw [resRk_eq]
    exact famCxU_finrank_eq P s (sq s) (hsq s) (hsq0 s) (hfix s) T n

/-- **Retained models of the family stage complexes** (Lemma `ex:limits-inner-limit` at the
family level, tex 4391–4451, 4444–4448). Kind: PROVED from the prints. -/
theorem exists_famCxU_retained' (pr : RIPrints) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ (r : Fin 4 → ℕ) (G' : Set ℕ), (∀ s ∈ G', 0 < s) ∧ (∀ᶠ s in (U : Filter ℕ), s ∈ G') ∧
      (∀ s ∈ G', ∀ j : Fin 4, resRk (fun s => stagedCx P s T) s ((j : ℕ) : ℤ) = r j) ∧
      Nonempty (∀ s (_ : s ∈ G'), RetainedModel (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T)
        (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))) :=
  exists_famCxU_retained P sq hsq hsq0 hfix T pr hpl hk0 hpin
    (famResidualCmp P sq hsq hsq0 hfix T pr hpl hk0 hpin) U hU

/-- **A retained family source from the family stage complexes** (tex 4391–4451, 5394–5430),
with the residual comparison discharged; the inputs are the Euler characteristic `heul` of the
address complexes and the budget `hbud` of the full-condition shape. Kind: PROVED from the prints,
`heul` and `hbud`. -/
theorem exists_famCxU_source' (pr : RIPrints) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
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
      (∀ᶠ s in (U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) :=
  exists_famCxU_source P sq hsq hsq0 hfix T pr hpl hk0 hpin
    (famResidualCmp P sq hsq hsq0 hfix T pr hpl hk0 hpin) U hU N heul hbud z hz lam hlam

/-- **The source at the support `∅`** (tex 4391–4451, 4519–4575): the only remaining input is the
budget `hbud`. Kind: PROVED from the prints and `hbud`. -/
theorem exists_famCxU_source_empty' (pr : RIPrints) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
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
  exists_famCxU_source_empty P sq hsq hsq0 hfix pr hpl hk0 hpin
    (famResidualCmp P sq hsq hsq0 hfix ∅ pr hpl hk0 hpin) U hU N hbud z hz lam hlam

end ZInQ.Contrib.OneProof.Ms2Retained
