import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Det
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_Core

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Det` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic PrintsArith O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even _root_.ZInQ.Manuscript.RC.KSplit KSplitSeed
open KsplitHpacket
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
section Det

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSourceNC C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocksNC G D.m₂ p)
/-- **The determinant of a constituent of a decomposition** (PROVED): for a decomposition at
level `4N` and character `χ`, every constituent `i` occurring in it has
`det ρ_i(g) = cyc₂(g) · χ(g)` on all of `G_ℚ`. -/
theorem det_rho_eqNC {M : ℕ} [NeZero M] (hM : M ∣ 4 * Hd.N) {χ : DirichletCharacter ℂ M}
    (x : ALLIndex M χ ⊕ EisKey M χ) (i : IdxNC D G h Hd)
    (hi : GDatum.forget x = i.1) (g : GalQ) :
    (↑(rhoMNC D G h hI Hd i g) : Matrix (Fin 2) (Fin 2) CoefC).det =
      (weightTwist (jZ hI) g : CoefC) * (dirichletGalois (χ.ringHomComp ofC) g : CoefC) := by
  let avoid := avoidMNC D G h hI Hd ∪ (2 * (4 * Hd.N) * D.m₂).primeFactors
  have hm0 : 2 * (4 * Hd.N) * D.m₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (by norm_num) (NeZero.ne _)))
      D.m₂_pos.ne'
  refine congrFun (eq_of_frobenius
    (fun g => (↑(rhoMNC D G h hI Hd i g) : Matrix (Fin 2) (Fin 2) CoefC).det)
    (fun g => (weightTwist (jZ hI) g : CoefC) * (dirichletGalois (χ.ringHomComp ofC) g : CoefC))
    (Continuous.matrix_det (constituentOf h hI D.T₂ i.1).cont)
    ((continuous_weightTwist hI).mul (continuous_dirichletGalois _)) avoid ?_) g
  intro σ q hq hqa hσ
  have hq1 : q ∉ avoidMNC D G h hI Hd := fun hm => hqa (Finset.mem_union_left _ hm)
  have hq2 : ¬ q ∣ 2 * (4 * Hd.N) * D.m₂ := fun hd =>
    hqa (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hm0⟩))
  have hqtwo : q ≠ 2 := fun e => hq2 (by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
  have hqN : q.Coprime M := (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
    hq2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hd hM) 2) _)
  have hqm : q.Coprime D.m₂ := (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
    hq2 (dvd_mul_of_dvd_right hd _)
  have hgood : D.T₂.Good q := ⟨hq, hqm⟩
  have hql : q ∉ (constituentOf h hI D.T₂ i.1).level := fun hm =>
    hq1 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hm⟩)
  have hdet := (constituentOf h hI D.T₂ i.1).det q hgood hql σ hσ
  change (↑((constituentOf h hI D.T₂ i.1).ρ σ) : Matrix (Fin 2) (Fin 2) CoefC).det = _
  rw [hdet, (constituentOf_spec h hI D.T₂ i.1).2.1 q hq, ← hi, datumChar_forget x hqN,
    weightTwist_frobAt hI hq hqtwo hσ, dirichletGalois_frob _ hq hqN hσ, MulChar.ringHomComp_apply]

/-- **The Galois character of `κ` is the sign on `√p`** (PROVED by density from `κ(q) = (p/q)`). -/
theorem dirichletGalois_kappaNC [Fact p.Prime] (g : GalQ) :
    (dirichletGalois (Hd.κ.ringHomComp ofC) g : CoefC) = positivePrimeSign CoefC p g := by
  have hm0 : 4 * Hd.N * p * 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Hd.neN.ne)
      (Fact.out : p.Prime).ne_zero) two_ne_zero
  refine congrFun (eq_of_frobenius (fun g => (dirichletGalois (Hd.κ.ringHomComp ofC) g : CoefC))
    (fun g => positivePrimeSign CoefC p g) (continuous_dirichletGalois _)
    (continuous_positivePrimeSign p) (4 * Hd.N * p * 2).primeFactors ?_) g
  intro σ q hq hqa hσ
  have hnd : ¬ q ∣ 4 * Hd.N * p * 2 := fun hd => hqa (Nat.mem_primeFactors.2 ⟨hq, hd, hm0⟩)
  have hq2 : q ≠ 2 := fun e => hnd (by rw [e]; exact dvd_mul_left 2 _)
  have hqd : ¬ q ∣ 4 * Hd.N * p := fun hd => hnd (dvd_mul_of_dvd_left hd 2)
  have hqN : q.Coprime (4 * Hd.N) := (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
    hqd (dvd_mul_of_dvd_left hd p)
  have hqp : ¬ (q : ℤ) ∣ (p : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun hd => hqd (dvd_mul_of_dvd_right hd _)
  have : Fact q.Prime := ⟨hq⟩
  change (dirichletGalois (Hd.κ.ringHomComp ofC) σ : CoefC) = positivePrimeSign CoefC p σ
  rw [dirichletGalois_frob _ hq hqN hσ, MulChar.ringHomComp_apply, Hd.κ_frob q hq hq2 hqd,
    positivePrimeSign_at_frob hq2 hqp hσ]
  rfl

/-- The raised character agrees with `ψ₀` at the primes prime to `4N` (PROVED). -/
theorem psi1_eqNC {q : ℕ} (hq : q.Coprime (4 * Hd.N)) :
    Hd.ψ₁ (q : ZMod (4 * Hd.N)) = Hd.ψ₀ (q : ZMod (4 * Hd.N₁)) := by
  rw [← ZMod.coe_unitOfCoprime q hq, HalfIntegralBlocksNC.ψ₁,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast Hd.hN₁]

/-- The Galois characters of `ψ₁` and `ψ₀` agree (PROVED by density). -/
theorem dirichletGalois_psi1NC (g : GalQ) :
    (dirichletGalois (Hd.ψ₁.ringHomComp ofC) g : CoefC) =
      (dirichletGalois (Hd.ψ₀.ringHomComp ofC) g : CoefC) := by
  refine congrFun (eq_of_frobenius (fun g => (dirichletGalois (Hd.ψ₁.ringHomComp ofC) g : CoefC))
    (fun g => (dirichletGalois (Hd.ψ₀.ringHomComp ofC) g : CoefC)) (continuous_dirichletGalois _)
    (continuous_dirichletGalois _) (4 * Hd.N).primeFactors ?_) g
  intro σ q hq hqa hσ
  have hqN : q.Coprime (4 * Hd.N) := (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
    hqa (Nat.mem_primeFactors.2 ⟨hq, hd, NeZero.ne _⟩)
  rw [dirichletGalois_frob _ hq hqN hσ, dirichletGalois_frob _ hq
    (Nat.Coprime.coprime_dvd_right Hd.hN₁ hqN) hσ, MulChar.ringHomComp_apply,
    MulChar.ringHomComp_apply, psi1_eqNC D G Hd hqN]

end Det

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
