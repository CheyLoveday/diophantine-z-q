import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSBridge
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituent
import ZInQKernel.Contrib.OneProof.K16KatoLatticeBC

/-!
# The uniform period datum: the universal `L_S` reading and the lattice transport

The nodes of App E are parametric in one `KatoPeriodDatum W` (`K16KatoPeriodDatum`), held once by the
uniform datum `K : EllKatoUniform` (field `K.Pd`). This file states the facts that live at that level.

* `KatoLSReadingPd Pd S D χ`: Kato's `L_S(f, χ, 1)` reading (`KatoLSReading`, §6.2 p. 161) for the
  period datum's `LS`; `katoLSReading_of_pd` (PROVED, by definition): it is `KatoLSReading` of every node
  `Zl.toZetaDataWith zl` over `Pd`.
* `EllKatoUniform.KatoLSReadingAll K`: the universal reading `∀ D [NeZero D] χ, KatoLSReadingPd K.Pd
  (prime(2DN)) D χ` at the level of `K`; `EllKatoUniform.katoLSReading_of_all` (PROVED): each constituent's
  reading at its own `(D, χ)` is an instance.
* `KatoLattice.baseChangeEquiv Λ : ℚ₂ ⊗_{ℤ₂} Λ.L ≃ₗ[ℚ₂] W.V` (PROVED; now in `K16KatoLatticeBC`, imported here): a
  Galois-stable lattice spans `W.V` freely after inverting `2`, so data stated on the uniform `W.V` (such as the
  stage-1 comparison of `S(f)` with `Fil⁰ D_dR(W.V(1))`) transport to every node's lattice.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.KatoLS

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}

/-- **Kato's `L_S(f, χ, 1)` reading for the period datum** (the body of `KatoLSReading`, at `Pd.LS`). -/
def KatoLSReadingPd (Pd : KatoPeriodDatum W) (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D) :
    Prop :=
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    (∀ s : ℂ, 3 / 2 < s.re →
      LSeriesHasSum (katoLSCoeff W S χ) s (G s) ∧
      HasProd (fun ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ∉ S} => katoLSFactor W χ s ℓ) (G s)) ∧
    Pd.LS S D χ = G 1

/-- **The datum's reading is the reading of every node over it** (PROVED, by definition). -/
theorem katoLSReading_of_pd {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W} (Zl : KatoZetaDataLoc W M Pd)
    (zl : Zl.ZlocCoord) {S : Finset ℕ} {D : ℕ} {χ : DirichletCharacter ℂ D}
    (h : KatoLSReadingPd Pd S D χ) : KatoLSReading (Zl.toZetaDataWith zl) S D χ :=
  h

end ZInQ.Manuscript.RC.KatoSupport


namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even.KatoLS ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.CloudB3RC53

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **The universal `L_S` reading at the level of `K`**: for every level `D` and character `χ` mod `D`,
Kato's reading of `L_{prime(2DN)}(f, χ, 1)` for the uniform period datum. -/
def EllKatoUniform.KatoLSReadingAll (K : EllKatoUniform ℓ N hℓ hNp L cE) : Prop :=
  ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D),
    KatoLSReadingPd K.Pd (2 * D * K.W.N).primeFactors D χ

/-- **Each node's reading is an instance of the universal one** (PROVED). -/
theorem EllKatoUniform.katoLSReading_of_all (K : EllKatoUniform ℓ N hℓ hNp L cE)
    (h : K.KatoLSReadingAll) {M : ℕ} [NeZero M] (Zl : KatoZetaDataLoc K.W M K.Pd) (zl : Zl.ZlocCoord)
    (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D) :
    KatoLSReading (Zl.toZetaDataWith zl) (2 * D * K.W.N).primeFactors D χ :=
  katoLSReading_of_pd Zl zl (h D χ)

end ZInQ.Manuscript.RC.Even.ExpStar
