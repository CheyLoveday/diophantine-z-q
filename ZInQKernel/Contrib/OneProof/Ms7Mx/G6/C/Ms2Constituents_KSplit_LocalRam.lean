import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.LocalRam
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_Integral

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.LocalRam` (generated): its declarations over the central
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
open Matrix
section Ram

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSourceNC C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocksNC G D.m₂ p)
include Hd in
theorem p_ne_twoNC (hp : p.Prime) : p ≠ 2 := by
  rintro rfl
  exact Hd.p_sq (by rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; exact dvd_mul_right 4 _)

theorem dvd_div_pNC {a : ℕ} (hp : p.Prime) (ha : a ∣ 4 * Hd.N) (hpa : ¬ p ∣ a) :
    a ∣ 4 * Hd.N / p := by
  refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)) ?_
  rw [Nat.mul_div_cancel' Hd.p_dvd]; exact ha

/-- **The character of `θ B` and `θ Θ_{p}` is quadratic at `p`** (PROVED). -/
theorem chiB_quadNC (hp : p.Prime) (u : (ZMod (4 * Hd.N))ˣ)
    (hu : ((u : ZMod (4 * Hd.N)).cast : ZMod (4 * Hd.N / p)) = 1) :
    chiBNC D G Hd u = (jacobiSym ((u : ZMod (4 * Hd.N)).val : ℤ) p : ℂ) := by
  have hd := dvd_div_pNC D G Hd hp Hd.hN₁ Hd.p_N₁
  have h1 : ((u : ZMod (4 * Hd.N)).cast : ZMod (4 * Hd.N₁)) = 1 := by
    rw [← cast_cast_of_dvd hd (Nat.div_dvd_of_dvd Hd.p_dvd), hu]
    exact map_one (ZMod.castHom hd (ZMod (4 * Hd.N₁)))
  rw [chiBNC, MulChar.coeToFun_mul, Pi.mul_apply, Hd.κ_quad u hu, HalfIntegralBlocksNC.ψ₁,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, h1, map_one, one_mul]

/-- **The ramified constituents at the fresh prime** (PROVED). -/
theorem ram_of_ctxNC (hp : p.Prime) (x : ALLIndex (4 * Hd.N) (chiBNC D G Hd) ⊕
    EisKey (4 * Hd.N) (chiBNC D G Hd)) :
    (p ∣ GDatum.cond (GDatum.forget x) ∧ ¬ p ∣ GDatum.deg (GDatum.forget x)) ∧
      ZInQ.Manuscript.RC.EvenDensity.BridgeB.LineLocal
        (constituentOf h hI D.T₂ (GDatum.forget x)).ρ p
        (ofC (lamQ p (GDatum.forget x))) :=
  ram_of_ctx_gen D h hI hp (p_ne_twoNC D G Hd hp) x Hd.p_dvd Hd.p_sq (chiB_quadNC D G Hd hp)

end Ram

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
