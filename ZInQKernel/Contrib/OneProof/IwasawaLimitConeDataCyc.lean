import ZInQKernel.Contrib.OneProof.IwasawaLimitConeData
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycFrob

/-!
# Lane L3, edition 5: `K16ConeData.ofEtale` with the cyclotomic cones

`K16ConeData.ofEtaleCyc` instantiates `K16ConeData.ofEtale` (edition 4) with, at each deleted odd
place `q`,
* `Wq q = Λ ⊗[ℤ₂] W_q` for a finite free `ℤ₂`-module `W_q` with basis `b q`;
* `ψ q = cycCone (Fr q) (σ q) = 1 - σ_q⁻¹ • Fr_q`;
* the levels `V q n = cycConeLevel (κι q) n` with transitions `cycConeTrans`, level cones
  `cycConeN (b q) (Fr q) (σ q) n`, finiteness `cycConeLevel_finite`;
* `κ q = cycKappa (b q)` with `hκ = cycKappa_cone (b q) (Fr q) (σ q)`.

What remains as input: the per-place data (`W_q`, `b q`, `Fr q`, `σ q`), `hφ` (for a rank-2 place
at `σ_q = cycFrobUnit q hq`, `cycFrob_hφ` gives it), and the finite-level identifications (a).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16Finiteness ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Manuscript.RC.Even

variable (K : Type) [Field K] [NumberField K] (M : ℕ) {X : ℕ → EtaleAb (k16U K M)}
  {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, cycLevel n →+* End (X n)}
  (hc : IsCompatAction cycTransition X τ act)

/-- **`K16ConeData.ofEtale` with the cyclotomic cones.** -/
def K16ConeData.ofEtaleCyc (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (κι : ι → Type) [∀ q, Fintype (κι q)]
    [∀ q, DecidableEq (κι q)] (Wb : ι → Type) [∀ q, AddCommGroup (Wb q)]
    [∀ q, Module ℤ_[2] (Wb q)] [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    (b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)) (Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q)
    (σ : ι → cycIwasawaRingˣ)
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      ∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      piTrans (P := fun q n => LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
        (fun q => kerTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
          (cycConeN_isSeqHom (b q) (Fr q) (σ q))) n (eOne (n + 1) x))
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
      ∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      piTrans (P := fun q n => cokFam (cycConeN (b q) (Fr q) (σ q)) n)
        (fun q => cokTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
          (cycConeN_isSeqHom (b q) (Fr q) (σ q))) n (eTwo (n + 1) x)) :
    K16ConeData R :=
  K16ConeData.ofEtale K M hc hL hM hloc R (fun q => TensorProduct ℤ_[2] cycIwasawaRing (Wb q))
    (fun q => cycCone (Fr q) (σ q)) hφ (fun q => cycConeLevel (κι q))
    (fun q => cycConeTrans (κι q)) (fun q => cycConeN (b q) (Fr q) (σ q))
    (fun q => cycConeN_isSeqHom (b q) (Fr q) (σ q)) (fun _ n => cycConeLevel_finite n)
    (fun q => cycKappa (b q)) (fun q => cycKappa_cone (b q) (Fr q) (σ q)) eOne heOne eTwo heTwo

end ZInQ.Manuscript.RC.Even
