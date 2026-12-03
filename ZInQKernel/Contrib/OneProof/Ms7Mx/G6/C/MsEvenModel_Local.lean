import ZInQKernel.Contrib.OneProof.MsEvenModel.Local
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsEvenModel_Assemble

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsEvenModel.Local` (generated): its declarations over the central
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

noncomputable section
namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.PrintsArith
open NumberField Matrix
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSourceNC L hk S} {V : Place F}
  {H : PhaseScalarsAtNC G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
/-- **The manuscript's local structure at the added primes** (tex 9754–9873; kinds in the module
docstring). -/
structure MsLocalDataNC (M : MsCoordDataNC D G V H hS hlow) where
  ram : Finset ℕ → ℕ → Set M.sys.I
  Up : Finset ℕ → ℕ → (M.sys.I → M.K) →ₗ[M.K] (M.sys.I → M.K)
  /-- the operator acts on the span of the constituents of `U` -/
  Up_supp : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ v ∈ supp (M.sU U : Set M.sys.I),
    Up U p v ∈ supp (M.sU U : Set M.sys.I)
  /-- the Fourier normalization of `U_p^{(2)}` at coefficient one on the actual sum -/
  Up_one : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ v ∈ supp (M.sU U : Set M.sys.I),
    M.sys.Φ (M.sU U) (Up U p v) 1 = M.sys.Φ (M.sU U) v p
  /-- the ramified part of the actual sum is invariant -/
  Up_ram : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ v : M.sys.I → M.K,
    (∀ i, i ∉ (M.sU U : Set M.sys.I) ∩ ram U p → v i = 0) →
      ∀ i, i ∉ (M.sU U : Set M.sys.I) ∩ ram U p → Up U p v i = 0
  /-- the old blocks have level prime to `p` -/
  old : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I), i ∉ ram U p →
    p ∉ M.sys.level i
  /-- the ramified eigenline -/
  line : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I) ∩ ram U p,
    ∃ lam : M.K, (∀ v ∈ supp (M.sU U : Set M.sys.I), Up U p v i = lam * v i) ∧
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((p : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ,
        bitChar p τ = Multiplicative.ofAdd 1 → ∀ φ : GalQ, IsArithFrobAt ℤ φ Q →
        ∃ (b : GL (Fin 2) M.K) (mu : M.K),
          (↑(b * M.sys.ρ i τ * b⁻¹) : Matrix (Fin 2) (Fin 2) M.K) = diagonal ![1, -1] ∧
          (↑(b * M.sys.ρ i φ * b⁻¹) : Matrix (Fin 2) (Fin 2) M.K) = diagonal ![lam, mu]

namespace MsLocalDataNC

variable {M : MsCoordDataNC D G V H hS hlow} (Lc : MsLocalDataNC M)
/-- **The local blocks at `(U, p)`** (PROVED, definition). -/
def blocks (B : ℕ) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) {p : ℕ} (hpU : p ∈ U)
    (P : LocalPair p) : LocalBlocks (M.evenCoords B).model U P where
  active := (M.sU U : Set M.sys.I)
  ramified := Lc.ram U p
  Up := Lc.Up U p
  supported := fun i hi => by
    change M.sys.formAt M.vF U i = 0
    have h := EigenSystem.formAt_supp (R := M.RU) M.generators M.vF_mem U
    rw [M.sAt_eq hU] at h
    exact h i hi
  preserves_ramified := Lc.Up_ram U hU p hpU
  old := fun i hi hr => by
    have hp := hU p hpU
    exact M.sys.unram i p hp (Lc.old U hU p hpU i hi hr) P.Q P.maximal P.above P.τ P.inertia
  newLine := fun i hi => by
    obtain ⟨lam, hUp, hloc⟩ := Lc.line U hU p hpU i hi
    obtain ⟨b, mu, hτ, hφ⟩ := hloc P.Q P.maximal P.above P.τ P.inertia P.flip P.φ P.frob
    exact ⟨b, lam, mu, hτ, hφ, fun v hv => hUp v hv⟩

/-- **`U_p^{(2)}` at coefficient one** on the local blocks (PROVED from `Up_one`). -/
theorem upAtOne (B : ℕ) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) {p : ℕ} (hpU : p ∈ U)
    (P : LocalPair p) (hp : p ≠ 0) : (M.evenCoords B).A.UpAtOne (Lc.blocks B U hU hpU P) hp := by
  intro v hv
  change M.sys.coefKL (Lc.Up U p v) ⟨1, one_ne_zero⟩ = M.sys.coefKL v ⟨p, hp⟩
  rw [EigenSystem.coefKL_supp (Lc.Up_supp U hU p hpU v hv), EigenSystem.coefKL_supp hv]
  exact Lc.Up_one U hU p hpU v hv

include Lc in
/-- **The second stage `EvenLocalNC`** at every budget (PROVED). -/
theorem evenLocal (B : ℕ) : EvenLocalNC (M.evenCoords B) :=
  ⟨fun U p hpU hU _ P => ⟨Lc.blocks B U hU hpU P, Lc.upAtOne B U hU hpU P _⟩⟩

end MsLocalDataNC

/-- **Both stages at every budget from the manuscript's constituent data** (PROVED): the input
of `evenDensityModels_of_coordsNC` at a place. -/
theorem exists_coords_localNC (M : MsCoordDataNC D G V H hS hlow) (Lc : MsLocalDataNC M) (B : ℕ) :
    ∃ Q : EvenCoordsNC D G V H hS hlow B, EvenLocalNC Q :=
  ⟨M.evenCoords B, Lc.evenLocal B⟩

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
