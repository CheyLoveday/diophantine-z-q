import ZInQKernel.Contrib.OneProof.MsEvenModel.Assemble

/-!
# The even constituent model: the local structure at the added primes (`EvenLocal`)

Manuscript `diophantine_zq.tex`, App F (tex 9754–9873). At a good set `U` and `p ∈ U`, the
constituents of `F_U` split into the ramified blocks at `p` (the block `θ B_U` and the unary blocks
with `p ∣ J`: level exponent one with primitive quadratic character at `p`) and the old blocks
(the unary blocks with `p ∤ J`, degeneracies of forms at a level omitting `p`, tex 9754–9760).

The input `MsLocalData` records, at every such `(U, p)`:

* `ram U p`: the ramified constituents;
* `Up U p`: the weight-two operator `U_p^{(2)}` on the constituent coordinates, with its Fourier
  normalization at coefficient one `(U_p f)[1] = f[p]` (tex 9841–9856) on the actual sum, and the
  invariance of the ramified part;
* `old`: the old constituents have level prime to `p` (tex 9757–9760), hence are unramified at `p`;
* `line`: on a ramified constituent, `U_p^{(2)}` acts by a scalar `λ`, and in a basis of the two
  character lines an inertia element with quadratic character `−1` and an arithmetic Frobenius act
  by `diag(1, −1)` and `diag(λ, μ)` (tex 9799–9873; Casselman 1973, Theorem 1, and Carayol 1986,
  Théorème A, local–global compatibility at `p`, as in `Leaves.CarayolThmARamifiedLine`; on
  Eisenstein blocks the character-pair calculation).

`MsLocalData.evenLocal` proves `EvenDensity.EvenLocal` for the first stage built by
`MsCoordData.evenCoords` (PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.PrintsArith
open NumberField Matrix

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSource L hk S} {V : Place F}
  {H : PhaseScalarsAt G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}

/-- **The manuscript's local structure at the added primes** (tex 9754–9873; kinds in the module
docstring). -/
structure MsLocalData (M : MsCoordData D G V H hS hlow) where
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

namespace MsLocalData

variable {M : MsCoordData D G V H hS hlow} (Lc : MsLocalData M)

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
/-- **The second stage `EvenLocal`** at every budget (PROVED). -/
theorem evenLocal (B : ℕ) : EvenLocal (M.evenCoords B) :=
  ⟨fun U p hpU hU _ P => ⟨Lc.blocks B U hU hpU P, Lc.upAtOne B U hU hpU P _⟩⟩

end MsLocalData

/-- **Both stages at every budget from the manuscript's constituent data** (PROVED): the input
of `evenDensityModels_of_coords` at a place. -/
theorem exists_coords_local (M : MsCoordData D G V H hS hlow) (Lc : MsLocalData M) (B : ℕ) :
    ∃ Q : EvenCoords D G V H hS hlow B, EvenLocal Q :=
  ⟨M.evenCoords B, Lc.evenLocal B⟩

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
