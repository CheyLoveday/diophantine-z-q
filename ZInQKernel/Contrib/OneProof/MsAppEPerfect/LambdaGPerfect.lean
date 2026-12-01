import ZInQKernel.Contrib.OneProof.MsAppEPerfect.PositivePerfect
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.LambdaGLimit

/-!
# `Λ[G]`-perfection of the positive complex with derived coefficient change

Appendix E, Proposition `ex:app-even-scalar`, first assertion (tex 7369–7372): "Let `C⁺` be the
fiber of the
ordinary global cochains to the ordinary real cochains, with real degree zero retained. It has a
compatible finite free model under the coefficient changes used here." Proof, tex 7386–7426: the
compatible minimal models at the finite quotients, their inverse limit ("the bounded finite free
limit model"), the inverse-limit comparison quasi-isomorphism, and "This also identifies its
derived coefficient changes with the finite-quotient constructions".

Here the finite quotients are the group rings `A_j = (ℤ/2^{j+1})[Γ_{j+3}][G]` along the diagonal
(cofinal among the `(ℤ/2^i)[Γ_n × G]`), `G` a finite commutative `2`-group, and `Λ[G]` is their
inverse limit (`lamG_exists`, `lamG_eq_zero`). For a tower of coefficient modules over the `A_j`
(`GTower`: flat, finite, discrete, transitions surjective with kernel `(ker ρ) • M`), the theorem
`gTower_lambdaG_perfect` gives:

* a bounded complex `P` of finite free `Λ[G]`-modules in degrees `[0, 3]` (ranks `r`, matrices `D`
  over `Λ[G]`, `D² = 0`);
* for every `j`, its coefficient change `P ⊗_{Λ[G]} A_j` (the matrices `D.map (Λ[G] → A_j)`) is a
  minimal graded finite free model of `C⁺_j = C⁺(M_j)` (actual inclusion, projection, contraction):
  **derived coefficient change**;
* comparison quasi-isomorphisms `P ⊗ A_j → C⁺_j`, exactly compatible with the reductions;
* the limit comparison `P → lim_j C⁺_j` is a quasi-isomorphism on compatible sequences.

This is the manuscript's statement over `Λ[G]`, which strengthens the tree's `PosLambdaPerfect`
(over `Λ`, `(ℤ/2^i)[Γ_n]`-models, no comparison data). The inputs `hfin`, `hvan` at every level are
discharged from the printed leaf `MilneADT_I_4_10_rat`.

Kinds: definitions and PROVED (from the printed leaf).
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional Matrix
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.SelmerComplex NumberField IsDedekindDomain

/-- The diagonal coefficient rings `A_j = (ℤ/2^{j+1})[Γ_{j+3}][G]`. -/
abbrev DiagRing (G : Type) [CommMonoid G] (j : ℕ) : Type := MonoidAlgebra (GRing (j + 1) (j + 1)) G

theorem two_pow_diagRing (G : Type) [CommMonoid G] (j : ℕ) : (2 : DiagRing G j) ^ (j + 1) = 0 := by
  have h : (2 : DiagRing G j) = MonoidAlgebra.singleOneRingHom (2 : GRing (j + 1) (j + 1)) :=
    (map_ofNat _ 2).symm
  rw [h, ← map_pow, two_pow_GRing, map_zero]

/-- **A tower of coefficient modules over the diagonal group rings** `A_j` (the shape of
`ℤ[Γ_n × G](χ) ⊗ E[2^i]` along `n = i + 2 = j + 3`): flat finite discrete `A_j[G_{ℚ,S}]`-modules
with surjective semilinear equivariant transitions of kernel `(ker ρ) • M`. -/
structure GTower (S : Set (HeightOneSpectrum (𝓞 ℚ))) (G : Type) [CommMonoid G] where
  /-- The coefficient modules. -/
  M : ℕ → Type
  [acg : ∀ n, AddCommGroup (M n)]
  [mod : ∀ n, Module (DiagRing G n) (M n)]
  [dma : ∀ n, DistribMulAction (GKS ℚ S) (M n)]
  [comm : ∀ n, SMulCommClass (GKS ℚ S) (DiagRing G n) (M n)]
  [top : ∀ n, TopologicalSpace (M n)]
  [disc : ∀ n, DiscreteTopology (M n)]
  [cadd : ∀ n, ContinuousAdd (M n)]
  [csmul : ∀ n, ContinuousSMul (GKS ℚ S) (M n)]
  [flat : ∀ n, Module.Flat (DiagRing G n) (M n)]
  [fin : ∀ n, Finite (M n)]
  /-- The transitions. -/
  π : ∀ n, M (n + 1) →ₛₗ[diagRedG G n] M n
  π_smul : ∀ n (g : GKS ℚ S) (m : M (n + 1)), π n (g • m) = g • π n m
  π_surj : ∀ n, Function.Surjective (π n)
  π_ker : ∀ n (m : M (n + 1)), π n m = 0 →
    m ∈ (RingHom.ker (diagRedG G n)) • (⊤ : Submodule (DiagRing G (n + 1)) (M (n + 1)))

attribute [instance] GTower.acg GTower.mod GTower.dma GTower.comm GTower.top GTower.disc
  GTower.cadd GTower.csmul GTower.flat GTower.fin

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} {G : Type} [CommMonoid G]

theorem diagRedG_surjective (j : ℕ) : Function.Surjective (diagRedG G j) := by
  have hd : Function.Surjective (diagRed j) := by
    intro z
    obtain ⟨f, rfl⟩ := lamLevel_surjective (j + 1) (j + 1) z
    exact ⟨lamLevel (j + 2) (j + 2) f, diagRed_lamLevel j f⟩
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add y z hy hz =>
    obtain ⟨y', rfl⟩ := hy
    obtain ⟨z', rfl⟩ := hz
    exact ⟨y' + z', map_add _ _ _⟩
  | single g c =>
    obtain ⟨c', rfl⟩ := hd c
    exact ⟨MonoidAlgebra.single g c', MonoidAlgebra.mapRingHom_single _ _ _⟩

/-- A tower over the diagonal group rings is a `PosTower`. -/
def GTower.toPosTower (Q : GTower S G) [∀ n, IsLocalRing (DiagRing G n)]
    (hnil : ∀ n, IsNilpotent (IsLocalRing.maximalIdeal (DiagRing G n))) : PosTower S where
  A := DiagRing G
  nil := hnil
  two n := ⟨n + 1, two_pow_diagRing G n⟩
  ρ := diagRedG G
  ρ_surj := diagRedG_surjective
  M := Q.M
  π := Q.π
  π_smul := Q.π_smul
  π_surj := Q.π_surj
  π_ker := Q.π_ker

/-- **`Λ[G]`-perfection of the positive complex with derived coefficient change** (Proposition
`ex:app-even-scalar`, first assertion, tex 7369–7372), on a tower over the diagonal group
rings. -/
def LambdaGPerfect (Q : GTower S G) [∀ n, IsLocalRing (DiagRing G n)]
    (hnil : ∀ n, IsNilpotent (IsLocalRing.maximalIdeal (DiagRing G n))) : Prop :=
  let P := Q.toPosTower hnil
  ∃ (r : ℤ → ℕ) (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) (MonoidAlgebra ZInQ.Manuscript.RC.Uniform.Lambda G))
    (M : ∀ n, FixedModel (P.X n) r) (φ : ∀ n, GHom (M n).modelCx (P.X n)),
    -- a bounded complex of finite free `Λ[G]`-modules in degrees `[0, 3]`
    (∀ a, a < 0 ∨ 3 < a → r a = 0) ∧
    (∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), D b c hbc * D a b hab = 0) ∧
    -- its coefficient change to every level is a minimal model of that level
    (∀ n a b (h : a + 1 = b), (D a b h).map (lamGRed G n) = (M n).dC a b h) ∧
    (∀ n (a b : ℤ) (h : a + 1 = b) i j, (M n).dC a b h i j ∈ IsLocalRing.maximalIdeal (P.A n)) ∧
    -- comparison quasi-isomorphisms, exactly compatible with the reductions
    (∀ n, IsQIso (φ n)) ∧
    (∀ n a (v : Fin (r a) → P.A (n + 1)),
      (P.trans n).π a ((φ (n + 1)).f a a rfl v) = (φ n).f a a rfl (vecRed (ρ := P.ρ n) (r a) v)) ∧
    -- the limit comparison is a quasi-isomorphism
    (∀ (i : ℤ) (x : ∀ n, (P.X n).X i), (∀ n, (P.trans n).π i (x (n + 1)) = x n) →
      (∀ n, (P.X n).d i (i + 1) rfl (x n) = 0) →
      ∃ (v : ∀ n, Fin (r i) → P.A n) (y : ∀ n, (P.X n).X (i - 1)),
        (∀ n, vecRed (ρ := P.ρ n) (r i) (v (n + 1)) = v n) ∧
        (∀ n, (M n).dC i (i + 1) rfl *ᵥ v n = 0) ∧
        (∀ n, (P.trans n).π (i - 1) (y (n + 1)) = y n) ∧
        ∀ n, x n = (φ n).f i i rfl (v n) + (P.X n).d (i - 1) i (by omega) (y n)) ∧
    (∀ (i : ℤ) (v : ∀ n, Fin (r i) → P.A n) (y : ∀ n, (P.X n).X (i - 1)),
      (∀ n, vecRed (ρ := P.ρ n) (r i) (v (n + 1)) = v n) →
      (∀ n, (M n).dC i (i + 1) rfl *ᵥ v n = 0) →
      (∀ n, (P.trans n).π (i - 1) (y (n + 1)) = y n) →
      (∀ n, (φ n).f i i rfl (v n) = (P.X n).d (i - 1) i (by omega) (y n)) →
      ∃ w : ∀ n, Fin (r (i - 1)) → P.A n,
        (∀ n, vecRed (ρ := P.ρ n) (r (i - 1)) (w (n + 1)) = w n) ∧
        ∀ n, (M n).dC (i - 1) i (by omega) *ᵥ w n = v n)

/-- **The `Λ[G]`-perfection theorem** (first assertion, tex 7369–7372), from the printed leaf
`MilneADT_I_4_10_rat`. -/
theorem gTower_lambdaG_perfect [Finite G] (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) (Q : GTower S G)
    [∀ n, IsLocalRing (DiagRing G n)]
    (hnil : ∀ n, IsNilpotent (IsLocalRing.maximalIdeal (DiagRing G n))) :
    LambdaGPerfect Q hnil := by
  obtain ⟨r, M, φ, hr, hmin, hD, hq, hc, hlimS, hlimI⟩ :=
    posTower_perfect hT hS h2 (Q.toPosTower hnil)
  obtain ⟨D, hsq, hDred⟩ := exists_lift_matrices (A := DiagRing G) (ρ := diagRedG G)
    (lamGRed G) (lamG_eq_zero) (lamG_exists) (fun n a b h => (M n).dC a b h) hD
    (fun n a b c hab hbc => (M n).dC_sq a b c hab hbc)
  exact ⟨r, D, M, φ, hr, hsq, hDred, hmin, hq, hc, hlimS, hlimI⟩

end ZInQ.Contrib.MsAppEPerfect
