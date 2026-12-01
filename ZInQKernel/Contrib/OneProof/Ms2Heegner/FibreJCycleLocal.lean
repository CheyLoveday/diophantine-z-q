import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreJCycleGlobal

/-!
# The Kummer cycle `j_s(b₁)`: local lifts modulo `t`, generic part

Manuscript `diophantine_zq.tex`, display (4.5) in the fibre `t = 0` (tex 3895–3925) with the local
conditions of `C_∅` (tex 2743–2760, 3470–3498, 4142–4146). The local component of the Kummer
cycle at a place `v` is a local-condition cochain `u_v` whose image is the restriction of the global
lift, modulo `t` and modulo coboundaries.

* `LiftMod τ ι R` (definition of a `Prop`): some `u ∈ U¹` with `du ∈ τ U²` and `R − ι u − dℓ ∈ τ L¹`
  for some `ℓ ∈ L⁰`.
* `liftMod_id` (full conditions), `liftMod_cocycleCondition` (cocycle conditions, in particular the
  Kummer conditions), `liftMod_genuineιq` (the unramified conditions), `liftMod_pi` (products)
  (PROVED).
* `exists_cone_of_liftMod` (PROVED): the local hypotheses of `selBc_cycle_of_mod` from
  `LiftMod τ D.ι (res c)`.

Kinds: definitions and PROVED.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3E2.NormCochain
open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

section Generic

variable {k : Type} [CommRing k] (τ : k)

/-- **A local lift modulo `τ`** of `R ∈ L¹` along `ι : U → L` (tex 3912–3918): some `u ∈ U¹` with
`du ∈ τ U²` and `R − ι u ∈ dL⁰ + τ L¹`. Kind: definition (of a `Prop`). -/
def LiftMod {U L : GCx k} (ι : GHom U L) (R : L.X 1) : Prop :=
  ∃ u : U.X 1, (∃ u' : U.X 2, U.d 1 2 rfl u = τ • u') ∧
    ∃ ℓ : L.X 0, ∃ ℓ' : L.X 1, R - ι.f 1 1 rfl u - L.d 0 1 rfl ℓ = τ • ℓ'

/-- **Full conditions**: `R` lifts to itself when `dR ∈ τ L²`. Kind: PROVED. -/
theorem liftMod_id (L : GCx k) (R : L.X 1) (hR : ∃ r : L.X 2, L.d 1 2 rfl R = τ • r) :
    LiftMod τ (idGHom L) R :=
  ⟨R, hR, 0, 0, by
    change R - R - L.d 0 1 rfl 0 = τ • 0
    rw [map_zero, sub_self, sub_zero, smul_zero]⟩

/-- **Products** (the local conditions of a Selmer datum are products over the places).
Kind: PROVED. -/
theorem liftMod_pi {V : Type} {U L : V → GCx k} (ι : ∀ v, GHom (U v) (L v)) (R : (piCx L).X 1)
    (h : ∀ v, LiftMod τ (ι v) (R v)) : LiftMod τ (piMap ι) R := by
  choose u hu ℓ ℓ' hℓ using h
  choose u' hu' using hu
  exact ⟨u, ⟨u', funext hu'⟩, ℓ, ℓ', funext hℓ⟩

/-- **The cone equations modulo `τ`**: the local hypotheses of `selBc_cycle_of_mod`.
Kind: PROVED. -/
theorem exists_cone_of_liftMod (D : SelData k) (c : D.G.X 1) (hl : LiftMod τ D.ι (D.res.f 1 1 rfl c)) :
    ∃ (u : D.U.X 1) (ℓ : D.L.X 0), (∃ u' : D.U.X 2, D.U.d 1 2 rfl u = τ • u') ∧
      ∃ ℓ' : D.L.X 1, D.res.f 1 1 rfl c - D.ι.f 1 1 rfl u - D.L.d 0 1 rfl ℓ = τ • ℓ' := by
  obtain ⟨u, hu, ℓ, ℓ', hℓ⟩ := hl
  exact ⟨u, ℓ, hu, ℓ', hℓ⟩

end Generic

section Cocycle

variable {k : Type} [CommRing k] (τ : k) {G : Type} [Group G] [TopologicalSpace G]
  [ContinuousMul G] {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M]
  [SMulCommClass G k M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
  [ContinuousSMul G M]

/-- **Cocycle conditions** (in particular the Kummer conditions, tex 3413–3438): a cochain of
`Z ⊔ B¹` lifts to itself. Kind: PROVED. -/
theorem liftMod_cocycleCondition (Z : Submodule k (contCochain k G M 1))
    (hZ : ∀ z ∈ Z, contD k G M 1 z = 0) (R : contCochain k G M 1) (hR : R ∈ Z ⊔ contB1 k G M) :
    LiftMod τ (cocycleConditionι Z hZ) R :=
  ⟨ofCondOne Z hZ ⟨R, hR⟩, ⟨0, by rw [cocycleCondition_d₁, smul_zero]⟩, 0, 0, by
    rw [cocycleConditionι_f_one, condOne_ofCondOne, map_zero, sub_zero, smul_zero]
    exact sub_self _⟩

end Cocycle

section Ur

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  {k : Type} [CommRing k] [TopologicalSpace k] (τ : k)
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M]

/-- **Unramified conditions** (tex 3470–3487): `R` lifts modulo `τ` to `x ∈ X = U¹` when every
value `R(σ) − f(c_x(σ))` is divisible by `τ`, `c_x` the unramified cocycle with value `x` at the
Frobenius. Kind: PROVED. -/
theorem liftMod_genuineιq (w : Places K S) (X : TopRep k (GUr K w.1))
    [ContinuousSMul (GUr K w.1) X.V] [DiscreteTopology X.V] [Finite X.V] (f : X.V →ₗ[k] M)
    (hf : ∀ (g : Gloc K w.1) (x : X.V), f (resUr K w.1 g • x) = locMap K S w.1 g • f x)
    (R : contCochain k (Gloc K w.1) (ResMod (locMap K S w.1) M) 1) (x : X.V)
    (hR : ∀ σ : Gloc K w.1, ∃ m : M, τ • m =
      asFun k (Gloc K w.1) (ResMod (locMap K S w.1) M)
        (R : (groupCohomology.inhomogeneousCochains
          (rep k (Gloc K w.1) (ResMod (locMap K S w.1) M))).X 1) (fun _ => σ) -
        (show ResMod (locMap K S w.1) M from f (urCocycle (eUr K w.1) X x (resUr K w.1 σ)))) :
    LiftMod τ (genuineιq K S k M w X f hf) R := by
  refine ⟨(urG1 w X).inv.hom x, ⟨0, ?_⟩, 0, ?_⟩
  · have hz := HomologicalComplex.isZero_double_X
      (ModuleCat.ofHom (frob (eUr K w.1) X - 1)) rel01 2 (by decide) (by decide)
    have h0 : (urCx K w.1 X).d 1 2 = 0 := hz.eq_of_tgt _ _
    change ModuleCat.Hom.hom ((urCx K w.1 X).d 1 2) ((urG1 w X).inv.hom x) = τ • 0
    rw [h0, smul_zero]
    rfl
  · rw [genuineιq_f1, iso_inv_hom_apply', map_zero, sub_zero]
    refine Exists.imp (fun c' hc' => hc') (exists_smul_eq_contCochain (k := k) (G := Gloc K w.1)
      (M := ResMod (locMap K S w.1) M) τ _ fun y => ?_)
    obtain ⟨m, hm⟩ := hR (y 0)
    have hy : (fun _ : Fin 1 => y 0) = y := funext fun j => by rw [Subsingleton.elim j 0]
    rw [hy] at hm
    exact ⟨m, hm⟩

end Ur

end ZInQ.Contrib.OneProof.Ms2Heegner
