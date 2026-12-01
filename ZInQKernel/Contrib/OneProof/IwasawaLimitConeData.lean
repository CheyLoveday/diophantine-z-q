import ZInQKernel.Contrib.OneProof.IwasawaLimitConeLimits
import ZInQKernel.Contrib.OneProof.IwasawaLimitK16Induced
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing
import ZInQKernel.Contrib.OneProof.RC.Even.K16ConeData
import ZInQKernel.Contrib.OneProof.KatoK16ShapiroLocalize
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Lane L3, edition 4: the (K16) cone data from the étale tower

`K16ConeData.ofLimits` assembles the integration lane's `K16ConeData R` from
* an `O`-linear `K16Tower` with its three exactness facts;
* finite free `O`-modules `W q` with endomorphisms `ψ q` (the local cones `1 − Fr ⊗ σ_q⁻¹`);
* `O`-linear identifications `e₃ : lim H¹(Y, B_n) ≃ ∀ q, ker ψ q` and
  `e₆ : lim H²(Y, B_n) ≃ ∀ q, coker ψ q`;
* injectivity of the base changes `φ q = R ⊗ ψ q`.

Its fields are `Mj = R ⊗ lim H¹(Y, j_* M_n)`, `Mfull = R ⊗ lim H¹(U, M_n)`,
`H2j = R ⊗ lim H²(Y, j_* M_n)`, `H2full = R ⊗ lim H²(U, M_n)`, `W q = R ⊗ W q`, `φ q = R ⊗ ψ q`.
The maps `π₁`, `c₂` are the base changes of the limit maps followed by the identifications
`R ⊗ lim H^i(Y, B_n) ≃ ∀ q, ker/coker φ q` (`coneKerEquiv`, `coneCokEquiv`: `e₃`, `e₆`, the
product formula and flat base change of kernels and cokernels).

`coneE₃`, `coneE₆` derive `e₃`, `e₆` from
* (a) finite-level identifications `H^i(RΓ(Y, B_n)) ≃ ⊕_q ker/coker (ψ_{q,n})`, natural in `n`
  (explicit hypotheses: the glue lane's per-place identification is not yet available);
* (b) limits of kernels (no hypothesis) and of cokernels (finite levels);
* (c) identifications `κ q : W q ≃ lim_n V_{q,n}` compatible with the cone maps.

`hφ_of_det` gives `hφ` from `det (ψ q) ≠ 0` in `R` (L2c's `injective_iff_det_ne_zero`).

`K16ConeData.ofEtale` is the instance: `O = cycIwasawaRing`, the tower `katoK16LamTower` of the
coefficient system `X n` with `ℤ/2ⁿ[Γ_n]` acting (edition 3), the three exactness facts from the
glue lane's lift theorem (`katoK16Lam_iwasawa_exact`).

Universes: every field of `K16ConeData R` is in `Type` (level `0`); the tower is
`K16Tower.{0, 0}` and the base field `K : Type`.
-/

noncomputable section

open TensorProduct AlgebraicGeometry CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16Finiteness ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Manuscript.RC.Even

section Assembly

variable {O : Type} [CommRing O] (R : Type) [CommRing R] [Algebra O R] [Module.Flat O R]
  (T : K16Tower.{0, 0} O) {ι : Type} [Fintype ι] [DecidableEq ι] (Wq : ι → Type)
  [∀ q, AddCommGroup (Wq q)] [∀ q, Module O (Wq q)] (ψ : ∀ q, Wq q →ₗ[O] Wq q)

/-- `R ⊗ lim H¹(Y, B_n) ≃ ∀ q, ker (R ⊗ ψ q)`. -/
def coneKerEquiv (e₃ : T.limHc1 ≃ₗ[O] ∀ q, LinearMap.ker (ψ q)) :
    R ⊗[O] T.limHc1 ≃ₗ[R] ∀ q, LinearMap.ker ((ψ q).baseChange R) :=
  e₃.baseChange O R _ _ ≪≫ₗ TensorProduct.piRight O R R (fun q => LinearMap.ker (ψ q)) ≪≫ₗ
    LinearEquiv.piCongrRight fun q => baseChangeKerEquiv R (ψ q)

/-- `R ⊗ lim H²(Y, B_n) ≃ ∀ q, coker (R ⊗ ψ q)`. -/
def coneCokEquiv (e₆ : T.limHc2 ≃ₗ[O] ∀ q, Wq q ⧸ LinearMap.range (ψ q)) :
    R ⊗[O] T.limHc2 ≃ₗ[R] ∀ q, (R ⊗[O] Wq q) ⧸ LinearMap.range ((ψ q).baseChange R) :=
  e₆.baseChange O R _ _ ≪≫ₗ
    TensorProduct.piRight O R R (fun q => Wq q ⧸ LinearMap.range (ψ q)) ≪≫ₗ
    LinearEquiv.piCongrRight fun q => baseChangeCokEquiv R (ψ q)

variable [∀ q, Module.Free O (Wq q)] [∀ q, Module.Finite O (Wq q)]

/-- **The (K16) cone data from limits.** -/
def K16ConeData.ofLimits
    (hT : Function.Injective T.limF₁ ∧ Function.Exact T.limF₁ T.limPi₁ ∧
      Function.Exact T.limF₂ T.limC₂)
    (e₃ : T.limHc1 ≃ₗ[O] ∀ q, LinearMap.ker (ψ q))
    (e₆ : T.limHc2 ≃ₗ[O] ∀ q, Wq q ⧸ LinearMap.range (ψ q))
    (hφ : ∀ q, Function.Injective ((ψ q).baseChange R)) : K16ConeData R where
  Mj := R ⊗[O] T.limHj1
  Mfull := R ⊗[O] T.limHf1
  H2j := R ⊗[O] T.limHj2
  H2full := R ⊗[O] T.limHf2
  ι := ι
  W q := R ⊗[O] Wq q
  φ q := (ψ q).baseChange R
  hφ := hφ
  f₁ := T.limF₁.baseChange R
  hf₁ := baseChange_injective_of_flat R hT.1
  π₁ := (coneKerEquiv R T Wq ψ e₃).toLinearMap ∘ₗ T.limPi₁.baseChange R
  h₁ := (baseChange_exact_of_flat R hT.2.1).comp_injective _
    (coneKerEquiv R T Wq ψ e₃).injective (map_zero _)
  f₂ := T.limF₂.baseChange R
  c₂ := (coneCokEquiv R T Wq ψ e₆).toLinearMap ∘ₗ T.limC₂.baseChange R
  hex := (baseChange_exact_of_flat R hT.2.2).comp_injective _
    (coneCokEquiv R T Wq ψ e₆).injective (map_zero _)

end Assembly

section Det

variable {O : Type} [CommRing O] (R : Type) [CommRing R] [IsDomain R] [Algebra O R]
  {W : Type} [AddCommGroup W] [Module O W] [Module.Free O W] [Module.Finite O W]

/-- `hφ` from the determinant (L2c): if `det ψ` stays nonzero in the domain `R`, then
`R ⊗ ψ` is injective. -/
theorem hφ_of_det (ψ : W →ₗ[O] W) (hdet : algebraMap O R (LinearMap.det ψ) ≠ 0) :
    Function.Injective (ψ.baseChange R) := by
  refine (ZInQ.Manuscript.RC.K16Shapiro.injective_iff_det_ne_zero _).mpr ?_
  rw [LinearMap.det_baseChange]
  exact hdet

end Det

section Identifications

variable {O : Type} [CommRing O] (T : K16Tower.{0, 0} O) {ι : Type} (Wq : ι → Type)
  [∀ q, AddCommGroup (Wq q)] [∀ q, Module O (Wq q)] (ψ : ∀ q, Wq q →ₗ[O] Wq q)
  (V : ι → ℕ → Type) [∀ q n, AddCommGroup (V q n)] [∀ q n, Module O (V q n)]
  (v : ∀ q n, V q (n + 1) →ₗ[O] V q n) (ψn : ∀ q n, V q n →ₗ[O] V q n)
  (hψn : ∀ q, IsSeqHom (v q) (v q) (ψn q))
  (κ : ∀ q, Wq q ≃ₗ[O] seqLim (v q))
  (hκ : ∀ q x, κ q (ψ q x) = seqLimMap (v q) (v q) (ψn q) (hψn q) (κ q x))

include hκ in
theorem map_ker_cone (q : ι) :
    (LinearMap.ker (ψ q)).map (κ q : Wq q →ₗ[O] seqLim (v q)) =
      LinearMap.ker (seqLimMap (v q) (v q) (ψn q) (hψn q)) := by
  ext y
  obtain ⟨x, rfl⟩ := (κ q).surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    LinearMap.mem_ker, ← hκ, LinearEquiv.map_eq_zero_iff]

include hκ in
theorem map_range_cone (q : ι) :
    (LinearMap.range (ψ q)).map (κ q : Wq q →ₗ[O] seqLim (v q)) =
      LinearMap.range (seqLimMap (v q) (v q) (ψn q) (hψn q)) := by
  rw [← LinearMap.range_comp]
  have h : (κ q : Wq q →ₗ[O] seqLim (v q)) ∘ₗ ψ q =
      seqLimMap (v q) (v q) (ψn q) (hψn q) ∘ₗ (κ q : Wq q →ₗ[O] seqLim (v q)) :=
    LinearMap.ext (hκ q)
  rw [h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (κ q))]

/-- The kernel side of (c), for one place. -/
def coneKerκ (q : ι) : LinearMap.ker (ψ q) ≃ₗ[O]
    seqLim (A := fun n => LinearMap.ker (ψn q n)) (kerTrans (v q) (ψn q) (hψn q)) :=
  (κ q).ofSubmodules _ _ (map_ker_cone Wq ψ V v ψn hψn κ hκ q) ≪≫ₗ
    (seqLimKerEquiv (v q) (ψn q) (hψn q)).symm

/-- The cokernel side of (b) and (c), for one place. -/
def coneCokκ (hfin : ∀ q n, Finite (V q n)) (q : ι) : (Wq q ⧸ LinearMap.range (ψ q)) ≃ₗ[O]
    seqLim (A := fun n => cokFam (ψn q) n) (cokTrans (v q) (ψn q) (hψn q)) :=
  Submodule.Quotient.equiv _ _ (κ q) (map_range_cone Wq ψ V v ψn hψn κ hκ q) ≪≫ₗ
    seqLimCokEquiv (v q) (ψn q) (hψn q) (hfin q)

/-- **`e₃` from (a), (b), (c).** -/
def coneE₃ (eOne : ∀ n, (T.E n).Hc1 ≃ₗ[O] ∀ q, LinearMap.ker (ψn q n))
    (heOne : ∀ n x, eOne n (T.pHc1 n x) =
      piTrans (P := fun q n => LinearMap.ker (ψn q n))
        (fun q => kerTrans (v q) (ψn q) (hψn q)) n (eOne (n + 1) x)) :
    T.limHc1 ≃ₗ[O] ∀ q, LinearMap.ker (ψ q) :=
  (seqLimEquivOfEquiv (A := fun n => (T.E n).Hc1) (B := fun n => ∀ q, LinearMap.ker (ψn q n))
      T.pHc1 (piTrans (P := fun q n => LinearMap.ker (ψn q n))
        fun q => kerTrans (v q) (ψn q) (hψn q)) eOne heOne).trans
    ((seqLimPiEquiv (P := fun q n => LinearMap.ker (ψn q n))
        fun q => kerTrans (v q) (ψn q) (hψn q)).trans
      (LinearEquiv.piCongrRight fun q => coneKerκ Wq ψ V v ψn hψn κ hκ q).symm)

/-- **`e₆` from (a), (b), (c).** -/
def coneE₆ (hfin : ∀ q n, Finite (V q n))
    (eTwo : ∀ n, (T.E n).Hc2 ≃ₗ[O] ∀ q, cokFam (ψn q) n)
    (heTwo : ∀ n x, eTwo n (T.pHc2 n x) =
      piTrans (P := fun q n => cokFam (ψn q) n)
        (fun q => cokTrans (v q) (ψn q) (hψn q)) n (eTwo (n + 1) x)) :
    T.limHc2 ≃ₗ[O] ∀ q, Wq q ⧸ LinearMap.range (ψ q) :=
  (seqLimEquivOfEquiv (A := fun n => (T.E n).Hc2) (B := fun n => ∀ q, cokFam (ψn q) n)
      T.pHc2 (piTrans (P := fun q n => cokFam (ψn q) n)
        fun q => cokTrans (v q) (ψn q) (hψn q)) eTwo heTwo).trans
    ((seqLimPiEquiv (P := fun q n => cokFam (ψn q) n)
        fun q => cokTrans (v q) (ψn q) (hψn q)).trans
      (LinearEquiv.piCongrRight fun q => coneCokκ Wq ψ V v ψn hψn κ hκ hfin q).symm)

end Identifications

section Etale

variable (K : Type) [Field K] [NumberField K] (M : ℕ) {X : ℕ → EtaleAb (k16U K M)}
  {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, cycLevel n →+* End (X n)}
  (hc : IsCompatAction cycTransition X τ act)

/-- **`K16ConeData.ofEtale`.** The (K16) cone data over a flat `cycIwasawaRing`-algebra `R`
(e.g. `R = A_𝔭`), from the étale coefficient system `X n` (with `ℤ/2ⁿ[Γ_n]` acting compatibly),
`FinitenessLiterature`, `M ≠ 0`, the coefficient hypothesis, the local cones `ψ q` on finite free
`Λ`-modules `W q` with injective base change, and the identifications (a) and (c). -/
def K16ConeData.ofEtale (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (Wq : ι → Type) [∀ q, AddCommGroup (Wq q)]
    [∀ q, Module cycIwasawaRing (Wq q)] [∀ q, Module.Free cycIwasawaRing (Wq q)]
    [∀ q, Module.Finite cycIwasawaRing (Wq q)] (ψ : ∀ q, Wq q →ₗ[cycIwasawaRing] Wq q)
    (hφ : ∀ q, Function.Injective ((ψ q).baseChange R))
    (V : ι → ℕ → Type) [∀ q n, AddCommGroup (V q n)] [∀ q n, Module cycIwasawaRing (V q n)]
    (v : ∀ q n, V q (n + 1) →ₗ[cycIwasawaRing] V q n)
    (ψn : ∀ q n, V q n →ₗ[cycIwasawaRing] V q n) (hψn : ∀ q, IsSeqHom (v q) (v q) (ψn q))
    (hfin : ∀ q n, Finite (V q n))
    (κ : ∀ q, Wq q ≃ₗ[cycIwasawaRing] seqLim (v q))
    (hκ : ∀ q x, κ q (ψ q x) = seqLimMap (v q) (v q) (ψn q) (hψn q) (κ q x))
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      ∀ q, LinearMap.ker (ψn q n))
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      piTrans (P := fun q n => LinearMap.ker (ψn q n)) (fun q => kerTrans (v q) (ψn q) (hψn q)) n (eOne (n + 1) x))
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing] ∀ q, cokFam (ψn q) n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      piTrans (P := fun q n => cokFam (ψn q) n) (fun q => cokTrans (v q) (ψn q) (hψn q)) n (eTwo (n + 1) x)) :
    K16ConeData R :=
  K16ConeData.ofLimits R (katoK16LamTower K M hc) Wq ψ
    (katoK16Lam_iwasawa_exact K M hL hM hloc hc)
    (coneE₃ (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ eOne heOne)
    (coneE₆ (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ hfin eTwo heTwo) hφ

end Etale

end ZInQ.Manuscript.RC.Even
