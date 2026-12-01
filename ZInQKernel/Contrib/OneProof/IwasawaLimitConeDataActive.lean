import ZInQKernel.Contrib.OneProof.IwasawaLimitConeData
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycKappa
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Lane L3, edition 6: active-place summands in the cone identifications

Active primes are not in the index set `ι` of the local cones, so the finite-level
identifications carry an extra summand killed by `2`:

* `eOne n : H¹(RΓ(Y, B_n)) ≃ (∀ q ∈ ι, ker ψ_{q,n}) × E¹_n`,
* `eTwo n : H²(RΓ(Y, B_n)) ≃ (∀ q ∈ ι, coker ψ_{q,n}) × E²_n`,

natural in `n`, with every `E^i_n` killed by `2`. Over a flat `O`-algebra `R` in which `2` is a
unit, the extra summand disappears after `R ⊗ lim`.

Generic tools (namespace `ZInQ.Manuscript.RC.IwasawaLimit`):
* `prodTrans`, `seqLimProdEquiv`: the limit of a product of two systems is the product of the
  limits.
* `seqLim_two_nsmul`: the limit of a system killed by `2` is killed by `2`.
* `tensor_eq_zero_of_two_nsmul`: `R ⊗ L = 0` when `L` is killed by `2` and `2` is a unit of `R`.
* `prodSndZeroEquiv`, `baseChangeDropActive`: `R ⊗ (X × L) ≃ R ⊗ X` in that situation.
* `baseChangePiKerEquiv`, `baseChangePiCokEquiv`: `R ⊗ ∀ q, ker/coker ψ q ≃ ∀ q, ker/coker (R ⊗ ψ q)`.

The cone data (namespace `ZInQ.Manuscript.RC.Even`):
* `coneE₃Active`, `coneE₆Active`: `lim H^i(RΓ(Y, B_n)) ≃ (∀ q, ker/coker ψ q) × lim E^i` over `O`.
* `coneKerEquivActive`, `coneCokEquivActive`: the `R`-linear identifications
  `R ⊗ lim H^i(RΓ(Y, B_n)) ≃ ∀ q, ker/coker (R ⊗ ψ q)`.
* `K16ConeData.ofLimitsR`: `ofLimits` with `R`-linear identifications; `ofLimits` is the special
  case `ofLimits_eq_ofLimitsR` (by `rfl`), i.e. the old statement is the case `E = 0`.
* `K16ConeData.ofEtaleWithActive`, `K16ConeData.ofEtaleCycWithActive`: `ofEtale` and
  `ofEtaleCyc` with the active summands.
-/

noncomputable section

open TensorProduct AlgebraicGeometry CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16Finiteness

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u v w

section Prod

variable {O : Type u} [CommRing O] {A B : ℕ → Type v} [∀ n, AddCommGroup (A n)]
  [∀ n, Module O (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module O (B n)]
  (pA : ∀ n, A (n + 1) →ₗ[O] A n) (pB : ∀ n, B (n + 1) →ₗ[O] B n)

/-- The transitions of a product of two systems. -/
def prodTrans (n : ℕ) : A (n + 1) × B (n + 1) →ₗ[O] A n × B n :=
  (pA n).prodMap (pB n)

/-- **The limit of a product of two systems is the product of the limits.** -/
def seqLimProdEquiv :
    seqLim (A := fun n => A n × B n) (prodTrans pA pB) ≃ₗ[O] seqLim pA × seqLim pB where
  toFun x :=
    (⟨fun n => ((x : ∀ n, A n × B n) n).1, (mem_seqLim pA).mpr fun n =>
        congrArg Prod.fst ((mem_seqLim (A := fun n => A n × B n) (prodTrans pA pB)).mp x.2 n)⟩,
      ⟨fun n => ((x : ∀ n, A n × B n) n).2, (mem_seqLim pB).mpr fun n =>
        congrArg Prod.snd ((mem_seqLim (A := fun n => A n × B n) (prodTrans pA pB)).mp x.2 n)⟩)
  invFun y := ⟨fun n => ((y.1 : ∀ n, A n) n, (y.2 : ∀ n, B n) n),
    (mem_seqLim (A := fun n => A n × B n) (prodTrans pA pB)).mpr fun n =>
      Prod.ext ((mem_seqLim pA).mp y.1.2 n) ((mem_seqLim pB).mp y.2.2 n)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Prod

section Two

variable {O : Type u} [CommRing O]

/-- The limit of a system killed by `2` is killed by `2`. -/
theorem seqLim_two_nsmul {E : ℕ → Type v} [∀ n, AddCommGroup (E n)] [∀ n, Module O (E n)]
    (pE : ∀ n, E (n + 1) →ₗ[O] E n) (hE : ∀ n (z : E n), 2 • z = 0) (z : seqLim pE) :
    2 • z = 0 := by
  apply Subtype.ext
  funext n
  exact hE n ((z : ∀ n, E n) n)

/-- `R ⊗ L = 0` when `L` is killed by `2` and `2` is a unit of `R`. -/
theorem tensor_eq_zero_of_two_nsmul (R : Type w) [CommRing R] [Algebra O R]
    (h2 : IsUnit (2 : R)) {L : Type v} [AddCommGroup L] [Module O L]
    (hL : ∀ z : L, 2 • z = 0) (x : R ⊗[O] L) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    obtain ⟨c, hc⟩ := h2
    have hr : r = ↑c⁻¹ * r + ↑c⁻¹ * r := by
      rw [← two_mul, ← mul_assoc, ← hc, Units.mul_inv, one_mul]
    have hm : m + m = 0 := by
      rw [← two_nsmul]
      exact hL m
    rw [hr, add_tmul, ← tmul_add, hm, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- `X × Y ≃ X` when `Y = 0`. -/
def prodSndZeroEquiv {S : Type u} [Semiring S] {X Y : Type v} [AddCommGroup X] [Module S X]
    [AddCommGroup Y] [Module S Y] (hY : ∀ y : Y, y = 0) : (X × Y) ≃ₗ[S] X where
  toFun p := p.1
  invFun x := (x, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Prod.ext rfl (hY p.2).symm
  right_inv _ := rfl

/-- **Dropping the active summand**: `R ⊗ (X × L) ≃ R ⊗ X` when `L` is killed by `2` and `2` is a
unit of `R`. -/
def baseChangeDropActive (R : Type) [CommRing R] [Algebra O R] (h2 : IsUnit (2 : R))
    {X L : Type} [AddCommGroup X] [Module O X] [AddCommGroup L] [Module O L]
    (hL : ∀ z : L, 2 • z = 0) : R ⊗[O] (X × L) ≃ₗ[R] R ⊗[O] X :=
  TensorProduct.prodRight O R R X L ≪≫ₗ prodSndZeroEquiv (tensor_eq_zero_of_two_nsmul R h2 hL)

end Two

section PiBaseChange

variable {O : Type} [CommRing O] (R : Type) [CommRing R] [Algebra O R] [Module.Flat O R]
  {ι : Type} [Fintype ι] [DecidableEq ι] (Wq : ι → Type) [∀ q, AddCommGroup (Wq q)]
  [∀ q, Module O (Wq q)] (ψ : ∀ q, Wq q →ₗ[O] Wq q)

/-- `R ⊗ ∀ q, ker ψ q ≃ ∀ q, ker (R ⊗ ψ q)`. -/
def baseChangePiKerEquiv :
    R ⊗[O] (∀ q, LinearMap.ker (ψ q)) ≃ₗ[R] ∀ q, LinearMap.ker ((ψ q).baseChange R) :=
  TensorProduct.piRight O R R (fun q => LinearMap.ker (ψ q)) ≪≫ₗ
    LinearEquiv.piCongrRight fun q => baseChangeKerEquiv R (ψ q)

/-- `R ⊗ ∀ q, coker ψ q ≃ ∀ q, coker (R ⊗ ψ q)`. -/
def baseChangePiCokEquiv :
    R ⊗[O] (∀ q, Wq q ⧸ LinearMap.range (ψ q)) ≃ₗ[R]
      ∀ q, (R ⊗[O] Wq q) ⧸ LinearMap.range ((ψ q).baseChange R) :=
  TensorProduct.piRight O R R (fun q => Wq q ⧸ LinearMap.range (ψ q)) ≪≫ₗ
    LinearEquiv.piCongrRight fun q => baseChangeCokEquiv R (ψ q)

end PiBaseChange

end ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript.RC.IwasawaLimit

section Active

variable {O : Type} [CommRing O] (T : K16Tower.{0, 0} O) {ι : Type} (Wq : ι → Type)
  [∀ q, AddCommGroup (Wq q)] [∀ q, Module O (Wq q)] (ψ : ∀ q, Wq q →ₗ[O] Wq q)
  (V : ι → ℕ → Type) [∀ q n, AddCommGroup (V q n)] [∀ q n, Module O (V q n)]
  (v : ∀ q n, V q (n + 1) →ₗ[O] V q n) (ψn : ∀ q n, V q n →ₗ[O] V q n)
  (hψn : ∀ q, IsSeqHom (v q) (v q) (ψn q))
  (κ : ∀ q, Wq q ≃ₗ[O] seqLim (v q))
  (hκ : ∀ q x, κ q (ψ q x) = seqLimMap (v q) (v q) (ψn q) (hψn q) (κ q x))

/-- **`lim H¹(RΓ(Y, B_n)) ≃ (∀ q, ker ψ q) × lim E¹`** from the finite-level identifications
with an active summand. -/
def coneE₃Active (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module O (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[O] E1 n)
    (eOne : ∀ n, (T.E n).Hc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψn q n)) × E1 n)
    (heOne : ∀ n x, eOne n (T.pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1 n (eOne (n + 1) x)) :
    T.limHc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψ q)) × seqLim pE1 :=
  (seqLimEquivOfEquiv (A := fun n => (T.E n).Hc1)
      (B := fun n => (∀ q, LinearMap.ker (ψn q n)) × E1 n) T.pHc1
      (prodTrans (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1) eOne heOne).trans
    ((seqLimProdEquiv (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1).trans
      (LinearEquiv.prodCongr
        ((seqLimPiEquiv (P := fun q n => LinearMap.ker (ψn q n))
            fun q => kerTrans (v q) (ψn q) (hψn q)).trans
          (LinearEquiv.piCongrRight fun q => coneKerκ Wq ψ V v ψn hψn κ hκ q).symm)
        (LinearEquiv.refl O _)))

/-- **`lim H²(RΓ(Y, B_n)) ≃ (∀ q, coker ψ q) × lim E²`** (finite levels). -/
def coneE₆Active (hfin : ∀ q n, Finite (V q n)) (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)]
    [∀ n, Module O (E2 n)] (pE2 : ∀ n, E2 (n + 1) →ₗ[O] E2 n)
    (eTwo : ∀ n, (T.E n).Hc2 ≃ₗ[O] (∀ q, cokFam (ψn q) n) × E2 n)
    (heTwo : ∀ n x, eTwo n (T.pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2 n (eTwo (n + 1) x)) :
    T.limHc2 ≃ₗ[O] (∀ q, Wq q ⧸ LinearMap.range (ψ q)) × seqLim pE2 :=
  (seqLimEquivOfEquiv (A := fun n => (T.E n).Hc2)
      (B := fun n => (∀ q, cokFam (ψn q) n) × E2 n) T.pHc2
      (prodTrans (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2) eTwo heTwo).trans
    ((seqLimProdEquiv (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2).trans
      (LinearEquiv.prodCongr
        ((seqLimPiEquiv (P := fun q n => cokFam (ψn q) n)
            fun q => cokTrans (v q) (ψn q) (hψn q)).trans
          (LinearEquiv.piCongrRight fun q => coneCokκ Wq ψ V v ψn hψn κ hκ hfin q).symm)
        (LinearEquiv.refl O _)))

end Active

section AssemblyActive

variable {O : Type} [CommRing O] (R : Type) [CommRing R] [Algebra O R] [Module.Flat O R]
  (T : K16Tower.{0, 0} O) {ι : Type} [Fintype ι] [DecidableEq ι] (Wq : ι → Type)
  [∀ q, AddCommGroup (Wq q)] [∀ q, Module O (Wq q)] (ψ : ∀ q, Wq q →ₗ[O] Wq q)

/-- **`R ⊗ lim H¹(RΓ(Y, B_n)) ≃ ∀ q, ker (R ⊗ ψ q)`** with an active summand killed by `2`. -/
def coneKerEquivActive {L : Type} [AddCommGroup L] [Module O L]
    (e : T.limHc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψ q)) × L) (hL : ∀ z : L, 2 • z = 0)
    (h2 : IsUnit (2 : R)) :
    R ⊗[O] T.limHc1 ≃ₗ[R] ∀ q, LinearMap.ker ((ψ q).baseChange R) :=
  e.baseChange O R _ _ ≪≫ₗ baseChangeDropActive R h2 hL ≪≫ₗ baseChangePiKerEquiv R Wq ψ

/-- **`R ⊗ lim H²(RΓ(Y, B_n)) ≃ ∀ q, coker (R ⊗ ψ q)`** with an active summand killed by `2`. -/
def coneCokEquivActive {L : Type} [AddCommGroup L] [Module O L]
    (e : T.limHc2 ≃ₗ[O] (∀ q, Wq q ⧸ LinearMap.range (ψ q)) × L) (hL : ∀ z : L, 2 • z = 0)
    (h2 : IsUnit (2 : R)) :
    R ⊗[O] T.limHc2 ≃ₗ[R] ∀ q, (R ⊗[O] Wq q) ⧸ LinearMap.range ((ψ q).baseChange R) :=
  e.baseChange O R _ _ ≪≫ₗ baseChangeDropActive R h2 hL ≪≫ₗ baseChangePiCokEquiv R Wq ψ

variable [∀ q, Module.Free O (Wq q)] [∀ q, Module.Finite O (Wq q)]

/-- **The (K16) cone data from limits, with `R`-linear identifications.** -/
def K16ConeData.ofLimitsR
    (hT : Function.Injective T.limF₁ ∧ Function.Exact T.limF₁ T.limPi₁ ∧
      Function.Exact T.limF₂ T.limC₂)
    (e₃R : R ⊗[O] T.limHc1 ≃ₗ[R] ∀ q, LinearMap.ker ((ψ q).baseChange R))
    (e₆R : R ⊗[O] T.limHc2 ≃ₗ[R] ∀ q, (R ⊗[O] Wq q) ⧸ LinearMap.range ((ψ q).baseChange R))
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
  π₁ := e₃R.toLinearMap ∘ₗ T.limPi₁.baseChange R
  h₁ := (baseChange_exact_of_flat R hT.2.1).comp_injective _ e₃R.injective (map_zero e₃R)
  f₂ := T.limF₂.baseChange R
  c₂ := e₆R.toLinearMap ∘ₗ T.limC₂.baseChange R
  hex := (baseChange_exact_of_flat R hT.2.2).comp_injective _ e₆R.injective (map_zero e₆R)

/-- **The old statement is a special case**: `ofLimits` is `ofLimitsR` with the identifications
`coneKerEquiv`, `coneCokEquiv` (no active summand). -/
theorem K16ConeData.ofLimits_eq_ofLimitsR
    (hT : Function.Injective T.limF₁ ∧ Function.Exact T.limF₁ T.limPi₁ ∧
      Function.Exact T.limF₂ T.limC₂)
    (e₃ : T.limHc1 ≃ₗ[O] ∀ q, LinearMap.ker (ψ q))
    (e₆ : T.limHc2 ≃ₗ[O] ∀ q, Wq q ⧸ LinearMap.range (ψ q))
    (hφ : ∀ q, Function.Injective ((ψ q).baseChange R)) :
    K16ConeData.ofLimits R T Wq ψ hT e₃ e₆ hφ =
      K16ConeData.ofLimitsR R T Wq ψ hT (coneKerEquiv R T Wq ψ e₃) (coneCokEquiv R T Wq ψ e₆)
        hφ := by
  unfold K16ConeData.ofLimits K16ConeData.ofLimitsR
  rfl

end AssemblyActive

section EtaleActive

variable (K : Type) [Field K] [NumberField K] (M : ℕ) {X : ℕ → EtaleAb (k16U K M)}
  {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, cycLevel n →+* End (X n)}
  (hc : IsCompatAction cycTransition X τ act)

/-- **`K16ConeData.ofEtale` with active summands.** As `ofEtale`, but the finite-level
identifications are `eOne n : H¹(RΓ(Y, B_n)) ≃ (∀ q, ker ψ_{q,n}) × E¹_n` and
`eTwo n : H²(RΓ(Y, B_n)) ≃ (∀ q, coker ψ_{q,n}) × E²_n`, natural in `n`, with `E^i_n` killed by
`2`, and `2` is a unit of `R`. -/
def K16ConeData.ofEtaleWithActive (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R))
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
    (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module cycIwasawaRing (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[cycIwasawaRing] E1 n) (hE1 : ∀ n (z : E1 n), 2 • z = 0)
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      (∀ q, LinearMap.ker (ψn q n)) × E1 n)
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1 n (eOne (n + 1) x))
    (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module cycIwasawaRing (E2 n)]
    (pE2 : ∀ n, E2 (n + 1) →ₗ[cycIwasawaRing] E2 n) (hE2 : ∀ n (z : E2 n), 2 • z = 0)
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
      (∀ q, cokFam (ψn q) n) × E2 n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2 n (eTwo (n + 1) x)) :
    K16ConeData R :=
  K16ConeData.ofLimitsR R (katoK16LamTower K M hc) Wq ψ
    (katoK16Lam_iwasawa_exact K M hL hM hloc hc)
    (coneKerEquivActive R (katoK16LamTower K M hc) Wq ψ
      (coneE₃Active (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ E1 pE1 eOne heOne)
      (seqLim_two_nsmul pE1 hE1) h2)
    (coneCokEquivActive R (katoK16LamTower K M hc) Wq ψ
      (coneE₆Active (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ hfin E2 pE2 eTwo heTwo)
      (seqLim_two_nsmul pE2 hE2) h2) hφ

/-- **`K16ConeData.ofEtaleCyc` with active summands** (cyclotomic cones at the places of `ι`). -/
def K16ConeData.ofEtaleCycWithActive (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R))
    {ι : Type} [Fintype ι] [DecidableEq ι] (κι : ι → Type) [∀ q, Fintype (κι q)]
    [∀ q, DecidableEq (κι q)] (Wb : ι → Type) [∀ q, AddCommGroup (Wb q)]
    [∀ q, Module ℤ_[2] (Wb q)] [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    (b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)) (Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q)
    (σ : ι → cycIwasawaRingˣ)
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module cycIwasawaRing (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[cycIwasawaRing] E1 n) (hE1 : ∀ n (z : E1 n), 2 • z = 0)
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      (∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) × E1 n)
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
          fun q => kerTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) pE1 n (eOne (n + 1) x))
    (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module cycIwasawaRing (E2 n)]
    (pE2 : ∀ n, E2 (n + 1) →ₗ[cycIwasawaRing] E2 n) (hE2 : ∀ n (z : E2 n), 2 • z = 0)
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
      (∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) × E2 n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) (B := E2)
        (piTrans (P := fun q n => cokFam (cycConeN (b q) (Fr q) (σ q)) n)
          fun q => cokTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) pE2 n (eTwo (n + 1) x)) :
    K16ConeData R :=
  K16ConeData.ofEtaleWithActive K M hc hL hM hloc R h2
    (fun q => TensorProduct ℤ_[2] cycIwasawaRing (Wb q)) (fun q => cycCone (Fr q) (σ q)) hφ
    (fun q => cycConeLevel (κι q)) (fun q => cycConeTrans (κι q))
    (fun q => cycConeN (b q) (Fr q) (σ q)) (fun q => cycConeN_isSeqHom (b q) (Fr q) (σ q))
    (fun _ n => cycConeLevel_finite n) (fun q => cycKappa (b q))
    (fun q => cycKappa_cone (b q) (Fr q) (σ q)) E1 pE1 hE1 eOne heOne E2 pE2 hE2 eTwo heTwo

end EtaleActive

end ZInQ.Manuscript.RC.Even
