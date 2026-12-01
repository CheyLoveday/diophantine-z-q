import ZInQKernel.Contrib.OneProof.IwasawaLimitConeDataActive

/-!
# Lane L3, edition 7: active summands killed by `2^k`

Edition 6 allowed an extra summand `E^i_n` killed by `2` in the finite-level identifications.
At old bad primes, `H¹(I_q, T)` is free plus a finite `2`-group, so the torsion is bounded by
`2^k` for a fixed `k` (independent of `n`). This file generalizes edition 6 to that case.

Generic (namespace `ZInQ.Manuscript.RC.IwasawaLimit`):
* `seqLim_two_pow_nsmul`: the limit of a system killed by `2^k` is killed by `2^k`.
* `tensor_eq_zero_of_two_pow_nsmul`: `R ⊗ L = 0` when `L` is killed by `2^k` and `2` is a unit of
  `R`.
* `baseChangeDropActivePow`: `R ⊗ (X × L) ≃ R ⊗ X` in that situation.
* `two_pow_one_nsmul_of_two_nsmul`, `baseChangeDropActive_eq_pow`: edition 6 is the case `k = 1`.

Cone data (namespace `ZInQ.Manuscript.RC.Even`):
* `coneE₃ActivePow`, `coneE₆ActivePow`: the same equivalences as `coneE₃Active`, `coneE₆Active`
  (they do not use the torsion bound; equal by definition, `coneE₃ActivePow_eq`,
  `coneE₆ActivePow_eq`).
* `coneKerEquivActivePow`, `coneCokEquivActivePow`: `R ⊗ lim H^i ≃ ∀ q, ker/coker (R ⊗ ψ q)` with
  the extra limit killed by `2^k`.
* `K16ConeData.ofEtaleWithActivePow`, `K16ConeData.ofEtaleCycWithActivePow`: the `2^k` versions,
  with `ofEtaleWithActive_eq_pow`, `ofEtaleCycWithActive_eq_pow` (the edition-6 statements are
  the case `k = 1`).
-/

noncomputable section

open TensorProduct AlgebraicGeometry CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16Finiteness

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u v w

section TwoPow

variable {O : Type u} [CommRing O]

/-- The limit of a system killed by `2^k` is killed by `2^k`. -/
theorem seqLim_two_pow_nsmul {E : ℕ → Type v} [∀ n, AddCommGroup (E n)] [∀ n, Module O (E n)]
    (pE : ∀ n, E (n + 1) →ₗ[O] E n) (k : ℕ) (hE : ∀ n (z : E n), (2 ^ k : ℕ) • z = 0)
    (z : seqLim pE) : (2 ^ k : ℕ) • z = 0 := by
  apply Subtype.ext
  funext n
  exact hE n ((z : ∀ n, E n) n)

/-- `R ⊗ L = 0` when `L` is killed by `2^k` and `2` is a unit of `R`. -/
theorem tensor_eq_zero_of_two_pow_nsmul (R : Type w) [CommRing R] [Algebra O R]
    (h2 : IsUnit (2 : R)) (k : ℕ) {L : Type v} [AddCommGroup L] [Module O L]
    (hL : ∀ z : L, (2 ^ k : ℕ) • z = 0) (x : R ⊗[O] L) : x = 0 := by
  have hk : ∀ y : R ⊗[O] L, (2 ^ k : ℕ) • y = 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul r m => rw [← TensorProduct.tmul_smul, hL m, tmul_zero]
    | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  obtain ⟨c, hc⟩ := h2
  have hx : x = (((c⁻¹ : Rˣ) : R) ^ k) • ((2 ^ k : ℕ) • x) := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ← hc,
      Units.inv_mul, one_pow, one_smul]
  rw [hx, hk, smul_zero]

/-- **Dropping an active summand killed by `2^k`.** -/
def baseChangeDropActivePow (R : Type) [CommRing R] [Algebra O R] (h2 : IsUnit (2 : R))
    (k : ℕ) {X L : Type} [AddCommGroup X] [Module O X] [AddCommGroup L] [Module O L]
    (hL : ∀ z : L, (2 ^ k : ℕ) • z = 0) : R ⊗[O] (X × L) ≃ₗ[R] R ⊗[O] X :=
  TensorProduct.prodRight O R R X L ≪≫ₗ
    prodSndZeroEquiv (tensor_eq_zero_of_two_pow_nsmul R h2 k hL)

/-- "Killed by `2`" is "killed by `2^1`". -/
theorem two_pow_one_nsmul_of_two_nsmul {L : Type v} [AddCommGroup L]
    (hL : ∀ z : L, 2 • z = 0) (z : L) : (2 ^ 1 : ℕ) • z = 0 := by
  rw [pow_one]
  exact hL z

/-- Edition 6's `baseChangeDropActive` is the case `k = 1`. -/
theorem baseChangeDropActive_eq_pow (R : Type) [CommRing R] [Algebra O R]
    (h2 : IsUnit (2 : R)) {X L : Type} [AddCommGroup X] [Module O X] [AddCommGroup L]
    [Module O L] (hL : ∀ z : L, 2 • z = 0) :
    baseChangeDropActive (O := O) (X := X) R h2 hL =
      baseChangeDropActivePow (O := O) (X := X) R h2 1 (two_pow_one_nsmul_of_two_nsmul hL) :=
  rfl

end TwoPow

end ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript.RC.IwasawaLimit

section ActivePow

variable {O : Type} [CommRing O] (T : K16Tower.{0, 0} O) {ι : Type} (Wq : ι → Type)
  [∀ q, AddCommGroup (Wq q)] [∀ q, Module O (Wq q)] (ψ : ∀ q, Wq q →ₗ[O] Wq q)
  (V : ι → ℕ → Type) [∀ q n, AddCommGroup (V q n)] [∀ q n, Module O (V q n)]
  (v : ∀ q n, V q (n + 1) →ₗ[O] V q n) (ψn : ∀ q n, V q n →ₗ[O] V q n)
  (hψn : ∀ q, IsSeqHom (v q) (v q) (ψn q))
  (κ : ∀ q, Wq q ≃ₗ[O] seqLim (v q))
  (hκ : ∀ q x, κ q (ψ q x) = seqLimMap (v q) (v q) (ψn q) (hψn q) (κ q x))

/-- `coneE₃Active` for the `2^k` variant (the equivalence does not use the torsion bound). -/
def coneE₃ActivePow (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module O (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[O] E1 n)
    (eOne : ∀ n, (T.E n).Hc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψn q n)) × E1 n)
    (heOne : ∀ n x, eOne n (T.pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1 n (eOne (n + 1) x)) :
    T.limHc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψ q)) × seqLim pE1 :=
  coneE₃Active T Wq ψ V v ψn hψn κ hκ E1 pE1 eOne heOne

theorem coneE₃ActivePow_eq (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module O (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[O] E1 n)
    (eOne : ∀ n, (T.E n).Hc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψn q n)) × E1 n)
    (heOne : ∀ n x, eOne n (T.pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1 n (eOne (n + 1) x)) :
    coneE₃ActivePow T Wq ψ V v ψn hψn κ hκ E1 pE1 eOne heOne =
      coneE₃Active T Wq ψ V v ψn hψn κ hκ E1 pE1 eOne heOne :=
  rfl

/-- `coneE₆Active` for the `2^k` variant. -/
def coneE₆ActivePow (hfin : ∀ q n, Finite (V q n)) (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)]
    [∀ n, Module O (E2 n)] (pE2 : ∀ n, E2 (n + 1) →ₗ[O] E2 n)
    (eTwo : ∀ n, (T.E n).Hc2 ≃ₗ[O] (∀ q, cokFam (ψn q) n) × E2 n)
    (heTwo : ∀ n x, eTwo n (T.pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2 n (eTwo (n + 1) x)) :
    T.limHc2 ≃ₗ[O] (∀ q, Wq q ⧸ LinearMap.range (ψ q)) × seqLim pE2 :=
  coneE₆Active T Wq ψ V v ψn hψn κ hκ hfin E2 pE2 eTwo heTwo

theorem coneE₆ActivePow_eq (hfin : ∀ q n, Finite (V q n)) (E2 : ℕ → Type)
    [∀ n, AddCommGroup (E2 n)] [∀ n, Module O (E2 n)] (pE2 : ∀ n, E2 (n + 1) →ₗ[O] E2 n)
    (eTwo : ∀ n, (T.E n).Hc2 ≃ₗ[O] (∀ q, cokFam (ψn q) n) × E2 n)
    (heTwo : ∀ n x, eTwo n (T.pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2 n (eTwo (n + 1) x)) :
    coneE₆ActivePow T Wq ψ V v ψn hψn κ hκ hfin E2 pE2 eTwo heTwo =
      coneE₆Active T Wq ψ V v ψn hψn κ hκ hfin E2 pE2 eTwo heTwo :=
  rfl

end ActivePow

section AssemblyActivePow

variable {O : Type} [CommRing O] (R : Type) [CommRing R] [Algebra O R] [Module.Flat O R]
  (T : K16Tower.{0, 0} O) {ι : Type} [Fintype ι] [DecidableEq ι] (Wq : ι → Type)
  [∀ q, AddCommGroup (Wq q)] [∀ q, Module O (Wq q)] (ψ : ∀ q, Wq q →ₗ[O] Wq q)

/-- `R ⊗ lim H¹ ≃ ∀ q, ker (R ⊗ ψ q)` with an active summand killed by `2^k`. -/
def coneKerEquivActivePow {L : Type} [AddCommGroup L] [Module O L]
    (e : T.limHc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψ q)) × L) (k : ℕ)
    (hL : ∀ z : L, (2 ^ k : ℕ) • z = 0) (h2 : IsUnit (2 : R)) :
    R ⊗[O] T.limHc1 ≃ₗ[R] ∀ q, LinearMap.ker ((ψ q).baseChange R) :=
  e.baseChange O R _ _ ≪≫ₗ baseChangeDropActivePow R h2 k hL ≪≫ₗ baseChangePiKerEquiv R Wq ψ

/-- `R ⊗ lim H² ≃ ∀ q, coker (R ⊗ ψ q)` with an active summand killed by `2^k`. -/
def coneCokEquivActivePow {L : Type} [AddCommGroup L] [Module O L]
    (e : T.limHc2 ≃ₗ[O] (∀ q, Wq q ⧸ LinearMap.range (ψ q)) × L) (k : ℕ)
    (hL : ∀ z : L, (2 ^ k : ℕ) • z = 0) (h2 : IsUnit (2 : R)) :
    R ⊗[O] T.limHc2 ≃ₗ[R] ∀ q, (R ⊗[O] Wq q) ⧸ LinearMap.range ((ψ q).baseChange R) :=
  e.baseChange O R _ _ ≪≫ₗ baseChangeDropActivePow R h2 k hL ≪≫ₗ baseChangePiCokEquiv R Wq ψ

theorem coneKerEquivActive_eq_pow {L : Type} [AddCommGroup L] [Module O L]
    (e : T.limHc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψ q)) × L) (hL : ∀ z : L, 2 • z = 0)
    (h2 : IsUnit (2 : R)) :
    coneKerEquivActive R T Wq ψ e hL h2 =
      coneKerEquivActivePow R T Wq ψ e 1 (two_pow_one_nsmul_of_two_nsmul hL) h2 :=
  rfl

theorem coneCokEquivActive_eq_pow {L : Type} [AddCommGroup L] [Module O L]
    (e : T.limHc2 ≃ₗ[O] (∀ q, Wq q ⧸ LinearMap.range (ψ q)) × L) (hL : ∀ z : L, 2 • z = 0)
    (h2 : IsUnit (2 : R)) :
    coneCokEquivActive R T Wq ψ e hL h2 =
      coneCokEquivActivePow R T Wq ψ e 1 (two_pow_one_nsmul_of_two_nsmul hL) h2 :=
  rfl

end AssemblyActivePow

section EtaleActivePow

variable (K : Type) [Field K] [NumberField K] (M : ℕ) {X : ℕ → EtaleAb (k16U K M)}
  {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, cycLevel n →+* End (X n)}
  (hc : IsCompatAction cycTransition X τ act)

/-- **`K16ConeData.ofEtale` with active summands killed by `2^k`.** -/
def K16ConeData.ofEtaleWithActivePow (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) (k : ℕ)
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
    (pE1 : ∀ n, E1 (n + 1) →ₗ[cycIwasawaRing] E1 n)
    (hE1 : ∀ n (z : E1 n), (2 ^ k : ℕ) • z = 0)
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      (∀ q, LinearMap.ker (ψn q n)) × E1 n)
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1 n (eOne (n + 1) x))
    (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module cycIwasawaRing (E2 n)]
    (pE2 : ∀ n, E2 (n + 1) →ₗ[cycIwasawaRing] E2 n)
    (hE2 : ∀ n (z : E2 n), (2 ^ k : ℕ) • z = 0)
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
      (∀ q, cokFam (ψn q) n) × E2 n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2 n (eTwo (n + 1) x)) :
    K16ConeData R :=
  K16ConeData.ofLimitsR R (katoK16LamTower K M hc) Wq ψ
    (katoK16Lam_iwasawa_exact K M hL hM hloc hc)
    (coneKerEquivActivePow R (katoK16LamTower K M hc) Wq ψ
      (coneE₃ActivePow (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ E1 pE1 eOne heOne) k
      (seqLim_two_pow_nsmul pE1 k hE1) h2)
    (coneCokEquivActivePow R (katoK16LamTower K M hc) Wq ψ
      (coneE₆ActivePow (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ hfin E2 pE2 eTwo heTwo) k
      (seqLim_two_pow_nsmul pE2 k hE2) h2) hφ

/-- **Edition 6 is the case `k = 1`.** -/
theorem K16ConeData.ofEtaleWithActive_eq_pow (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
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
    K16ConeData.ofEtaleWithActive K M hc hL hM hloc R h2 Wq ψ hφ V v ψn hψn hfin κ hκ
        E1 pE1 hE1 eOne heOne E2 pE2 hE2 eTwo heTwo =
      K16ConeData.ofEtaleWithActivePow K M hc hL hM hloc R h2 1 Wq ψ hφ V v ψn hψn hfin κ hκ
        E1 pE1 (fun n => two_pow_one_nsmul_of_two_nsmul (hE1 n)) eOne heOne
        E2 pE2 (fun n => two_pow_one_nsmul_of_two_nsmul (hE2 n)) eTwo heTwo :=
  rfl

/-- **`K16ConeData.ofEtaleCyc` with active summands killed by `2^k`.** -/
def K16ConeData.ofEtaleCycWithActivePow (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) (k : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (κι : ι → Type) [∀ q, Fintype (κι q)]
    [∀ q, DecidableEq (κι q)] (Wb : ι → Type) [∀ q, AddCommGroup (Wb q)]
    [∀ q, Module ℤ_[2] (Wb q)] [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    (b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)) (Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q)
    (σ : ι → cycIwasawaRingˣ)
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module cycIwasawaRing (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[cycIwasawaRing] E1 n)
    (hE1 : ∀ n (z : E1 n), (2 ^ k : ℕ) • z = 0)
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      (∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) × E1 n)
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
          fun q => kerTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) pE1 n (eOne (n + 1) x))
    (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module cycIwasawaRing (E2 n)]
    (pE2 : ∀ n, E2 (n + 1) →ₗ[cycIwasawaRing] E2 n)
    (hE2 : ∀ n (z : E2 n), (2 ^ k : ℕ) • z = 0)
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
      (∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) × E2 n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) (B := E2)
        (piTrans (P := fun q n => cokFam (cycConeN (b q) (Fr q) (σ q)) n)
          fun q => cokTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) pE2 n (eTwo (n + 1) x)) :
    K16ConeData R :=
  K16ConeData.ofEtaleWithActivePow K M hc hL hM hloc R h2 k
    (fun q => TensorProduct ℤ_[2] cycIwasawaRing (Wb q)) (fun q => cycCone (Fr q) (σ q)) hφ
    (fun q => cycConeLevel (κι q)) (fun q => cycConeTrans (κι q))
    (fun q => cycConeN (b q) (Fr q) (σ q)) (fun q => cycConeN_isSeqHom (b q) (Fr q) (σ q))
    (fun _ n => cycConeLevel_finite n) (fun q => cycKappa (b q))
    (fun q => cycKappa_cone (b q) (Fr q) (σ q)) E1 pE1 hE1 eOne heOne E2 pE2 hE2 eTwo heTwo

/-- **Edition 6's cyclotomic statement is the case `k = 1`.** -/
theorem K16ConeData.ofEtaleCycWithActive_eq_pow (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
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
    K16ConeData.ofEtaleCycWithActive K M hc hL hM hloc R h2 κι Wb b Fr σ hφ
        E1 pE1 hE1 eOne heOne E2 pE2 hE2 eTwo heTwo =
      K16ConeData.ofEtaleCycWithActivePow K M hc hL hM hloc R h2 1 κι Wb b Fr σ hφ
        E1 pE1 (fun n => two_pow_one_nsmul_of_two_nsmul (hE1 n)) eOne heOne
        E2 pE2 (fun n => two_pow_one_nsmul_of_two_nsmul (hE2 n)) eTwo heTwo :=
  rfl

end EtaleActivePow

end ZInQ.Manuscript.RC.Even
