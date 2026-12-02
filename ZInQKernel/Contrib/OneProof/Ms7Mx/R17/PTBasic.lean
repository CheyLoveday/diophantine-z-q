import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.NSWPoitouTate

/-!
# Cochain-level helpers for the comparison with Poitou–Tate

Underlying functions of continuous cochains, the cup product with a degree-zero class, and the
vanishing of the local duality pairing on a coboundary against a cocycle.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT

section Generic

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type u} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]

theorem cochain_ext {n : ℕ} (x y : (contCochains k G M).X n) (h : ∀ g, cFun x g = cFun y g) :
    x = y := Subtype.ext (funext h)

theorem cFun_add {n : ℕ} (x y : (contCochains k G M).X n) (g : Fin n → G) :
    cFun (x + y) g = cFun x g + cFun y g := rfl

theorem cFun_smul {n : ℕ} (c : k) (x : (contCochains k G M).X n) (g : Fin n → G) :
    cFun (c • x) g = c • cFun x g := rfl

end Generic

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

section Res

variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
  [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M]

theorem cFun_res (n : ℕ) (y : (gl K S M).X n) (v : Places K S) (g : Fin n → Gloc K v.1) :
    cFun (((rs K S M).f n n rfl y v : (lc K S M v).X n) :
      (contCochains (ZMod 2) (Gloc K v.1) (ResMod (locMap K S v.1) M)).X n) g =
      cFun (y : (contCochains (ZMod 2) (GKS K S) M).X n) (fun i => locMap K S v.1 (g i)) := by
  rfl

end Res

section Pair

variable {A B T : Type} [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction (GKS K S) A]
  [SMulCommClass (GKS K S) (ZMod 2) A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
  [AddCommGroup B] [Module (ZMod 2) B] [DistribMulAction (GKS K S) B]
  [SMulCommClass (GKS K S) (ZMod 2) B] [TopologicalSpace B] [ContinuousAdd B]
  [ContinuousConstSMul (ZMod 2) B] [ContinuousSMul (GKS K S) B]
  [AddCommGroup T] [Module (ZMod 2) T] [DistribMulAction (GKS K S) T]
  [SMulCommClass (GKS K S) (ZMod 2) T] [TopologicalSpace T] [ContinuousAdd T]
  [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T]
  (β : A →ₗ[ZMod 2] B →ₗ[ZMod 2] T)
  (hβ : ∀ (g : GKS K S) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
  (hβc : Continuous fun x : A × B => β x.1 x.2)

/-- The local cup product, at one place, on underlying functions. -/
theorem cFun_localSumPair (p q n : ℕ) (h : (p : ℤ) + q = n) (x : (lo K S A).X p)
    (y : (lo K S B).X q) (v : Places K S) (g : Fin n → Gloc K v.1) :
    cFun (((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) β hβ hβc).P p q n h x y v : (lc K S T v).X n) :
      (contCochains (ZMod 2) (Gloc K v.1) (ResMod (locMap K S v.1) T)).X n) g =
      cupFun (resPairing (ZMod 2) (GKS K S) β (locMap K S v.1)) p q n (by omega)
        (cFun ((x v : (lc K S A v).X p) :
          (contCochains (ZMod 2) (Gloc K v.1) (ResMod (locMap K S v.1) A)).X p))
        (cFun ((y v : (lc K S B v).X q) :
          (contCochains (ZMod 2) (Gloc K v.1) (ResMod (locMap K S v.1) B)).X q)) g := by
  rfl

omit [NumberField K] in
/-- The global cup product on underlying functions. -/
theorem cFun_globalPair (p q n : ℕ) (h : (p : ℤ) + q = n) (x : (gl K S A).X p)
    (y : (gl K S B).X q) (g : Fin n → GKS K S) :
    cFun (((globalPair (ZMod 2) (GKS K S) β hβ hβc).P p q n h x y : (gl K S T).X n) :
      (contCochains (ZMod 2) (GKS K S) T).X n) g =
      cupFun β p q n (by omega) (cFun (x : (contCochains (ZMod 2) (GKS K S) A).X p))
        (cFun (y : (contCochains (ZMod 2) (GKS K S) B).X q)) g := by
  rfl

end Pair

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic
