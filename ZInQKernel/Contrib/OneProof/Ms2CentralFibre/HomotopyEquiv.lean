import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.FourModel
import ZInQKernel.Contrib.OneProof.MsLemma88.BaseChange

/-!
# A homotopy inverse of four-term matrix complexes identifies their matrix cohomology

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3940–3968: "Retained homotopy inverses remain
homotopy inverses", "the base change of the two inverse identities is again the two inverse
identities") and Lemma 9.1 (tex 4391–4451).

For a cochain map `f : C → C'` of four-term matrix complexes over a field with a homotopy inverse
`g` (`MsLemma88.FourHom`, `MsLemma88.FourHomotopyInverse`), the maps induced by `f` on the matrix
cohomology are isomorphisms, with inverses induced by `g`:

* `kerMapEquiv` (degree 0), `midMapEquiv` (degrees 1, 2), `cokerMapEquiv` (degree 3)
  (definitions, the inverse identities PROVED);
* **`FourHomotopyInverse.e0Equiv`, `e1Equiv`, `e2Equiv`, `e3Equiv`** (definitions):
  `ker d⁰ ≃ ker d'⁰`, `matHi C ≃ matHi C'`, each the map induced by `f`
  (`e1Equiv_mk`: on the class of a cycle `v`, the class of `f₁ v`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open Matrix
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.GenuineSelmerB (matH1 matH2 matH3)
open ZInQ.Contrib.OneProof.MsLemma88 (FourHom FourHomotopyInverse)

variable {K : Type} [Field K]

section Generic

variable {α0 α1 α2 β0 β1 β2 : Type} [Fintype α0] [Fintype α1] [Fintype β0] [Fintype β1]
  [Fintype α2] [Fintype β2]

/-- The map induced on `ker d_B / im d_A` by matrices commuting with the differentials.
Definition. -/
def midMapOf (dA : Matrix α1 α0 K) (dB : Matrix α2 α1 K) (eA : Matrix β1 β0 K)
    (eB : Matrix β2 β1 K) (F0 : Matrix β0 α0 K) (F1 : Matrix β1 α1 K) (F2 : Matrix β2 α2 K)
    (c0 : F1 * dA = eA * F0) (c1 : F2 * dB = eB * F1) :
    (LinearMap.ker dB.mulVecLin ⧸ (LinearMap.range dA.mulVecLin).comap
        (LinearMap.ker dB.mulVecLin).subtype) →ₗ[K]
      (LinearMap.ker eB.mulVecLin ⧸ (LinearMap.range eA.mulVecLin).comap
        (LinearMap.ker eB.mulVecLin).subtype) :=
  Submodule.mapQ _ _ (F1.mulVecLin.restrict (p := LinearMap.ker dB.mulVecLin)
      (q := LinearMap.ker eB.mulVecLin) (fun v hv => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← c1, ← Matrix.mulVec_mulVec, hv,
          Matrix.mulVec_zero]))
    (fun v hv => by
      obtain ⟨w, hw⟩ := hv
      refine ⟨F0 *ᵥ w, ?_⟩
      change eA *ᵥ (F0 *ᵥ w) = F1 *ᵥ v.1
      rw [Matrix.mulVec_mulVec, ← c0, ← Matrix.mulVec_mulVec]
      exact congrArg _ hw)

omit [Fintype β2] in
theorem midMapOf_mk (dA : Matrix α1 α0 K) (dB : Matrix α2 α1 K) (eA : Matrix β1 β0 K)
    (eB : Matrix β2 β1 K) (F0 : Matrix β0 α0 K) (F1 : Matrix β1 α1 K) (F2 : Matrix β2 α2 K)
    (c0 : F1 * dA = eA * F0) (c1 : F2 * dB = eB * F1) (v : LinearMap.ker dB.mulVecLin) :
    ∃ h : F1 *ᵥ v.1 ∈ LinearMap.ker eB.mulVecLin,
      midMapOf dA dB eA eB F0 F1 F2 c0 c1 (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk ⟨F1 *ᵥ v.1, h⟩ :=
  ⟨_, rfl⟩

/-- `G F = 1 + d h + h d` induces the identity on `ker d_B / im d_A`. PROVED. -/
theorem midMapOf_comp [DecidableEq α1] (dA : Matrix α1 α0 K) (dB : Matrix α2 α1 K) (eA : Matrix β1 β0 K)
    (eB : Matrix β2 β1 K) (F0 : Matrix β0 α0 K) (F1 : Matrix β1 α1 K) (F2 : Matrix β2 α2 K)
    (G0 : Matrix α0 β0 K) (G1 : Matrix α1 β1 K) (G2 : Matrix α2 β2 K)
    (c0 : F1 * dA = eA * F0) (c1 : F2 * dB = eB * F1)
    (c0' : G1 * eA = dA * G0) (c1' : G2 * eB = dB * G1)
    (h1 : Matrix α0 α1 K) (h2 : Matrix α1 α2 K) (e1 : G1 * F1 = 1 + dA * h1 + h2 * dB) :
    (midMapOf eA eB dA dB G0 G1 G2 c0' c1') ∘ₗ (midMapOf dA dB eA eB F0 F1 F2 c0 c1) =
      LinearMap.id := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro v
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
  rw [Submodule.Quotient.eq]
  refine ⟨h1 *ᵥ v.1, ?_⟩
  have hv : dB *ᵥ v.1 = 0 := v.2
  change dA *ᵥ (h1 *ᵥ v.1) = G1 *ᵥ (F1 *ᵥ v.1) - v.1
  rw [show G1 *ᵥ (F1 *ᵥ v.1) = (G1 * F1) *ᵥ v.1 from Matrix.mulVec_mulVec _ _ _, e1,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    show (h2 * dB) *ᵥ v.1 = h2 *ᵥ (dB *ᵥ v.1) from (Matrix.mulVec_mulVec _ _ _).symm, hv,
    Matrix.mulVec_zero, add_zero, show (dA * h1) *ᵥ v.1 = dA *ᵥ (h1 *ᵥ v.1) from
      (Matrix.mulVec_mulVec _ _ _).symm]
  abel

/-- **The isomorphism `ker d_B / im d_A ≃ ker e_B / im e_A` induced by a homotopy inverse pair.**
Definition. -/
def midMapEquiv [DecidableEq α1] [DecidableEq β1] (dA : Matrix α1 α0 K) (dB : Matrix α2 α1 K) (eA : Matrix β1 β0 K)
    (eB : Matrix β2 β1 K) (F0 : Matrix β0 α0 K) (F1 : Matrix β1 α1 K) (F2 : Matrix β2 α2 K)
    (G0 : Matrix α0 β0 K) (G1 : Matrix α1 β1 K) (G2 : Matrix α2 β2 K)
    (c0 : F1 * dA = eA * F0) (c1 : F2 * dB = eB * F1)
    (c0' : G1 * eA = dA * G0) (c1' : G2 * eB = dB * G1)
    (h1 : Matrix α0 α1 K) (h2 : Matrix α1 α2 K) (k1 : Matrix β0 β1 K) (k2 : Matrix β1 β2 K)
    (e1 : G1 * F1 = 1 + dA * h1 + h2 * dB) (e1' : F1 * G1 = 1 + eA * k1 + k2 * eB) :
    (LinearMap.ker dB.mulVecLin ⧸ (LinearMap.range dA.mulVecLin).comap
        (LinearMap.ker dB.mulVecLin).subtype) ≃ₗ[K]
      (LinearMap.ker eB.mulVecLin ⧸ (LinearMap.range eA.mulVecLin).comap
        (LinearMap.ker eB.mulVecLin).subtype) :=
  LinearEquiv.ofLinearMap (midMapOf dA dB eA eB F0 F1 F2 c0 c1) (midMapOf eA eB dA dB G0 G1 G2 c0' c1')
    (midMapOf_comp eA eB dA dB G0 G1 G2 F0 F1 F2 c0' c1' c0 c1 k1 k2 e1')
    (midMapOf_comp dA dB eA eB F0 F1 F2 G0 G1 G2 c0 c1 c0' c1' h1 h2 e1)

end Generic

section Ends

variable {α0 α1 β0 β1 : Type} [Fintype α0] [Fintype α1] [Fintype β0] [Fintype β1]

/-- **The isomorphism `ker d ≃ ker e` in degree zero.** Definition. -/
def kerMapEquiv [DecidableEq α0] [DecidableEq β0] (d : Matrix α1 α0 K) (e : Matrix β1 β0 K) (F0 : Matrix β0 α0 K)
    (F1 : Matrix β1 α1 K) (G0 : Matrix α0 β0 K) (G1 : Matrix α1 β1 K)
    (c0 : F1 * d = e * F0) (c0' : G1 * e = d * G0) (h1 : Matrix α0 α1 K) (k1 : Matrix β0 β1 K)
    (e0 : G0 * F0 = 1 + h1 * d) (e0' : F0 * G0 = 1 + k1 * e) :
    LinearMap.ker d.mulVecLin ≃ₗ[K] LinearMap.ker e.mulVecLin :=
  LinearEquiv.ofLinearMap
    (F0.mulVecLin.restrict (p := LinearMap.ker d.mulVecLin) (q := LinearMap.ker e.mulVecLin)
      (fun v hv => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← c0, ← Matrix.mulVec_mulVec, hv,
          Matrix.mulVec_zero]))
    (G0.mulVecLin.restrict (p := LinearMap.ker e.mulVecLin) (q := LinearMap.ker d.mulVecLin)
      (fun v hv => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← c0', ← Matrix.mulVec_mulVec, hv,
          Matrix.mulVec_zero]))
    (LinearMap.ext fun v => Subtype.ext (by
      have hv : e *ᵥ v.1 = 0 := v.2
      change F0 *ᵥ (G0 *ᵥ v.1) = v.1
      rw [Matrix.mulVec_mulVec, e0', Matrix.add_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, add_zero]))
    (LinearMap.ext fun v => Subtype.ext (by
      have hv : d *ᵥ v.1 = 0 := v.2
      change G0 *ᵥ (F0 *ᵥ v.1) = v.1
      rw [Matrix.mulVec_mulVec, e0, Matrix.add_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, add_zero]))

/-- The cokernel map induced in the top degree. Definition. -/
def cokerMapOf (d : Matrix α1 α0 K) (e : Matrix β1 β0 K) (F0 : Matrix β0 α0 K)
    (F1 : Matrix β1 α1 K) (c : F1 * d = e * F0) :
    ((α1 → K) ⧸ LinearMap.range d.mulVecLin) →ₗ[K] ((β1 → K) ⧸ LinearMap.range e.mulVecLin) :=
  Submodule.mapQ _ _ F1.mulVecLin (fun v hv => by
    obtain ⟨w, hw⟩ := hv
    refine ⟨F0 *ᵥ w, ?_⟩
    change e *ᵥ (F0 *ᵥ w) = F1 *ᵥ v
    rw [Matrix.mulVec_mulVec, ← c, ← Matrix.mulVec_mulVec]
    exact congrArg _ hw)

theorem cokerMapOf_comp [DecidableEq α1] (d : Matrix α1 α0 K) (e : Matrix β1 β0 K) (F0 : Matrix β0 α0 K)
    (F1 : Matrix β1 α1 K) (G0 : Matrix α0 β0 K) (G1 : Matrix α1 β1 K)
    (c : F1 * d = e * F0) (c' : G1 * e = d * G0) (h : Matrix α0 α1 K)
    (e3 : G1 * F1 = 1 + d * h) :
    (cokerMapOf e d G0 G1 c') ∘ₗ (cokerMapOf d e F0 F1 c) = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro v
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
  rw [Submodule.Quotient.eq]
  refine ⟨h *ᵥ v, ?_⟩
  change d *ᵥ (h *ᵥ v) = G1 *ᵥ (F1 *ᵥ v) - v
  rw [show G1 *ᵥ (F1 *ᵥ v) = (G1 * F1) *ᵥ v from Matrix.mulVec_mulVec _ _ _, e3,
    Matrix.add_mulVec, Matrix.one_mulVec,
    show (d * h) *ᵥ v = d *ᵥ (h *ᵥ v) from (Matrix.mulVec_mulVec _ _ _).symm]
  abel

/-- **The isomorphism of cokernels in the top degree.** Definition. -/
def cokerMapEquiv [DecidableEq α1] [DecidableEq β1] (d : Matrix α1 α0 K) (e : Matrix β1 β0 K) (F0 : Matrix β0 α0 K)
    (F1 : Matrix β1 α1 K) (G0 : Matrix α0 β0 K) (G1 : Matrix α1 β1 K)
    (c : F1 * d = e * F0) (c' : G1 * e = d * G0) (h : Matrix α0 α1 K) (k : Matrix β0 β1 K)
    (e3 : G1 * F1 = 1 + d * h) (e3' : F1 * G1 = 1 + e * k) :
    ((α1 → K) ⧸ LinearMap.range d.mulVecLin) ≃ₗ[K] ((β1 → K) ⧸ LinearMap.range e.mulVecLin) :=
  LinearEquiv.ofLinearMap (cokerMapOf d e F0 F1 c) (cokerMapOf e d G0 G1 c')
    (cokerMapOf_comp e d G0 G1 F0 F1 c' c k e3')
    (cokerMapOf_comp d e F0 F1 G0 G1 c c' h e3)

end Ends

/-! ### The four degrees -/

namespace FourHomotopyInverseEquiv

variable {ι0 ι1 ι2 ι3 κ0 κ1 κ2 κ3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [Fintype κ0] [Fintype κ1] [Fintype κ2] [Fintype κ3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq κ0] [DecidableEq κ1] [DecidableEq κ2] [DecidableEq κ3]
  {C : FourCx K ι0 ι1 ι2 ι3} {C' : FourCx K κ0 κ1 κ2 κ3} {f : FourHom C C'} {g : FourHom C' C}

/-- **`ker d⁰ ≃ ker d'⁰`**, induced by `f`. Definition. -/
def e0Equiv (H : FourHomotopyInverse f g) :
    LinearMap.ker C.d0.mulVecLin ≃ₗ[K] LinearMap.ker C'.d0.mulVecLin :=
  kerMapEquiv C.d0 C'.d0 f.f0 f.f1 g.f0 g.f1 f.c0 g.c0 H.h1 H.k1 H.e0 H.e0'

/-- **`matH1 C ≃ matH1 C'`**, induced by `f`. Definition. -/
def e1Equiv (H : FourHomotopyInverse f g) : matH1 C ≃ₗ[K] matH1 C' :=
  midMapEquiv C.d0 C.d1 C'.d0 C'.d1 f.f0 f.f1 f.f2 g.f0 g.f1 g.f2 f.c0 f.c1 g.c0 g.c1
    H.h1 H.h2 H.k1 H.k2 H.e1 H.e1'

/-- **`matH2 C ≃ matH2 C'`**, induced by `f`. Definition. -/
def e2Equiv (H : FourHomotopyInverse f g) : matH2 C ≃ₗ[K] matH2 C' :=
  midMapEquiv C.d1 C.d2 C'.d1 C'.d2 f.f1 f.f2 f.f3 g.f1 g.f2 g.f3 f.c1 f.c2 g.c1 g.c2
    H.h2 H.h3 H.k2 H.k3 H.e2 H.e2'

/-- **`matH3 C ≃ matH3 C'`**, induced by `f`. Definition. -/
def e3Equiv (H : FourHomotopyInverse f g) : matH3 C ≃ₗ[K] matH3 C' :=
  cokerMapEquiv C.d2 C'.d2 f.f2 f.f3 g.f2 g.f3 f.c2 g.c2 H.h3 H.k3 H.e3 H.e3'

/-- On the class of a cycle `v`, `e1Equiv` is the class of `f₁ v`. PROVED. -/
theorem e1Equiv_mk (H : FourHomotopyInverse f g) (v : LinearMap.ker C.d1.mulVecLin) :
    ∃ h : f.f1 *ᵥ v.1 ∈ LinearMap.ker C'.d1.mulVecLin,
      e1Equiv H (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨f.f1 *ᵥ v.1, h⟩ :=
  midMapOf_mk C.d0 C.d1 C'.d0 C'.d1 f.f0 f.f1 f.f2 f.c0 f.c1 v

end FourHomotopyInverseEquiv

end ZInQ.Contrib.OneProof.Ms2CentralFibre
