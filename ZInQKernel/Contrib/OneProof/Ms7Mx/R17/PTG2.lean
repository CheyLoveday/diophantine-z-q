import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTEdge
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.NSWLocInv

/-!
# Global duality modulo two from the printed Poitou–Tate sequence

For a number field without real places, a finite set of finite places containing those above two,
finite discrete `ℤ/2`-modules `A`, `A'` and a perfect equivariant pairing into a two-element
module with trivial action, the traced global cup adjoint
`C(G_S, A) → Hom(C_c(G_S, A'), ℤ/2)[-3]` is a quasi-isomorphism for every degree-three trace on
the compact cone that kills coboundaries and induces an isomorphism on `H³`.

The proof compares, degree by degree on cocycles, with the nine-term Poitou–Tate sequence as
printed (NSW (8.6.10) with (8.6.7)–(8.6.8) and local duality (7.2.6), (7.1.8)), using local
invariants from NSW (7.1.8)(ii): the trace restricted to the local part is the sum of the local
invariants, the adjoint on `(0, y)` is local duality, and on Ш it is the printed pairing (in
degree two after the cup-one correction).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTG2

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWLocInv
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTCoef ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace
open ZInQ.Contrib.OneProof.Ms7Mx.R17.QIBridge

/-- **Global duality over `ℤ/2`**: the traced global cup adjoint of the strict conditions is a
quasi-isomorphism. -/
def GlobalDualityMod2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], IsTotallyComplex K →
    ∀ (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
    (∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) →
    ∀ (A A' T : Type)
      [AddCommGroup A] [Module (ZMod 2) A] [Finite A]
      [DistribMulAction (GKS K S) A] [SMulCommClass (GKS K S) (ZMod 2) A]
      [TopologicalSpace A] [DiscreteTopology A] [ContinuousAdd A]
      [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
      [AddCommGroup A'] [Module (ZMod 2) A'] [Finite A']
      [DistribMulAction (GKS K S) A'] [SMulCommClass (GKS K S) (ZMod 2) A']
      [TopologicalSpace A'] [DiscreteTopology A'] [ContinuousAdd A']
      [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A']
      [AddCommGroup T] [Module (ZMod 2) T]
      [DistribMulAction (GKS K S) T] [SMulCommClass (GKS K S) (ZMod 2) T]
      [TopologicalSpace T] [DiscreteTopology T] [ContinuousAdd T]
      [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T],
      Nonempty (T ≃ₗ[ZMod 2] ZMod 2) → (∀ (g : GKS K S) (x : T), g • x = x) →
      ∀ (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
        (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
        (hβc : Continuous fun x : A × A' => β x.1 x.2),
        Function.Bijective β → Function.Bijective β.flip →
        ∀ (tr : (coneCx (strictPairData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
            (fun v => locMap K S v.1) β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
          (htr : ∀ z, tr ((coneCx (strictPairData (ZMod 2) (GKS K S)
            (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) β hβ hβc).resE).d 2 3 rfl z)
              = 0),
          InducesIsoH3 tr →
          QuasiIso (GHom.toCC (globalDualityMap (strictPairData (ZMod 2) (GKS K S)
            (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) β hβ hβc) tr htr))

/-- **Global duality over `ℤ/2` from the two printed rows.** -/
theorem globalDualityMod2_of_prints (hPT : NSWPoitouTateMod2) (hLoc : NSWLocalInvariantMod2) :
    GlobalDualityMod2 := by
  intro K _ _ hK S hS h2 A A' T
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hT htriv β hβ hβc hb hb' tr htr h3
  obtain ⟨e⟩ := hT
  have hloc := hLoc K S T ⟨e⟩ htriv
  choose t ht hiso using hloc
  have : Finite T := Finite.of_equiv _ e.symm.toEquiv
  have : Finite (Places K S) := hS.to_subtype
  have H := hPT K hK S hS h2 A A' T ⟨e⟩ htriv β hβ hβc hb hb' t ht hiso
  have H' := hPT K hK S hS h2 A' A T ⟨e⟩ htriv β.flip (fun g b a => hβ g a b)
    (hβc.comp continuous_swap) hb' (by rw [LinearMap.flip_flip]; exact hb) t ht hiso
  have HT := hPT K hK S hS h2 T T T ⟨e⟩ htriv (betaT e) (betaT_equivariant htriv e)
    (betaT_continuous e) (betaT_bijective e) (betaT_flip_bijective e) t ht hiso
  have hnorm := lam_eq_sum β hβ hβc htriv e t HT tr htr h3
  apply quasiIso_of_coh
  · intro n
    by_cases hn : n < 0
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTEdge.inj_neg β hβ hβc tr htr n hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | h
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg0.inj0 β hβ hβc t tr htr hnorm H
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg1.inj1 β hβ hβc t tr htr hnorm H
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg2.inj2 β hβ hβc t tr htr hnorm H
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTEdge.inj_ge3 β hβ hβc t tr htr H n h
  · intro n
    by_cases hn : n < 0
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTEdge.surj_neg β hβ hβc t tr htr H' n hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with
      rfl | rfl | rfl | rfl | h
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg0.surj0 β hβ hβc t tr htr hnorm H H'
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg1.surj1 β hβ hβc t tr htr ht hnorm H
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTDeg2.surj2 β hβ hβc t tr htr ht hnorm H
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTEdge.surj3 β hβ hβc t tr htr H'
    · exact ZInQ.Contrib.OneProof.Ms7Mx.R17.PTEdge.surj_ge4 β hβ hβc tr htr n h

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTG2
