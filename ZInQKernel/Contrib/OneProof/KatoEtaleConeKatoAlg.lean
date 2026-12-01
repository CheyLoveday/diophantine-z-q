import ZInQKernel.Contrib.OneProof.RC.Even.KatoFullIwasawa
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Algebra for the K16 cone assembly

* `katoCKInvLevel n`, `katoCKInv`: the involution `[γ] ↦ [γ⁻¹]` of `ℤ/2ⁿ[Γ_n]` and of
  `cycIwasawaRing = lim_n ℤ/2ⁿ[Γ_n]` (`katoCKInvEquiv`, `katoCKInv_invol`).
* `katoCKTwist = ι ∘ fullProj : Λ → cycIwasawaRing` (`Λ = fullIwasawaRing`), surjective
  (`katoCKTwist_surjective`), with `katoCKTwist_fullSign : δ ↦ 1`.
* `katoCKSurjBC`: for a surjective ring map `φ : S → T`, a `T`-algebra `R` and a `T`-module `L`, both
  viewed over `S` through `φ`, `R ⊗[S] L ≃ R ⊗[T] L` (`R`-linearly). -/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro

section Inv

/-- The involution `[γ] ↦ [γ⁻¹]` of `ℤ/2ⁿ[Γ_n]` (`Γ_n` is commutative). -/
def katoCKInvLevel (n : ℕ) : cycLevel n →+* cycLevel n :=
  MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ n)) (invMonoidHom : CycGroup n →* CycGroup n)

theorem katoCKInvLevel_single (n : ℕ) (a : CycGroup n) (r : ZMod (2 ^ n)) :
    katoCKInvLevel n (MonoidAlgebra.single a r) = MonoidAlgebra.single a⁻¹ r := by
  rw [katoCKInvLevel, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

theorem katoCKInvLevel_invol (n : ℕ) (x : cycLevel n) :
    katoCKInvLevel n (katoCKInvLevel n x) = x := by
  rw [← RingHom.comp_apply, katoCKInvLevel, ← MonoidAlgebra.mapDomainRingHom_comp]
  have h : (invMonoidHom : CycGroup n →* CycGroup n).comp invMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun a => inv_inv a
  rw [h, MonoidAlgebra.mapDomainRingHom_id]
  rfl

theorem katoCKInvLevel_trans (n : ℕ) :
    (cycTransition n).comp (katoCKInvLevel (n + 1)) = (katoCKInvLevel n).comp (cycTransition n) := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, katoCKInvLevel_single, cycTransition,
      MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, inv_one, map_one]
  · intro a
    simp only [RingHom.comp_apply, katoCKInvLevel_single, cycTransition,
      MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, map_one, map_inv]

/-- **The involution `ι` of `cycIwasawaRing`**, levelwise `[γ] ↦ [γ⁻¹]`. -/
def katoCKInv : cycIwasawaRing →+* cycIwasawaRing :=
  (RingHom.pi fun n => (katoCKInvLevel n).comp (seqRingLimProj cycTransition n)).codRestrict
    (seqRingLim cycTransition) fun x n => by
      show cycTransition n (katoCKInvLevel (n + 1) ((x : ∀ n, cycLevel n) (n + 1))) =
        katoCKInvLevel n ((x : ∀ n, cycLevel n) n)
      rw [← RingHom.comp_apply, katoCKInvLevel_trans, RingHom.comp_apply, x.2 n]

theorem katoCKInv_apply_coe (x : cycIwasawaRing) (n : ℕ) :
    ((katoCKInv x : cycIwasawaRing) : ∀ n, cycLevel n) n =
      katoCKInvLevel n ((x : ∀ n, cycLevel n) n) :=
  rfl

theorem katoCKInv_invol (x : cycIwasawaRing) : katoCKInv (katoCKInv x) = x :=
  Subtype.ext (funext fun n => katoCKInvLevel_invol n _)

/-- `ι` as a ring automorphism. -/
def katoCKInvEquiv : cycIwasawaRing ≃+* cycIwasawaRing :=
  RingEquiv.ofRingHom katoCKInv katoCKInv (RingHom.ext katoCKInv_invol)
    (RingHom.ext katoCKInv_invol)

theorem katoCKInvEquiv_apply (x : cycIwasawaRing) : katoCKInvEquiv x = katoCKInv x := rfl

end Inv

section Twist

/-- `fullProj` is surjective (`katoFull_agreement`, `katoAug` has the section `katoIncl`). -/
theorem katoCK_fullProj_surjective : Function.Surjective fullProj := by
  intro c
  refine ⟨katoFullEquiv (katoIncl (iwasawaEquiv.symm c)), ?_⟩
  rw [fullProj_katoFullEquiv, katoAug_katoIncl, RingEquiv.apply_symm_apply]

/-- **The twisted projection** `ι ∘ fullProj : Λ → cycIwasawaRing`, `δ ↦ 1`, `[u] ↦ [π₊ u]⁻¹`. -/
def katoCKTwist : fullIwasawaRing →+* cycIwasawaRing := katoCKInv.comp fullProj

theorem katoCKTwist_apply_coe (x : fullIwasawaRing) (n : ℕ) :
    ((katoCKTwist x : cycIwasawaRing) : ∀ n, cycLevel n) n =
      katoCKInvLevel n (fullProjLevel n ((x : ∀ n, fullLevel n) n)) :=
  rfl

theorem katoCKTwist_surjective : Function.Surjective katoCKTwist := by
  intro c
  obtain ⟨l, hl⟩ := katoCK_fullProj_surjective (katoCKInv c)
  exact ⟨l, by rw [katoCKTwist, RingHom.comp_apply, hl, katoCKInv_invol]⟩

theorem katoCKTwist_fullSign : katoCKTwist fullSign = 1 := by
  rw [katoCKTwist, RingHom.comp_apply, fullProj_fullSign, map_one]

/-- `ι ∘ fullProj ∘ katoFullEquiv = ι ∘ iwasawaEquiv ∘ katoAug` (`katoFull_agreement`). -/
theorem katoCKTwist_katoFullEquiv :
    katoCKTwist.comp katoFullEquiv.toRingHom =
      (katoCKInv.comp iwasawaEquiv.toRingHom).comp katoAug := by
  rw [katoCKTwist, RingHom.comp_assoc, katoFull_agreement, RingHom.comp_assoc]

end Twist

section SurjBC

open TensorProduct

variable {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (hφ : Function.Surjective φ)
  (R : Type) [CommRing R] [Algebra T R] [Algebra S R] (hR : ∀ (s : S) (r : R), s • r = φ s • r)
  (L : Type) [AddCommGroup L] [Module T L] [Module S L] (hL : ∀ (s : S) (x : L), s • x = φ s • x)

include hR in
theorem katoCK_smulComm : SMulCommClass T S R :=
  ⟨fun t s r => by rw [hR, hR, smul_comm]⟩

include hR hL in
theorem katoCK_compat_down : CompatibleSMul T S R L :=
  ⟨fun s r x => by rw [hR, hL, smul_tmul]⟩

include hφ hR hL in
theorem katoCK_compat_up : CompatibleSMul S T R L :=
  ⟨fun t r x => by
    obtain ⟨s, rfl⟩ := hφ t
    rw [← hR, ← hL, smul_tmul]⟩

/-- **Base change along a surjection**: `R ⊗[S] L ≃ R ⊗[T] L` when `S` acts on `R` and `L` through
a surjective `φ : S → T`. -/
def katoCKSurjBC : R ⊗[S] L ≃ₗ[R] R ⊗[T] L :=
  haveI := katoCK_smulComm φ R hR
  haveI := katoCK_compat_down φ R hR L hL
  haveI := katoCK_compat_up φ hφ R hR L hL
  equivOfCompatibleSMul T S R R L

theorem katoCKSurjBC_tmul (r : R) (x : L) :
    katoCKSurjBC φ hφ R hR L hL (r ⊗ₜ x) = r ⊗ₜ x :=
  rfl

end SurjBC

end ZInQ.Manuscript.RC.KatoSupport
