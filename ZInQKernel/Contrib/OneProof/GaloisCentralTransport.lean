import ZInQKernel.Contrib.OneProof.GaloisSixTermWitness

/-! # Transporting the six-term central data along isomorphisms of `P` and `H²`

`CentralLengthGalois.transportPH C eP eH`, for `eP : C.P ≃ₗ[ℤ₂] Q` and `eH : C.H2p ≃ₗ[ℤ₂] Q'` with
`Q`, `Q'` arbitrary `ℤ₂`-modules, is the central length data with `P := Q` and `H2p := Q'`:
`a := eP ∘ a`, `π := π ∘ eP⁻¹`, `j₁ := eH ∘ j₁`, `j₂ := j₂ ∘ eH⁻¹`, and every other field unchanged
(`X₁ … X₅`, `M`, `HR1`, `Tp`, `ρ`, `f₁ … f₄`, `j₃` and all numbers `i, s, G, r₂, g, r₁, k, m, p₀, aₛ,
lH2p`). The exactness and length fields are transported (lengths are invariant under linear
equivalences). Used to state the central identifications of a model on its own central
specialization: with `Q := H¹(P ⊗_{σ₀} ℤ₂)` and `Q' := H²(P ⊗_{σ₀} ℤ₂)` the identifications become
the identity. For the canonical six-term witness: `EllSixTermHyp.Ct H eP eH` and its facts.
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open Submodule

section Lemmas

variable {A B : Type} [AddCommGroup A] [Module ℤ_[2] A] [AddCommGroup B] [Module ℤ_[2] B]

/-- Torsion is carried onto torsion by a linear equivalence. -/
theorem map_torsion_equiv (e : A ≃ₗ[ℤ_[2]] B) :
    (torsion ℤ_[2] A).map (e : A →ₗ[ℤ_[2]] B) = torsion ℤ_[2] B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := (mem_torsion_iff x).mp hx
    exact (mem_torsion_iff _).mpr ⟨c, by
      show (c : ℤ_[2]) • e x = 0
      rw [← map_smul, show (c : ℤ_[2]) • x = c • x from rfl, hc, map_zero]⟩
  · intro hy
    obtain ⟨c, hc⟩ := (mem_torsion_iff y).mp hy
    refine ⟨e.symm y, (mem_torsion_iff _).mpr ⟨c, ?_⟩, e.apply_symm_apply y⟩
    show (c : ℤ_[2]) • e.symm y = 0
    rw [← map_smul, show (c : ℤ_[2]) • y = c • y from rfl, hc, map_zero]

/-- The length of the torsion is invariant. -/
theorem length_torsion_equiv (e : A ≃ₗ[ℤ_[2]] B) :
    Module.length ℤ_[2] ↥(torsion ℤ_[2] A) = Module.length ℤ_[2] ↥(torsion ℤ_[2] B) := by
  have h := (e.submoduleMap (torsion ℤ_[2] A)).length_eq
  rw [h]
  exact congrArg (fun S : Submodule ℤ_[2] B => Module.length ℤ_[2] S) (map_torsion_equiv e)

/-- Lengths of `S ⧸ (T ∩ S)` agree for equal pairs of submodules. -/
theorem length_quot_congr {S₁ S₂ T₁ T₂ : Submodule ℤ_[2] B} (hS : S₁ = S₂) (hT : T₁ = T₂) :
    Module.length ℤ_[2] (S₁ ⧸ T₁.comap S₁.subtype) =
      Module.length ℤ_[2] (S₂ ⧸ T₂.comap S₂.subtype) := by
  subst hS hT; rfl

/-- `S ⧸ (T ∩ S)` is carried onto `e(S) ⧸ (e(T) ∩ e(S))`. -/
theorem length_quot_map (e : A ≃ₗ[ℤ_[2]] B) (S T : Submodule ℤ_[2] A) :
    Module.length ℤ_[2] (S ⧸ T.comap S.subtype) =
      Module.length ℤ_[2] (↥(S.map (e : A →ₗ[ℤ_[2]] B)) ⧸
        (T.map (e : A →ₗ[ℤ_[2]] B)).comap (S.map (e : A →ₗ[ℤ_[2]] B)).subtype) := by
  refine LinearEquiv.length_eq (Submodule.Quotient.equiv _ _ (e.submoduleMap S) ?_)
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨⟨x, hxS⟩, hxT, hxy⟩
    refine ⟨x, hxT, ?_⟩
    have := congrArg Subtype.val hxy
    exact this
  · intro hyT
    obtain ⟨x, hxT, rfl⟩ := hyT
    obtain ⟨x', hx'S, hx'⟩ := hy
    have hxx' : x' = x := e.injective hx'
    subst hxx'
    exact ⟨⟨x', hx'S⟩, hxT, rfl⟩

theorem exact_equiv_comp {C' : Type} [AddCommGroup C'] [Module ℤ_[2] C'] {A' : Type} [AddCommGroup A']
    [Module ℤ_[2] A'] (f : A' →ₗ[ℤ_[2]] A) (g : A →ₗ[ℤ_[2]] C') (e : A ≃ₗ[ℤ_[2]] B)
    (h : Function.Exact f g) :
    Function.Exact ((e : A →ₗ[ℤ_[2]] B) ∘ₗ f) (g ∘ₗ (e.symm : B →ₗ[ℤ_[2]] A)) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h (e.symm y)).mp hy
    exact ⟨x, by simp [hx]⟩
  · rintro ⟨x, rfl⟩
    exact (h _).mpr ⟨x, by simp⟩

end Lemmas

namespace CentralLengthGalois

variable (C : CentralLengthGalois) {Q Q' : Type} [AddCommGroup Q] [Module ℤ_[2] Q]
  [AddCommGroup Q'] [Module ℤ_[2] Q'] (eP : C.P ≃ₗ[ℤ_[2]] Q) (eH : C.H2p ≃ₗ[ℤ_[2]] Q')

/-- **The central length data transported along `eP : P ≃ Q` and `eH : H2p ≃ Q'`.** -/
def transportPH : CentralLengthGalois where
  X₁ := C.X₁
  X₂ := C.X₂
  X₃ := C.X₃
  Xloc := C.Xloc
  XR := C.XR
  X₅ := C.X₅
  f₁ := C.f₁
  f₂ := C.f₂
  f₃ := C.f₃
  f₄ := C.f₄
  ex₁ := C.ex₁
  ex₁₂ := C.ex₁₂
  ex₂₃ := C.ex₂₃
  ex₃₄ := C.ex₃₄
  ex₄ := C.ex₄
  i := C.i
  s := C.s
  G := C.G
  r₂ := C.r₂
  g := C.g
  len₁ := C.len₁
  len₂ := C.len₂
  lenloc := C.lenloc
  lenR := C.lenR
  len₅ := C.len₅
  M := C.M
  HR1 := C.HR1
  ρ := C.ρ
  r₁ := C.r₁
  k := C.k
  m := C.m
  lenHR1 := C.lenHR1
  lenTors := C.lenTors
  lenK := C.lenK
  lenFree := C.lenFree
  Tp := C.Tp
  P := Q
  a := (eP : C.P →ₗ[ℤ_[2]] Q) ∘ₗ C.a
  π := C.π ∘ₗ (eP.symm : Q →ₗ[ℤ_[2]] C.P)
  exa := eP.injective.comp C.exa
  exaπ := exact_equiv_comp C.a C.π eP C.exaπ
  exπ := C.exπ.comp eP.symm.surjective
  torsFree := C.torsFree
  p₀ := C.p₀
  aₛ := C.aₛ
  lenP := (length_torsion_equiv eP).symm.trans C.lenP
  lenSat := by
    refine Eq.trans ?_ C.lenSat
    rw [length_quot_map eP]
    symm
    apply length_quot_congr
    · rw [Submodule.map_equiv_eq_comap_symm, Submodule.comap_comp]
    · rw [Submodule.map_sup, ← LinearMap.range_comp, map_torsion_equiv]
  H2p := Q'
  j₁ := (eH : C.H2p →ₗ[ℤ_[2]] Q') ∘ₗ C.j₁
  j₂ := C.j₂ ∘ₗ (eH.symm : Q' →ₗ[ℤ_[2]] C.H2p)
  j₃ := C.j₃
  exj₁ := eH.injective.comp C.exj₁
  exj₁₂ := exact_equiv_comp C.j₁ C.j₂ eH C.exj₁₂
  exj₂₃ := by
    intro y
    have h := C.exj₂₃ y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := h.mp hy
      exact ⟨eH x, by simp [hx]⟩
    · rintro ⟨x, rfl⟩
      exact h.mpr ⟨eH.symm x, rfl⟩
  exj₃ := C.exj₃
  lH2p := C.lH2p
  lenH2p := eH.length_eq.symm.trans C.lenH2p

@[simp] theorem transportPH_P : (C.transportPH eP eH).P = Q := rfl
@[simp] theorem transportPH_H2p : (C.transportPH eP eH).H2p = Q' := rfl
theorem transportPH_M : (C.transportPH eP eH).M = C.M := rfl
theorem transportPH_HR1 : (C.transportPH eP eH).HR1 = C.HR1 := rfl
theorem transportPH_Tp : (C.transportPH eP eH).Tp = C.Tp := rfl
theorem transportPH_ρ : (C.transportPH eP eH).ρ = C.ρ := rfl
theorem transportPH_a : (C.transportPH eP eH).a = (eP : C.P →ₗ[ℤ_[2]] Q) ∘ₗ C.a := rfl
theorem transportPH_a_apply (t : C.Tp) : (C.transportPH eP eH).a t = eP (C.a t) := rfl
theorem transportPH_π : (C.transportPH eP eH).π = C.π ∘ₗ (eP.symm : Q →ₗ[ℤ_[2]] C.P) := rfl
theorem transportPH_π_apply (b : C.P) : (C.transportPH eP eH).π (eP b) = C.π b := by
  show C.π (eP.symm (eP b)) = C.π b
  rw [LinearEquiv.symm_apply_apply]
theorem transportPH_j₁ : (C.transportPH eP eH).j₁ = (eH : C.H2p →ₗ[ℤ_[2]] Q') ∘ₗ C.j₁ := rfl
theorem transportPH_j₂ : (C.transportPH eP eH).j₂ = C.j₂ ∘ₗ (eH.symm : Q' →ₗ[ℤ_[2]] C.H2p) := rfl
theorem transportPH_j₃ : (C.transportPH eP eH).j₃ = C.j₃ := rfl
theorem transportPH_i : (C.transportPH eP eH).i = C.i := rfl
theorem transportPH_s : (C.transportPH eP eH).s = C.s := rfl
theorem transportPH_G : (C.transportPH eP eH).G = C.G := rfl
theorem transportPH_g : (C.transportPH eP eH).g = C.g := rfl
theorem transportPH_r₁ : (C.transportPH eP eH).r₁ = C.r₁ := rfl
theorem transportPH_m : (C.transportPH eP eH).m = C.m := rfl
theorem transportPH_p₀ : (C.transportPH eP eH).p₀ = C.p₀ := rfl
theorem transportPH_aₛ : (C.transportPH eP eH).aₛ = C.aₛ := rfl
theorem transportPH_lH2p : (C.transportPH eP eH).lH2p = C.lH2p := rfl

/-- `p₀ = 0` when `P` is torsion free. -/
theorem p₀_eq_zero_of_torsion_eq_bot (C : CentralLengthGalois) (h : torsion ℤ_[2] C.P = ⊥) :
    C.p₀ = 0 := by
  have h0 : Module.length ℤ_[2] ↥(torsion ℤ_[2] C.P) = 0 := by
    rw [Module.length_eq_zero_iff, h]
    infer_instance
  exact_mod_cast C.lenP.symm.trans h0

/-- `p₀ = 0` for the transported data when the target `Q` is torsion free; then also the original
`C.p₀` vanishes (`transportPH_p₀`). -/
theorem transportPH_p₀_eq_zero (hQ : torsion ℤ_[2] Q = ⊥) : (C.transportPH eP eH).p₀ = 0 :=
  p₀_eq_zero_of_torsion_eq_bot _ hQ

end CentralLengthGalois

/-! ## The canonical six-term witness, transported -/

section Witness

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois Abelian
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.SelmerTwoPower WeierstrassCurve

variable {ℓ N : ℕ} {hNp : EllPinnedN ℓ N} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory.{w} AddCommGrpCat.{0}]

namespace EllSixTermHyp

variable (H : EllSixTermHyp (h := h) hNp U) {Q Q' : Type} [AddCommGroup Q] [Module ℤ_[2] Q]
  [AddCommGroup Q'] [Module ℤ_[2] Q'] (eP : H.C.P ≃ₗ[ℤ_[2]] Q) (eH : H.C.H2p ≃ₗ[ℤ_[2]] Q')

/-- **The canonical six-term witness with `P` and `H²` replaced by `Q`, `Q'`.** -/
def Ct : CentralLengthGalois := H.C.transportPH eP eH

theorem Ct_s : (H.Ct eP eH).s = shaLen (Ecurve ℓ) h := H.s_eq

theorem Ct_i : (H.Ct eP eH).i = flen (L₂ (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc'
    (two_mem_ellS hNp.ne_zero h U) ⧸ J₂ (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc' H.h1'
    (two_mem_ellS hNp.ne_zero h U)) := H.i_eq

theorem Ct_G : ((H.Ct eP eH).G : ℤ) =
    ∑ p ∈ ellS N h U, (appEBdLocalTorsLen (ellE ℓ h) p : ℤ) := H.G_eq

theorem Ct_g : (H.Ct eP eH).g =
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (ellE ℓ h).toAffine.Point 2)) := H.g_eq

theorem Ct_r₁_le : (H.Ct eP eH).r₁ ≤ 2 := H.r₁_le

end EllSixTermHyp

end Witness

end ZInQ.Contrib.GaloisPT
