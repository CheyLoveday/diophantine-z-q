import Mathlib.RingTheory.Length
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.Coset.Card

/-! # The held-free part of the central length input: abstract assembly

`CentralLengthGalois` mirrors the held-free fields of the App E central length input: the
five-term `f`-sequence `X₁ ↪ X₂ → X₃ → Xloc × XR ↠ X₅`, the restriction `ρ : M → HR1` with its
lengths, the positive cone `0 → Tp → P → ker ρ → 0` with the saturation index, and the
sequence `0 → HR1/ρ → H2p → X₃ ↠ XR`.

`PTLimitData` is the input at the level of `ℤ₂`-adic limits, as produced from Poitou–Tate
(Milne ADT I Thm 4.10, NSW (8.6.10)) at finite levels:
* `ψ : X₂ → X₃` with `range ψ = ker res` (the Selmer dual onto `Ш²`),
* `res : X₃ → Xloc × XR` and `γ : Xloc × XR → X₅` with `range res = ker γ`, and `γ` already
  surjective on the finite part `Xloc` (the dual of `H⁰(G_S, D) ↪ H⁰(ℚ₂, D)`),
* finiteness of `X₂, Xloc, XR, X₅, HR1`, of the torsion of `M`,
* the cone data.

**`PTLimitData.toCentral`** builds `CentralLengthGalois` by pure algebra; every length is the
actual length of the module (`flen`), and every finiteness needed for that is derived:
`X₃` (an extension of finite groups), `H2p`, the torsion of `P` (it embeds in the torsion of
`ker ρ` since `Tp` is torsion free), and the saturation quotient. Also `j₃ = snd ∘ res` is
surjective: given `x ∈ XR`, pick `y ∈ Xloc` with `γ(y, 0) = γ(0, x)`, then `(-y, x) ∈ ker γ`.
-/

open Submodule

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-- The length of a module, as a natural number (`0` for infinite length). -/
def flen (M : Type) [AddCommGroup M] [Module ℤ_[2] M] : ℕ := (Module.length ℤ_[2] M).toNat

lemma flen_spec (M : Type) [AddCommGroup M] [Module ℤ_[2] M] [Finite M] :
    Module.length ℤ_[2] M = (flen M : ℕ∞) := by
  have : IsArtinian ℤ_[2] M := isArtinian_of_finite
  rw [flen, ENat.natCast_toNat (Module.length_ne_top)]

/-- The held-free fields of the central length input: a verbatim mirror of the source
structure with the held fields (`v2u`, `vfree`, `e₂`, `v2exp`, `wedge`, `expStar`) removed. -/
structure CentralLengthGalois where
  X₁ : Type
  X₂ : Type
  X₃ : Type
  Xloc : Type
  XR : Type
  X₅ : Type
  [g₁ : AddCommGroup X₁]
  [m₁ : Module ℤ_[2] X₁]
  [g₂ : AddCommGroup X₂]
  [m₂ : Module ℤ_[2] X₂]
  [g₃ : AddCommGroup X₃]
  [m₃ : Module ℤ_[2] X₃]
  [gl : AddCommGroup Xloc]
  [ml : Module ℤ_[2] Xloc]
  [gR : AddCommGroup XR]
  [mR : Module ℤ_[2] XR]
  [g₅ : AddCommGroup X₅]
  [m₅ : Module ℤ_[2] X₅]
  f₁ : X₁ →ₗ[ℤ_[2]] X₂
  f₂ : X₂ →ₗ[ℤ_[2]] X₃
  f₃ : X₃ →ₗ[ℤ_[2]] Xloc × XR
  f₄ : Xloc × XR →ₗ[ℤ_[2]] X₅
  ex₁ : Function.Injective f₁
  ex₁₂ : Function.Exact f₁ f₂
  ex₂₃ : Function.Exact f₂ f₃
  ex₃₄ : Function.Exact f₃ f₄
  ex₄ : Function.Surjective f₄
  i : ℕ
  s : ℕ
  G : ℕ
  r₂ : ℕ
  g : ℕ
  len₁ : Module.length ℤ_[2] X₁ = i
  len₂ : Module.length ℤ_[2] X₂ = s
  lenloc : Module.length ℤ_[2] Xloc = G
  lenR : Module.length ℤ_[2] XR = r₂
  len₅ : Module.length ℤ_[2] X₅ = g
  /-- `H¹_glob` -/
  M : Type
  /-- `H¹(ℝ, T)` -/
  HR1 : Type
  [gM : AddCommGroup M]
  [mM : Module ℤ_[2] M]
  [gH : AddCommGroup HR1]
  [mH : Module ℤ_[2] HR1]
  ρ : M →ₗ[ℤ_[2]] HR1
  r₁ : ℕ
  k : ℕ
  m : ℕ
  lenHR1 : Module.length ℤ_[2] HR1 = r₁
  lenTors : Module.length ℤ_[2] ↥(torsion ℤ_[2] M) = g
  lenK : Module.length ℤ_[2] ↥(LinearMap.ker ρ ⊓ torsion ℤ_[2] M) = k
  lenFree : Module.length ℤ_[2] (M ⧸ (LinearMap.ker ρ ⊔ torsion ℤ_[2] M)) = m
  /-- `T⁺ = H⁰(ℝ, T)` -/
  Tp : Type
  /-- `P = H¹(C_h⁺)` -/
  P : Type
  [gT : AddCommGroup Tp]
  [mT : Module ℤ_[2] Tp]
  [gP : AddCommGroup P]
  [mP : Module ℤ_[2] P]
  a : Tp →ₗ[ℤ_[2]] P
  π : P →ₗ[ℤ_[2]] ↥(LinearMap.ker ρ)
  exa : Function.Injective a
  exaπ : Function.Exact a π
  exπ : Function.Surjective π
  torsFree : torsion ℤ_[2] Tp = ⊥
  p₀ : ℕ
  aₛ : ℕ
  lenP : Module.length ℤ_[2] ↥(torsion ℤ_[2] P) = p₀
  lenSat : Module.length ℤ_[2] (↥((torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π) ⧸
    (LinearMap.range a ⊔ torsion ℤ_[2] P).comap
      ((torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π).subtype) = aₛ
  /-- `H²(C_h⁺)` -/
  H2p : Type
  [gH2 : AddCommGroup H2p]
  [mH2 : Module ℤ_[2] H2p]
  j₁ : (HR1 ⧸ LinearMap.range ρ) →ₗ[ℤ_[2]] H2p
  j₂ : H2p →ₗ[ℤ_[2]] X₃
  j₃ : X₃ →ₗ[ℤ_[2]] XR
  exj₁ : Function.Injective j₁
  exj₁₂ : Function.Exact j₁ j₂
  exj₂₃ : Function.Exact j₂ j₃
  exj₃ : Function.Surjective j₃
  lH2p : ℕ
  lenH2p : Module.length ℤ_[2] H2p = lH2p

attribute [instance] CentralLengthGalois.g₁ CentralLengthGalois.m₁ CentralLengthGalois.g₂
  CentralLengthGalois.m₂ CentralLengthGalois.g₃ CentralLengthGalois.m₃ CentralLengthGalois.gl
  CentralLengthGalois.ml CentralLengthGalois.gR CentralLengthGalois.mR CentralLengthGalois.g₅
  CentralLengthGalois.m₅ CentralLengthGalois.gM CentralLengthGalois.mM CentralLengthGalois.gH
  CentralLengthGalois.mH CentralLengthGalois.gT CentralLengthGalois.mT CentralLengthGalois.gP
  CentralLengthGalois.mP CentralLengthGalois.gH2 CentralLengthGalois.mH2

/-! ### Finiteness helpers -/

section Helpers

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ_[2] A] [Module ℤ_[2] B]

/-- A module with a finite submodule and finite quotient is finite. -/
lemma finite_of_ker_range (f : A →ₗ[ℤ_[2]] B) (hk : Finite (LinearMap.ker f))
    (hr : Finite (LinearMap.range f)) : Finite A := by
  have : Finite (A ⧸ (LinearMap.ker f).toAddSubgroup) :=
    Finite.of_equiv _ (f.quotKerEquivRange).toEquiv.symm
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (LinearMap.ker f).toAddSubgroup
  apply Nat.finite_of_card_ne_zero
  rw [hcard]
  refine mul_ne_zero ?_ ?_
  · exact Nat.card_pos.ne'
  · exact (Nat.card_pos (α := (LinearMap.ker f))).ne'

lemma finite_of_injective (f : A →ₗ[ℤ_[2]] B) (hf : Function.Injective f) [Finite B] : Finite A :=
  Finite.of_injective f hf

lemma finite_of_surjective (f : A →ₗ[ℤ_[2]] B) (hf : Function.Surjective f) [Finite A] :
    Finite B :=
  Finite.of_surjective f hf

end Helpers

/-- The limit-level input (see the module docstring). -/
structure PTLimitData where
  X₂ : Type
  X₃ : Type
  Xloc : Type
  XR : Type
  X₅ : Type
  [ag₂ : AddCommGroup X₂]
  [ag₃ : AddCommGroup X₃]
  [agl : AddCommGroup Xloc]
  [agR : AddCommGroup XR]
  [ag₅ : AddCommGroup X₅]
  [md₂ : Module ℤ_[2] X₂]
  [md₃ : Module ℤ_[2] X₃]
  [mdl : Module ℤ_[2] Xloc]
  [mdR : Module ℤ_[2] XR]
  [md₅ : Module ℤ_[2] X₅]
  ψ : X₂ →ₗ[ℤ_[2]] X₃
  res : X₃ →ₗ[ℤ_[2]] Xloc × XR
  γ : Xloc × XR →ₗ[ℤ_[2]] X₅
  ψ_range : LinearMap.range ψ = LinearMap.ker res
  res_range : LinearMap.range res = LinearMap.ker γ
  γloc_surj : Function.Surjective (γ ∘ₗ LinearMap.inl ℤ_[2] Xloc XR)
  fin₂ : Finite X₂
  finLoc : Finite Xloc
  finR : Finite XR
  fin₅ : Finite X₅
  M : Type
  HR1 : Type
  [agM : AddCommGroup M]
  [agH : AddCommGroup HR1]
  [mdM : Module ℤ_[2] M]
  [mdH : Module ℤ_[2] HR1]
  ρ : M →ₗ[ℤ_[2]] HR1
  finHR1 : Finite HR1
  finTors : Finite (torsion ℤ_[2] M)
  /-- both `X₅ = H⁰(G_S, D)^∨` and the torsion of `H¹(G_S, T)` have the length of
  `E(ℚ)[2^∞]` -/
  gEq : flen X₅ = flen (torsion ℤ_[2] M)
  Tp : Type
  P : Type
  [agT : AddCommGroup Tp]
  [agP : AddCommGroup P]
  [mdT : Module ℤ_[2] Tp]
  [mdP : Module ℤ_[2] P]
  a : Tp →ₗ[ℤ_[2]] P
  π : P →ₗ[ℤ_[2]] LinearMap.ker ρ
  exa : Function.Injective a
  exaπ : LinearMap.range a = LinearMap.ker π
  exπ : Function.Surjective π
  torsFree : torsion ℤ_[2] Tp = ⊥
  H2p : Type
  [agQ : AddCommGroup H2p]
  [mdQ : Module ℤ_[2] H2p]
  j₁ : (HR1 ⧸ LinearMap.range ρ) →ₗ[ℤ_[2]] H2p
  j₂ : H2p →ₗ[ℤ_[2]] X₃
  exj₁ : Function.Injective j₁
  exj₁₂ : LinearMap.range j₁ = LinearMap.ker j₂
  exj₂₃ : LinearMap.range j₂ = LinearMap.ker (LinearMap.snd ℤ_[2] Xloc XR ∘ₗ res)

namespace PTLimitData

variable (D : PTLimitData)

attribute [instance] ag₂ ag₃ agl agR ag₅ md₂ md₃ mdl mdR md₅ agM agH mdM mdH agT agP mdT mdP
  agQ mdQ

/-- `j₃ : X₃ → XR`, the restriction to the real place. -/
def j₃ : D.X₃ →ₗ[ℤ_[2]] D.XR := LinearMap.snd ℤ_[2] D.Xloc D.XR ∘ₗ D.res

theorem j₃_surjective : Function.Surjective D.j₃ := by
  intro x
  obtain ⟨y, hy⟩ := D.γloc_surj (D.γ (0, x))
  have hmem : ((-y, x) : D.Xloc × D.XR) ∈ LinearMap.ker D.γ := by
    rw [LinearMap.mem_ker]
    have h1 : ((-y, x) : D.Xloc × D.XR) = (0, x) - (y, 0) := by ext <;> simp
    rw [h1, map_sub]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply] at hy
    rw [hy, sub_self]
  rw [← D.res_range] at hmem
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, by simp [j₃, hz]⟩

/-- `γ` is surjective. -/
theorem γ_surjective : Function.Surjective D.γ := fun x => by
  obtain ⟨y, hy⟩ := D.γloc_surj x
  exact ⟨_, hy⟩

/-- `X₃` is finite. -/
theorem finite_X₃ : Finite D.X₃ := by
  have := D.fin₂
  have := D.finLoc
  have := D.finR
  refine finite_of_ker_range D.res ?_ ?_
  · rw [← D.ψ_range]
    exact Finite.of_surjective _ (LinearMap.surjective_rangeRestrict D.ψ)
  · exact Subtype.finite

/-- `H2p` is finite. -/
theorem finite_H2p : Finite D.H2p := by
  have := D.finHR1
  have := D.finite_X₃
  have : Finite (D.HR1 ⧸ LinearMap.range D.ρ) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  refine finite_of_ker_range D.j₂ ?_ Subtype.finite
  rw [← D.exj₁₂]
  exact Finite.of_surjective _ (LinearMap.surjective_rangeRestrict D.j₁)

/-- The torsion of `ker ρ` is finite. -/
theorem finite_tors_ker : Finite (torsion ℤ_[2] (LinearMap.ker D.ρ)) := by
  have := D.finTors
  refine Finite.of_injective
    (fun x : torsion ℤ_[2] (LinearMap.ker D.ρ) =>
      (⟨((x : LinearMap.ker D.ρ) : D.M), ?_⟩ : torsion ℤ_[2] D.M)) ?_
  · obtain ⟨⟨c, hc⟩, hcx⟩ := (Submodule.mem_torsion_iff _).mp x.2
    exact (Submodule.mem_torsion_iff _).mpr ⟨⟨c, hc⟩, by
      have := congrArg Subtype.val hcx
      simpa using this⟩
  · intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg Subtype.val hxy :))

/-- The torsion of `P` injects into the torsion of `ker ρ`, hence is finite. -/
theorem finite_tors_P : Finite (torsion ℤ_[2] D.P) := by
  have := D.finite_tors_ker
  refine Finite.of_injective
    (fun x : torsion ℤ_[2] D.P => (⟨D.π x, ?_⟩ : torsion ℤ_[2] (LinearMap.ker D.ρ))) ?_
  · obtain ⟨c, hcx⟩ := (Submodule.mem_torsion_iff _).mp x.2
    refine (Submodule.mem_torsion_iff _).mpr ⟨c, ?_⟩
    rw [Submonoid.smul_def] at hcx ⊢
    rw [← map_smul, hcx, map_zero]
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only at h
    have hk : ((x : D.P) - y) ∈ LinearMap.ker D.π := by
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    rw [← D.exaπ] at hk
    obtain ⟨t, ht⟩ := hk
    have htors : (x : D.P) - y ∈ torsion ℤ_[2] D.P := sub_mem x.2 y.2
    obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff _).mp htors
    rw [Submonoid.smul_def] at hc
    have hct : (c : ℤ_[2]) • t = 0 := by
      apply D.exa
      rw [map_smul, ht, map_zero]
      exact hc
    have ht0 : t ∈ torsion ℤ_[2] D.Tp :=
      (Submodule.mem_torsion_iff _).mpr ⟨c, by rw [Submonoid.smul_def]; exact hct⟩
    rw [D.torsFree, Submodule.mem_bot] at ht0
    rw [ht0, map_zero] at ht
    exact Subtype.ext (sub_eq_zero.mp ht.symm)

/-- The saturation quotient is finite. -/
theorem finite_sat : Finite (↥((torsion ℤ_[2] ↥(LinearMap.ker D.ρ)).comap D.π) ⧸
    (LinearMap.range D.a ⊔ torsion ℤ_[2] D.P).comap
      ((torsion ℤ_[2] ↥(LinearMap.ker D.ρ)).comap D.π).subtype) := by
  have := D.finite_tors_ker
  set W := (torsion ℤ_[2] ↥(LinearMap.ker D.ρ)).comap D.π
  -- the map `W → tors(ker ρ)` induced by `π`
  let πW : W →ₗ[ℤ_[2]] torsion ℤ_[2] ↥(LinearMap.ker D.ρ) :=
    (D.π.comp W.subtype).codRestrict _ (fun w => w.2)
  have : Finite (W ⧸ LinearMap.ker πW) :=
    Finite.of_equiv _ (πW.quotKerEquivRange).toEquiv.symm
  have hle : LinearMap.ker πW ≤ (LinearMap.range D.a ⊔ torsion ℤ_[2] D.P).comap W.subtype := by
    intro w hw
    have hw' : D.π (w : D.P) = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
      exact this
    have : (w : D.P) ∈ LinearMap.range D.a := by rw [D.exaπ]; exact hw'
    exact Submodule.mem_sup_left this
  exact Finite.of_surjective _ (Submodule.factor_surjective hle)

/-- The free quotient `M ⧸ (ker ρ ⊔ tors)` is finite. -/
theorem finite_free : Finite (D.M ⧸ (LinearMap.ker D.ρ ⊔ torsion ℤ_[2] D.M)) := by
  have := D.finHR1
  have : Finite (D.M ⧸ LinearMap.ker D.ρ) :=
    Finite.of_equiv _ (D.ρ.quotKerEquivRange).toEquiv.symm
  exact Finite.of_surjective _ (Submodule.factor_surjective le_sup_left)

/-- **Assembly**: the held-free central length input from the limit-level data. -/
def toCentral : CentralLengthGalois := by
  haveI := D.fin₂
  haveI := D.finLoc
  haveI := D.finR
  haveI := D.fin₅
  haveI := D.finHR1
  haveI := D.finTors
  haveI := D.finite_X₃
  haveI := D.finite_H2p
  haveI := D.finite_tors_P
  haveI := D.finite_sat
  haveI := D.finite_free
  haveI : Finite (LinearMap.ker D.ψ) := Subtype.finite
  haveI : Finite ↥(LinearMap.ker D.ρ ⊓ torsion ℤ_[2] D.M) :=
    Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective _)
  exact
  { X₁ := LinearMap.ker D.ψ
    X₂ := D.X₂
    X₃ := D.X₃
    Xloc := D.Xloc
    XR := D.XR
    X₅ := D.X₅
    f₁ := (LinearMap.ker D.ψ).subtype
    f₂ := D.ψ
    f₃ := D.res
    f₄ := D.γ
    ex₁ := Subtype.val_injective
    ex₁₂ := LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
    ex₂₃ := LinearMap.exact_iff.mpr D.ψ_range.symm
    ex₃₄ := LinearMap.exact_iff.mpr D.res_range.symm
    ex₄ := D.γ_surjective
    i := flen (LinearMap.ker D.ψ)
    s := flen D.X₂
    G := flen D.Xloc
    r₂ := flen D.XR
    g := flen (torsion ℤ_[2] D.M)
    len₁ := flen_spec _
    len₂ := flen_spec _
    lenloc := flen_spec _
    lenR := flen_spec _
    len₅ := (flen_spec _).trans (congrArg _ D.gEq)
    M := D.M
    HR1 := D.HR1
    ρ := D.ρ
    r₁ := flen D.HR1
    k := flen ↥(LinearMap.ker D.ρ ⊓ torsion ℤ_[2] D.M)
    m := flen (D.M ⧸ (LinearMap.ker D.ρ ⊔ torsion ℤ_[2] D.M))
    lenHR1 := flen_spec _
    lenTors := flen_spec _
    lenK := flen_spec _
    lenFree := flen_spec _
    Tp := D.Tp
    P := D.P
    a := D.a
    π := D.π
    exa := D.exa
    exaπ := LinearMap.exact_iff.mpr D.exaπ.symm
    exπ := D.exπ
    torsFree := D.torsFree
    p₀ := flen (torsion ℤ_[2] D.P)
    aₛ := flen (↥((torsion ℤ_[2] ↥(LinearMap.ker D.ρ)).comap D.π) ⧸
      (LinearMap.range D.a ⊔ torsion ℤ_[2] D.P).comap
        ((torsion ℤ_[2] ↥(LinearMap.ker D.ρ)).comap D.π).subtype)
    lenP := flen_spec _
    lenSat := flen_spec _
    H2p := D.H2p
    j₁ := D.j₁
    j₂ := D.j₂
    j₃ := D.j₃
    exj₁ := D.exj₁
    exj₁₂ := LinearMap.exact_iff.mpr D.exj₁₂.symm
    exj₂₃ := LinearMap.exact_iff.mpr D.exj₂₃.symm
    exj₃ := D.j₃_surjective
    lH2p := flen D.H2p
    lenH2p := flen_spec _ }

end PTLimitData

end ZInQ.Contrib.GaloisPT
