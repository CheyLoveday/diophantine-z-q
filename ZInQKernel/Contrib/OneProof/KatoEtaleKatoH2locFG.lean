import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalH2loc
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoRank
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoRankTate
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNaturalT
import Mathlib.RingTheory.Support

/-! # Finite generation and an annihilator of `H2loc` from Kato (12.2.3)

Source: K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
(2004), §12.2, p. 220 (verbatim): "(12.2.3) 𝐇^q_loc(T) = 0 if q ≠ 1, 2, 𝐇¹_loc(T) and 𝐇²_loc(T)
are finitely generated ℤ_p[[G_∞]]-modules, and dim(𝐇¹_loc(T)_𝔮) = rank_{ℤ_p}(T),
dim(𝐇²_loc(T)_𝔮) = 0 for any prime ideal 𝔮 of ℤ_p[[G_∞]] of height 0."

* `katoHLKato1223 E χ hχ`: the conclusion `Kato1223` of (12.2.3), unchanged, for Kato's local object
  `𝐇^q_loc,Kato = katoKLHlocKato E χ hχ q` (natural action, a `KatoLam`-module through
  `katoFullEquiv`, `katoHLModuleLam`) with `rank_{ℤ₂}(T) = 2`.
* `katoHL_kill_lam`: from it, some `s ∈ KatoLam` outside the augmentation prime `𝔮₊ = katoRkPlus`
  (height `0`) kills `𝐇²_loc,Kato` (`𝐇²_loc,Kato` is finitely generated with zero localization at
  `𝔮₊`).
* `katoHL_fg_kill`: for a `cycIwasawaRing`-algebra `R` with injective structure map and `2 ∈ Rˣ`,
  `H2loc = R ⊗_cyc katoGPLocLimTarget 2` is spanned by finitely many explicit elements and killed by
  one nonzero `a ∈ R` (transport along `katoKLH2locEquivKatoTwo`; `a` is the image of `s`, nonzero
  because `fullProj ∘ katoFullEquiv = iwasawaEquiv ∘ katoAug`).
* Projections `katoHLn`, `katoHLv`, `katoHLhv`, `katoHLa`, `katoHLha`, `katoHLhkill`, and the
  corollaries at `R = (cycIwasawaRing)_𝔭` with `2 ∉ 𝔭` (`katoHLAtPrime_fg_kill`, …).

No global instances are declared; `katoHLModuleLam` is an `abbrev` used through `letI`, and
`katoKLAlgOfCyc` is a local instance. -/

open scoped TensorProduct

universe u v w

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Manuscript.RC.K16Shapiro

section Abstract

/-- A finite module of rank `0` over a ring which is a field is trivial. -/
theorem katoHL_subsingleton_of_finrank {K : Type u} {V : Type v} [CommRing K] (hK : IsField K)
    [AddCommGroup V] [Module K V] [Module.Finite K V] (h : Module.finrank K V = 0) :
    Subsingleton V := by
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : V, z = 0 := by
    intro z
    obtain ⟨a, ha, haz⟩ := (Module.finrank_eq_zero_iff.mp h) z
    obtain ⟨b, hb⟩ := hK.mul_inv_cancel ha
    rw [← one_smul K z, ← hb, mul_comm, mul_smul, haz, smul_zero]
  rw [hz x, hz y]

/-- A finite module whose localization at a prime `𝔮` vanishes is killed by an element outside
`𝔮`. -/
theorem katoHL_exists_kill {A : Type u} {N : Type v} [CommRing A] [AddCommGroup N] [Module A N]
    [Module.Finite A N] (𝔮 : Ideal A) [𝔮.IsPrime]
    (h : Subsingleton (LocalizedModule 𝔮.primeCompl N)) :
    ∃ s : A, s ∉ 𝔮 ∧ ∀ x : N, s • x = 0 := by
  have hns : (⟨𝔮, inferInstance⟩ : PrimeSpectrum A) ∉ Module.support A N :=
    Module.notMem_support_iff.mpr h
  rw [Module.mem_support_iff_of_finite] at hns
  obtain ⟨s, hs, hsq⟩ := Set.not_subset.mp hns
  exact ⟨s, hsq, fun x => Module.mem_annihilator.mp hs x⟩

/-- A finite module of rank `0` at a prime `𝔮` with `A_𝔮` a field is killed by an element outside
`𝔮`. -/
theorem katoHL_exists_kill_of_finrank {A : Type u} {N : Type v} [CommRing A] [AddCommGroup N]
    [Module A N] [Module.Finite A N] (𝔮 : Ideal A) [𝔮.IsPrime]
    (hK : IsField (Localization.AtPrime 𝔮))
    (h : Module.finrank (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl N) = 0) :
    ∃ s : A, s ∉ 𝔮 ∧ ∀ x : N, s • x = 0 := by
  have : Module.Finite (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl N) :=
    Module.Finite.of_isLocalizedModule 𝔮.primeCompl (LocalizedModule.mkLinearMap 𝔮.primeCompl N)
  exact katoHL_exists_kill 𝔮 (katoHL_subsingleton_of_finrank hK h)

/-- If `s` kills `N`, then its image kills `S ⊗_A N`. -/
theorem katoHL_tensor_smul_eq_zero {A : Type u} {S : Type v} {N : Type w} [CommRing A]
    [CommRing S] [Algebra A S] [AddCommGroup N] [Module A N] {s : A} (hs : ∀ x : N, s • x = 0)
    (z : S ⊗[A] N) : algebraMap A S s • z = 0 := by
  rw [algebraMap_smul]
  induction z using TensorProduct.inductionOn with
  | tmul r x => rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hs, TensorProduct.tmul_zero]
  | add y z hy hz => rw [smul_add, hy, hz, add_zero]

/-- Finite generation through a ring map `f : A →+* B` (`A` acting through `f`). -/
theorem katoHL_finite_of_compHom {A : Type u} {B : Type v} {N : Type w} [CommRing A] [CommRing B]
    [AddCommGroup N] [Module B N] (f : A →+* B)
    (h : @Module.Finite A N _ _ (Module.compHom N f)) : Module.Finite B N := by
  let _ : Module A N := Module.compHom N f
  let _ : Algebra A B := f.toAlgebra
  have : IsScalarTower A B N := ⟨fun a b x => mul_smul (f a) b x⟩
  exact Module.Finite.of_restrictScalars_finite A B N

/-- Transport of "finitely generated, killed by a nonzero element" along a linear equivalence. -/
theorem katoHL_transport {R : Type u} {X : Type v} {Y : Type w} [CommRing R] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) [Module.Finite R X] {a : R}
    (ha : a ≠ 0) (hk : ∀ x : X, a • x = 0) :
    ∃ (n : ℕ) (v : Fin n → Y), Submodule.span R (Set.range v) = ⊤ ∧
      ∃ b : R, b ≠ 0 ∧ ∀ m : Y, b • m = 0 := by
  have : Module.Finite R Y := Module.Finite.equiv e
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := Y)
  refine ⟨n, v, hv, a, ha, fun m => ?_⟩
  rw [← e.apply_symm_apply m, ← map_smul, hk, map_zero]

end Abstract

section Kato

variable (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- Kato's local object `𝐇^q_loc,Kato` as a `KatoLam`-module through `katoFullEquiv`. -/
abbrev katoHLModuleLam (q : ℕ) : Module KatoLam (katoKLHlocKato E χ hχ q) :=
  Module.compHom (katoKLHlocKato E χ hχ q) katoFullEquiv.toRingHom

/-- **Kato (12.2.3) for the local object of `T(χ)`**: the conclusion `Kato1223` (unchanged) for
`𝐇^q_loc = katoKLHlocKato E χ hχ q` (natural action, `KatoLam` acting through `katoFullEquiv`) and
`rank_{ℤ₂}(T) = 2`. -/
def katoHLKato1223 : Prop :=
  @Kato1223 (fun q => (katoKLHlocKato E χ hχ q : Type)) (fun _ => inferInstance)
    (fun q => katoHLModuleLam E χ hχ q) 2

/-- From (12.2.3): an element of `KatoLam` outside `𝔮₊` kills `𝐇²_loc,Kato`. -/
theorem katoHL_kill_lam (h23 : katoHLKato1223 E χ hχ) :
    ∃ s : KatoLam, s ∉ katoRkPlus ∧ ∀ x : katoKLHlocKato E χ hχ 2, katoFullEquiv s • x = 0 := by
  let _ : Module KatoLam (katoKLHlocKato E χ hχ 2) := katoHLModuleLam E χ hχ 2
  have hfin : Module.Finite KatoLam (katoKLHlocKato E χ hχ 2) :=
    @Kato1223.fg_two _ _ (fun q => katoHLModuleLam E χ hχ q) _ h23
  have h0 : katoLitDim katoRkPlus (katoKLHlocKato E χ hχ 2) = 0 :=
    @Kato1223.dim_two _ _ (fun q => katoHLModuleLam E χ hχ q) _ h23 katoRkPlus _ katoRkPlus_height
  exact katoHL_exists_kill_of_finrank katoRkPlus katoRk_isField h0

/-- From (12.2.3): `𝐇²_loc,Kato` is a finitely generated `fullIwasawaRing`-module. -/
theorem katoHL_finite_full (h23 : katoHLKato1223 E χ hχ) :
    Module.Finite fullIwasawaRing (katoKLHlocKato E χ hχ 2) :=
  katoHL_finite_of_compHom katoFullEquiv.toRingHom
    (@Kato1223.fg_two _ _ (fun q => katoHLModuleLam E χ hχ q) _ h23)

attribute [local instance high] katoKLAlgOfCyc

/-- The image in `R` of an element of `KatoLam` outside `𝔮₊` is nonzero, for `R` a
`cycIwasawaRing`-algebra with injective structure map, viewed over `fullIwasawaRing` through
`fullProj`. -/
theorem katoHL_algebraMap_ne_zero (R : Type) [CommRing R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) {s : KatoLam} (hs : s ∉ katoRkPlus) :
    algebraMap fullIwasawaRing R (katoFullEquiv s) ≠ 0 := by
  change algebraMap cycIwasawaRing R (fullProj (katoFullEquiv s)) ≠ 0
  rw [fullProj_katoFullEquiv, map_ne_zero_iff _ hR, map_ne_zero_iff _ iwasawaEquiv.injective]
  exact fun h => hs (katoRk_mem_plus_iff.mpr h)

variable (M : ℕ) [NeZero M]

/-- **`H2loc` is finitely generated and killed by a nonzero element** (from (12.2.3)): for a
`cycIwasawaRing`-algebra `R` with injective structure map and `2 ∈ Rˣ`,
`R ⊗_cyc katoGPLocLimTarget 2` is spanned by `n` explicit elements and killed by some `a ≠ 0`. -/
theorem katoHL_fg_kill (R : Type) [CommRing R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))
    (h23 : katoHLKato1223 E χ hχ) :
    ∃ (n : ℕ) (v : Fin n → R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2),
      Submodule.span R (Set.range v) = ⊤ ∧
        ∃ a : R, a ≠ 0 ∧ ∀ m : R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2, a • m = 0 := by
  obtain ⟨s, hs, hk⟩ := katoHL_kill_lam E χ hχ h23
  have := katoHL_finite_full E χ hχ h23
  have : Module.Finite R (R ⊗[fullIwasawaRing] katoKLHlocKato E χ hχ 2) := inferInstance
  exact katoHL_transport (katoKLH2locEquivKatoTwo M E χ hχ R h2).symm
    (katoHL_algebraMap_ne_zero R hR hs) (katoHL_tensor_smul_eq_zero hk)

section Proj

variable (R : Type) [CommRing R] [Algebra cycIwasawaRing R]
  (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))
  (h23 : katoHLKato1223 E χ hχ)

/-- The number of generators of `H2loc`. -/
def katoHLn : ℕ := Classical.choose (katoHL_fg_kill E χ hχ M R hR h2 h23)

/-- The generators of `H2loc`. -/
def katoHLv : Fin (katoHLn E χ hχ M R hR h2 h23) → R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2 :=
  Classical.choose (Classical.choose_spec (katoHL_fg_kill E χ hχ M R hR h2 h23))

theorem katoHLhv : Submodule.span R (Set.range (katoHLv E χ hχ M R hR h2 h23)) = ⊤ :=
  (Classical.choose_spec (Classical.choose_spec (katoHL_fg_kill E χ hχ M R hR h2 h23))).1

/-- The nonzero element of `R` killing `H2loc`. -/
def katoHLa : R :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (katoHL_fg_kill E χ hχ M R hR h2 h23))).2

theorem katoHLha : katoHLa E χ hχ M R hR h2 h23 ≠ 0 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (katoHL_fg_kill E χ hχ M R hR h2 h23))).2).1

theorem katoHLhkill (m : R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2) :
    katoHLa E χ hχ M R hR h2 h23 • m = 0 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (katoHL_fg_kill E χ hχ M R hR h2 h23))).2).2 m

end Proj

section Literal

/-- The local representation `Res_ι T(χ)`: `ρ_χ` on `T₂E` restricted along the decomposition map
`ι : Gal(Ω₂/ℚ₂) → Gal(ℚ̄/ℚ)` (`katoLCIota`). -/
abbrev katoHLLocRep : Gal(katoLCOmega2/ℚ_[2]) →* (ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) :=
  (katoRTTwistRep E χ).comp katoLCIota

/-- **Kato (12.2.3), literal form, for `Res_ι T(χ)`**: Kato's local hypotheses on
`(T₂E, Res_ι ρ_χ)` imply the conclusion `Kato1223` (unchanged) for the local object
`𝐇^q_loc = katoKLHlocKato E χ hχ q` with `rank_{ℤ₂}(T) = finrank_{ℤ₂} T₂E` (`KatoNAProp1223`).
The local object is built from the glue's coefficients `A_m = concA E χ hχ m`, which are
`T(χ)/2ᵐ` (`katoRTLevelEquiv`). -/
def katoHLKatoProp1223 : Prop :=
  @KatoNAProp1223 katoLCOmega2 _ _ (ellTate E Qb) _ _ (katoHLLocRep E χ)
    (fun q => (katoKLHlocKato E χ hχ q : Type)) (fun _ => inferInstance)
    (fun q => katoHLModuleLam E χ hχ q)

/-- Kato's local hypotheses on `Res_ι T(χ)` from the continuity of `ρ_χ` (`T₂E` is finitely
generated; `ι` is continuous). -/
theorem katoHL_localTHyp [E.IsElliptic]
    (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    KatoLocalTHyp katoLCOmega2 (ellTate E Qb) (katoHLLocRep E χ) where
  fg := finite_ellTate E Qb
  cont n t := (hc n t).preimage katoLCIota_continuous

/-- The literal form gives `katoHLKato1223` (`rank_{ℤ₂} T₂E = 2`). -/
theorem katoHLKato1223_of_prop [E.IsElliptic] (hP : katoHLKatoProp1223 E χ hχ)
    (hT : KatoLocalTHyp katoLCOmega2 (ellTate E Qb) (katoHLLocRep E χ)) :
    katoHLKato1223 E χ hχ := by
  have h := hP hT
  rw [finrank_ellTate_algebraicClosure E] at h
  exact h

/-- The literal form and the continuity of `ρ_χ` give `katoHLKato1223`. -/
theorem katoHLKato1223_of_prop_cont [E.IsElliptic] (hP : katoHLKatoProp1223 E χ hχ)
    (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) : katoHLKato1223 E χ hχ :=
  katoHLKato1223_of_prop E χ hχ hP (katoHL_localTHyp E χ hc)

end Literal

section AtPrime

variable (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime]

/-- `cycIwasawaRing ≅ ℤ₂[[T]]` is a domain. -/
theorem katoHL_cyc_isDomain : IsDomain cycIwasawaRing :=
  (iwasawaEquiv.symm.toMulEquiv).isDomain

/-- `cycIwasawaRing → (cycIwasawaRing)_𝔭` is injective. -/
theorem katoHL_atPrime_injective :
    Function.Injective (algebraMap cycIwasawaRing (Localization.AtPrime 𝔭)) := by
  have := katoHL_cyc_isDomain
  exact IsLocalization.injective (Localization.AtPrime 𝔭)
    (Ideal.primeCompl_le_nonZeroDivisors 𝔭)

/-- `2 ∈ ((cycIwasawaRing)_𝔭)ˣ` when `2 ∉ 𝔭`. -/
theorem katoHL_atPrime_two (h2 : (2 : cycIwasawaRing) ∉ 𝔭) :
    IsUnit (2 : Localization.AtPrime 𝔭) := by
  have h := IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨2, h2⟩ : 𝔭.primeCompl)
  rwa [map_ofNat] at h

/-- **`H2loc` at `R = (cycIwasawaRing)_𝔭`, `2 ∉ 𝔭`**: finitely generated and killed by a nonzero
element. -/
theorem katoHLAtPrime_fg_kill (h2 : (2 : cycIwasawaRing) ∉ 𝔭) (h23 : katoHLKato1223 E χ hχ) :
    ∃ (n : ℕ) (v : Fin n → Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2),
      Submodule.span (Localization.AtPrime 𝔭) (Set.range v) = ⊤ ∧
        ∃ a : Localization.AtPrime 𝔭, a ≠ 0 ∧
          ∀ m : Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2, a • m = 0 :=
  katoHL_fg_kill E χ hχ M (Localization.AtPrime 𝔭) (katoHL_atPrime_injective 𝔭)
    (katoHL_atPrime_two 𝔭 h2) h23

end AtPrime

/-- **`H2loc` from the literal (12.2.3)**: with Kato's statement for `Res_ι T(χ)` and the continuity
of `ρ_χ`, `R ⊗_cyc katoGPLocLimTarget 2` is finitely generated and killed by a nonzero element. -/
theorem katoHL_fg_kill_of_prop [E.IsElliptic] (hP : katoHLKatoProp1223 E χ hχ)
    (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) (R : Type) [CommRing R]
    [Algebra cycIwasawaRing R] (hR : Function.Injective (algebraMap cycIwasawaRing R))
    (h2 : IsUnit (2 : R)) :
    ∃ (n : ℕ) (v : Fin n → R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2),
      Submodule.span R (Set.range v) = ⊤ ∧
        ∃ a : R, a ≠ 0 ∧ ∀ m : R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2, a • m = 0 :=
  katoHL_fg_kill E χ hχ M R hR h2 (katoHLKato1223_of_prop_cont E χ hχ hP hc)

end Kato

end ZInQ.Manuscript.RC.KatoSupport
