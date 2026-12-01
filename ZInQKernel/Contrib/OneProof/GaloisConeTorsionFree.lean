import ZInQKernel.Contrib.OneProof.GaloisCentralTransport

/-! # The positive-cone module `P` is torsion free

For a `G_S`-tower `A n` with inclusions `ι n : A n ⟶ A (n+1)` (injective, with
`u n ≫ ι n = 2`), the limit `P = lim_n H⁰(G, Q(A n))`, `Q(A) = CoInd(A)/A`, of the positive-cone
system `sysQ 0` has no `ℤ₂`-torsion:
* `Q(ι)` is injective (`coindQuotMap_injective`): an element of `CoInd(A)` whose image in `CoInd(B)`
  comes from `B` is the unit of its value at `1`, because `ι` is injective;
* `H⁰ = Hom(ℤ, −)` preserves injectivity (`extMap_zero_injective`);
* `Q(u ≫ ι) = Q(2) = 2` (`coindQuotMap_two`), so `H⁰Q(ι)(xₙ) = 2 x_{n+1}`; hence `2x = 0` forces
  `x = 0`, and torsion elements vanish (`ℤ₂ = 2^ℕ · ℤ₂ˣ ∪ {0}`).
For the concrete tower (`towerI`) this gives `torsion ℤ₂ C.P = ⊥` and `C.p₀ = 0` for the canonical
six-term witness (`EllSixTermHyp.p₀_eq_zero`).
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent

section CoindQuot

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Hs : Subgroup G)

/-- The projection `CoInd(A) → Q(A)` is surjective on elements. -/
theorem coindQuotπ_surjective (A : DiscMod G) :
    Function.Surjective (coindQuotπ Hs A).hom.hom.hom := by
  have : Epi (coindQuotπ Hs A) := (coindSESObj_shortExact Hs A).epi_g
  exact (AddCommGrpCat.epi_iff_surjective _).1 ((forgetDisc G).map_epi _)

/-- Exactness of `A → CoInd(A) → Q(A)` on elements. -/
theorem coindQuotπ_eq_zero_iff (A : DiscMod G)
    (F : ((coindFin Hs).obj ((pullbackDisc (subgroupIncl Hs)).obj A)).obj.V) :
    (coindQuotπ Hs A).hom.hom.hom F = 0 → ∃ a, (coindUnit Hs A).hom.hom.hom a = F := by
  have h := (coindSESObj_shortExact Hs A).exact.map (forgetDisc G)
  rw [ShortComplex.ab_exact_iff] at h
  exact h F

theorem coindQuotπ_unit (A : DiscMod G) (a : A.obj.V) :
    (coindQuotπ Hs A).hom.hom.hom ((coindUnit Hs A).hom.hom.hom a) = 0 := by
  have h := congrArg (fun φ : A ⟶ coindQuot Hs A => φ.hom.hom.hom a)
    (cokernel.condition (coindUnit Hs A))
  exact h

/-- **`Q(f)` is injective for `f` injective.** -/
theorem coindQuotMap_injective {A B : DiscMod G} (f : A ⟶ B)
    (hf : Function.Injective f.hom.hom.hom) :
    Function.Injective (coindQuotMap Hs f).hom.hom.hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨F, rfl⟩ := coindQuotπ_surjective Hs A x
  have h1 : (coindQuotπ Hs B).hom.hom.hom
      (((coindFin Hs).map ((pullbackDisc (subgroupIncl Hs)).map f)).hom.hom.hom F) = 0 := by
    have := congrArg (fun φ => φ.hom.hom.hom F) (coindQuotπ_naturality Hs f)
    exact this.symm.trans hx
  obtain ⟨b, hb⟩ := coindQuotπ_eq_zero_iff Hs B _ h1
  have hval : ∀ g : G, f.hom.hom.hom (F.1 g) = (B.obj.ρ g).asHom.hom b := fun g =>
    (congrArg (fun Φ : ((coindFin Hs).obj ((pullbackDisc (subgroupIncl Hs)).obj B)).obj.V => Φ.1 g)
      hb).symm
  have hF : F = (coindUnit Hs A).hom.hom.hom (F.1 1) := by
    apply Subtype.ext
    funext g
    show F.1 g = (A.obj.ρ g).asHom.hom (F.1 1)
    apply hf
    have hc : f.hom.hom.hom ((A.obj.ρ g).asHom.hom (F.1 1)) =
        (B.obj.ρ g).asHom.hom (f.hom.hom.hom (F.1 1)) :=
      ConcreteCategory.congr_hom (f.hom.comm g) (F.1 1)
    rw [hc, hval 1, hval g]
    have h1' : (B.obj.ρ (1 : G)).asHom.hom b = b := by
      rw [map_one]; rfl
    rw [h1']
  rw [hF]
  exact coindQuotπ_unit Hs A _

/-- `Q(f + f) = Q(f) + Q(f)` on elements. -/
theorem coindQuotMap_add_apply {A B : DiscMod G} (f g : A ⟶ B) (y : (coindQuot Hs A).obj.V) :
    (coindQuotMap Hs (f + g)).hom.hom.hom y =
      (coindQuotMap Hs f).hom.hom.hom y + (coindQuotMap Hs g).hom.hom.hom y := by
  obtain ⟨F, rfl⟩ := coindQuotπ_surjective Hs A y
  have e : ∀ h : A ⟶ B, (coindQuotMap Hs h).hom.hom.hom ((coindQuotπ Hs A).hom.hom.hom F) =
      (coindQuotπ Hs B).hom.hom.hom
        (((coindFin Hs).map ((pullbackDisc (subgroupIncl Hs)).map h)).hom.hom.hom F) := fun h =>
    congrArg (fun φ => φ.hom.hom.hom F) (coindQuotπ_naturality Hs h)
  rw [e, e, e, ← map_add]
  congr 1

end CoindQuot

/-! ## Injectivity of `H⁰` -/

section ExtZero

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [HasExt.{0} (DiscMod G)]

/-- `H⁰ = Hom(ℤ, −)` preserves injectivity. -/
theorem extMap_zero_injective {A B : DiscMod G} (f : A ⟶ B)
    (hf : Function.Injective f.hom.hom.hom) :
    Function.Injective (extMap (trivialZDisc G) 0 f) := by
  have hmono : Mono f := discMod_mono_of_injective _ hf
  intro x y hxy
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [extMap_apply, extMap_apply, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀] at hxy
  rw [(cancel_mono f).1 ((Ext.mk₀_bijective _ _).1 hxy)]

end ExtZero

/-! ## The limit is torsion free -/

section Tower

variable {D : GSData} (T : GSTower D) [CompactSpace D.G] [TotallyDisconnectedSpace D.G] [T2Space D.G]
  (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal)
  (ι : ∀ n, T.A n ⟶ T.A (n + 1)) (hι : ∀ n, Function.Injective (ι n).hom.hom.hom)
  (hu : ∀ n, T.u n ≫ ι n = 𝟙 _ + 𝟙 _)

attribute [local instance] FinSys.md

omit [CompactSpace D.G] [TotallyDisconnectedSpace D.G] [T2Space D.G] in
include hu in
/-- `H⁰Q(ι) ∘ H⁰Q(u) = 2` on `H⁰(G, Q(A (n+1)))`. -/
theorem extMap_Q_u_ι (n : ℕ)
    (z : Ext.{0} (trivialZDisc D.G) (coindQuot D.Hreal (T.A (n + 1))) 0) :
    extMap (trivialZDisc D.G) 0 (coindQuotMap D.Hreal (ι n))
      (extMap (trivialZDisc D.G) 0 (coindQuotMap D.Hreal (T.u n)) z) = (2 : ℕ) • z := by
  rw [← extMap_comp]
  have hQ : coindQuotMap D.Hreal (T.u n) ≫ coindQuotMap D.Hreal (ι n) =
      𝟙 (coindQuot D.Hreal (T.A (n + 1))) + 𝟙 (coindQuot D.Hreal (T.A (n + 1))) := by
    apply DiscMod.hom_ext
    intro y
    have e1 := congrArg (fun φ => φ.hom.hom.hom y)
      ((coindQuotFunctor D.Hreal).map_comp (T.u n) (ι n)).symm
    refine e1.trans ?_
    show (coindQuotMap D.Hreal (T.u n ≫ ι n)).hom.hom.hom y = _
    rw [hu n, coindQuotMap_add_apply]
    have hid : coindQuotMap D.Hreal (𝟙 (T.A (n + 1))) = 𝟙 _ := (coindQuotFunctor D.Hreal).map_id _
    rw [hid]
    rfl
  rw [hQ, extMap_apply, Ext.mk₀_add, Ext.comp_add, ← extMap_apply, extMap_id, two_nsmul]

include hι hu in
/-- **No `2`-torsion**: `2 • x = 0` in `lim_n H⁰(G, Q(A n))` forces `x = 0`. -/
theorem sysQ_two_smul_eq_zero (x : (T.sysQ 0 h1 h3).L) (hx : (2 : ℕ) • x = 0) : x = 0 := by
  apply Subtype.ext
  funext n
  have hcomp : ((T.sysQ 0 h1 h3).t n) ((x : ∀ n, (T.sysQ 0 h1 h3).X n) (n + 1)) =
      (x : ∀ n, (T.sysQ 0 h1 h3).X n) n := x.2 n
  have h2 : (2 : ℕ) • (x : ∀ n, (T.sysQ 0 h1 h3).X n) (n + 1) = 0 :=
    congrArg (fun z : (T.sysQ 0 h1 h3).L => (z : ∀ n, (T.sysQ 0 h1 h3).X n) (n + 1)) hx
  apply extMap_zero_injective (coindQuotMap D.Hreal (ι n))
    (coindQuotMap_injective D.Hreal (ι n) (hι n))
  refine Eq.trans ?_ (map_zero (extMap (trivialZDisc D.G) 0 (coindQuotMap D.Hreal (ι n)))).symm
  rw [← hcomp]
  exact (extMap_Q_u_ι T ι hu n _).trans h2

include hι hu in
theorem sysQ_two_pow_smul_eq_zero : ∀ (v : ℕ) (x : (T.sysQ 0 h1 h3).L),
    (2 : ℤ_[2]) ^ v • x = 0 → x = 0 := by
  intro v
  induction v with
  | zero => intro x hx; simpa using hx
  | succ v ih =>
    intro x hx
    apply ih x
    apply sysQ_two_smul_eq_zero T h1 h3 ι hι hu
    rw [← Nat.cast_smul_eq_nsmul ℤ_[2], smul_smul]
    rw [pow_succ] at hx
    rw [mul_comm] at hx
    exact_mod_cast hx

include hι hu in
/-- **`P = lim_n H⁰(G, Q(A n))` is torsion free.** -/
theorem sysQ_torsion_eq_bot : Submodule.torsion ℤ_[2] (T.sysQ 0 h1 h3).L = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := (Submodule.mem_torsion_iff x).mp hx
  rw [Submodule.mem_bot]
  change c • x = 0 at hcx
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  apply sysQ_two_pow_smul_eq_zero T h1 h3 ι hι hu c.valuation x
  have hcu := PadicInt.unitCoeff_spec hc0
  have hc' : (((PadicInt.unitCoeff hc0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * c = (2 : ℤ_[2]) ^ c.valuation := by
    calc _ = (((PadicInt.unitCoeff hc0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) *
          (((PadicInt.unitCoeff hc0 : ℤ_[2]ˣ) : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ c.valuation) := by
            rw [← hcu]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]; norm_cast
  have h0 : (((PadicInt.unitCoeff hc0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • (c • x) = 0 := by
    rw [hcx, smul_zero]
  rwa [smul_smul, hc'] at h0

end Tower

/-! ## The concrete tower and the six-term witness -/

section Concrete

attribute [local instance] ksDecEq

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower WeierstrassCurve

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ)

/-- `towerI` is injective (the inclusion `E[2ⁿ] ⊆ E[2ⁿ⁺¹]`). -/
theorem towerI_injective (n : ℕ) : Function.Injective (towerI S E n).hom.hom.hom := by
  intro P Q hPQ
  have hP := coe_towerI_apply S E n P
  have hQ := coe_towerI_apply S E n Q
  have h' : (towerMap S E (towerI S E n) P : ellPoints E (KS S)) =
      (towerMap S E (towerI S E n) Q : ellPoints E (KS S)) := congrArg Subtype.val hPQ
  exact Subtype.ext (hP.symm.trans (h'.trans hQ))

/-- `towerU ≫ towerI = 2`. -/
theorem towerU_towerI (n : ℕ) : towerU S E n ≫ towerI S E n = 𝟙 _ + 𝟙 _ := by
  apply tower_hom_ext
  intro P
  rw [towerMap_comp, coe_towerI_apply, coe_towerU_apply]
  exact two_zsmul (P : ellPoints E (KS S))

end Concrete

section Witness

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower WeierstrassCurve

variable {ℓ N : ℕ} {hNp : EllPinnedN ℓ N} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory.{w} AddCommGrpCat.{0}]

namespace EllSixTermHyp

variable (H : EllSixTermHyp (h := h) hNp U)

/-- **The positive-cone module `P` of the canonical witness is torsion free.** -/
theorem torsion_P_eq_bot : Submodule.torsion ℤ_[2] H.C.P = ⊥ :=
  sysQ_torsion_eq_bot (gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR) H.h1'
    (finiteCohReal_S (ellS N h U) H.invv H.invR) (towerI (ellS N h U) (ellE ℓ h))
    (towerI_injective (ellS N h U) (ellE ℓ h)) (towerU_towerI (ellS N h U) (ellE ℓ h))

/-- **`p₀ = 0`** for the canonical six-term witness. -/
theorem p₀_eq_zero : H.C.p₀ = 0 :=
  CentralLengthGalois.p₀_eq_zero_of_torsion_eq_bot H.C H.torsion_P_eq_bot

/-- `p₀ = 0` also after transport (`transportPH_p₀`). -/
theorem Ct_p₀ {Q Q' : Type} [AddCommGroup Q] [Module ℤ_[2] Q] [AddCommGroup Q'] [Module ℤ_[2] Q']
    (eP : H.C.P ≃ₗ[ℤ_[2]] Q) (eH : H.C.H2p ≃ₗ[ℤ_[2]] Q') : (H.Ct eP eH).p₀ = 0 := H.p₀_eq_zero

end EllSixTermHyp

end Witness

end ZInQ.Contrib.GaloisPT
