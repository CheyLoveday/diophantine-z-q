import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosModel
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwoTermDetFree

/-!
# Appendix E: the inner inputs of the positive model from a localized comparison

For the defined wedge model `Pm.wedge cE` with its native model `Pm.native cE` (with identity
`ι`), this file derives the algebraic fields of `EvenNativeModel.InnerDataMF` from a
*localized-comparison package* `EvenPosModel.LocalCmp`, which keeps only the cohomological
comparison data at one character `x` and one height-one prime (`R = A_𝔭`):

* the agreement of the two rationalizations (`hcompat`), the vanishing outside degrees one and
  two (`hex`), the positive-cone map `π` (surjective, kernel `R a`, `a` not torsion, value at the
  positive lift), the identification `eH2` and torsion of `H²`;
* the determinant lattice (`hdet`), as a NAMED DETERMINANT FIELD, stated for *some* basis whose
  first vector is `a` (MANUSCRIPT TEXT, tex 7576–7578).

From these, and a trivialization `Mj ≃ R` of the cone module (`toInnerDataMFOfFree`: from `Mj` free
of rank one, an input, since the cone does not record it), `LocalCmp.toInnerDataMF` builds the
basis `(a, ẽ)` of `H¹(C⁺_x ⊗ R)` (`ẽ` any lift of the generator of `Mj`), and PROVES:

* `hbas`, `ha`, `hπ_a`, `hπ_ker` (the basis and its first vector);
* `hH1` (a free module over a domain is torsion-free);
* `hθ₀` for the constructed basis, from `hdet` and `twoTermDetModelFree_of_basis_zero_eq`: the
  model-free determinant statement does not depend on the basis once its first vector is fixed (the
  change of basis is triangular, and its diagonal unit is absorbed into `w`).

`twoTermH2Torsion_of_equiv` derives `TwoTermH2Torsion` from `eH2` and torsion of `H2`.
-/

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Manuscript.RC.Even.Outer

attribute [local instance] isLocalRing_lamTwoGroupRing

/-! ## Two-term lemmas -/

section TwoTerm

variable {R : Type} [CommRing R] (Q : CochainComplex (ModuleCat.{0} R) ℤ)

/-- **A two-term complex with free `H¹` over a domain has torsion-free `H¹`** (PROVED). -/
theorem twoTermH1TorsionFree_of_basis [IsDomain R] {ι : Type}
    (hbas : Module.Basis ι R (LinearMap.ker (twoTermDbar Q))) : TwoTermH1TorsionFree Q := by
  intro r x hr hx hrx
  have hc : (Submodule.Quotient.mk x : Q.X 1 ⧸ twoTermB1 Q) ∈ LinearMap.ker (twoTermDbar Q) := by
    rw [LinearMap.mem_ker]
    exact Subtype.ext ((twoTermDbar_mk Q x).trans hx)
  have h0 : r • (⟨_, hc⟩ : LinearMap.ker (twoTermDbar Q)) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_smul, ← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hrx
  have h1 : (⟨_, hc⟩ : LinearMap.ker (twoTermDbar Q)) = 0 := by
    apply hbas.repr.injective
    rw [map_zero]
    ext i
    have h2 := congrArg (fun f => f i) (congrArg hbas.repr h0)
    simp only [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at h2
    rw [Finsupp.coe_zero, Pi.zero_apply]
    exact (mul_eq_zero.mp h2).resolve_left hr
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val h1)

/-- **`H²` of a two-term complex is torsion when it is identified with a torsion module**
(PROVED). -/
theorem twoTermH2Torsion_of_equiv {H2 : Type} [AddCommGroup H2] [Module R H2]
    (eH2 : H2 ≃ₗ[R] (twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q)))
    (htors : ∀ h : H2, ∃ r : R, r ≠ 0 ∧ r • h = 0) : TwoTermH2Torsion Q := by
  intro w hw
  have hwz : w ∈ twoTermZ2 Q := hw
  obtain ⟨r, hr, hrh⟩ := htors (eH2.symm (Submodule.Quotient.mk ⟨w, hwz⟩))
  have h1 : r • (Submodule.Quotient.mk ⟨w, hwz⟩ :
      twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q)) = 0 := by
    have h2 := congrArg eH2 hrh
    rwa [map_smul, LinearEquiv.apply_symm_apply, map_zero] at h2
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨q, hq⟩ := h1
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨r, hr, z, ?_⟩
  have h3 := congrArg Subtype.val hq
  rw [twoTermDbar_mk] at h3
  exact h3

end TwoTerm

/-! ## The determinant statement does not depend on the second basis vector -/

section BasisChange

variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K] {V : Type} [AddCommGroup V]
  [Module K V] {Q : CochainComplex (ModuleCat.{0} R) ℤ}
  {lat : LinearMap.ker (twoTermDbar Q) →ₛₗ[algebraMap R K] V} {θ : ⋀[K]^2 V}

/-- `u ∧ (s u + t v) = t (u ∧ v)` (PROVED: alternating, linear in the second slot). -/
theorem ιMulti_pair_add_smul (u v : V) (s t : K) :
    exteriorPower.ιMulti K 2 ![u, s • u + t • v] = t • exteriorPower.ιMulti K 2 ![u, v] := by
  have h : ∀ w : V, exteriorPower.ιMulti K 2 ![u, w] =
      ((exteriorPower.ιMulti K 2).curryLeft u) ![w] :=
    fun w => (AlternatingMap.curryLeft_apply_apply _ u ![w]).symm
  rw [h, h, AlternatingMap.map_vecCons_add, AlternatingMap.map_vecCons_smul,
    AlternatingMap.map_vecCons_smul, ← h u,
    (exteriorPower.ιMulti K 2).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide),
    smul_zero, zero_add]

/-- **The model-free determinant statement for one basis gives it for every basis with the same
first vector** (PROVED: the change of basis is triangular with a unit diagonal entry `c₁`, which is
absorbed into the unit `w`). -/
theorem twoTermDetModelFree_of_basis_zero_eq
    {hb hb' : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar Q))} (h0 : hb' 0 = hb 0)
    (h : TwoTermDetModelFree Q hb lat θ) : TwoTermDetModelFree Q hb' lat θ := by
  obtain ⟨ϖ, w, n, hϖ, hn, hθ⟩ := h
  have h1 : hb' 1 = hb.repr (hb' 1) 0 • hb 0 + hb.repr (hb' 1) 1 • hb 1 := by
    conv_lhs => rw [← hb.sum_repr (hb' 1)]
    rw [Fin.sum_univ_two]
  have h2 : hb 1 = hb'.repr (hb 1) 0 • hb' 0 + hb'.repr (hb 1) 1 • hb' 1 := by
    conv_lhs => rw [← hb'.sum_repr (hb 1)]
    rw [Fin.sum_univ_two]
  have hu : hb'.repr (hb 1) 1 * hb.repr (hb' 1) 1 = 1 := by
    have h3 := congrArg (fun v => hb.repr v 1) h2
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h0,
      Module.Basis.repr_self, Finsupp.single_apply] at h3
    simpa using h3.symm
  let u : Rˣ := ⟨hb.repr (hb' 1) 1, hb'.repr (hb 1) 1, by rw [mul_comm]; exact hu, hu⟩
  refine ⟨ϖ, w * u⁻¹, n, hϖ, hn, ?_⟩
  have hw : exteriorPower.ιMulti K 2 ![lat (hb' 0), lat (hb' 1)] =
      algebraMap R K (hb.repr (hb' 1) 1) • exteriorPower.ιMulti K 2 ![lat (hb 0), lat (hb 1)] := by
    conv_lhs => rw [h0, h1, map_add lat, LinearMap.map_smulₛₗ lat, LinearMap.map_smulₛₗ lat]
    exact ιMulti_pair_add_smul (K := K) (lat (hb 0)) (lat (hb 1)) _ _
  rw [hw, smul_smul, ← map_mul (algebraMap R K), hθ]
  congr 2
  rw [Units.val_mul]
  change (↑w : R) * ϖ ^ n = ↑w * hb'.repr (hb 1) 1 * ϖ ^ n * hb.repr (hb' 1) 1
  linear_combination (-((↑w : R) * ϖ ^ n)) * hu

end BasisChange

/-! ## The localized-comparison package -/

section Package

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- **The localized comparison at one character `x` and one height-one prime** (`R = A_𝔭`): the
cohomological inputs of `InnerDataMF` for the defined model, without its basis. Each field is
MANUSCRIPT TEXT at the cited lines; `hdet` is the named determinant field. -/
structure EvenPosModel.LocalCmp (Pm : EvenPosModel hΛ ΛG toOuter) (cE : ℕ) (x : Fin nb → ZMod 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] (toR : ΛG →+* R)
    (Mj : Type) [AddCommGroup Mj] [Module R Mj] (y : Mj) (F : R) (H2 : Type) [AddCommGroup H2]
    [Module R H2] where
  /-- the two rationalizations `ΛG → Frac A` agree -/
  hcompat : (algebraMap R (FractionRing A)).comp toR = (baseChangeHom A hΛ x).comp toOuter
  /-- no cohomology outside degrees one and two (MANUSCRIPT TEXT, tex 7573–7574) -/
  hex : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → (baseChangeComplex toR Pm.P).ExactAt i
  /-- the positive-cone map (MANUSCRIPT TEXT, tex 7558–7561) -/
  π : LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P)) →ₗ[R] Mj
  hπ_surj : Function.Surjective π
  /-- its kernel is `R a`, `a` the image of the real invariant generator (tex 7558–7566) -/
  hπ_ker : LinearMap.ker π = Submodule.span R {innerUnitH1 R toR Pm.P Pm.aΛ}
  /-- `a` is not torsion (MANUSCRIPT TEXT, tex 7562–7566: `a` is part of a basis) -/
  ha_tf : ∀ r : R, r • innerUnitH1 R toR Pm.P Pm.aΛ = 0 → r = 0
  /-- the image of the positive lift (MANUSCRIPT TEXT, tex 7519–7521, 7547–7548) -/
  hπ_b : π (innerUnitH1 R toR Pm.P Pm.bΛ) = ((2 : R) ^ (cE + 1) * F) • y
  /-- `H²(C⁺_x ⊗ R) = H²(C_{S,x} ⊗ R)` (MANUSCRIPT TEXT, tex 7561) -/
  eH2 : H2 ≃ₗ[R] (twoTermZ2 (baseChangeComplex toR Pm.P) ⧸
    LinearMap.range (twoTermDbar (baseChangeComplex toR Pm.P)))
  /-- torsion degree-two cohomology (MANUSCRIPT TEXT, tex 7575–7576) -/
  hH2 : TwoTermH2Torsion (baseChangeComplex toR Pm.P)
  /-- **the determinant lattice** (NAMED DETERMINANT FIELD; MANUSCRIPT TEXT, tex 7576–7578), for
  some basis whose first vector is `a` -/
  hdet : ∃ hb : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P))),
    hb 0 = innerUnitH1 R toR Pm.P Pm.aΛ ∧
      TwoTermDetModelFree (baseChangeComplex toR Pm.P) hb
        ((Pm.native cE).lat x R toR hcompat) ((Pm.wedge cE).θ x)

variable {Pm : EvenPosModel hΛ ΛG toOuter} {cE : ℕ} {x : Fin nb → ZMod 2} {R : Type} [CommRing R]
  [IsDomain R] [Algebra R (FractionRing A)] {toR : ΛG →+* R} {Mj : Type} [AddCommGroup Mj]
  [Module R Mj] {y : Mj} {F : R} {H2 : Type} [AddCommGroup H2] [Module R H2]

/-- **The basis `(a, ẽ)` of `H¹(C⁺_x ⊗ R)`** (PROVED), for a trivialization `e : Mj ≃ R` of the cone
module and a lift `ẽ` of `e⁻¹ 1`: `H¹ / R a ≅ Mj ≅ R` and `a` is not torsion. -/
noncomputable def EvenPosModel.LocalCmp.basis (L : Pm.LocalCmp cE x R toR Mj y F H2)
    (e : Mj ≃ₗ[R] R) :
    Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P))) :=
  let a := innerUnitH1 R toR Pm.P Pm.aΛ
  let et := (L.hπ_surj (e.symm 1)).choose
  have het : L.π et = e.symm 1 := (L.hπ_surj (e.symm 1)).choose_spec
  have hπe : ∀ t : R, L.π (t • et) = e.symm t := fun t => by
    rw [map_smul, het, ← map_smul, smul_eq_mul, mul_one]
  Module.Basis.mk (v := ![a, et])
    (LinearIndependent.pair_iff.mpr fun s t hst => by
      have ht : t = 0 := by
        have h1 := congrArg L.π hst
        rw [map_add, map_smul, hπe, map_zero] at h1
        have ha0 : L.π a = 0 := by
          have : a ∈ LinearMap.ker L.π := by
            rw [L.hπ_ker]
            exact Submodule.mem_span_singleton_self a
          exact this
        rw [ha0, smul_zero, zero_add] at h1
        simpa using congrArg e h1
      refine ⟨L.ha_tf s ?_, ht⟩
      rw [ht, zero_smul, add_zero] at hst
      exact hst)
    (fun h _ => by
      rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
      have hk : h - e (L.π h) • et ∈ LinearMap.ker L.π := by
        rw [LinearMap.mem_ker, map_sub, hπe, LinearEquiv.symm_apply_apply, sub_self]
      rw [L.hπ_ker] at hk
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hk
      exact ⟨s, e (L.π h), by rw [hs, sub_add_cancel]⟩)

theorem EvenPosModel.LocalCmp.basis_zero (L : Pm.LocalCmp cE x R toR Mj y F H2)
    (e : Mj ≃ₗ[R] R) : L.basis e 0 = innerUnitH1 R toR Pm.P Pm.aΛ := by
  rw [EvenPosModel.LocalCmp.basis, Module.Basis.mk_apply]
  rfl

/-- **`InnerDataMF` for the defined model from the localized comparison** (PROVED: the basis, `ha`,
`hπ_a`, `hπ_ker`, `hH1`, and `hθ₀` for that basis from `hdet`). -/
noncomputable def EvenPosModel.LocalCmp.toInnerDataMF (L : Pm.LocalCmp cE x R toR Mj y F H2)
    (e : Mj ≃ₗ[R] R) : (Pm.native cE).InnerDataMF x R toR Mj y F H2 where
  hcompat := L.hcompat
  hex := L.hex
  hH1 := twoTermH1TorsionFree_of_basis _ (L.basis e)
  hH2 := L.hH2
  hbas := L.basis e
  ha := L.basis_zero e
  π := L.π
  hπ_surj := L.hπ_surj
  hπ_a := by
    have : L.basis e 0 ∈ LinearMap.ker L.π := by
      rw [L.hπ_ker, L.basis_zero e]
      exact Submodule.mem_span_singleton_self _
    exact this
  hπ_ker := by
    change LinearMap.ker L.π = Submodule.span R {L.basis e 0}
    rw [L.hπ_ker, L.basis_zero e]
  hπ_b := L.hπ_b
  eH2 := L.eH2
  hθ₀ := by
    obtain ⟨hb, hb0, hdet⟩ := L.hdet
    exact twoTermDetModelFree_of_basis_zero_eq ((L.basis_zero e).trans hb0.symm) hdet

/-- A module free of rank one is isomorphic to the ring. -/
noncomputable def linearEquivOfFinrankEqOne [Module.Free R Mj] [Module.Finite R Mj]
    (hrk : Module.finrank R Mj = 1) : Mj ≃ₗ[R] R :=
  (Module.finBasisOfFinrankEq R Mj hrk).equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)

/-- **`InnerDataMF` from the localized comparison, with the cone module free of rank one**
(PROVED; the freeness of `Mj` is an input, not a field of the cone). -/
noncomputable def EvenPosModel.LocalCmp.toInnerDataMFOfFree (L : Pm.LocalCmp cE x R toR Mj y F H2)
    [Module.Free R Mj] [Module.Finite R Mj] (hrk : Module.finrank R Mj = 1) :
    (Pm.native cE).InnerDataMF x R toR Mj y F H2 :=
  L.toInnerDataMF (linearEquivOfFinrankEqOne hrk)

/-- **The inner conjunct of ELLIOT from the localized comparison** (PROVED), in the `Nonempty`
form in which v2.4's ELLIOT conjunct states it. -/
theorem EvenPosModel.LocalCmp.nonempty_innerDataMF
    (hL : Nonempty (Pm.LocalCmp cE x R toR Mj y F H2)) (he : Nonempty (Mj ≃ₗ[R] R)) :
    Nonempty ((Pm.native cE).InnerDataMF x R toR Mj y F H2) :=
  hL.elim fun L => he.elim fun e => ⟨L.toInnerDataMF e⟩

/-- **The inner conjunct of ELLIOT from the localized comparison, `Mj` free of rank one**
(PROVED). -/
theorem EvenPosModel.LocalCmp.nonempty_innerDataMF_ofFree
    (hL : Nonempty (Pm.LocalCmp cE x R toR Mj y F H2)) [Module.Free R Mj] [Module.Finite R Mj]
    (hrk : Module.finrank R Mj = 1) :
    Nonempty ((Pm.native cE).InnerDataMF x R toR Mj y F H2) :=
  hL.elim fun L => ⟨L.toInnerDataMFOfFree hrk⟩

/-- **The inner conjuncts of the defined common model from the localized comparison** (PROVED). -/
theorem EvenPosModel.LocalCmp.nonempty_innerAt [IsDiscreteValuationRing R]
    [IsFractionRing R (FractionRing A)] (L : Pm.LocalCmp cE x R toR Mj y F H2)
    (e : Mj ≃ₗ[R] R) :
    Nonempty ((Pm.native cE).toCommon.InnerAt x R toR Mj y F H2) :=
  (L.toInnerDataMF e).nonempty_innerAt

end Package


/-! ## The bridge to v2.4's ELLIOT conjunct -/

section Bridge

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- **The restated ELLIOT existential implies v2.4's** (PROVED). v2.4's ELLIOT conjunct has the
form `∃ (M : EvenWedgeModel …) (Nn : EvenNativeModel M …), Φ M Nn`, with `Φ M Nn` the conjunction of
the `InnerDataMF` conjunct (every `x`, every height-one `𝔭`) and the `CentralAt` conjunct (every
corank-zero `x`). Its restatement is `∃ Pm : EvenPosModel …, Φ (Pm.wedge cE) (Pm.native cE)`: the
wedge model and the native model are *defined* from `Pm` (`EvenPosModel.wedge`,
`EvenPosModel.native`), so only `Pm` is existential. Any `Φ` may be used, so the swap needs no
re-derivation. -/
theorem EvenPosModel.toELLIOT {cE : ℕ}
    (Φ : (M : EvenWedgeModel A nb cE) → EvenNativeModel M hΛ ΛG toOuter → Prop)
    (h : ∃ Pm : EvenPosModel hΛ ΛG toOuter, Φ (Pm.wedge cE) (Pm.native cE)) :
    ∃ (M : EvenWedgeModel A nb cE) (Nn : EvenNativeModel M hΛ ΛG toOuter), Φ M Nn := by
  obtain ⟨Pm, hPm⟩ := h
  exact ⟨Pm.wedge cE, Pm.native cE, hPm⟩

/-- **The restated ELLIOT existential, with the inner conjunct from localized comparisons**
(PROVED). If `Pm` carries, at every index `j` of the inner conjunct, a localized comparison, the
cone module `Mj` is free of rank one at every index, and `Pm` satisfies the remaining conjunct `Ψ`,
then v2.4's form `∃ M Nn, (∀ j, Nonempty (Nn.InnerDataMF …)) ∧ Ψ M Nn` holds. The index `j` ranges
over the pairs `(x, 𝔭)` (with `𝔭` prime of height one), the per-index data being functions of `j`.
The freeness of `Mj` is an input: the cone does not record it. -/
theorem EvenPosModel.toELLIOT_localCmp {cE : ℕ} {J : Type} (xj : J → Fin nb → ZMod 2)
    (Rj : J → Type) [∀ j, CommRing (Rj j)] [∀ j, IsDomain (Rj j)]
    [∀ j, Algebra (Rj j) (FractionRing A)] (toRj : ∀ j, ΛG →+* Rj j) (Mjj : J → Type)
    [∀ j, AddCommGroup (Mjj j)] [∀ j, Module (Rj j) (Mjj j)] (yj : ∀ j, Mjj j) (Fj : ∀ j, Rj j)
    (H2j : J → Type) [∀ j, AddCommGroup (H2j j)] [∀ j, Module (Rj j) (H2j j)]
    (Ψ : (M : EvenWedgeModel A nb cE) → EvenNativeModel M hΛ ΛG toOuter → Prop)
    [hfree : ∀ j, Module.Free (Rj j) (Mjj j)] [hfin : ∀ j, Module.Finite (Rj j) (Mjj j)]
    (hrk : ∀ j, Module.finrank (Rj j) (Mjj j) = 1)
    (h : ∃ Pm : EvenPosModel hΛ ΛG toOuter,
      (∀ j, Nonempty (Pm.LocalCmp cE (xj j) (Rj j) (toRj j) (Mjj j) (yj j) (Fj j) (H2j j))) ∧
        Ψ (Pm.wedge cE) (Pm.native cE)) :
    ∃ (M : EvenWedgeModel A nb cE) (Nn : EvenNativeModel M hΛ ΛG toOuter),
      (∀ j, Nonempty (Nn.InnerDataMF (xj j) (Rj j) (toRj j) (Mjj j) (yj j) (Fj j) (H2j j))) ∧
        Ψ M Nn := by
  obtain ⟨Pm, hL, hΨ⟩ := h
  exact ⟨Pm.wedge cE, Pm.native cE,
    fun j => EvenPosModel.LocalCmp.nonempty_innerDataMF_ofFree (hL j) (hrk j), hΨ⟩

end Bridge

end ZInQ.Manuscript.RC.Even.AppE
