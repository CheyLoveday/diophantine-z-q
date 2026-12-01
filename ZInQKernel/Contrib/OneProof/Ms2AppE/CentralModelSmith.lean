import ZInQKernel.Contrib.OneProof.Ms2AppE.WedgeGenuine

/-!
# Smith data of finitely generated `ℤ₂`-modules

Manuscript App. E, (E.4a) (tex 7572–7589): "Let `d_1, …, d_r` be the nonzero Smith entries of a
finite free model of `C⁺_x ⊗ R` … its degree-one cohomology is free [modulo torsion], and its
degree-two cohomology is torsion". Over the principal ideal domain `ℤ₂` the elementary divisor
theorem, in its module form (the structure theorem for finitely generated modules over a PID,
Mathlib's `Module.equiv_free_prod_directSum`), puts the cohomology of a finite free complex in the
shape `ℤ₂^n ⊕ ⊕_i ℤ₂/(d_i)`, `d_i ≠ 0`. This file turns that into the Smith shapes of
`DVRDeterminant.lean`:

* `exists_free_prod_Zq` — a finitely generated `ℤ₂`-module is additively `ℤ₂^n × ∏_i ℤ₂/(d_i)`
  with all `d_i ≠ 0`; PROVED;
* `exists_smithH1` — an abelian group additively isomorphic to such a module, whose quotient by
  its torsion is additively `ℤ₂²`, is `SmithH1 e` for nonzero `e`; PROVED;
* `exists_smithH2` — an abelian group additively isomorphic to such a module and all of whose
  elements are torsion is `SmithH2 d` for nonzero `d`; PROVED.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE.CentralModel

open Module ZInQ.Manuscript.Ms2AppE

/-- `ℤ₂^n` has no `ℤ`-torsion. -/
theorem zsmul_eq_zero_fun {n : ℕ} {k : ℤ} (hk : k ≠ 0) {v : Fin n → ℤ_[2]} (h : k • v = 0) :
    v = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]] at h
  exact (smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 hk)

/-- `ℤ₂^n` is `2`-adically separated. -/
theorem twoSeparated_fun (n : ℕ) : TwoSeparated (Fin n → ℤ_[2]) := by
  intro y hy
  funext j
  by_contra hj
  obtain ⟨y', hy'⟩ := hy ((y j).valuation + 1)
  have hyj : y j = (2 : ℤ_[2]) ^ ((y j).valuation + 1) * y' j := congrFun hy' j
  have hmem : y j ∈ Ideal.span {(2 : ℤ_[2]) ^ ((y j).valuation + 1)} :=
    Ideal.mem_span_singleton'.2 ⟨y' j, by rw [mul_comm]; exact hyj.symm⟩
  have := (PadicInt.mem_span_pow_iff_le_valuation (y j) hj _).1 (by exact_mod_cast hmem)
  omega

/-- Every element of `∏_i ℤ₂/(d_i)` is torsion. -/
theorem mem_torsion_pi_Zq {ι : Type} [Fintype ι] (d : ι → ℤ_[2]) (hd : ∀ i, d i ≠ 0)
    (t : (i : ι) → Zq (d i)) : ∃ k : ℤ, k ≠ 0 ∧ k • t = 0 := by
  have h : ((t, 0) : SmithH1 d) ∈ Submodule.torsion ℤ (SmithH1 d) := by
    rw [torsion_SmithH1 d hd]
    rfl
  obtain ⟨⟨k, hk⟩, hkt⟩ := (Submodule.mem_torsion_iff _).1 h
  exact ⟨k, nonZeroDivisors.ne_zero hk, congrArg Prod.fst hkt⟩

/-- `ℤ₂/(x)`, as a `ℤ₂`-module quotient, is `Zq x` additively. -/
def quotZq (x : ℤ_[2]) : (ℤ_[2] ⧸ Submodule.span ℤ_[2] {x}) ≃+ Zq x :=
  (Submodule.Quotient.restrictScalarsEquiv ℤ (Submodule.span ℤ_[2] {x})).symm.toAddEquiv

/-- **A finitely generated `ℤ₂`-module is additively `ℤ₂^n × ∏_i ℤ₂/(d_i)`, `d_i ≠ 0`**
(structure theorem over the PID `ℤ₂`). PROVED. -/
theorem exists_free_prod_Zq (X : Type) [AddCommGroup X] [Module ℤ_[2] X] [Module.Finite ℤ_[2] X] :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (d : ι → ℤ_[2]), (∀ i, d i ≠ 0) ∧
      Nonempty (X ≃+ (Fin n → ℤ_[2]) × ((i : ι) → Zq (d i))) := by
  obtain ⟨n, ι, hι, p, hp, e, ⟨f⟩⟩ := Module.equiv_free_prod_directSum ℤ_[2] X
  refine ⟨n, ι, hι, fun i => p i ^ e i, fun i => pow_ne_zero _ (hp i).ne_zero, ⟨?_⟩⟩
  refine f.toAddEquiv.trans (AddEquiv.prodCongr
    (Finsupp.linearEquivFunOnFinite ℤ_[2] ℤ_[2] (Fin n)).toAddEquiv
    ((DirectSum.linearEquivFunOnFintype ℤ_[2] ι _).toAddEquiv.trans
      (AddEquiv.piCongrRight fun i => quotZq (p i ^ e i))))

/-- **`SmithH1` from a free quotient of rank two.** PROVED. -/
theorem exists_smithH1 (H : Type) [AddCommGroup H] {n : ℕ} {ι : Type} [Fintype ι]
    (d : ι → ℤ_[2]) (hd : ∀ i, d i ≠ 0) (eH : H ≃+ (Fin n → ℤ_[2]) × ((i : ι) → Zq (d i)))
    (g : (H ⧸ Submodule.torsion ℤ H) ≃+ V2) : Nonempty (SmithH1 d ≃+ H) := by
  let Φ : (Fin n → ℤ_[2]) →+ V2 :=
    g.toAddMonoidHom.comp ((Submodule.mkQ (Submodule.torsion ℤ H)).toAddMonoidHom.comp
      (eH.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)))
  have hΦ : ∀ v, Φ v = g (Submodule.Quotient.mk (eH.symm (v, 0))) := fun v => rfl
  have htors : ∀ t : (i : ι) → Zq (d i), eH.symm (0, t) ∈ Submodule.torsion ℤ H := fun t => by
    obtain ⟨k, hk, hkt⟩ := mem_torsion_pi_Zq d hd t
    refine (Submodule.mem_torsion_iff _).2 ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, ?_⟩
    change k • eH.symm (0, t) = 0
    rw [← map_zsmul, Prod.smul_mk, smul_zero, hkt, Prod.mk_zero_zero, map_zero]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hΦ, AddEquivClass.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨⟨k, hk⟩, hkv⟩ := (Submodule.mem_torsion_iff _).1 hv
    change k • eH.symm (v, 0) = 0 at hkv
    rw [← map_zsmul, AddEquivClass.map_eq_zero_iff] at hkv
    exact zsmul_eq_zero_fun (nonZeroDivisors.ne_zero hk) (congrArg Prod.fst hkv)
  have hsurj : Function.Surjective Φ := by
    intro w
    obtain ⟨y, rfl⟩ := g.surjective w
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨(eH h).1, ?_⟩
    rw [hΦ]
    congr 1
    rw [Submodule.Quotient.eq]
    have : eH.symm ((eH h).1, 0) - h = -eH.symm (0, (eH h).2) := by
      rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, ← map_add, Prod.mk_add_mk, add_zero,
        zero_add, Prod.mk.eta, AddEquiv.symm_apply_apply, sub_self]
    rw [this]
    exact Submodule.neg_mem _ (htors _)
  let L : (Fin n → ℤ_[2]) ≃ₗ[ℤ_[2]] V2 :=
    LinearEquiv.ofBijective
      { toFun := Φ
        map_add' := map_add Φ
        map_smul' := fun c v => map_smul_of_separated twoSeparated_V2 Φ c v }
      ⟨hinj, hsurj⟩
  have hn : n = 2 := by
    have := L.finrank_eq
    simpa using this
  subst hn
  exact ⟨(AddEquiv.prodComm).trans eH.symm⟩

/-- **`SmithH2` from torsion.** PROVED. -/
theorem exists_smithH2 (H : Type) [AddCommGroup H] {n : ℕ} {ι : Type} [Fintype ι]
    (d : ι → ℤ_[2]) (eH : H ≃+ (Fin n → ℤ_[2]) × ((i : ι) → Zq (d i)))
    (htors : ∀ h : H, h ∈ Submodule.torsion ℤ H) : Nonempty (SmithH2 d ≃+ H) := by
  have h0 : ∀ v : Fin n → ℤ_[2], v = 0 := fun v => by
    obtain ⟨⟨k, hk⟩, hkv⟩ := (Submodule.mem_torsion_iff _).1 (htors (eH.symm (v, 0)))
    change k • eH.symm (v, 0) = 0 at hkv
    rw [← map_zsmul, AddEquivClass.map_eq_zero_iff] at hkv
    exact zsmul_eq_zero_fun (nonZeroDivisors.ne_zero hk) (congrArg Prod.fst hkv)
  refine ⟨AddEquiv.trans ?_ eH.symm⟩
  exact
    { toFun := fun t => (0, t)
      invFun := fun p => p.2
      left_inv := fun t => rfl
      right_inv := fun p => Prod.ext (h0 _ ▸ (h0 p.1).symm) rfl
      map_add' := fun s t => by simp }

end ZInQ.Manuscript.Ms2AppE.CentralModel
