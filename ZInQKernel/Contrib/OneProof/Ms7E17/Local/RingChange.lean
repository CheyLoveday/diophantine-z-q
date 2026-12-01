import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Cochains

/-!
# Continuous cohomology does not depend on the coefficient ring

For a commutative ring `R` and an `R`-module `M` with a commuting `G`-action, the repository's
`contCohomology R G M n` (standard continuous cochains, computed in `R`-modules) and
`contCohomology ℤ G M n` (the same cochains, computed in abelian groups) have the same underlying
group. This is the identification used when a print states a result for the cohomology groups
`Hⁿ(G, M)` of a `G`-module and the consumer reads them as `R`-modules (e.g. `R = 𝔽₂`).

* `contCochainsRestrictIso`: restriction of scalars along `ℤ → R` carries `C^•_cont(G, M)` over `R`
  to `C^•_cont(G, M)` over `ℤ`;
* `contCohomologyRingChange : contCohomology R G M n ≃+ contCohomology ℤ G M n`.

All declarations are definitions or proved statements.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex

variable (R : Type) [CommRing R] (G : Type) [Group G] [TopologicalSpace G] [ContinuousMul G]
  (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

/-- Restriction of scalars along `ℤ → R`. -/
abbrev resZ : ModuleCat R ⥤ ModuleCat ℤ := ModuleCat.restrictScalars (Int.castRingHom R)

/-- `(-1 : R)^m • x = (-1 : ℤ)^m • x`. -/
theorem neg_one_pow_smul_eq {N : Type} [AddCommGroup N] [Module R N] (m : ℕ) (x : N) :
    ((-1 : R) ^ m) • x = ((-1 : ℤ) ^ m) • x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, mul_smul, mul_smul, neg_one_smul, neg_one_smul]
    exact ih (-x)

/-- A continuous cochain over `R`, read as a function. -/
abbrev funR {n : ℕ} (x : (contCochains R G M).X n) : (Fin n → G) → M :=
  asFun R G M ((contSubCx R G M).el x : (groupCohomology.inhomogeneousCochains (rep R G M)).X n)

/-- A continuous cochain over `ℤ`, read as a function. -/
abbrev funZ {n : ℕ} (x : (contCochains ℤ G M).X n) : (Fin n → G) → M :=
  asFun ℤ G M ((contSubCx ℤ G M).el x : (groupCohomology.inhomogeneousCochains (rep ℤ G M)).X n)

/-- The degree-`n` component: the continuous `n`-cochains over `R`, as an abelian group, are the
continuous `n`-cochains over `ℤ`. -/
def contCochainRestrictEquiv (n : ℕ) :
    (resZ R).obj ((contCochains R G M).X n) ≃ₗ[ℤ] (contCochains ℤ G M).X n where
  toFun x := (contSubCx ℤ G M).ofSub ⟨funR R G M (n := n) x,
    mem_contCochain.mpr (mem_contCochain.mp ((contSubCx R G M).el (n := n) x).2)⟩
  invFun y := (contSubCx R G M).ofSub ⟨funZ G M y,
    mem_contCochain.mpr (mem_contCochain.mp ((contSubCx ℤ G M).el y).2)⟩
  map_add' _ _ := rfl
  map_smul' z x := by
    apply Subtype.ext
    funext g
    change ((z : R) • funR R G M (n := n) x g) = z • funR R G M (n := n) x g
    exact Int.cast_smul_eq_zsmul R z _
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Restriction of scalars carries `C^•_cont(G, M)` over `R` to `C^•_cont(G, M)` over `ℤ`.** -/
def contCochainsRestrictIso :
    ((resZ R).mapHomologicalComplex _).obj (contCochains R G M) ≅ contCochains ℤ G M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (contCochainRestrictEquiv R G M n).toModuleIso) (by
      intro i j hij
      obtain rfl : j = i + 1 := hij.symm
      ext x
      apply Subtype.ext
      funext g
      have hR := contCochains_d_apply (k := R) (G := G) (M := M) i x g
      have hZ := contCochains_d_apply (k := ℤ) (G := G) (M := M) i
        (contCochainRestrictEquiv R G M i x) g
      change funZ G M (((contCochains ℤ G M).d i (i + 1)).hom
          (contCochainRestrictEquiv R G M i x)) g =
        funR R G M (((contCochains R G M).d i (i + 1)).hom x) g
      refine hZ.trans (Eq.trans ?_ hR.symm)
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (neg_one_pow_smul_eq R _ _).symm)

/-- **`Hⁿ(G, M)` over `R` and over `ℤ` are the same group.** -/
def contCohomologyRingChange (n : ℕ) :
    contCohomology R G M n ≃+ contCohomology ℤ G M n :=
  let K := contCochains R G M
  let e₁ : (resZ R).obj (K.homology n) ≅ (((resZ R).mapHomologicalComplex _).obj K).homology n :=
    (ShortComplex.mapHomologyIso (K.sc n) (resZ R)).symm
  let e₂ := HomologicalComplex.homologyMapIso (contCochainsRestrictIso R G M) n
  (e₁ ≪≫ e₂).toLinearEquiv.toAddEquiv

end ZInQ.Contrib.OneProof.Ms7E17
