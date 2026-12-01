import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoAlg
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNatural

/-! # Algebra for the natural-action cone forms

* `katoNATens iR L`: `R ⊗[S] L` for an explicitly given `S`-algebra structure `iR` on `R`, with its
  `R`-module structure; `katoNATwistEquiv`: if two `S`-algebra structures on `R` differ by an
  involution `σ` of `S` (`algebraMap iR s = algebraMap iR' (σ s)`) and `e : L ≃+ L'` is
  `σ`-semilinear, then `R ⊗[S, iR] L ≃ₗ[R] R ⊗[S, iR'] L'`, `r ⊗ x ↦ r ⊗ e x`.
* `katoNA_fullProj_inv`: `fullProj ∘ ι_Λ = ι_cyc ∘ fullProj` (`ι_Λ = katoNAInv`,
  `ι_cyc = katoCKInv`).
* `katoNAAlgOfCyc`, `katoNAAlgLamOfCyc`: a `cycIwasawaRing`-algebra as a `Λ`-algebra through the
  untwisted projection `fullProj`, and as a `KatoLam`-algebra through `fullProj ∘ katoFullEquiv`
  (`= iwasawaEquiv ∘ katoAug`, `katoFull_agreement`; `katoNA_hψ`). -/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro

open scoped TensorProduct

universe u

section TwistTensor

variable {S : Type u} [CommRing S] {R : Type u} [CommRing R]

/-- `R` with the `S`-algebra structure `iR` (a type synonym). -/
def katoNARing (_iR : Algebra S R) : Type u := R

/-- The ring structure of `katoNARing`. -/
instance katoNARingCommRing (iR : Algebra S R) : CommRing (katoNARing iR) :=
  inferInstanceAs (CommRing R)

/-- The `S`-algebra structure of `katoNARing iR` is `iR`. -/
instance katoNARingAlgebra (iR : Algebra S R) : Algebra S (katoNARing iR) := iR

/-- `R ⊗[S] L` for the `S`-module structure on `R` given by the algebra `iR`. -/
abbrev katoNATens (iR : Algebra S R) (L : Type u) [AddCommGroup L] [Module S L] : Type u :=
  katoNARing iR ⊗[S] L

/-- The `R`-module structure of `katoNATens` (on the left factor). -/
instance katoNATensModule (iR : Algebra S R) (L : Type u) [AddCommGroup L] [Module S L] :
    Module R (katoNATens iR L) :=
  inferInstanceAs (Module (katoNARing iR) (katoNARing iR ⊗[S] L))

variable (iR : Algebra S R) {L : Type u} [AddCommGroup L] [Module S L]

/-- The identity `R → katoNARing iR`. -/
def katoNAToRing (r : R) : katoNARing iR := r

theorem katoNAToRing_mul (r r' : R) :
    katoNAToRing iR (r * r') = katoNAToRing iR r * katoNAToRing iR r' :=
  rfl

theorem katoNAToRing_add (r r' : R) :
    katoNAToRing iR (r + r') = katoNAToRing iR r + katoNAToRing iR r' :=
  rfl

theorem katoNAToRing_algebraMap (s : S) :
    katoNAToRing iR (@algebraMap S R _ _ iR s) = algebraMap S (katoNARing iR) s :=
  rfl

/-- Pure tensors in `katoNATens`. -/
def katoNATmul (r : R) (x : L) : katoNATens iR L :=
  katoNAToRing iR r ⊗ₜ[S] x

theorem katoNATmul_add_left (r r' : R) (x : L) :
    katoNATmul iR (r + r') x = katoNATmul iR r x + katoNATmul iR r' x :=
  TensorProduct.add_tmul (katoNAToRing iR r) (katoNAToRing iR r') x

theorem katoNATmul_add_right (r : R) (x x' : L) :
    katoNATmul iR r (x + x') = katoNATmul iR r x + katoNATmul iR r x' :=
  TensorProduct.tmul_add (katoNAToRing iR r) x x'

theorem katoNATmul_algebraMap (s : S) (r : R) (x : L) :
    katoNATmul iR (@algebraMap S R _ _ iR s * r) x = katoNATmul iR r (s • x) := by
  change katoNAToRing iR (@algebraMap S R _ _ iR s * r) ⊗ₜ[S] x = katoNAToRing iR r ⊗ₜ[S] (s • x)
  rw [katoNAToRing_mul, katoNAToRing_algebraMap, ← Algebra.smul_def, TensorProduct.smul_tmul]

theorem katoNATmul_mul (r' r : R) (x : L) :
    katoNATmul iR (r' * r) x = r' • katoNATmul iR r x := by
  change katoNAToRing iR (r' * r) ⊗ₜ[S] x = katoNAToRing iR r' • (katoNAToRing iR r ⊗ₜ[S] x)
  rw [TensorProduct.smul_tmul', smul_eq_mul, katoNAToRing_mul]

theorem katoNATens_induction {P : katoNATens iR L → Prop}
    (ht : ∀ r x, P (katoNATmul iR r x)) (hadd : ∀ a b, P a → P b → P (a + b))
    (z : katoNATens iR L) : P z :=
  TensorProduct.inductionOn (motive := P) z (fun r x => ht r x) hadd

variable {L' : Type u} [AddCommGroup L'] [Module S L']

/-- `(r, x) ↦ r ⊗ e x` as a biadditive map. -/
def katoNABil (e : L ≃+ L') : R →+ L →+ katoNATens iR L' :=
  AddMonoidHom.mk' (fun r => AddMonoidHom.mk' (fun x => katoNATmul iR r (e x))
    (fun x y => by rw [map_add, katoNATmul_add_right]))
    (fun r r' => AddMonoidHom.ext fun x => katoNATmul_add_left iR r r' (e x))

variable (iR' : Algebra S R) (σ : S →+* S)

/-- `r ⊗ x ↦ r ⊗ e x` from `R ⊗[S, iR] L` to `R ⊗[S, iR'] L'`. -/
def katoNATwistFun (hR : ∀ s, @algebraMap S R _ _ iR s = @algebraMap S R _ _ iR' (σ s))
    (e : L ≃+ L') (he : ∀ s x, e (s • x) = σ s • e x) :
    katoNATens iR L →+ katoNATens iR' L' :=
  TensorProduct.liftAddHom (M := katoNARing iR) (katoNABil iR' e) fun s r x => by
    obtain ⟨r', rfl⟩ : ∃ r' : R, katoNAToRing iR r' = r := ⟨r, rfl⟩
    have h1 : s • katoNAToRing iR r' = katoNAToRing iR (@algebraMap S R _ _ iR' (σ s) * r') := by
      rw [Algebra.smul_def, ← katoNAToRing_algebraMap, ← katoNAToRing_mul, hR]
    rw [h1]
    exact (katoNATmul_algebraMap iR' (σ s) r' (e x)).trans
      (congrArg (katoNATmul iR' r') (he s x).symm)

theorem katoNATwistFun_tmul (hR : ∀ s, @algebraMap S R _ _ iR s = @algebraMap S R _ _ iR' (σ s))
    (e : L ≃+ L') (he : ∀ s x, e (s • x) = σ s • e x) (r : R) (x : L) :
    katoNATwistFun iR iR' σ hR e he (katoNATmul iR r x) = katoNATmul iR' r (e x) :=
  TensorProduct.liftAddHom_tmul _ _ (katoNAToRing iR r) x

theorem katoNA_hR_symm (hR : ∀ s, @algebraMap S R _ _ iR s = @algebraMap S R _ _ iR' (σ s))
    (hσ : ∀ s, σ (σ s) = s) (s : S) : @algebraMap S R _ _ iR' s = @algebraMap S R _ _ iR (σ s) := by
  rw [hR, hσ]

theorem katoNA_he_symm (hσ : ∀ s, σ (σ s) = s) (e : L ≃+ L') (he : ∀ s x, e (s • x) = σ s • e x) (s : S) (y : L') :
    e.symm (s • y) = σ s • e.symm y :=
  e.injective (by rw [AddEquiv.apply_symm_apply, he, hσ, AddEquiv.apply_symm_apply])

/-- **Change of the `S`-structures by an involution**: `R ⊗[S, iR] L ≃ₗ[R] R ⊗[S, iR'] L'`,
`r ⊗ x ↦ r ⊗ e x`, when `iR = iR' ∘ σ` and `e` is `σ`-semilinear, `σ` involutive. -/
def katoNATwistEquiv (hR : ∀ s, @algebraMap S R _ _ iR s = @algebraMap S R _ _ iR' (σ s))
    (hσ : ∀ s, σ (σ s) = s) (e : L ≃+ L') (he : ∀ s x, e (s • x) = σ s • e x) :
    katoNATens iR L ≃ₗ[R] katoNATens iR' L' where
  toFun := katoNATwistFun iR iR' σ hR e he
  invFun := katoNATwistFun iR' iR σ (katoNA_hR_symm iR iR' σ hR hσ) e.symm
    (katoNA_he_symm σ hσ e he)
  map_add' := map_add _
  map_smul' r z := by
    refine katoNATens_induction iR (P := fun z => katoNATwistFun iR iR' σ hR e he
      (r • z) = r • katoNATwistFun iR iR' σ hR e he z) ?_ ?_ z
    · intro r' x
      rw [← katoNATmul_mul, katoNATwistFun_tmul, katoNATwistFun_tmul, katoNATmul_mul]
    · intro a b ha hb
      simp only [smul_add, map_add] at ha hb ⊢
      rw [ha, hb]
  left_inv z := by
    refine katoNATens_induction iR (P := fun z => katoNATwistFun iR' iR σ
      (katoNA_hR_symm iR iR' σ hR hσ) e.symm (katoNA_he_symm σ hσ e he)
        (katoNATwistFun iR iR' σ hR e he z) = z) ?_ ?_ z
    · intro r x
      rw [katoNATwistFun_tmul, katoNATwistFun_tmul]
      rw [AddEquiv.symm_apply_apply]
    · intro a b ha hb
      rw [map_add, map_add, ha, hb]
  right_inv z := by
    refine katoNATens_induction iR' (P := fun z => katoNATwistFun iR iR' σ hR e he
      (katoNATwistFun iR' iR σ (katoNA_hR_symm iR iR' σ hR hσ) e.symm
        (katoNA_he_symm σ hσ e he) z) = z) ?_ ?_ z
    · intro r x
      rw [katoNATwistFun_tmul, katoNATwistFun_tmul]
      rw [AddEquiv.apply_symm_apply]
    · intro a b ha hb
      rw [map_add, map_add, ha, hb]

theorem katoNATwistEquiv_tmul (hR : ∀ s, @algebraMap S R _ _ iR s = @algebraMap S R _ _ iR' (σ s))
    (hσ : ∀ s, σ (σ s) = s) (e : L ≃+ L') (he : ∀ s x, e (s • x) = σ s • e x) (r : R) (x : L) :
    katoNATwistEquiv iR iR' σ hR hσ e he (katoNATmul iR r x) = katoNATmul iR' r (e x) :=
  katoNATwistFun_tmul iR iR' σ hR e he r x

end TwistTensor

section Untwisted

/-- `fullProj ∘ ι_Λ = ι_cyc ∘ fullProj` on the levels. -/
theorem katoNA_fullProjLevel_inv (n : ℕ) :
    (fullProjLevel n).comp (katoNAInvLevel n) = (katoCKInvLevel n).comp (fullProjLevel n) := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, katoNAInvLevel_single, fullProjLevel_single, katoCKInvLevel_single,
      inv_one, map_one]
  · intro a
    simp only [RingHom.comp_apply, katoNAInvLevel_single, fullProjLevel_single, katoCKInvLevel_single,
      map_inv]

/-- **`fullProj ∘ ι_Λ = ι_cyc ∘ fullProj`.** -/
theorem katoNA_fullProj_inv (l : fullIwasawaRing) : fullProj (katoNAInv l) = katoCKInv (fullProj l) :=
  Subtype.ext (funext fun n => RingHom.congr_fun (katoNA_fullProjLevel_inv n) _)

variable (S : Type) [CommRing S] [Algebra cycIwasawaRing S]

/-- **A `cycIwasawaRing`-algebra as a `Λ`-algebra through the untwisted projection** `fullProj`. -/
abbrev katoNAAlgOfCyc : Algebra fullIwasawaRing S :=
  ((algebraMap cycIwasawaRing S).comp fullProj).toAlgebra

/-- **A `cycIwasawaRing`-algebra as a `KatoLam`-algebra through `fullProj ∘ katoFullEquiv`**
(`= iwasawaEquiv ∘ katoAug`, `katoFull_agreement`). -/
abbrev katoNAAlgLamOfCyc : Algebra KatoLam S :=
  ((algebraMap cycIwasawaRing S).comp (fullProj.comp katoFullEquiv.toRingHom)).toAlgebra

/-- `ψ = algebraMap ∘ iwasawaEquiv : ℤ₂[[T]] → cycIwasawaRing → S`. -/
def katoNAPsi : PowerSeries ℤ_[2] →+* S :=
  (algebraMap cycIwasawaRing S).comp iwasawaEquiv.toRingHom

/-- The untwisted structure map of `S` over `KatoLam` is `ψ ∘ katoAug`. -/
theorem katoNA_hψ :
    @algebraMap KatoLam S _ _ (katoNAAlgLamOfCyc S) = (katoNAPsi S).comp katoAug :=
  RingHom.ext fun f => congrArg (algebraMap cycIwasawaRing S) (fullProj_katoFullEquiv f)

/-- For the untwisted structure, `δ ↦ 1`. -/
theorem katoNA_cyc_fullSign :
    @algebraMap fullIwasawaRing S _ _ (katoNAAlgOfCyc S) fullSign = 1 := by
  change algebraMap cycIwasawaRing S (fullProj fullSign) = 1
  rw [fullProj_fullSign, map_one]

end Untwisted

end ZInQ.Manuscript.RC.KatoSupport
