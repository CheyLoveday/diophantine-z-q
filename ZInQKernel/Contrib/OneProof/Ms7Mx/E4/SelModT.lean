import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.SelHom
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.ModT
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.FibreStage

/-!
# Maps of Selmer data from maps modulo `t` (piece (b) of Lemma 8.8)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3904–3938) and (5.7c) (tex 5315–5324).

Suppose the pieces of a map of Selmer data `D → D'` are given modulo `t`: maps of complexes
modulo `t` (`ModTHom`), with `ι' φ_U ≡ φ_L ι` and `res' φ_G ≡ φ_L res + ι' κ` modulo `t`. Base
change along a ring in which `t` vanishes then gives a genuine map of Selmer data.

* `SelDataHom.ofModT` (PROVED): this map of the base-changed data.
* `selBcGHom`: the identification `B ⊗ selCx D → selCx (D ⊗ B)` as a chain map.
* `pi_exists_smul`: componentwise divisibility by `t` in a product.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open TensorProduct ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.OneProof.MsHeegnerStages

/-! ### Componentwise divisibility in a product -/

/-- **An element of a product divisible by `t` in every component is divisible by `t`.**
PROVED. -/
theorem pi_exists_smul {k : Type} [CommRing k] {ι : Type} {N : ι → Type}
    [∀ w, AddCommGroup (N w)] [∀ w, Module k (N w)] (t : k) (x : ∀ w, N w)
    (h : ∀ w, ∃ y : N w, x w = t • y) : ∃ y : ∀ w, N w, x = t • y :=
  ⟨fun w => Classical.choose (h w), funext fun w => Classical.choose_spec (h w)⟩

/-! ### The base-changed map of Selmer data -/

section OfModT

variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B]
  (σ : A →+* A') {t : A'} (hσ : ∀ a : A, algebraMap A' B (σ a) = algebraMap A B a)
  (ht : algebraMap A' B t = 0)

/-- **A map of Selmer data modulo `t` gives a map of the base-changed Selmer data** along `B`, in
which `t` vanishes (tex 3912–3938, 5315–5324). Definition (the two identities PROVED from the
congruences). -/
def SelDataHom.ofModT (D : SelData A) (D' : SelData A') (φG : ModTHom σ t D.G D'.G)
    (φU : ModTHom σ t D.U D'.U) (φL : ModTHom σ t D.L D'.L) (κ : ModTHom σ t D.G D'.U)
    (hι : ∀ (i : ℤ) (u : D.U.X i),
      ∃ y, D'.ι.f i i rfl (φU.f i u) - φL.f i (D.ι.f i i rfl u) = t • y)
    (hres : ∀ (i : ℤ) (a : D.G.X i),
      ∃ y, D'.res.f i i rfl (φG.f i a) - φL.f i (D.res.f i i rfl a) -
        D'.ι.f i i rfl (κ.f i a) = t • y) :
    SelDataHom (SelData.bc B D) (SelData.bc B D') where
  φG := φG.bc hσ ht
  φU := φU.bc hσ ht
  φL := φL.bc hσ ht
  κ := κ.bc hσ ht
  hι i j h u := by
    subst h
    exact bcSl_square σ hσ ht (D.ι.f i i rfl) (D'.ι.f i i rfl) (φU.f i) (φL.f i) (hι i) u
  hres i j h a := by
    subst h
    exact bcSl_square3 σ hσ ht (D.res.f i i rfl) (D'.res.f i i rfl) (D'.ι.f i i rfl) (φG.f i)
      (φL.f i) (κ.f i) (hres i) a

end OfModT

/-! ### The base change of a Selmer cone as a chain map -/

section BcGHom

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B]

/-- **The identification `B ⊗ selCx D ≅ selCx (D ⊗ B)`** (`selBcEquiv`) as a chain map.
Definition (commutation PROVED: `selBcEquiv_comm`). -/
def selBcGHom (D : SelData A) : GHom (bcCx B (selCx D)) (selCx (SelData.bc B D)) where
  f i j h := h ▸ (selBcEquiv B D i).toLinearMap
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    exact selBcEquiv_comm B D i i₁ h₁ x

theorem selBcGHom_f (D : SelData A) (n : ℤ) (x : (bcCx B (selCx D)).X n) :
    (selBcGHom B D).f n n rfl x = selBcEquiv B D n x :=
  rfl

end BcGHom

end ZInQ.Contrib.OneProof.Ms7Mx.E4
