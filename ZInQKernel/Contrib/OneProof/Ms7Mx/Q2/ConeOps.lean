import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Cone

/-!
# Q2′, part 22: operations on cone bounds (piece CP4b2)

Lemma 8.8 (M: tex 5315–5353, 3501–3530). Bookkeeping for the condition maps of the stage
comparison: cone bounds survive composing with degreewise bijective chain maps, products, the
transport `gcxTr` along an equality of condition complexes, and enlarging the bound.

* `ConeBound.comp_bij_right`, `ConeBound.comp_bij_left` (PROVED): composing with a degreewise
  bijective chain map on either side.
* `coneBound_prodMapG` (PROVED): products of two condition maps.
* `coneBound_gcxTr`, `ghomBound_gcxTr` (PROVED): the transport along `U = U'`.
* `ConeBound.of_dvd` (PROVED): `μ ∣ ν` and a cone bound `μ` give the cone bound `ν`.
* `ConeBound.one_of_bound_one` (PROVED): a map bounded by `1` has cone bounded by `1`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open ZInQ.Manuscript.RC.SelmerComplex (prodCx prodMapG)

variable {R : Type} [CommRing R]

/-- **Composing on the right with a degreewise bijective chain map** keeps a cone bound.
PROVED. -/
theorem ConeBound.comp_bij_right {U' U V : GCx R} {f : GHom U' U} {μ : R} (hf : ConeBound f μ)
    (G : GHom U V) (hG : ∀ n, Function.Bijective (G.f n n rfl)) :
    ConeBound (ghomComp f G) μ := by
  intro k i j hki hij u' v hu hv
  obtain ⟨v₀, rfl⟩ := (hG i).2 v
  have hv' : f.f j j rfl u' = U.d i j hij v₀ := by
    apply (hG j).1
    rw [ghom_comm G i j hij v₀]
    exact hv
  obtain ⟨w', z, h1, h2⟩ := hf k i j hki hij u' v₀ hu hv'
  refine ⟨w', G.f k k rfl z, h1, ?_⟩
  change G.f i i rfl (f.f i i rfl w') - V.d k i hki (G.f k k rfl z) = μ • G.f i i rfl v₀
  rw [← ghom_comm G k i hki z, ← map_sub, h2, map_smul]

/-- **Composing on the left with a degreewise bijective chain map** keeps a cone bound.
PROVED. -/
theorem ConeBound.comp_bij_left {U'' U' U : GCx R} {f : GHom U' U} {μ : R} (hf : ConeBound f μ)
    (g : GHom U'' U') (hg : ∀ n, Function.Bijective (g.f n n rfl)) :
    ConeBound (ghomComp g f) μ := by
  intro k i j hki hij u'' v hu hv
  have hgu : U'.d j (j + 1) rfl (g.f j j rfl u'') = 0 := by
    rw [← ghom_comm g j (j + 1) rfl u'', hu, map_zero]
  obtain ⟨w', z, h1, h2⟩ := hf k i j hki hij (g.f j j rfl u'') v hgu hv
  obtain ⟨w'', rfl⟩ := (hg i).2 w'
  refine ⟨w'', z, ?_, h2⟩
  apply (hg j).1
  rw [ghom_comm g i j hij w'', h1, map_smul]

/-- **Products of condition maps**: componentwise cone bounds. PROVED. -/
theorem coneBound_prodMapG {A A' B B' : GCx R} {f : GHom A A'} {g : GHom B B'} {μ : R}
    (hf : ConeBound f μ) (hg : ConeBound g μ) : ConeBound (prodMapG f g) μ := by
  intro k i j hki hij u' v hu hv
  obtain ⟨a, b⟩ := u'
  obtain ⟨c, e⟩ := v
  have hu1 : A.d j (j + 1) rfl a = 0 := congrArg Prod.fst hu
  have hu2 : B.d j (j + 1) rfl b = 0 := congrArg Prod.snd hu
  have hv1 : f.f j j rfl a = A'.d i j hij c := congrArg Prod.fst hv
  have hv2 : g.f j j rfl b = B'.d i j hij e := congrArg Prod.snd hv
  obtain ⟨w₁, z₁, h11, h12⟩ := hf k i j hki hij a c hu1 hv1
  obtain ⟨w₂, z₂, h21, h22⟩ := hg k i j hki hij b e hu2 hv2
  refine ⟨(w₁, w₂), (z₁, z₂), ?_, ?_⟩
  · exact Prod.ext h11 h21
  · exact Prod.ext h12 h22

/-- **Enlarging the bound**: `μ ∣ ν`. PROVED. -/
theorem ConeBound.of_dvd {U' U : GCx R} {f : GHom U' U} {μ ν : R} (hf : ConeBound f μ)
    (h : μ ∣ ν) : ConeBound f ν := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm]
  exact hf.mul_left c

/-- A map bounded by `1` on cohomology has cone bounded by `1`. PROVED. -/
theorem ConeBound.one_of_bound_one {U' U : GCx R} {f : GHom U' U} (hf : GHomBound f 1) :
    ConeBound f 1 := by
  have h := coneBound_of_bound hf
  rwa [one_mul] at h

/-- **Cone bounds through the transport** `gcxTr` along `U = U'`. PROVED. -/
theorem coneBound_gcxTr {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {U U' : GCx A}
    (e : U = U') {X : GCx B} (F : GHom X (gcxBaseChange B U')) {μ : B} (hF : ConeBound F μ) :
    ConeBound (gcxTr e F) μ := by
  subst e
  exact hF

/-- **Bounds through the transport** `gcxTr` along `U = U'`. PROVED. -/
theorem ghomBound_gcxTr {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {U U' : GCx A}
    (e : U = U') {X : GCx B} (F : GHom X (gcxBaseChange B U')) {μ : B} (hF : GHomBound F μ) :
    GHomBound (gcxTr e F) μ := by
  subst e
  exact hF

/-- **Bijectivity through the transport** `gcxTr` along `U = U'`. PROVED. -/
theorem gcxTr_bijective {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {U U' : GCx A}
    (e : U = U') {X : GCx B} (F : GHom X (gcxBaseChange B U'))
    (hF : ∀ n, Function.Bijective (F.f n n rfl)) (n : ℤ) :
    Function.Bijective ((gcxTr e F).f n n rfl) := by
  subst e
  exact hF n

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
