import ZInQKernel.Contrib.OneProof.MsLemma88.SelChange
import ZInQKernel.Contrib.OneProof.MsLemma88.Functional

/-!
# Lemma 8.8: central specialization preserves the same class

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986,
p. 53), on Selmer complexes `selCx` of local-condition data, over a commutative ring `k`
(in the use `k = ℚ₂`, the residue field of `A = Λ_(t)`).

Setting of the proof (tex 3951–3968): `K₀`, `R₀` share the global cochains, the full local
complexes and the restriction, and differ in the local conditions `U_K → U_R`; likewise `S₀`,
`K₀ᶜ`, `R₀ᶜ` on the conjugate-dual side with conditions `U_⊥ → U_Kᶜ → U_Rᶜ`. The comparisons are
`i = selChange φ_i : K₀ → R₀`, `s = selChange φ_s : S₀ → K₀ᶜ`, `q = selChange φ_q : K₀ᶜ → R₀ᶜ`, and
`j₀ = s ≫ q`. Each condition map is injective with cokernel the full/Kummer (or Kummer/orthogonal)
quotients at the changed places; those quotients are acyclic by the local vanishing
(tex 3925–3936).

**`centralSpecialization`** (PROVED) gives, from those hypotheses:

1. `i`, `s`, `q` and `j₀ = s ≫ q` are quasi-isomorphisms ("all three maps are
   quasi-isomorphisms, by the preceding local vanishing and the unchanged old conditions");
2. for cohomology pairings and transports with the two compatibilities given by the retained
   duality homotopies, `PD_R(i x, y) = PD_K(x, s y)` and `c(i P) = q c_K(P)`, and the boundary
   `z₀ = i(LmP)`: `(λ_z)₀(i x) = PD_R(i x, j₀⁻¹ c(z₀)) = PD_K(x, c_K(LmP))`.

The hypotheses are the inputs the text proves or retains before this step: the local vanishing
(acyclicity of the quotients), the compatibilities from the retained duality homotopies, and the
boundary (4.5). They are not discharged here on the actual objects.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsLemma88

open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

universe u

variable {k : Type} [CommRing k]

/-- **A change of local conditions with acyclic quotient** (tex 3925–3957): conditions
`U → U'` over the same `L`, compatible with the two condition maps, injective with acyclic
cokernel `Q`. Definition (data). -/
structure CondChange {L : GCx k} {U U' : GCx k} (ι : GHom U L) (ι' : GHom U' L) where
  /-- the map of conditions -/
  φ : GHom U U'
  /-- it is a map over `L` -/
  hφ : ∀ (n m : ℤ) (h : n = m) (u : U.X n), ι'.f n m h (φ.f n n rfl u) = ι.f n m h u
  /-- the quotient -/
  Q : CochainComplex (ModuleCat.{0} k) ℤ
  /-- the projection to the quotient -/
  g : U'.toCC ⟶ Q
  /-- `0 → U → U' → Q → 0` is a complex -/
  hw : GHom.toCC φ ≫ g = 0
  /-- and is short exact -/
  hT : (ShortComplex.mk _ _ hw).ShortExact
  /-- the local vanishing: the quotient is acyclic -/
  hQ : Q.Acyclic

/-- The comparison of Selmer complexes of a change of conditions. Definition. -/
abbrev CondChange.cmp {G L : GCx k} (res : GHom G L) {U U' : GCx k} {ι : GHom U L}
    {ι' : GHom U' L} (X : CondChange ι ι') :
    (selCx (selDataOf G L res U ι)).toCC ⟶ (selCx (selDataOf G L res U' ι')).toCC :=
  selChange G res X.φ X.hφ

/-- The comparison is a quasi-isomorphism. PROVED. -/
instance CondChange.quasiIso_cmp {G L : GCx k} (res : GHom G L) {U U' : GCx k} {ι : GHom U L}
    {ι' : GHom U' L} (X : CondChange ι ι') : QuasiIso (X.cmp res) :=
  quasiIso_selChange_of_acyclic_quotient G res X.φ X.hφ X.g X.hw X.hT X.hQ

/-- **Lemma 8.8** (tex 3895–3986): the central computation of the proof (tex 3951–3968), from
the listed inputs, in Selmer-complex form. PROVED. -/
theorem centralSpecialization
    {G L : GCx k} (res : GHom G L) {UK UR : GCx k} {ιK : GHom UK L} {ιR : GHom UR L}
    (Xi : CondChange ιK ιR)
    {Gc Lc : GCx k} (resc : GHom Gc Lc) {Uperp UKc URc : GCx k} {ιperp : GHom Uperp Lc}
    {ιKc : GHom UKc Lc} {ιRc : GHom URc Lc} (Xs : CondChange ιperp ιKc) (Xq : CondChange ιKc ιRc)
    (n m : ℤ)
    (PDR : ((selCx (selDataOf G L res UR ιR)).toCC.homology n) →ₗ[k]
      ((selCx (selDataOf Gc Lc resc Uperp ιperp)).toCC.homology m) →ₗ[k] k)
    (PDK : ((selCx (selDataOf G L res UK ιK)).toCC.homology n) →ₗ[k]
      ((selCx (selDataOf Gc Lc resc UKc ιKc)).toCC.homology m) →ₗ[k] k)
    (hPD : ∀ x y, PDR ((HomologicalComplex.homologyMap (Xi.cmp res) n).hom x) y =
      PDK x ((HomologicalComplex.homologyMap (Xs.cmp resc) m).hom y))
    (cR : ((selCx (selDataOf G L res UR ιR)).toCC.homology n) →ₗ[k]
      ((selCx (selDataOf Gc Lc resc URc ιRc)).toCC.homology m))
    (cK : ((selCx (selDataOf G L res UK ιK)).toCC.homology n) →ₗ[k]
      ((selCx (selDataOf Gc Lc resc UKc ιKc)).toCC.homology m))
    (hc : ∀ P, cR ((HomologicalComplex.homologyMap (Xi.cmp res) n).hom P) =
      (HomologicalComplex.homologyMap (Xq.cmp resc) m).hom (cK P))
    (z0 : (selCx (selDataOf G L res UR ιR)).toCC.homology n)
    (LmP : (selCx (selDataOf G L res UK ιK)).toCC.homology n)
    (hz : z0 = (HomologicalComplex.homologyMap (Xi.cmp res) n).hom LmP) :
    QuasiIso (Xi.cmp res) ∧ QuasiIso (Xs.cmp resc) ∧ QuasiIso (Xq.cmp resc) ∧
      QuasiIso (Xs.cmp resc ≫ Xq.cmp resc) ∧
      ∀ x, PDR ((HomologicalComplex.homologyMap (Xi.cmp res) n).hom x)
          ((homologyEquiv (Xs.cmp resc ≫ Xq.cmp resc) m).symm (cR z0)) = PDK x (cK LmP) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun x =>
    centralFunctional_eq_homology (Xi.cmp res) (Xs.cmp resc) (Xq.cmp resc) n m PDR PDK hPD cR cK hc
      z0 LmP hz x⟩

end ZInQ.Contrib.OneProof.MsLemma88
