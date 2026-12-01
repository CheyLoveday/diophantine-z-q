import ZInQKernel.Contrib.OneProof.EtaleGaloisLocalDomain

/-! # Geometric generic fibers of étale `R`-schemes with domain coordinate ring

Setting: `R` a domain with an injective ring map `c : R → ℚ`, `η = Spec c : Spec ℚ ⟶ Spec R`, and
the geometric point `Spec ℚ̄ ⟶ Spec ℚ`. For an étale `h : Spec A ⟶ Spec R`, the points of the
geometric generic fiber `Fib(Spec A)` (of `etaleBaseChange η` of `Spec A`) give ring maps
`χ_t : A → ℚ̄` extending `R → ℚ → ℚ̄` (`fibRingHom`), injectively in `t`, with
`χ_{σ t} = σ ∘ χ_t`.

* `fib_transitive`: if `A` is a domain, `Gal(ℚ̄/ℚ)` acts transitively on `Fib(Spec A)`: every
  `χ_t` is injective (its kernel lies over `0`, `eq_bot_of_comap_eq_bot`), and two injective maps
  differ by a Galois element (`exists_algEquiv_comp_eq`).
* `fib_nonempty`: if `A` is a domain, `Fib(Spec A)` is nonempty (the generic point of `Spec A`
  lies over the image of `η`; lift through the étale base change).
* `exists_domain_open`: for `R` Dedekind, every point of an étale `W → Spec R` lies in an open
  `Spec A ⊂ W` with `A` a domain (an affine open, then a basic open from
  `exists_away_isDomain`). -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.GaloisPT

section Fiber

variable {R : Type} [CommRing R] (c : R →+* ℚ)

/-- A point of the geometric generic fiber of `h : Spec A ⟶ Spec R`, as a morphism into the
pullback. -/
def fibLeft {A : CommRingCat.{0}} (h : Spec A ⟶ Spec (CommRingCat.of R)) [Etale h]
    (t : Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h))) : Spec (CommRingCat.of Qbar) ⟶ pullback h (Spec.map (CommRingCat.ofHom c)) :=
  t.left

theorem fibLeft_snd {A : CommRingCat.{0}} (h : Spec A ⟶ Spec (CommRingCat.of R)) [Etale h]
    (t : Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h))) :
    fibLeft c h t ≫ pullback.snd h (Spec.map (CommRingCat.ofHom c)) = geomPt ℚ Qbar :=
  Over.w t

theorem fibLeft_galOver {A : CommRingCat.{0}} (h : Spec A ⟶ Spec (CommRingCat.of R)) [Etale h]
    (σ : Qbar ≃ₐ[ℚ] Qbar)
    (t : Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h))) :
    fibLeft c h (galOver σ ≫ t) = Spec.map (CommRingCat.ofHom (σ : Qbar →+* Qbar)) ≫ fibLeft c h t := by
  change (galOver σ).left ≫ t.left = _
  rw [galOver_left]
  rfl

/-- The ring map `A → ℚ̄` of a point of the geometric generic fiber of `h : Spec A ⟶ Spec R`. -/
def fibRingHom {A : CommRingCat.{0}} (h : Spec A ⟶ Spec (CommRingCat.of R)) [Etale h]
    (t : Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h))) : A →+* Qbar :=
  (Spec.preimage (fibLeft c h t ≫ pullback.fst h (Spec.map (CommRingCat.ofHom c)))).hom

theorem fibRingHom_comp {A : CommRingCat.{0}} (h : Spec A ⟶ Spec (CommRingCat.of R)) [Etale h]
    (t : Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h))) :
    (fibRingHom c h t).comp (Spec.preimage h).hom = (algebraMap ℚ Qbar).comp c := by
  have hsnd := fibLeft_snd c h t
  have key : Spec.preimage h ≫ Spec.preimage (fibLeft c h t ≫ pullback.fst h
      (Spec.map (CommRingCat.ofHom c))) = CommRingCat.ofHom c ≫
        CommRingCat.ofHom (algebraMap ℚ Qbar) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
      pullback.condition, ← Category.assoc, hsnd]
    rfl
  exact congrArg CommRingCat.Hom.hom key

theorem fibRingHom_injective {A : CommRingCat.{0}} (h : Spec A ⟶ Spec (CommRingCat.of R))
    [Etale h] {t t' : Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h))} (he : fibRingHom c h t = fibRingHom c h t') : t = t' := by
  have h1 : Spec.preimage (fibLeft c h t ≫ pullback.fst h (Spec.map (CommRingCat.ofHom c))) =
      Spec.preimage (fibLeft c h t' ≫ pullback.fst h (Spec.map (CommRingCat.ofHom c))) :=
    CommRingCat.hom_ext he
  have h2 := congrArg Spec.map h1
  rw [Spec.map_preimage, Spec.map_preimage] at h2
  apply Over.OverMorphism.ext
  exact pullback.hom_ext h2 ((fibLeft_snd c h t).trans (fibLeft_snd c h t').symm)

theorem fibRingHom_galOver {A : CommRingCat.{0}} (h : Spec A ⟶ Spec (CommRingCat.of R))
    [Etale h] (σ : Qbar ≃ₐ[ℚ] Qbar)
    (t : Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h))) :
    fibRingHom c h (galOver σ ≫ t) = (σ : Qbar →+* Qbar).comp (fibRingHom c h t) := by
  have h1 : Spec.preimage (fibLeft c h (galOver σ ≫ t) ≫ pullback.fst h
      (Spec.map (CommRingCat.ofHom c))) =
      Spec.preimage (fibLeft c h t ≫ pullback.fst h (Spec.map (CommRingCat.ofHom c))) ≫
        CommRingCat.ofHom (σ : Qbar →+* Qbar) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, fibLeft_galOver, Category.assoc]
  exact congrArg CommRingCat.Hom.hom h1


/-- **Transitivity.** For `A` a domain, `Gal(ℚ̄/ℚ)` acts transitively on the geometric generic
fiber of an étale `Spec A ⟶ Spec R`. -/
theorem fib_transitive (hc : Function.Injective c) {A : CommRingCat.{0}} [IsDomain A]
    (h : Spec A ⟶ Spec (CommRingCat.of R)) [Etale h]
    (t t' : Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h))) :
    ∃ σ : Qbar ≃ₐ[ℚ] Qbar, galOver σ ≫ t = t' := by
  let ψ := Spec.preimage h
  let _ : Algebra R A := ψ.hom.toAlgebra
  have hψ : Spec.map ψ = h := Spec.map_preimage h
  have : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.Etale R A := RingHom.etale_algebraMap.1 (HasRingHomProperty.Spec_iff.1 ‹_›)
  have hinj : ∀ s : Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h)), Function.Injective (fibRingHom c h s) := by
    intro s
    have : (RingHom.ker (fibRingHom c h s)).IsPrime := RingHom.ker_isPrime _
    refine (RingHom.injective_iff_ker_eq_bot _).2 (eq_bot_of_comap_eq_bot (R := R) _ ?_)
    change Ideal.comap ψ.hom (RingHom.ker (fibRingHom c h s)) = ⊥
    rw [RingHom.comap_ker, fibRingHom_comp]
    exact (RingHom.injective_iff_ker_eq_bot _).1 ((algebraMap ℚ Qbar).injective.comp hc)
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comp_eq (fibRingHom c h t) (fibRingHom c h t') (hinj t)
    (hinj t')
  refine ⟨σ, fibRingHom_injective c h ?_⟩
  rw [fibRingHom_galOver]
  exact RingHom.ext hσ

/-- **Nonemptiness.** For `A` a domain, the geometric generic fiber of an étale
`Spec A ⟶ Spec R` is nonempty. -/
theorem fib_nonempty [IsDomain R] (hc : Function.Injective c) {A : CommRingCat.{0}} [IsDomain A]
    (h : Spec A ⟶ Spec (CommRingCat.of R)) [Etale h] :
    Nonempty (Fib ℚ Qbar ((etaleBaseChange (Spec.map (CommRingCat.ofHom c))).obj
      (Scheme.Etale.mk h))) := by
  let ψ := Spec.preimage h
  let _ : Algebra R A := ψ.hom.toAlgebra
  have hψ : Spec.map ψ = h := Spec.map_preimage h
  have : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.Etale R A := RingHom.etale_algebraMap.1 (HasRingHomProperty.Spec_iff.1 ‹_›)
  have hψinj : Function.Injective ψ.hom := by
    have : Module.Flat R A := inferInstance
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A)
      (mem_nonZeroDivisors_of_ne_zero hr0)
    apply one_ne_zero (α := A)
    apply hreg
    change r • (1 : A) = r • (0 : A)
    rw [Algebra.smul_def, smul_zero, mul_one]
    exact hr
  let x : Spec A := ⟨⊥, inferInstance⟩
  let y : Spec (CommRingCat.of ℚ) := ⟨⊥, inferInstance⟩
  have hxy : h x = Spec.map (CommRingCat.ofHom c) y := by
    rw [← hψ]
    apply PrimeSpectrum.ext
    change Ideal.comap ψ.hom ⊥ = Ideal.comap c ⊥
    rw [← RingHom.ker_eq_comap_bot, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).1 hψinj, (RingHom.injective_iff_ker_eq_bot _).1 hc]
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
    (pullback.snd h (Spec.map (CommRingCat.ofHom c))) (geomPt ℚ Qbar) z
    (Subsingleton.elim (α := Spec (CommRingCat.of ℚ)) _ _)
  exact ⟨Over.homMk l hl⟩

end Fiber

section Cover

variable {R : Type} [CommRing R] [IsDedekindDomain R]

/-- **Domain neighbourhoods.** Every point of an étale `W → Spec R` (`R` Dedekind) lies in an
open `Spec A ⊂ W` with `A` a domain. -/
theorem exists_domain_open (W : (Spec (CommRingCat.of R)).Etale) (w : W.left) :
    ∃ (A : CommRingCat.{0}) (_ : IsDomain A) (j : Spec A ⟶ W.left) (_ : IsOpenImmersion j),
      w ∈ Set.range j := by
  obtain ⟨Uo, hU, hw, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := w) trivial
  have hVe : Etale W.hom := W.prop
  let φ := Spec.preimage (hU.fromSpec ≫ W.hom)
  have hφ : Spec.map φ = hU.fromSpec ≫ W.hom := Spec.map_preimage _
  have : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  let _ : Algebra R Γ(W.left, Uo) := φ.hom.toAlgebra
  have : Algebra.Etale R Γ(W.left, Uo) :=
    RingHom.etale_algebraMap.1 (HasRingHomProperty.Spec_iff.1 ‹_›)
  obtain ⟨x, hx⟩ : w ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hw
  have : IsNoetherianRing Γ(W.left, Uo) := Algebra.FiniteType.isNoetherianRing R _
  have := x.isPrime
  obtain ⟨f, hf, hdom⟩ := exists_away_isDomain
    (fun q _ => isDomain_atPrime_of_etale (R := R) q) x.asIdeal
  refine ⟨CommRingCat.of (Localization.Away f), hdom,
    Spec.map (CommRingCat.ofHom (algebraMap Γ(W.left, Uo) (Localization.Away f))) ≫
      hU.fromSpec, inferInstance, ?_⟩
  have hx' : x ∈ Set.range (PrimeSpectrum.comap (algebraMap Γ(W.left, Uo)
      (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact hf
  obtain ⟨y, hy⟩ := hx'
  let y' : Spec (CommRingCat.of (Localization.Away f)) := y
  refine ⟨y', ?_⟩
  have e1 := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (algebraMap Γ(W.left, Uo)
    (Localization.Away f)))) hU.fromSpec y'
  rw [e1, ← hx]
  congr 1

end Cover

end ZInQ.Contrib.EtaleGaloisComparison
