# rc-hcm-v21g-teeth results log

## Setup (base 179b266f7)
- checks: report, PrimeModelReach.lean, Check.lean exist; `def IsSeparableMor` found; base is ancestor; branch wip/rc-hcm-v21g-teeth. OK.

## Item 1 (doc findings)
- report: audit table file:line (rows :172, :174–:178), binder lists :160–:165 (PrimeModelReach lines, 134–139), :232 sentence, mirror-lemma bullet moved under LevelOrderLemma.lean:288, tex 9140–9142, :221, :223 (lines 10–20), hq in hEt row, teeth (a) wording, Jetchev–Kane scope (A052 reading, UNVERIFIED) and the 8473–8474 row.
- docstrings: VoightCandidates (VoightThm4232Etale rating clause + hq, SeparableReach status, VoightCor4237 surjectivity sentence); PrimeModelReach (teeth (a)).
- .fleet/rc-hcm-v21g-fixup.md:7, .fleet/rc-hcm-v21g.md:3, scratch/rc-hcm-v21g/builds.txt:65, :74.
- build ZInQKernel.Contrib.OneProof.RC.HCMV21.PrimeModelReach: OK (Build completed successfully (13571 jobs).)

## Item 4 (integrator items)
- Row.lean:12, :72 locators → RC/PMWire/Assembly.lean:122–124.
- pm-adelic-join.md:10, :115–119, :131; rc-pm-geometry.md:93–98; rc-stage-kummer.md:55, :66: v21f scope error replaced by the withdrawal (A052 reads N ≥ 1, UNVERIFIED); verdicts error → unverified.
- build ZInQKernel.Contrib.OneProof.RC.GoodRowWire.Assembly: OK (Build completed successfully (13747 jobs).)

## Item 2 (IsSeparableMor can fail) — PROVED
- RC/HCMV21/SeparableTeeth.lean: not_isSeparable_of_pow_mem (:28; isPurelyInseparable_iff_pow_mem + IsPurelyInseparable.surjective_algebraMap_of_isSeparable), affineLine (:40), isIntegral_affineLine (:43), frobeniusAffineLine (:47; w by Spec.map_comp, CommRingCat.ofHom_comp, AlgHom.comp_algebraMap), pow_eq_expand (:55; map_expand, map_frobenius_expand), X_mul_expand_ne (:61; natDegree_mul, natDegree_expand, mod q), not_isSeparableMor_frobenius_affineLine (:79).
- Route: hpt via genericPoint_eq_bot_of_affine + Ideal.comap_bot_of_injective + expand_injective; stalk map on toStalk = stalkMap_toStalk_apply (defeq, no erw); stalks as localizations via local instances StructureSheaf.stalkAlgebra / IsLocalization.to_stalk (Mathlib's scheme stalk does not carry them); injectivity of toStalk η by IsLocalization.injective (primeCompl ≤ nonZeroDivisors, no hη needed); field via rw hpt + function field; ExpChar via expChar_of_injective_ringHom and RingHom.expChar.
- Pitfall: toStalk lands in `(structurePresheafInCommRingCat R).stalk p`, not syntactically the scheme stalk: Field/Inv instances are not found; fix by typed `let tη : R →+* (scheme stalk) := algebraMap _ _`.

## Item 3 (teeth (b)) — PROVED
- isNonconstant_primeFrobBC (:170; surjective_primeFrobBC + exists_ne_of_dim_eq_one).
- not_forall_exists_pow_eq_functionField (:184): route (i). originPt_dims → dim 1 and spanFinrank 1 at the origin; not a field (ringKrullDim_eq_zero_of_isField); DVR by IsDiscreteValuationRing.TFAE .out 5 1; irreducible_of_span_eq_maximalIdeal (π ≠ 0 from isField_iff_maximalIdeal_eq); IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow; z^q = π contradicts irreducibility (q ≥ 2).
- not_isSeparableMor_primeFrobBC (:234): Fr = primeFrobBC ≫ G, G = pullback.map 𝟙 (Spec powHom) 𝟙 (pullback.map_isIso; powHom iso via bijective_frobenius, RingEquiv.toCommRingCatIso); pullback.hom_ext with primeFrobBC_left_fst / Over.w + fr_naturality, fr_Spec, fr_Spec_zmod (erw for assoc: the X.left vs pullback types); stalkMap_congr_hom + stalkMap_comp; frob_stalkMap (defeq); G.stalkMap surjective via isIso_iff_isIso_stalkMap; c bijective via ConcreteCategory.bijective_of_isIso; CharP of K via germ of natCast_of_hom.
- About 330 lines total file; no new import beyond PrimeModelReach.
- PrimeModelReach SilvermanII212PrimeModel docstring: teeth (b) proved sentence (item 6 edit, made before the builds).
- build ZInQKernel.Contrib.OneProof.RC.HCMV21.SeparableTeeth: OK (Build completed successfully (13572 jobs).)
