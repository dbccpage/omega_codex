import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.InfinityTypes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Matrix Complex

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI)
open AutomorphicRepresentationsGL (chC)

theorem s_motivic : St_exists → St_motivic := by
  intro ex k _ n ℓ _ σ R D c γ ρ I gal geo tied
  obtain ⟨⟨A, B, τ, alg, mat, part, par⟩, tie⟩ := ex k n ℓ σ R D I geo
  obtain ⟨B', par'⟩ := Motivic.exists_sum I ρ
  have s := I.sums.satake n B τ par
  have s' := I.sums.satake n B' ρ par'
  choose z frob using I.sums.frobenius
  obtain ⟨B₀, one, -⟩ := I.algebraic A alg
  have e : B' = B₀ := (one B').1 ⟨par'.unitary, ((part.2.and (s.1.and s'.1)).and (Eventually.and tied (tie A B τ c γ mat part par gal))).mono fun v e =>
    (s'.2 v _ e.1.2.2 (frob v)).symm.trans ((e.2.1 _ (frob v)).trans ((e.2.2 _ (frob v)).symm.trans ((s.2 v _ e.1.2.1 (frob v)).trans e.1.1)))⟩
  have H := I.reciprocity.2 k c ℓ σ
  obtain ⟨T, g, ss, m⟩ := H.galois A alg
  obtain ⟨-, -, wt, exact⟩ := H.compatible _ T A g ss m
  have p := Motivic.part_map (B := A) (f := id) (g := fun π => normTwist ((wt π : ℂ) / 2) π) fun π mem => by
    obtain ⟨π₀, u, eq, -⟩ := exact.tempered π mem
    obtain rfl : π₀ = π.f.twAbs ((wt π : ℂ) / 2) := Subtype.ext (by rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, eq])
    have := Motivic.part_twist I (π := normTwist ((wt π : ℂ) / 2) π) u.2 (-(wt π / 2))
    rwa [LFunctionPoles.twist_twist, ofReal_neg, ofReal_div, ofReal_intCast, ofReal_ofNat, add_neg_cancel, LFunctionPoles.twist_zero] at this
  rw [Multiset.map_id] at p
  rw [Motivic.iff_typed I par', e, ← (one _).1 p, Multiset.forall_mem_map_iff]
  refine fun π mem => ⟨wt π, fun x a ha => ?_⟩
  obtain ⟨⟨h, hh, -⟩, w⟩ := exact.weights (σ.symm.toRingHom.comp (D.e.comp (D.gal x : Qb →+* Qb)))
  obtain ⟨b, -, w⟩ := w h hh
  have o : π.f.parameterAtEmbedding (D.emb (inc k) x) = _ := (congrArg π.f.parameterAtEmbedding (RingHom.ext fun y => (σ.apply_symm_apply _).symm)).trans (w π mem)
  obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (ReciprocityAllWeights.GaloisAwayFromEll.archimedeanParameter_twist_abs π.f _ _).le ha)
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le o.le ha')
  exact ⟨by ring, -j, by ring⟩

end MainClauses.ArithmeticGeometry.Name
