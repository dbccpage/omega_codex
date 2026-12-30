import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ZariskiClosureNeighbourhoods
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedAssembly

set_option autoImplicit false

noncomputable section

open Matrix Topology Filter NumberField MainClauses.ArithmeticGeometry.SatoTateMaximalCompact MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.Pairs
open FontaineMazurTheory.SatoTate (cyclotomic cyclotomic_eq)

namespace MainClauses.ArithmeticGeometry.Name

theorem s_near : St_near := by
  intro k _ n ℓ _ σ R
  have : IsAlgClosure ℚ (AlgebraicClosure k) := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ k _⟩
  have : IsGalois ℚ (AlgebraicClosure k) := {}
  let P : AbsGaloisGroupOf k →* GL (Fin n) ℂ := (Matrix.GeneralLinearGroup.map σ.toRingHom).comp R
  let c : AbsGaloisGroupOf k →* ℂ :=
    { toFun g := σ (cyclotomic ℓ g)
      map_one' := by rw [cyclotomic_eq, map_one, inv_one, map_one]
      map_mul' a b := by rw [cyclotomic_eq, cyclotomic_eq, cyclotomic_eq, map_mul, mul_inv, map_mul] }
  obtain ⟨Q, hQ⟩ : ∃ Q : AbsGaloisGroupOf k →* GL (Fin n ⊕ Unit) ℂ, ∀ g, (Q g).val = blk (Fin n) ((R g).val.map σ, σ (cyclotomic ℓ g)) :=
    ⟨((blk (Fin n)).comp (((Units.coeHom _).comp P).prod c)).toHomUnits, fun _ => rfl⟩
  have lies (S x) : emb (Fin n) x ∈ zariskiClosureGL (Q '' S) ↔ LiesOver σ R S x := Near.emb_mem hQ S x
  have near (x g) : (emb (Fin n) x, g) ∈ Near.grp Q ↔ Near σ R x g := forall₂_congr fun S _ => lies S x
  refine ⟨⟨(Near.grp Q).comap ((emb (Fin n)).prodMap (MonoidHom.id _)),
    (Near.isClosed_grp Q).preimage (emb_isEmbedding.continuous.prodMap continuous_id), near⟩,
    fun x => ⟨fun h f hf => h f fun g _ => hf g, fun h f hf => h f fun g => hf g trivial⟩, fun S x hS h => ?_, fun v φ s a hφ hs => ?_⟩
  · obtain ⟨g, hg, m⟩ := Near.point Q hS ((lies S x).2 h)
    exact ⟨g, hg, (near x g).1 m⟩
  · refine (near s φ).1 (Near.part Q (fun O hO => ?_) φ _ ?_)
    · obtain ⟨E, _, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ O).1 hO
      have := E.fixingSubgroup.quotient_finite_of_isOpen E.fixingSubgroup_isOpen
      exact ⟨E.fixingSubgroup, Subgroup.index_ne_zero_of_finite, sub⟩
    · have h := Near.part_blk hs (σ (cyclotomic ℓ φ))
      have e : σ (cyclotomic ℓ φ) / ‖σ (cyclotomic ℓ φ)‖ = 1 := by
        have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
        rw [cyclotomic_eq, hφ.tate_eq a, map_inv₀, map_natCast]
        simp [h0]
      rw [e] at h
      rw [hQ]
      exact h

end MainClauses.ArithmeticGeometry.Name
