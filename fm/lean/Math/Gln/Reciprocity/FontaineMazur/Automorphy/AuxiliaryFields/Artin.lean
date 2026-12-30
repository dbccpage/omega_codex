import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.Fields

def MonomialArtin : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (q : ℕ) [NeZero q]
    (ρ : Gal(AlgebraicClosure E/E) →* GL (Fin q) ℂ) (ψ : Gal(AlgebraicClosure E/E) →* Multiplicative (Fin q)),
  q.Prime → Continuous ρ → (ArtinSatoTate.rep ρ).IsIrreducible → (∀ g, ψ g = 1 → ∃ d, (ρ g).val = Matrix.diagonal d) →
  ∃ φ : RamanujanSelberg.G E q → ℂ, RamanujanSelberg.IsCuspForm φ ∧ ∀ᶠ v : RamanujanSelberg.Pl E in cofinite, ∀ (P : Ideal (𝓞 (AlgebraicClosure E)))
    (σ : Gal(AlgebraicClosure E/E)),
    P.IsPrime → P.under (𝓞 E) = v.asIdeal → (∀ s, (∀ x : 𝓞 (AlgebraicClosure E), s • x - x ∈ P) → ρ s = 1) →
    (∀ x : 𝓞 (AlgebraicClosure E), σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → RamanujanSelberg.Sat v φ (ρ σ).val.charpoly.roots

private theorem isTower (F E : Type) [Field F] [Field E] [CharZero E] [Algebra F E] (h : Module.finrank F E = 2) : SolubleTowers.IsTower F E := by
  have two := (IntermediateField.relfinrank_eq_finrank_of_le (bot_le (a := (⊤ : IntermediateField F E)))).symm
  rw [IntermediateField.relfinrank_bot_left, IntermediateField.finrank_top', h] at two
  have galois (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] (h : Module.finrank K L = 2) : IsGalois K L :=
    have : Algebra.IsQuadraticExtension K L := ⟨h⟩
    inferInstance
  exact .single ⟨bot_le, galois _ _ two, two ▸ Nat.prime_two⟩

theorem monomialArtin_of_towers (h : SolubleTowers.Towers) : MonomialArtin := by
  intro E _ _ _ q _ ρ ψ _ cont irr diagonal
  have soluble : Group.IsSolvable ρ.range := by
    refine ⟨2, ?_⟩
    rw [← map_derivedSeries_eq ρ.rangeRestrict_surjective, Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict]
    refine Subgroup.commutator_le.2 fun g hg g' hg' => ?_
    obtain ⟨d, e⟩ := diagonal g (Abelianization.commutator_subset_ker ψ hg)
    obtain ⟨d', e'⟩ := diagonal g' (Abelianization.commutator_subset_ker ψ hg')
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute, ← Commute.units_val_iff, e, e']
    exact Matrix.commute_diagonal d d'
  obtain ⟨f, rfl, sat, -⟩ := ((h (maximalRealSubfield E) E (isTower _ _ (Algebra.IsQuadraticExtension.finrank_eq_two _ _))).2.2 q ρ cont irr soluble).1
  exact ⟨f.φ, f.cusp, .of_forall sat⟩

end FontaineMazurTheory.Automorphy.Fields
