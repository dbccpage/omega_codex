import Gln.Results.AllFields.AffineReduction.AffineModel

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

open AffCoh Aff in
theorem shift : RelativeCohomologyLawsAllRings → St_Chg → St_Rels → TowerLimitLaws → St_Shift := by
  intro H hC hR _ k ℓ _ M A f V a N t W ha ⟨L, e, l, N', t', _, _, he, hl, hV, hW⟩ i
  subst he
  obtain ⟨δ, i₁, e₁⟩ := (hR k ℓ).longExactSequence₃ a l _ _ _ (triple l (co l) rfl)
  obtain ⟨ε, -, e₂⟩ := (hR k ℓ).longExactSequence₃ a e W (co l) V ⟨‹_›, by
    rw [hW, Set.compl_union, Set.inter_comm]; rfl, SetLike.coe_injective (by rw [← compl_compl (V : Set M), ← hV]; rfl)⟩
  have w : UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) l rfl ≫ pullback.snd a _ = pullback.snd (l ≫ a) _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have b (n m) : Bijective (relPull a ℓ l rfl ⊤ ⊤ m n) := by
    refine chg hC ℓ _ ⊤ ⊤ le_top m (fun n => (pull_top (H _) _ _ m).2 (IsCohomologyIsomorphism.left (g := pullback.snd a _) ?_ ?_ m)) n
    · rw [w]
      exact ac_aff (inv ℓ CharactersWithLocalConditions.Qb) _ _ _ (hl.bc (IsPullback.of_hasPullback _ _))
    · exact ac_aff (inv ℓ CharactersWithLocalConditions.Qb) _ _ _ (ha.bc (IsPullback.of_hasPullback _ _))
  exact ⟨ε i, (e₂ i).1, fun n => longExact_bijective_third (fun m => (e₂ m).2 n) (longExact_zero (fun m => (e₁ m).2 n) (i₁ n) (b n)) i⟩

end MainClauses.ArithmeticGeometry.Mixed
