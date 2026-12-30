import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionStatement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Over

theorem qs {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (h : IsSeparatedOfFiniteType f) : IsQuasiCompactSeparated (fibre f) := by
  obtain ⟨h₁, -, h₂⟩ := h
  let g : fibre f ⟶ Spec (.of CharactersWithLocalConditions.Qb) := pullback.snd _ _
  have : QuasiCompact g := quasiCompact_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) h₂
  have : IsSeparated g := IsSeparated.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) h₁
  exact ⟨QuasiCompact.compactSpace_of_compactSpace g, ⟨by rw [← terminal.comp_from g]; infer_instance⟩⟩

theorem transfer (C : St_Chg) (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (h : γ ⁻¹ᵁ U = V) (i n : ℕ) :
    ((∀ m, Function.Injective (RelativeEtaleCohomology₂.pull γ U (γ ⁻¹ᵁ U) (ModuleCat.of (ZMod (ℓ ^ (m + 1))) (ZMod (ℓ ^ (m + 1)))) i)) → Function.Injective (RelativeEtaleCohomology₂.pull γ U V (Zn ℓ n) i)) ∧
    ((∀ m, Function.Surjective (RelativeEtaleCohomology₂.pull γ U (γ ⁻¹ᵁ U) (ModuleCat.of (ZMod (ℓ ^ (m + 1))) (ZMod (ℓ ^ (m + 1)))) i)) → Function.Surjective (RelativeEtaleCohomology₂.pull γ U V (Zn ℓ n) i)) := by
  subst h
  obtain ⟨z, e, he⟩ := C ℓ n
  rcases n with _ | m
  · exact ⟨fun _ _ _ _ => (z U i).elim _ _, fun _ y => ⟨0, (z _ i).elim _ _⟩⟩
  refine ⟨fun H x y h => ?_, fun H y => ?_⟩
  · obtain ⟨x, rfl⟩ := (e U i).surjective x
    obtain ⟨y, rfl⟩ := (e U i).surjective y
    rw [← he γ U _ i x le_rfl, ← he γ U _ i y le_rfl] at h
    rw [H m ((e _ i).injective h)]
  · obtain ⟨y, rfl⟩ := (e _ i).surjective y
    obtain ⟨x, rfl⟩ := H m y
    exact ⟨_, (he γ U _ i x le_rfl).symm⟩

end Over

theorem excisionOverField_of_steps : SchemeBaseChangeLaws → St_Chg → St_Rels → St_Exc → ExcisionOverField := fun B C R exc k ℓ hℓ _ _ f π V hf pr iso i n => by
  have hl : (ℓ : CharactersWithLocalConditions.Qb) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero
  have := Over.qs hf
  have T := Over.transfer C ℓ _ _ _ ((R k ℓ).preimage (f := f) π rfl V).1 i n
  have H (m : ℕ) := exc (ZMod (ℓ ^ (m + 1))) _ _ (B.pbc _ _ _ hl (B.relProjective f π pr)).2 (B.iso f π V iso) (ModuleCat.of _ (ZMod (ℓ ^ (m + 1)))) i
  exact ⟨T.1 fun m => (H m).1, T.2 fun m => (H m).2⟩

end MainClauses.ArithmeticGeometry.Mixed
