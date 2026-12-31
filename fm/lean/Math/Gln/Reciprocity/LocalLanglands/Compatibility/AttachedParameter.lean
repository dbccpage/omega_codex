import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal

theorem LocalLanglandsTheory.attached (D : LocalLanglandsTheory.Datum) (h : D.IsLanglands) (k : CharactersWithLocalConditions.Fld) [NumberField k] :
    (∀ A : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.Unit A → ∃ ρ : D.Z → LocalLanglandsTheory.Mat (AutomorphicTensorProduct.rank A), LocalLanglandsTheory.IsAttachedParameter A D ρ ∧ LocalLanglandsTheory.Compatible A D ρ) ∧
    ∀ (n : ℕ) (ρ : D.Z → LocalLanglandsTheory.Mat n), D.IsRep (LocalLanglandsTheory.inc k) ρ → ∃ A : AutomorphicTensorProduct.Isob k, LocalLanglandsTheory.IsAttachedParameter A D ρ ∧ LocalLanglandsTheory.Compatible A D ρ :=
  have L := LocalLanglandsTheory.lawsTranslation_holds LocalLanglandsTheory.compatibilityPrerequisites_holds D (LocalLanglandsTheory.s_weil D) k (h k _)
  have c := (LocalLanglandsTheory.localGlobal.2 D h).1 k
  ⟨fun A u => (L.par A u).imp fun ρ a => ⟨a, c A _ ρ a⟩, fun n ρ r => (L.aut n ρ r).imp fun A a => ⟨a, c A n ρ a⟩⟩
