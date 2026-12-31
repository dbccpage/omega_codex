import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
namespace RamanujanBound.Average.Link
open CategoryTheory Limits

variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {X Y Z : C} {δ ε : ℝ}

def Nearly (δ : ℝ) (X : C) (P : ∀ T, (T ⟶ X) → Prop) : Prop := ∃ (T : C) (p : T ⟶ X), len X ≤ rank p + δ ∧ P T p

theorem rank_le_comp_add (f : X ⟶ Y) (g : Y ⟶ Z) : rank f ≤ rank (f ≫ g) + isoError g := by
  linarith [rank_sylvester f g, isoError_eq g, rank_le_tgt g]

namespace Nearly
variable {P Q : ∀ T, (T ⟶ X) → Prop}

theorem mono (h : Nearly δ X P) (l : δ ≤ ε) (i : ∀ T p, P T p → Q T p) : Nearly ε X Q := by
  obtain ⟨T, p, r, h⟩ := h; exact ⟨T, p, by linarith, i T p h⟩

theorem bind (h : Nearly δ X P) (i : ∀ T p, P T p → Nearly ε T fun U q => Q U (q ≫ p)) : Nearly (δ + ε) X Q := by
  obtain ⟨T, p, r, h⟩ := h
  obtain ⟨U, q, r', h⟩ := i T p h
  exact ⟨U, q ≫ p, by linarith [rank_sylvester q p], h⟩

theorem eq {f g : X ⟶ Y} (h : rank (f - g) ≤ δ) : Nearly δ X fun _ p => p ≫ f = p ≫ g :=
  ⟨_, kernel.ι (f - g), by rw [rank_of_mono, len_kernel]; linarith, sub_eq_zero.1 (by rw [← Preadditive.comp_sub, kernel.condition])⟩

theorem zero {f : X ⟶ Y} (h : rank f ≤ δ) : Nearly δ X fun _ p => p ≫ f = 0 := by simpa using eq (f := f) (g := 0) (by simpa)

theorem lift (f : X ⟶ Z) (g : Y ⟶ Z) (h : len Z ≤ rank g + δ) : Nearly δ X fun T p => ∃ q : T ⟶ Y, p ≫ f = q ≫ g := by
  obtain ⟨T, p, r, z⟩ := zero (f := f ≫ cokernel.π g) (δ := δ) ((rank_le_tgt _).trans (by rw [len_cokernel]; linarith))
  obtain ⟨U, e, _, q, w⟩ := (ShortComplex.exact_cokernel g).exact_up_to_refinements (p ≫ f) (by simpa using z)
  exact ⟨U, e ≫ p, by simpa, q, by simpa using w⟩

theorem comap (h : Nearly δ X P) (f : Y ⟶ X) (s : ∀ T p U (q : U ⟶ T), P T p → P U (q ≫ p)) : Nearly δ Y fun T p => P T (p ≫ f) := by
  obtain ⟨T, p, r, h⟩ := h
  exact (lift f p r).mono le_rfl fun U u ⟨q, e⟩ => e ▸ s _ _ _ q h

theorem all {ι : Type*} [Fintype ι] {H : ι → Prop} {P : ι → ∀ T, (T ⟶ X) → Prop} (n : 0 ≤ δ) (h : ∀ i, H i → Nearly δ X (P i))
    (s : ∀ i T p U (q : U ⟶ T), P i T p → P i U (q ≫ p)) : Nearly (Fintype.card ι * δ) X fun T p => ∀ i, H i → P i T p := by
  classical
  suffices ∀ S : Finset ι, Nearly (S.card * δ) X fun T p => ∀ i ∈ S, H i → P i T p by simpa using this .univ
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨X, 𝟙 X, by simp, by simp⟩
  | insert i S m ih =>
    rw [Finset.card_insert_of_notMem m, Nat.cast_succ, add_one_mul]
    simp only [Finset.forall_mem_insert]
    by_cases z : H i
    · exact ih.bind fun T p w => ((h i z).comap p (s i)).mono le_rfl fun U q e => ⟨fun _ => e, fun j a b => s _ _ _ _ _ (w j a b)⟩
    · exact ih.mono (by linarith) fun T p w => ⟨(absurd · z), w⟩

theorem eqs {ι : Type*} [Fintype ι] (H : ι → Prop) {Y : ι → C} (f g : ∀ i, X ⟶ Y i) (n : 0 ≤ δ) (h : ∀ i, H i → rank (f i - g i) ≤ δ) :
    Nearly (Fintype.card ι * δ) X fun _ p => ∀ i, H i → p ≫ f i = p ≫ g i :=
  all (P := fun i _ p => p ≫ f i = p ≫ g i) n (fun i z => eq (h i z)) fun _ _ _ _ _ e => by simp [e]

end Nearly
end RamanujanBound.Average.Link
