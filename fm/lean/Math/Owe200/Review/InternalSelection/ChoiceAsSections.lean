import WitnessedDifference.PointingExtraction

namespace Owe200.ChoiceAsSections

open WitnessedDifference.PointingExtraction (UniqueChoice)
open WitnessedDifference.LocatedCellPrices (UniqueChoiceBool)

def Into (Y : Type) : Prop :=
  ∀ (I : Type) (R : I → Y → Prop), (∀ i, ∃ y, R i y) →
    (∀ i x y, R i x → R i y → x = y) → ∃ f : I → Y, ∀ i, R i (f i)

def Singletons (Y : Type) := {P : Y → Prop // (∃ y, P y) ∧ ∀ x y, P x → P y → x = y}

def Descriptions (Y : Type) : Prop := Nonempty ((p : Singletons Y) → {y : Y // p.val y})

theorem into_iff_descriptions (Y : Type) : Into Y ↔ Descriptions Y := by
  constructor
  · intro select
    obtain ⟨f,obeys⟩ := select (Singletons Y) (fun p y => p.val y) (fun p => p.property.1) (fun p => p.property.2)
    exact ⟨fun p => ⟨f p,obeys p⟩⟩
  · rintro ⟨get⟩ I R total unique
    let predicates (i : I) : Singletons Y := ⟨R i,total i,unique i⟩
    exact ⟨fun i => (get (predicates i)).val,fun i => (get (predicates i)).property⟩

theorem uniqueBool_iff_descriptions : UniqueChoiceBool ↔ Descriptions Bool := into_iff_descriptions Bool

theorem unique_iff_descriptions : UniqueChoice ↔ ∀ Y : Type, Descriptions Y := by
  constructor
  · intro h Y
    exact (into_iff_descriptions Y).mp (fun I => h I Y)
  · intro h I Y
    exact (into_iff_descriptions Y).mpr (h Y) I

/-- Commutation of mere inhabitation with dependent product for families of
    subsingleton small data types. Both the premise and the conclusion live in Prop. -/
def SubsingletonSections : Prop :=
  ∀ (I : Type) (F : I → Type), (∀ i, Subsingleton (F i)) →
    (∀ i, Nonempty (F i)) → Nonempty (∀ i, F i)

theorem unique_iff_subsingleton_sections : UniqueChoice ↔ SubsingletonSections := by
  constructor
  · intro select I F single total
    have covered (i : I) : ∃ a : Sigma F, a.1 = i := by
      obtain ⟨x⟩ := total i
      exact ⟨⟨i,x⟩,rfl⟩
    have one (i : I) (a b : Sigma F) (ha : a.1 = i) (hb : b.1 = i) : a = b := by
      obtain ⟨j,x⟩ := a
      obtain ⟨k,y⟩ := b
      cases ha; cases hb
      exact congrArg (Sigma.mk j) ((single j).allEq x y)
    obtain ⟨f,obeys⟩ := select I (Sigma F) (fun i a => a.1 = i) covered one
    exact ⟨fun i => obeys i ▸ (f i).2⟩
  · intro sections I Y R total single
    let F := fun i => {y : Y // R i y}
    have one (i : I) : Subsingleton (F i) := ⟨fun a b => Subtype.ext (single i _ _ a.property b.property)⟩
    have covered (i : I) : Nonempty (F i) := by
      obtain ⟨y,hy⟩ := total i
      exact ⟨⟨y,hy⟩⟩
    obtain ⟨f⟩ := sections I F one covered
    exact ⟨fun i => (f i).val,fun i => (f i).property⟩

/-- An available elimination from mere inhabitation into every subsingleton
    small data type would suffice for the named unrestricted proposition. -/
theorem unique_of_subsingleton_elimination
    (elim : ∀ A : Type, Subsingleton A → Nonempty A → A) : UniqueChoice :=
  unique_iff_subsingleton_sections.mpr (fun _ F single total => ⟨fun i => elim (F i) (single i) (total i)⟩)

#print axioms uniqueBool_iff_descriptions
#print axioms unique_iff_descriptions
#print axioms unique_iff_subsingleton_sections
#print axioms unique_of_subsingleton_elimination

end Owe200.ChoiceAsSections
