import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Arrows
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.OrderedFieldApproximation

open FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine

universe u

structure Elements {I : Type u} (S : Scale I) {P : I → Points} (β : ∀ i, (P i).Pairing) extends S.Ruler where
  El : ∀ (A : I → Type) [∀ i, AddCommGroup (A i)], Type (max u 1)
  [addCommGroup : ∀ (A : I → Type) [∀ i, AddCommGroup (A i)], AddCommGroup (El A)]
  map : ∀ {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)],
    (∀ i, A i →+ B i) → El A →+ El B
  id_map : ∀ {A : I → Type} [∀ i, AddCommGroup (A i)] x, map (fun i => .id (A i)) x = x
  comp_map : ∀ {A B C : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (C i)] (g : ∀ i, B i →+ C i) (f : ∀ i, A i →+ B i) x,
    map (fun i => (g i).comp (f i)) x = map g (map f x)
  add_map : ∀ {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    (f g : ∀ i, A i →+ B i) x, map (fun i => f i + g i) x = map f x + map g x
  exists_map : ∀ {A B C : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (C i)] [S.Moderate A] [S.Moderate B] {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i},
    (∀ i b, g i b = 0 → ∃ a, f i a = b) → ∀ {y}, map g y = 0 → ∃ x, map f x = y
  Definable' : ∀ {A : I → Type} [∀ i, AddCommGroup (A i)], AddSubgroup (El A) → Prop
  dim : ∀ {A : I → Type} [∀ i, AddCommGroup (A i)], AddSubgroup (El A) → Dim
  map' : ∀ {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] (f : ∀ i, A i →+ B i) {X},
    Definable' X → Definable' (X.map (map f)) ∧ dim (X.map (map f)) + dim (X ⊓ (map f).ker) = dim X
  inf_comap' : ∀ {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    (f : ∀ i, A i →+ B i) {X Y}, Definable' X → Definable' Y → Definable' (X ⊓ Y.comap (map f))
  dim_lt' : ∀ {A : I → Type} [∀ i, AddCommGroup (A i)] {X Y : AddSubgroup (El A)},
    Definable' X → Definable' Y → X < Y → dim X < dim Y
  group : ∀ {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)],
    (∀ i, (P i).Point (A i)) → AddSubgroup (El A)
  group_neg : ∀ {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)],
    group (fun i => (P i).neg (A i)) = ⊤
  map_mem_group : ∀ {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Finite (B i)] (f : ∀ i, A i →+ B i) {Z Z'}, S.Arrow (fun i a => f i a) Z Z' →
    ∀ {x}, x ∈ group Z → map f x ∈ group Z'
  group' : ∀ {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Finite (B i)] [S.Moderate A] {ι : ∀ i, A i →+ B i} {Z}, S.IsCrudeSubgroupOn ι Z →
    Definable' ((group Z).comap (map ι)) ∧ dim ((group Z).comap (map ι)) =
      value fun i => (β i).pair ((P i).subgroupPointNoise (ι i).range) (Z i) + Real.log (Nat.card (ι i).ker)

attribute [instance] Elements.addCommGroup
attribute [simp] Elements.id_map Elements.comp_map Elements.add_map Elements.group_neg

end FontaineMazurTheory.Fine
