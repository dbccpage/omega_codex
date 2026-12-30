import Mathlib

open Filter

namespace FontaineMazurTheory.System

inductive Witness (Old Rel : Type 1) : Type 1
  | old (x : Old)
  | new (p : ℕ → Witness Old Rel) (atoms : Rel → Option ℕ → Option ℕ → Prop)

def Witness.Asks {Old Rel : Type 1} (given : Rel → Old → Old → Prop) (n : Witness Old Rel) (r : Rel)
    (a b : Witness Old Rel) : Prop := match n with
  | old _ => ∃ x y, given r x y ∧ a = old x ∧ b = old y
  | new p atoms => ∃ u v, atoms r u v ∧ a = u.elim (new p atoms) p ∧ b = v.elim (new p atoms) p

theorem exists_saturated_set {Str : Type 2} {El : Str → Type 1} {Rel : Type 1} (Holds : ∀ M, Rel → El M → El M → Prop)
    (compact : ∀ {J : Type 1} (U : Ultrafilter J) (M : J → Str), ∃ (N : Str) (lim : (∀ j, El (M j)) → El N),
      ∀ r x y, (∀ᶠ j in U, Holds (M j) r (x j) (y j)) → Holds N r (lim x) (lim y)) (M₀ : Str) (x₀ : El M₀) :
    ∃ (M : Str) (W : Set (El M)) (j : El M₀ → El M), (∀ x, j x ∈ W) ∧
      (∀ r x y, Holds M₀ r x y → Holds M r (j x) (j y)) ∧
      ∀ (N) (φ : El M → El N), (∀ r, ∀ x ∈ W, ∀ y ∈ W, Holds M r x y → Holds N r (φ x) (φ y)) →
        ∀ p : ℕ → El M, (∀ n, p n ∈ W) → ∀ z, ∃ z₀ ∈ W, ∀ r (u v : Option ℕ),
          Holds N r (u.elim z (φ ∘ p)) (v.elim z (φ ∘ p)) → Holds M r (u.elim z₀ p) (v.elim z₀ p) := by
  classical
  have := zorn_subset_nonempty {s : Set (Witness (El M₀) Rel) | ∃ (M : Str) (i : Witness (El M₀) Rel → El M),
    ∀ n ∈ s, ∀ r a b, n.Asks (Holds M₀) r a b → a ∈ s ∧ b ∈ s ∧ Holds M r (i a) (i b)} ?chain (Set.range .old) ?start
  case start =>
    refine ⟨M₀, fun | .old x => x | .new .. => x₀, ?_⟩
    rintro _ ⟨_, rfl⟩ r _ _ ⟨x, y, h, rfl, rfl⟩
    exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩, h⟩
  case chain =>
    intro c good chain ne
    choose M i hi using fun s : c => good s.2
    have := ne.to_subtype
    have : IsDirectedOrder c := ⟨chain.directedOn.directed_val⟩
    obtain ⟨N, lim, h⟩ := compact (.of atTop) M
    refine ⟨⋃₀ c, ⟨N, fun n => lim (i · n), ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    rintro n ⟨s, hs, hn⟩ r a b asks
    obtain ⟨ha, hb, _⟩ := hi ⟨s, hs⟩ n hn r a b asks
    exact ⟨⟨s, hs, ha⟩, ⟨s, hs, hb⟩, h _ _ _ <| Ultrafilter.of_le _ <|
      (eventually_ge_atTop (⟨s, hs⟩ : c)).mono fun s' le => (hi s' n (le hn) r a b asks).2.2⟩
  obtain ⟨s, old, max⟩ := this
  obtain ⟨M, i, hi⟩ := max.prop
  refine ⟨M, i '' s, fun x => i (.old x), fun x => ⟨_, old ⟨x, rfl⟩, rfl⟩,
    fun r x y h => (hi _ (old ⟨x, rfl⟩) r _ _ ⟨x, y, h, rfl, rfl⟩).2.2, fun N φ keeps p hp z => ?_⟩
  choose q hq eq using hp
  obtain rfl : i ∘ q = p := funext eq
  set n : Witness (El M₀) Rel := .new q fun r u v => Holds N r (u.elim z (φ ∘ i ∘ q)) (v.elim z (φ ∘ i ∘ q))
  have hn : n ∈ s := by_contra fun fresh => fresh <| max.mem_of_prop_insert <| by
    refine ⟨N, fun a => if a ∈ s then φ (i a) else z, Set.forall_mem_insert.2 ⟨?_, fun m hm r a b asks => ?_⟩⟩
    · rintro r _ _ ⟨u, v, h, (rfl : _ = u.elim n q), (rfl : _ = v.elim n q)⟩
      cases u <;> cases v <;> simpa [hq, fresh] using h
    · obtain ⟨ha, hb, h⟩ := hi m hm r a b asks
      simpa [ha, hb] using keeps r _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
  refine ⟨i n, ⟨n, hn, rfl⟩, fun r u v h => ?_⟩
  have := (hi n hn r _ _ ⟨u, v, h, rfl, rfl⟩).2.2
  cases u <;> cases v <;> exact this

end FontaineMazurTheory.System
