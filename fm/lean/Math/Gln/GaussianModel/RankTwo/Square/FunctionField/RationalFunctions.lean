import Gln.GaussianModel.RankTwo.Square.Functions

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {P P' : SubField L} {A B : Posn → L.Sub ι} {X : L.Sub ι}

variable (Θ) in
def IsRat (P : SubField L) (A : Posn → L.Sub ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X B : L.Sub κ) (f : Mat κ ι), P X ∧ Θ.field B ∧ ∀ t, A t = (X ⊓ Θ.tr t B).map f

namespace IsRat

theorem const (x : P X) : IsRat Θ P fun _ => X := ⟨ι, ‹_›, X, ⊤, 1, x, Class.top _, by simp⟩

theorem tr (x : Θ.field X) : IsRat Θ P fun t => Θ.tr t X := ⟨ι, ‹_›, ⊤, X, 1, Class.top _, x, by simp⟩

theorem mono (a : IsRat Θ P A) (l : P ≤ P') : IsRat Θ P' A := let ⟨κ, k, X, B, f, x, h⟩ := a; ⟨κ, k, X, B, f, l x, h⟩

theorem inf (a : IsRat Θ P A) (b : IsRat Θ P B) : IsRat Θ P fun t => A t ⊓ B t := by
  obtain ⟨κ, _, X, Y, f, x, y, h⟩ := a
  obtain ⟨κ', _, X', Y', f', x', y', h'⟩ := b
  refine ⟨_, inferInstance, X.prod X' ⊓ Lin.Sub.ker (f.comp .fst - f'.comp .snd), Y.prod Y', f.comp .fst, by in_class, by in_class, fun t => ?_⟩
  dsimp only; rw [h, h', (Θ.tr t).map_prod y y']
  ext z; constructor
  · rintro ⟨⟨x, hx, rfl⟩, x', hx', e⟩
    exact ⟨Sum.elim x x', ⟨⟨by simpa using ⟨hx.1, hx'.1⟩, by simp [e]⟩, by simpa using ⟨hx.2, hx'.2⟩⟩, by simp⟩
  · rintro ⟨x, ⟨⟨a, k⟩, b⟩, rfl⟩
    exact ⟨⟨_, ⟨a.1, b.1⟩, by simp⟩, _, ⟨a.2, b.2⟩, .symm (by simpa [sub_eq_zero] using k)⟩

theorem map (a : IsRat Θ P A) (g : Mat ι κ) : IsRat Θ P fun t => (A t).map g :=
  let ⟨μ, m, X, Y, f, x, y, h⟩ := a; ⟨μ, m, X, Y, g.comp f, x, y, fun t => by simp only [h, Lin.Sub.map_map]⟩

theorem comap (a : IsRat Θ P A) (g : Mat κ ι) : IsRat Θ P fun t => (A t).comap g := by
  obtain ⟨μ, _, X, Y, f, x, y, h⟩ := a
  refine ⟨κ ⊕ μ, inferInstance, X.comap .snd ⊓ Lin.Sub.ker (f.comp .snd - g.comp .fst), Y.comap .snd, .fst, by in_class, by in_class, fun t => ?_⟩
  dsimp only; rw [h, (Θ.tr t).map_comap _ y]
  ext z; constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨Sum.elim z x, ⟨⟨by simpa using hx.1, by simp [e]⟩, by simpa using hx.2⟩, by simp⟩
  · rintro ⟨x, ⟨⟨a, k⟩, b⟩, rfl⟩
    exact ⟨_, ⟨a, b⟩, by simpa [sub_eq_zero] using k⟩

protected theorem perm (a : IsRat Θ P A) (g : Equiv.Perm Site) : IsRat Θ P fun t => perm g (A t) :=
  let ⟨μ, m, X, Y, f, x, y, h⟩ := a
  ⟨μ, m, perm g X, perm g Y, f, P.perm_mem g x, Θ.field.perm_mem g y, fun t => by simp [h, (Θ.tr t).map_perm g y]⟩

theorem sup (a : IsRat Θ P A) (b : IsRat Θ P B) : IsRat Θ P fun t => A t ⊔ B t := by
  simpa only [Lin.Sub.sup_eq_map, Lin.Sub.prod] using ((a.comap .fst).inf (b.comap .snd)).map (.fst + .snd)

theorem sites (a : IsRat Θ P A) : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (A t) := by
  obtain ⟨μ, _, X, Y, f, -, y, h⟩ := a
  obtain ⟨S, c, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  exact ⟨S, c, fun t => h t ▸ Class.map _ (Class.inf _ o ((on_iff c).2 fun g e => by rw [← (Θ.tr t).map_perm g y, On.fixed o' e]))⟩

protected theorem continuous (a : IsRat Θ P A) : Continuous A := by
  obtain ⟨μ, _, X, Y, f, -, y, h⟩ := a
  have : Continuous fun t => Θ.tr t Y := (Θ.cover.act.continuous y).comp posFlow.continuous_of
  rw [funext h]; fun_prop

end IsRat
end RankTwoForms.Square
