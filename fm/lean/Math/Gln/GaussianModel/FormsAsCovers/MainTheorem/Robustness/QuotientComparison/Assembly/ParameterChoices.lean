import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.RobustnessTheorem
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequenceAndBoundaryBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ChoicesExist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Good
open Filter Topology Summit.Main Far.Short
open FormsAsCovers.Cover.Model (Special)
variable {G : Given}

theorem exists_early {α : Type} [Nonempty α] {p : Choices G → Prop} {q : α → Choices G → Prop} (h : ∀ᶠ C in choices G, p C)
    (k : ∀ C, p C → ∃ a, ∀ᶠ A in C.T.counted.aligned, ∀ B : Atlases C.toScene, B.one = A → q a { C with atlases := B }) :
    ∃ a : Choices G → α, (∀ C A, a { C with atlases := A } = a C) ∧ ∀ᶠ C in choices G, q (a C) C := by
  refine ⟨fun C => Classical.epsilon fun a => ∀ᶠ A in C.T.counted.aligned, ∀ B : Atlases C.toScene, B.one = A → q a { C with atlases := B }, fun _ _ => rfl,
    h.mp (eventually_choices.2 fun X => .of_forall fun i => .of_forall fun o => .of_forall fun N => .of_forall fun ε A => .of_forall fun S => .of_forall fun η =>
      .of_forall fun κ K B => ?_)⟩
  obtain ⟨Z, m⟩ | no := em (∃ Z, p ⟨X, i, o, N, ε, A, η, κ, S, K, B, Z⟩)
  exacts [(Classical.epsilon_spec (k _ m)).mono fun _ h => .of_forall fun _ _ _ _ => h _ rfl, .of_forall fun _ => .of_forall fun _ _ _ m => (no ⟨_, m⟩).elim]

structure Eleven (C : Choices G) (Θ : Polytopes.Thetas G.n) where
  {A : C.T.counted.Atlas}
  R : Far.ModelWithoutLines C.o C.𝓖 A.model (fun (g : Unit → Special G.n) p => (g ())⁻¹ • p) (C.T.place · |>.1.det)
  inner : Summit.Total.IsInnerBase C.target.square.full R.toFooted
  Λ : Subgroup (Special G.n)
  letters : Set C.T.counted.F
  decides [C.HasGrids] (a : Choices.signs) (s : ℚ) : Decides (C := C) (X := C.total) a
    (Whole.trueFactor (W := C.T.counted) C.target.square.full.fibres (C.T.place · |>.1.chain) Θ Λ R.toFooted letters 0 C.atlases.one) {Z | R.toFooted.line.IsInner Z ∧ Good.IsSolid C (Z ⟨·, 0⟩)} s

set_option maxHeartbeats 3200000 in
variable (G) in
theorem exists_eleven : ∃ Θ : Choices G → Polytopes.Thetas G.n, (∀ C A, Θ { C with atlases := A } = Θ C) ∧ ∀ᶠ C in choices G, C.HasGrids → Nonempty (Eleven C (Θ C)) := by
  have large : ∀ᶠ C : Choices G in choices G, Summit.Total.HasGauge C.target.square.full C.o := eventually_choices.2 fun X => .of_forall fun _ =>
    (Summit.Total.eventually_hasGauge X.target.square.full).mono fun _ h => .of_forall fun _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ =>
      .of_forall fun _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ => h
  have := Summit.Near.Top.nonempty_thetas G
  refine exists_early (q := fun Θ C => C.HasGrids → Nonempty (Eleven C Θ)) (((Summit.Main.grids G).and large).and ((five G).and (points G))) fun C ⟨⟨_, large⟩, five, sound⟩ => ?_
  obtain ⟨⟨short, -⟩, long, -⟩ := sound.1 ⟨1, by simp⟩
  obtain ⟨Λ, -, h⟩ := exists_decides long short (five.1 _) large Set.countable_empty Set.countable_empty
  obtain ⟨A, R, inner, c, j, _, -, -, -, -, -, h⟩ := h.exists
  exact ⟨c.Θ, h.mono fun _ h B e _ => ⟨R, inner, Λ, .range j, fun _ s => by subst e; exact h s⟩⟩

end FormsAsCovers.Summit.Robustness.Good
