import Gln.GaussianModel.RankTwo.Points.Grid.Frames
import Gln.GaussianModel.RankTwo.Points.Grid.RandomRowsColumns
import Gln.GaussianModel.RankTwo.Points.Grid.Action.KroneckerProduct
import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Planes Filter Component Topology Grid

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

variable (W) in
def Grid.levels : Levels W := (Levels.exists_fresh W Set.countable_empty).choose

variable (W) in
def Grid.fresh : Filter (Levels W) := (freshPerms ∅).map (levels W).move

instance : (fresh W).NeBot := (freshPerms_neBot Set.countable_empty).map _

theorem Grid.eventually_disjoint {T : Set Site} (c : T.Countable) : ∀ᶠ Λ in fresh W, Disjoint Λ.sites T :=
  eventually_map.2 <| eventually_freshPerms.2 <| (Site.eventually_subset ((levels W).finite.countable.union c)).mono fun _ l _ _ h =>
    Set.disjoint_left.2 fun _ ⟨s, m, e⟩ t => h s (l (.inl m)) (l (.inr (e ▸ t)))

variable [Sheaves L] [Places L] (F : Far W) {Λ Λ' : Levels W} {M n : ℕ}

namespace Grid

variable (Λ Λ' M n) in
structure Model extends Frames F Λ Λ' M where
  pos : (0 : ℝ) < M / n
  cone : Draw F → Cone F.K ⟨n, _, pos⟩ ⟨n, _, pos⟩ (Λ.sites ∪ Λ'.sites) ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)
  diagonal (ω) : (cone ω).HasDiagonal
  plot (ω : Draw F) : ∃ y x, (ω.Good n → y = ω.rows n ∧ x = ω.cols n) ∧
    ∃ P : toPair.Plot (y · ·.1) (x · ·.1), (cone ω).ker = fun r c => both.space (P.Z r c)

class HasModels : Prop where
  out {Λ Λ' : Levels W} {M n} : Disjoint Λ.sites Λ'.sites → 0 < M → 0 < n → Nonempty (Model F Λ Λ' M n)

namespace Model
variable {F} (E : Model F Λ Λ' M n)

include E in
theorem card_pos : (0 : ℝ) < n := (div_pos_iff_of_pos_left (mod_cast E.a.pos)).1 E.pos

abbrev grid : Component.Grid F.K F.Pt (Draw F) :=
  ⟨_, _, _, (Λ.finite.union Λ'.finite).countable, _, by have := E.card_pos; positivity, E.cone, (·.pt n)⟩

theorem len_eq (Y Z) : E.grid.len Y Z = M * (n * ValuedField.len Y Z) := by
  have := E.card_pos; change (M / n : ℝ) / ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * _ = _; field_simp

theorem ae_plot : ∀ᶠ ω in (drawMean F).ae, ∃ P : E.Plot (ω.rows n · ·.1) (ω.cols n · ·.1), (E.cone ω).ker = fun r c => E.both.space (P.Z r c) :=
  (ae_good F n).mono fun ω g => by obtain ⟨y, x, h, k⟩ := E.plot ω; obtain ⟨rfl, rfl⟩ := h g; exact k

end Model

def gridFilter : Filter (Component.Grid F.K F.Pt (Draw F)) :=
  (fresh W).bind fun Λ => (fresh W).bind fun Λ' => atTop.bind fun M => atTop.bind fun n => map (Model.grid : Model F Λ Λ' M n → _) ⊤

variable {F} in
theorem eventually_grid {p : _ → Prop} : (∀ᶠ C in gridFilter F, p C) ↔
    ∀ᶠ (Λ) (Λ') in fresh W, ∀ᶠ (M) (n) in atTop, ∀ E : Model F Λ Λ' M n, p E.grid := by simp only [gridFilter, eventually_bind, eventually_map (f := ⊤), eventually_top]

variable {F} in
theorem eventually_grid_of {p : _ → Prop} (h : ∀ᶠ (M) (n) in atTop, ∀ ⦃Λ Λ'⦄ (E : Model F Λ Λ' M n), p E.grid) : ∀ᶠ C in gridFilter F, p C :=
  eventually_grid.2 (.of_forall fun _ => .of_forall fun _ => h.mono fun _ h => h.mono fun _ h E => h E)

variable {F} in
theorem eventually_grid_all {p : _ → Prop} (h : ∀ ⦃Λ Λ' M n⦄ (E : Model F Λ Λ' M n), p E.grid) : ∀ᶠ C in gridFilter F, p C :=
  eventually_grid_of (.of_forall fun _ => .of_forall fun _ _ _ E => h E)

end Grid

abbrev Far.grids [h : HasModels F] : Grids F.K F.w where
  Ω := Draw F
  mean := drawMean F
  filter := gridFilter F
  neBot := ⟨fun e => by
    obtain ⟨Λ, k⟩ := (eventually_grid.1 (eventually_false_iff_eq_bot.2 e)).exists
    obtain ⟨Λ', k, d⟩ := (k.and (eventually_disjoint Λ.finite.countable)).exists
    obtain ⟨M, k, a⟩ := (k.and (eventually_gt_atTop 0)).exists
    obtain ⟨n, k, b⟩ := (k.and (eventually_gt_atTop 0)).exists
    exact (h.out d.symm a b).elim k⟩
  law := eventually_grid_all fun _ _ _ _ _ r c f _ => drawMean_pt F r c f
  off c := eventually_grid.2 <| (eventually_disjoint c).mono fun _ a => (eventually_disjoint c).mono fun _ b =>
    .of_forall fun _ => .of_forall fun _ _ => a.union_left b
  fine p := eventually_grid_of <| .of_forall fun M => ((tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).eventually_le_const p).mono fun _ h _ _ _ => ⟨h, h⟩
  long m := eventually_grid_of <| (tendsto_natCast_atTop_atTop.eventually_ge_atTop m).mono fun M h => .of_forall fun n _ _ E => by
    simpa [Axis.mass, mul_div_cancel₀ _ E.card_pos.ne']

end RankTwoForms.Points
