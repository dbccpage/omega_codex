import Gln.GaussianModel.SteinbergForms.Theta.KernelFormula
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Defs

noncomputable section
namespace SteinbergForms.Reduction
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Theta
open SteinbergRankThree (RankTest KeepsRanks)

variable {I : Type*} {k L : Lin} {K : I → Lin} [Tensor k] [Tensor L] [∀ i, Tensor (K i)] (ξ : ∀ i, Galois.Point L (K i)) {α β A : Type} [Finite α] [Finite β]

def general : Filter I := .ofCountableInter {S | ∃ s : Set (RankTest L), s.Countable ∧ ∀ i, KeepsRanks (fun X => ξ i X) s → i ∈ S}
  (fun S c l => by
    choose s a b using l
    exact ⟨⋃ U, ⋃ m : U ∈ S, s m, c.biUnion a, fun i k U m => b m i fun t h => k t (Set.mem_iUnion₂.2 ⟨U, m, h⟩)⟩)
  fun _ _ ⟨s, c, h⟩ l => ⟨s, c, fun i k => l (h i k)⟩

instance : CountableInterFilter (general ξ) := inferInstanceAs (CountableInterFilter (.ofCountableInter ..))

variable {ξ} in
theorem eventually_general {P : I → Prop} : (∀ᶠ i in general ξ, P i) ↔ ∃ s : Set (RankTest L), s.Countable ∧ ∀ i, KeepsRanks (fun X => ξ i X) s → P i := .rfl

theorem eventually_map (f : GaussianFoundations.Mat α β) (X : L.Sub α) : ∀ᶠ i in general ξ, ξ i (X.map f) = (ξ i X).map f := by
  obtain ⟨g, e⟩ : ∃ g : GaussianFoundations.Mat _ _, ∀ {M : Lin} (Y : M.Sub α), (Y.reindex (Finite.equivFin α)).map g = (Y.map f).reindex (Finite.equivFin β) :=
    ⟨((GaussianFoundations.Mat.pull (Finite.equivFin β).symm).comp f).comp (.pull (Finite.equivFin α)), fun Y => by simp only [reindex_eq_map]; ext; simp⟩
  exact eventually_general.2 ⟨{⟨_, _, g, X.reindex (Finite.equivFin α)⟩}, by simp, fun i k =>
    (eq_of_le_of_rk_le (Lax.map_le ..) (by simpa [e] using k _ rfl)).symm⟩

def Takes (X : L.Sub Unit) (X' : ∀ i, (K i).Sub Unit) : Prop := ∀ᶠ i in general ξ, ξ i X = X' i

namespace Takes
variable {ξ} {X Y : L.Sub Unit} {X' Y' : ∀ i, (K i).Sub Unit}

protected theorem rfl : Takes ξ X fun i => ξ i X := .of_forall fun _ => rfl

protected theorem sup (a : Takes ξ X X') (b : Takes ξ Y Y') : Takes ξ (X ⊔ Y) fun i => X' i ⊔ Y' i := by
  filter_upwards [a, b, eventually_map ξ (.fst + .snd) (X.prod Y)] with i a b c
  simpa [Lin.Sub.sup_eq_map, a, b] using c

protected theorem inf (a : Takes ξ X X') (b : Takes ξ Y Y') : Takes ξ (X ⊓ Y) fun i => X' i ⊓ Y' i := by
  filter_upwards [a, b, a.sup b] with i a b c
  rw [← a, ← b] at c ⊢
  refine eq_of_le_of_rk_le (Lax.inf_le ..) ?_
  have r (Z : L.Sub Unit) : rk (ξ i Z) = rk Z := (ξ i).rk_eq Z
  linarith [rk_sup_add_inf X Y, rk_sup_add_inf (ξ i X) (ξ i Y), congr(rk $c), r X, r Y, r (X ⊓ Y), r (X ⊔ Y)]

variable {X : α → L.Sub Unit} {X' : α → ∀ i, (K i).Sub Unit}

omit [Finite α] in
theorem finsetSup (s : Finset α) (h : ∀ a, Takes ξ (X a) (X' a)) : Takes ξ (s.sup X) fun i => s.sup (X' · i) := by
  induction s using Finset.cons_induction with
  | empty => simp [Takes]
  | cons a s _ k => simpa only [Finset.sup_cons] using (h a).sup k

protected theorem inter (h : ∀ a, Takes ξ (X a) (X' a)) : Takes ξ (inter X) fun i => inter (X' · i) := by
  have := Fintype.ofFinite α
  have e {M : Lin} (Z : α → M.Sub Unit) : inter Z = Finset.univ.inf Z := by ext; simp
  simp only [e]
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simp [Takes]
  | cons a s _ k => simpa only [Finset.inf_cons] using (h a).inf k

end Takes

theorem eventually_count (c : Config L α) (Y : α → L.Sub Unit) : ∀ᶠ i in general ξ, (c.point (ξ i)).count (fun a => ξ i (Y a)) = c.count Y := by
  obtain ⟨g, o⟩ := c.exists_off Y
  filter_upwards [show Takes ξ ((c.move g).sol Y) _ from .inter fun _ => .sup .rfl .rfl] with i e
  rw [c.count_eq_move o, ← (ξ i).rk_eq, ← Config.count_move _ g, ← Config.point_move, Config.count_eq fun a => (ξ i).on (o a)]
  exact congrArg rk e.symm

theorem eventually_value [Complete L] [∀ i, Complete (K i)] {p : Theta.Pattern k A} {j : SitedFieldEmbedding k L} {j' : ∀ i, SitedFieldEmbedding k (K i)} {x : Family L A} {d c}
    (e : ∀ i (X : k.Sub Unit), ξ i (j X) = j' i X) (r : (p.map j).Regular x d c) (r' : ∀ i, (p.map (j' i)).Regular (fun w => (x w).point (ξ i)) d c) :
    ∀ᶠ i in general ξ, ξ i ((p.map j).value x) = (p.map (j' i)).value fun w => (x w).point (ξ i) := by
  suffices ∀ ε > 0, ∀ᶠ i in general ξ, dist (ξ i ((p.map j).value x)) ((p.map (j' i)).value fun w => (x w).point (ξ i)) ≤ ε from
    (eventually_countable_forall.2 fun n : ℕ => this (1 / (n + 1)) (by positivity)).mono fun i h => dist_le_zero.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h)
  intro ε pos
  obtain ⟨n, _, m, ν, w⟩ := p.exists_precise d r.pos (half_pos pos)
  obtain ⟨S, s, on⟩ := p.exists_on
  obtain ⟨g, apart, off⟩ := Config.exists_apart (fun b : Fin n × Fin m => x (p.degree + p.param b.1)) s
  have a := (w.map j).dist_lt (g := g) r apart ⟨fun _ => j.on (on.mark _), fun _ => j.on (on.label _)⟩ off
  filter_upwards [show Takes ξ (formula (fun k => j (p.slots n k)) (fun a => j (p.mark a)) fun b a => perm (g b) (((p.map j).config x (p.param b.1) ν).ker a)) _ from
    .finsetSup _ fun _ => .inf (.inter fun _ => .sup (.inter fun _ => .sup .rfl .rfl) .rfl) .rfl] with i t
  have b := (w.map (j' i)).dist_lt (g := g) (r' i) apart ⟨fun _ => (j' i).on (on.mark _), fun _ => (j' i).on (on.label _)⟩ off
  simp only [e, Point.map_perm] at t
  exact (dist_triangle_left ..).trans ((add_le_add (((ξ i).dist_le ..).trans a.le) ((congrArg (dist · _) t).trans_le b.le)).trans (add_halves ε).le)

theorem eventually_forall {l : Filter I} [CountableInterFilter l] {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] {P : I → X → Prop}
    (closed : ∀ i, IsClosed {x | P i x}) (h : ∀ x, ∀ᶠ i in l, P i x) : ∀ᶠ i in l, ∀ x, P i x :=
  let ⟨_, c, d⟩ := TopologicalSpace.exists_countable_dense X
  ((eventually_countable_ball c).2 fun x _ => h x).mono fun i k => d.induction k (closed i)

end SteinbergForms.Reduction
