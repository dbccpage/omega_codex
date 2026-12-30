import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Maps

noncomputable section
namespace SteinbergForms.Theta.Many
open GaussianFoundations Lin.Sub Reduction Finset

section
variable {K : Lin} [Ranked K] {κ : Type} [Finite κ]

theorem rk_map_graph_prod (f : K.Map Unit κ) (Z : K.Sub κ) : rk ((f.graph.prod Z).map (Mat.snd.comp .fst + .snd)) = 1 + rk Z - rk (f.preimage Z) := by
  have : (f.graph.prod Z).map (Mat.snd.comp .fst + .snd) = f.range ⊔ Z := by
    ext y; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup, Lin.Map.mem_image, mem_prod, Lin.Map.mem_graph]
    refine ⟨fun ⟨x, m, e⟩ => ⟨_, ⟨_, trivial, m.1⟩, _, m.2, by simpa using e⟩, ?_⟩
    rintro ⟨_, ⟨x, -, rfl⟩, z, m, rfl⟩; exact ⟨Sum.elim (Sum.elim x (f x)) z, ⟨rfl, m⟩, by simp⟩
  rw [this, f.rk_preimage, excess_eq_rank_sub_rank_inf₂, Nat.card_unique]; push_cast; linarith [rk_sup_add_inf f.range Z]

variable {Ω : Type} {e : Ω → K.Map Unit Unit}

theorem rk_sup_of_orthogonal (h : Pairwise fun a b => ∀ x, e a (e b x) = 0) (i : ∀ a x, e a (e a x) = e a x) {X : Ω → K.Sub Unit} (l : ∀ a, X a ≤ (e a).range)
    (s : Finset Ω) : rk (s.sup X) = ∑ a ∈ s, rk (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    have k : s.sup X ≤ (e a).ker := Finset.sup_le fun b m => (l b).trans (Lin.Map.image_le_iff.2 fun x _ => by simpa using h (ne_of_mem_of_not_mem m n).symm x)
    have z : X a ⊓ s.sup X = ⊥ := bot_unique fun x m => by
      obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 (l a m.1)
      simpa [i] using k m.2
    simpa [z, ih] using rk_sup_add_inf (X a) (s.sup X)

end

variable {L : Lin} [World L] {κ : Type} [Finite κ] {f : L.Map Unit κ} {U V : L.Div} {Z : L.Sub κ} {s : ℝ}

theorem exists_reduces (m : f.Mor 0 fun _ => U) (d : U ⊓ V = 0) : ∃ g : (Red V).Map Unit κ, Reduces (red V) f g ∧ g.graph = red V f.graph := by
  have u : 0 ≤ U := d ▸ inf_le_left
  have r := m.reduces d (by simpa) fun _ => le_rfl
  have e := r.rel_iff fun _ _ => Lin.Map.rel_graph
  refine ⟨⟨_, _, e⟩, r, ?_⟩
  ext x; exact Lin.Map.mem_graph.trans ((e _ _).symm.trans (iff_of_eq (congrArg (· ∈ red V f.graph) (Sum.elim_comp_inl_inr x))))

theorem ht_graph_le (m : f.Mor 0 fun _ => U) (u : 0 ≤ U) : ht f.graph ≤ ddeg U := by
  have a := m.deg_eq
  have b := (Lin.Map.Mor.one (L := L) (D := Sum.elim 0 fun _ => U) (D' := fun _ : Unit ⊕ κ => 0 + U) (by simpa using u)).exact m.bundle_graph₃
  simp only [Lin.Map.ker, Lin.Map.preimage_one, inf_bot_eq, Lin.Map.image_one, a] at b
  simp only [deg, Degrees.vol_add, Pi.zero_def, Degrees.vol_zero, Degrees.ht_top, Degrees.vol_bot] at b
  simpa using! b

variable (f V Z s) in
def Solves : Prop := lenAt V (Mat.snd.comp .fst + .snd) (f.graph.prod Z) ≤ ddeg V * (1 + rk Z - s)

theorem Solves.sum {β : Type} {t : Finset β} {V : β → L.Div} (p : ∀ a ∈ t, 0 ≤ V a) (d : (t : Set β).Pairwise fun a b => V a ⊓ V b = 0)
    (h : ∀ a ∈ t, Solves f (V a) Z s) : Solves f (∑ a ∈ t, V a) Z s := by
  rw [Solves, lenAt_sum _ _ p d, map_sum, sum_mul]; exact sum_le_sum h

theorem Solves.le (h : Solves f V Z s) (b : Bdl f.graph) (n : Neutral Z) : (s - rk (f.preimage Z)) * ddeg V ≤ ht f.graph := by
  let φ : Mat ((Unit ⊕ κ) ⊕ κ) κ := Mat.snd.comp .fst + .snd
  have B : Bdl (f.graph.prod Z) := Bdl.prod b n.1
  have l := lenAt_liouville φ V B
  rw [rk_map_graph_prod, Degrees.ht_prod b n.1, n.2] at l
  linarith [Degrees.ht_nonneg (Bdl.map (f := φ) B), Degrees.ht_nonneg (Bdl.inf B (Bdl.comap (f := φ) Bdl.bot)), show lenAt V φ _ ≤ _ from h]

theorem solves_of_idempotents {Ω : Type} [Fintype Ω] {e : Ω → L.Map Unit Unit} (p : PosDiv V) (d : U ⊓ V = 0) (m : f.Mor 0 fun _ => U)
    (me : ∀ a, (e a).Mor 0 fun _ => U) (o : ∀ a, On ∅ (e a).graph) (sum : (∑ a, e a - 1).Mor 0 fun _ => U - V)
    (orth : Pairwise fun a b => (e a * e b).Mor 0 fun _ => U - V)
    (h : ∀ a, ∃ (S : L.Sub Unit) (g : L.Map Unit κ), s ≤ rk S ∧ (g.Mor 0 fun _ => U - V) ∧ ∀ x ∈ S, f (e a x) - g x ∈ Z) : Solves f V Z s := by
  have u : 0 ≤ U := d ▸ inf_le_left
  have null {κ : Type} [Finite κ] {g : L.Map Unit κ} (m : g.Mor 0 fun _ => U - V) := m.reduces_zero d (by simpa) (fun _ => le_rfl) p
  obtain ⟨F, r, graph⟩ := exists_reduces m d
  choose E rE gE using fun a => exists_reduces (me a) d
  replace sum (x) : ∑ a, E a x = x := sub_eq_zero.1 <| congrFun (((Reduces.sum (s := univ) fun a _ => rE a).sub .id).unique (by
    convert null sum using 2; simp)) x
  replace orth : Pairwise fun a b => ∀ x, E a (E b x) = 0 := fun a b n => congrFun (((rE a).comp (rE b)).unique (null (orth n)))
  have idem (a x) : E a (E a x) = E a x := (Fintype.sum_eq_single a fun _ n => orth n x).symm.trans (sum _)
  rw [Solves, ← mul_rk_map_red p.nonneg, Lax.map_prod, ← graph, rk_map_graph_prod, (red V).rk_eq]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) p.pos.le
  have each (a) : rk (E a).range * s ≤ rk ((E a).range ⊓ F.preimage (red V Z)) := by
    obtain ⟨S, g, l, m, h⟩ := h a
    have on : RedOn V ∅ (E a).range := (RedOn V ∅).relImage (show RedOn V ∅ (E a).graph from gE a ▸ On.redOn (o a)) (GaussianFoundations.Class.top _)
    have := rk_nonneg (E a).range
    grw [l, ← rk_inf_pow_red on (Q := S) (by simp)]
    refine rk_mono fun x k => ⟨k.1, Lin.Map.mem_preimage.2 ?_⟩
    have := ((r.comp (rE a)).sub (null m)).mapsTo h x (by simpa using k.2)
    obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 k.1
    simpa [idem] using this
  have top : univ.sup (fun a => (E a).range) = ⊤ := top_unique fun x _ => sum x ▸ sum_mem fun a m =>
    le_sup (f := fun a => (E a).range) m (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)
  have l := sum_le_sum (s := univ) fun a _ => each a
  rw [← sum_mul, ← rk_sup_of_orthogonal orth idem fun _ => le_rfl, ← rk_sup_of_orthogonal orth idem fun _ => inf_le_left, top] at l
  simpa using l.trans (rk_mono (Finset.sup_le fun _ _ => inf_le_right))

end SteinbergForms.Theta.Many
