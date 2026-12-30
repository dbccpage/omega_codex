import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Maps
import Gln.GaussianModel.MaassForms.AdicConstants.BoundedMatrices

namespace SteinbergRankThree.Coordinates.Many.Thick.Liouville
open GaussianFoundations Lin.Sub Maass.Adic

section
variable {L : Lin} [Tensor L] {f : L.Map Unit Unit} {X Y : L.Sub Unit} {T : Set Site}

theorem mem_of_on (h : (On T).HasMap f) (o : On Tᶜ X) {x} (m : x ∈ X) : f x ∈ X :=
  ((image_of_indep (On.indep_compl h o)).le (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)).2

theorem excess_preimage_eq_rk_range_mul (h : (On T).HasMap f) (x : On Tᶜ X) (y : On Tᶜ Y) : exc (f.preimage X) (f.preimage Y) = rk f.range * exc X Y := by
  have e {X : L.Sub Unit} (o : On Tᶜ X) : rk (f.preimage X) = 1 - rk f.range * (1 - rk X) := by
    rw [f.rk_preimage, excess_eq_rank_sub_rank_inf₂, (On.indep_compl (h.image (Class.top _)) o).rk_inf]; simp; ring
  rw [excess_eq_rank_sub_rank_inf₂, ← f.preimage_inf, e x, e ((On _).inf x y), excess_eq_rank_sub_rank_inf₂]; ring

theorem excess_inter_le_sum₂ {α : Type} [Fintype α] (X Y : α → L.Sub Unit) : exc (inter X) (inter Y) ≤ ∑ a, exc (X a) (Y a) := by
  have e (X : α → L.Sub Unit) : inter X = Finset.univ.inf X := by ext; simp
  rw [e, e]
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s n ih => rw [Finset.inf_cons, Finset.inf_cons, Finset.sum_cons]; grw [excess_inf_inf, ih]

theorem le_rk_of_blocks {S γ : Type} [Fintype S] [Fintype γ] {e b : L.Map Unit Unit} {p : S → L.Map Unit Unit} {q : γ → L.Map Unit Unit}
    {X : γ → L.Sub Unit} {Y : S → L.Sub Unit} (cl : S → γ) (hb : (On T).HasMap b) (hp : ∀ s, (On T).HasMap (p s)) (hq : ∀ a, (On T).HasMap (q a))
    (hX : ∀ a, On Tᶜ (X a)) (hY : ∀ s, On Tᶜ (Y s)) (h : ∀ s x, e x = 0 → p s (f x) = p s (b (q (cl s) x))) :
    1 - rk e.range - ∑ a, rk (q a).range * (1 - rk (X a)) - ∑ s, rk (p s).range * exc (X (cl s)) (Y s) ≤
      rk (f.preimage (inter fun s => (p s).preimage (Y s))) := by
  have l : e.ker ⊓ inter (fun a => (q a).preimage (X a)) ≤ f.preimage (inter fun s => (p s).preimage (X (cl s))) := fun x m => by
    simp only [mem_inf, mem_inter, Lin.Map.mem_preimage, mem_bot] at m ⊢
    exact fun s => h s x m.1 ▸ mem_of_on (hp s) (hX _) (mem_of_on hb (hX _) (m.2 _))
  have h₁ := (f.excess_preimage_le₄ _ _).trans (excess_inter_le_sum₂ (fun s => (p s).preimage (X (cl s))) fun s => (p s).preimage (Y s))
  have h₂ := excess_inter_le_sum₂ (fun a => (q a).preimage ⊤) fun a => (q a).preimage (X a)
  simp only [excess_preimage_eq_rk_range_mul (hp _) (hX _) (hY _)] at h₁
  simp only [excess_preimage_eq_rk_range_mul (hq _) (Class.top _) (hX _)] at h₂
  rw [show inter (fun a => (q a).preimage ⊤) = ⊤ by ext; simp] at h₂
  have t (X : L.Sub Unit) : exc ⊤ X = 1 - rk X := by simp [excess_of_ge₂ le_top]
  have h₃ := (excess_mono₃ le_rfl l).trans (excess_inf_le₂ ⊤ _ _)
  have h₄ := e.rk_ker_add_range
  simp only [t, Nat.card_unique, Nat.cast_one] at h₂ h₃ h₄
  linarith [rk_le_rk_add_excess (f.preimage (inter fun s => (p s).preimage (X (cl s)))) (f.preimage (inter fun s => (p s).preimage (Y s)))]

end

variable {L : Lin} [World L] {f g : L.Map Unit Unit} {U V : L.Div} {Z : L.Sub Unit}

theorem rk_map_graph_prod : rk ((f.graph.prod Z).map (Mat.snd.comp .fst + .snd)) = 1 + rk Z - rk (f.preimage Z) := by
  have : (f.graph.prod Z).map (Mat.snd.comp .fst + .snd) = f.range ⊔ Z := by
    ext y; simp only [mem_map, mem_sup, Lin.Map.mem_image, mem_prod, Lin.Map.mem_graph]
    refine ⟨fun ⟨x, m, e⟩ => ⟨_, ⟨_, trivial, m.1⟩, _, m.2, by simpa using e⟩, ?_⟩
    rintro ⟨_, ⟨x, -, rfl⟩, z, m, rfl⟩; exact ⟨Sum.elim (Sum.elim x (f x)) z, ⟨rfl, m⟩, by simp⟩
  rw [this, f.rk_preimage, excess_eq_rank_sub_rank_inf₂, Nat.card_unique]; push_cast; linarith [rk_sup_add_inf f.range Z]

def Agree (V : L.Div) (f g : L.Map Unit Unit) : Prop := ∃ U, U ⊓ V = 0 ∧ (f.Mor 0 fun _ => U) ∧ (f - g).Mor 0 fun _ => U - V

theorem Agree.red_graph (h : Agree V f g) (p : PosDiv V) : red V f.graph = red V g.graph := by
  obtain ⟨U, d, m, n⟩ := h
  have u : 0 ≤ U := d ▸ inf_le_left
  have r := m.reduces d (by simpa) fun _ => le_rfl
  have s := r.sub (n.reduces_zero d (by simpa) (fun _ => le_rfl) p)
  ext x
  simpa [Lin.Sub.Rel] using (r.rel_iff (fun _ _ => Lin.Map.rel_graph) (x ∘ .inl) (x ∘ .inr)).trans
    (Iff.trans (by simp) (s.rel_iff (R := g.graph) (by simp) (x ∘ .inl) (x ∘ .inr)).symm)

theorem liouville {β : Type} {s : Finset β} {V : β → L.Div} (p : ∀ a ∈ s, PosDiv (V a)) (d : (s : Set β).Pairwise fun a b => V a ⊓ V b = 0)
    (b : Bdl f.graph) (n : Neutral Z) {r : ℝ} (h : ∀ a ∈ s, ∃ g, Agree (V a) f g ∧ r ≤ rk (g.preimage Z)) :
    (r - rk (f.preimage Z)) * ∑ a ∈ s, ddeg (V a) ≤ ht f.graph := by
  let φ : Mat ((Unit ⊕ Unit) ⊕ Unit) Unit := Mat.snd.comp .fst + .snd
  have B : Bdl (f.graph.prod Z) := Bdl.prod b n.1
  have l := lenAt_liouville φ (∑ a ∈ s, V a) B
  have k : ∑ a ∈ s, lenAt (V a) φ (f.graph.prod Z) ≤ ∑ a ∈ s, ddeg (V a) * (1 + rk Z - r) := Finset.sum_le_sum fun a m => by
    obtain ⟨g, e, l⟩ := h a m
    have := (p a m).pos
    rw [← mul_rk_map_red (p a m).nonneg, Lax.map_prod, e.red_graph (p a m), ← Lax.map_prod, mul_rk_map_red (p a m).nonneg]
    grw [lenAt_le _ _ (p a m).nonneg, rk_map_graph_prod, l]
  rw [lenAt_sum _ _ (fun a m => (p a m).nonneg) d, rk_map_graph_prod, Degrees.ht_prod b n.1, n.2, map_sum] at l
  rw [← Finset.sum_mul] at k
  linarith [Degrees.ht_nonneg (Bdl.map (f := φ) B), Degrees.ht_nonneg (Bdl.inf B (Bdl.comap (f := φ) Bdl.bot))]

end SteinbergRankThree.Coordinates.Many.Thick.Liouville
