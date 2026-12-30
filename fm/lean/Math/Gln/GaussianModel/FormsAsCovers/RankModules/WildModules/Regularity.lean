import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.Defs
import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.Main
import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.Main

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open FormsAsCovers.Tuples.Stable (box mem_box exc_img_eq_exc_pre exc_img_img_le)
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k N L : Lin} [Tensor k] [Complete k] [Products k] [Sited N] [Tensor L] [Complete L] [Products L] {ι : Type} {T B : Set Site}

theorem smul_map (j : SitedFieldEmbedding k N) (g : Laurent.Sym) (a : Op k) : g • a.map j.toHom = (g • a).map j.toHom := Op.graph_inj.1 (by simp)

theorem irregularity_le {d : Op N} (z : d * d = 0) (A B) : irregularity d A B ≤ irregularity d ⊥ A + irregularity d ⊥ B := by
  have : img d B ≤ d.ker := by rw [← pre_bot, ← img_le_iff, ← img_mul, z, img_zero]
  have a := rk_mono (le_inf (inf_le_right (b := A)) (inf_le_left.trans this))
  have b := rk_img (a := d) (X := A)
  simp only [irregularity, excess_bot₂]; rw [excess_eq_rank_sub_rank_inf₂] at b ⊢; linarith [rk_bot (α := N.Sub Unit)]

namespace Kron
variable {M : Kron k ι} {j : SitedFieldEmbedding k N} {X X' Z : N.Sub Unit} {Y : k.Sub Unit} {g : Laurent.Sym} {a : Op k}

variable (M) in
def enlarge (c : T.Countable) (c' : B.Countable) (d : Disjoint (M.sites ∪ T) (M.spare ∪ B)) : Kron k ι :=
  have o {a} (m : a ∈ own M.toMod) : a ∈ own (M.pad c) := ⟨⟨m.1, Lies.mono m.2 Set.subset_union_left⟩, Lies.mono m.2 Set.subset_union_left⟩
  { M with
    toMod := M.pad c
    spare := M.spare ∪ B
    spare_countable := M.spare_countable.union c'
    disjoint := d
    letter_mem i := ⟨M.letter_mem i, (M.letter_lies i).mono
      (Set.union_subset_union_right _ (d.mono Set.subset_union_right Set.subset_union_left).subset_compl_left)⟩
    letter_lies i := (M.letter_lies i).mono (Set.union_subset_union Set.subset_union_left Set.subset_union_left)
    p_mem := o M.p_mem
    q_mem := o M.q_mem }

theorem Rational.of_enlarge {c : T.Countable} {c' : B.Countable} {d} (h : (M.enlarge c c' d).Rational Y) : M.Rational Y :=
  ⟨h.1.mono fun _ m => ⟨m.1.1, Lies.mono m.2 (Set.compl_subset_compl.2 Set.subset_union_left)⟩,
    fun m => h.2 ⟨⟨m.1, Lies.mono m.2 Set.subset_union_left⟩, Lies.mono m.2 Set.subset_union_left⟩⟩

theorem Rational.moved (h : M.Rational Y) (f : ∀ s ∈ M.sites ∪ M.spare, g s = s) : M.Rational (perm g Y) :=
  ⟨definable_copy h.1 fun _ m => ⟨shared_ring _ (fun s m => f s (.inl m)) _ m.1, lies_copy_compl m.2 fun s m => f s (.inr m)⟩,
    fun m => Lies.fixed m.2 (fun s m => f s (.inl m)) ▸ (h.2 m).smul g⟩

theorem growth_moved (f : ∀ s ∈ M.sites ∪ M.spare, g s = s) (X) : M.growth j (perm g X) = M.growth j X := by
  have e {a} (m : a ∈ own M.toMod) : rk (img (a.map j.toHom) (perm g X)) = rk (img (a.map j.toHom) X) := by
    rw [← (perm g).rk_eq (img _ X), ← img_smul, smul_map, Lies.fixed m.2 fun s m => f s (.inl m)]
  rw [growth, growth, e M.p_mem, e M.q_mem]

variable (M j) in
theorem tilt_eq_growth' (i : SitedFieldEmbedding k L) (Y) : M.tilt i (i Y) = M.growth j (j Y) := by simp only [tilt, growth, img_up, img_map, Emb.rk_eq]

namespace IsWild

theorem lattice : M.IsWild j X → M.IsWild j X' → M.IsWild j (X ⊓ X') ∧ M.IsWild j (X ⊔ X') := by
  rintro ⟨T, c, d, o, k⟩ ⟨T', c', d', o', k'⟩
  replace o : On (M.sites ∪ (T ∪ T')) X := On.mono o (by grind)
  replace o' : On (M.sites ∪ (T ∪ T')) X' := On.mono o' (by grind)
  replace k a (m : a ∈ off M.ring (T ∪ T')) := k a ⟨m.1, Lies.mono m.2 (by grind)⟩
  replace k' a (m : a ∈ off M.ring (T ∪ T')) := k' a ⟨m.1, Lies.mono m.2 (by grind)⟩
  exact ⟨⟨_, c.union c', d.union_right d', by in_class, fun a m => (k a m).inf (k' a m)⟩,
    _, c.union c', d.union_right d', by in_class, fun a m => (k a m).sup (k' a m)⟩

theorem inf (h : M.IsWild j X) (k : M.IsWild j X') : M.IsWild j (X ⊓ X') := (h.lattice k).1

theorem sup (h : M.IsWild j X) (k : M.IsWild j X') : M.IsWild j (X ⊔ X') := (h.lattice k).2

theorem value (acts : Acts j) (o : On (M.sites ∪ M.spare)ᶜ Z) : M.IsWild j Z :=
  let ⟨T, l, c, o⟩ := On.exists_countable o
  ⟨T, c, Set.subset_compl_iff_disjoint_left.1 l, On.inr o, fun _ m => acts.keeps o m.2⟩

theorem keeps (h : M.IsWild j X) (m : a ∈ M.ring) (l : Lies (M.sites ∪ M.spare) a) : Keeps (a.map j.toHom) X :=
  let ⟨_, _, d, _, k⟩ := h; k a ⟨m, l.mono d.subset_compl_right⟩

theorem moved (f : ∀ s ∈ M.sites ∪ M.spare, g s = s) : M.IsWild j X → M.IsWild j (perm g X) := by
  rintro ⟨T, c, d, o, k⟩
  refine ⟨_, c.image g, Site.image_of_fix f ▸ (Set.disjoint_image_iff g.injective).2 d, On.copy o fun s m => f s (.inl m), fun a m => ?_⟩
  simpa [smul_map] using (k (g⁻¹ • a) ⟨shared_ring _ (fun s m => Equiv.Perm.inv_eq_iff_eq.2 (f s (.inl m)).symm) _ m.1,
    (Lies.image m.2 g⁻¹).mono (by rintro _ ⟨s, n, rfl⟩ m; exact n ⟨_, m, by simp⟩)⟩).smul g

theorem rational (c : T.Countable) (d : Disjoint (M.sites ∪ M.spare) T) (o : On (M.sites ∪ T) Y) (k : ∀ a ∈ off M.ring T, Keeps a Y) :
    M.IsWild j (j Y) := ⟨T, c, d, j.on o, fun a m => (k a m).map _⟩

variable {j : SitedFieldEmbedding k L} {X Z : L.Sub Unit} {d : Op k} {C γ : ℝ} (m : d ∈ M.ring) (l : Lies (M.sites ∪ M.spare) d)
  (pure : ∀ Y, M.Rational Y → irregularity d ⊥ Y ≤ C * (M.tilt j (j Y) + γ))
include m l pure

theorem irregularity_le : M.IsWild j X → irregularity (up j d) ⊥ X ≤ C * (M.tilt j X + γ) := by
  rintro ⟨T, c, apart, o, k⟩
  have := M.disjoint
  let M' := M.enlarge c Set.countable_empty (by grind)
  obtain ⟨w, i, new⟩ := Site.exists_new ℕ (M'.countable.union M'.spare_countable)
  have far : Disjoint ((M.sites ∪ T) ∪ (M.spare ∪ ∅)) (Set.range w) := Set.disjoint_right.2 (Set.forall_mem_range.2 new)
  obtain ⟨Y, s⟩ := exists_shadow (M := M') (j := j) ⟨o, fun m => k _ ⟨m.1, Lies.mono m.2 (by grind)⟩⟩ (Set.countable_range w)
    (Set.infinite_range_of_injective i) far
  refine le_trans ?_ ((pure Y s.toRational.of_enlarge).trans_eq (congrArg (fun x => C * (x + γ)) s.tilt_eq))
  have := s.le (.pre (a := d) ⟨⟨m, l.mono (by grind)⟩, l.mono (by grind)⟩ .bot)
  rw [pre_bot, ← Op.ker_map] at this
  simp only [irregularity, excess_bot₂, rk_img]; simp only [excess_eq_rank_sub_rank_inf₂, s.rk_eq, rk_bot]
  linarith [show rk (X ⊓ (up j d).ker) ≤ _ from this]

theorem irregularity_le_mul (h : M.IsWild j X) (o : On (M.sites ∪ M.spare)ᶜ Z) (le : X ≤ Z) :
    irregularity (up j d) ⊥ X ≤ C * (M.tilt j X + γ * rk Z) := by
  have cS := M.countable.union M.spare_countable
  obtain ⟨p, i, rfl, lp⟩ := exists_idem_off cS o
  obtain ⟨W, dW, cW, lW⟩ := lp.exists_countable
  have oW : On W p.ker := Class.comap _ (Op.lies_iff.1 lW)
  let F (Y : {Y // M.IsWild j Y}) := irregularity (up j d) ⊥ Y - C * M.tilt j Y
  have bound Y : F Y ≤ C * γ := by linarith [Y.2.irregularity_le m l pure]
  have bdd : BddAbove (Set.range F) := ⟨_, Set.forall_mem_range.2 bound⟩
  have : Nonempty {Y // M.IsWild j Y} := ⟨X, h⟩
  have key : (1 - ‖p‖) * ⨆ Y, F Y ≤ (⨆ Y, F Y) - F ⟨X, h⟩ := by
    rw [Real.mul_iSup_of_nonneg (sub_nonneg.2 (rank_le_one p))]
    refine ciSup_le fun ⟨Y, y⟩ => ?_
    obtain ⟨T, c, apart, oY, -⟩ := id y
    obtain ⟨g, f, far⟩ := exists_copy cS c cW apart
    have oY : On Wᶜ (perm g Y) := On.mono (On.copy oY fun s m => f s (.inl m)) (by grind)
    have e {a : Op k} (la : Lies (M.sites ∪ M.spare) a) :
        rk (img (up j a) (X ⊔ perm g Y ⊓ p.ker)) = rk (img (up j a) X) + (1 - ‖p‖) * rk (img (up j a) Y) := by
      have la := (up j).lies_iff.2 la
      have lc : Lies Wᶜ (up j a) := la.mono (by grind)
      have z : img (up j a) X ⊓ (img (up j a) (perm g Y) ⊓ p.ker) = ⊥ := bot_unique fun v m => mem_bot.2 <| funext fun _ =>
        ((Op.mem_range_idem i).1 (keeps_of_lies o (by rwa [compl_compl]) (img_mono le m.1))).symm.trans (Op.mem_ker.1 m.2.2)
      have := rk_sup_add_inf (img (up j a) X) (img (up j a) (perm g Y) ⊓ p.ker)
      have og := Op.lies_iff.1 lc
      rw [z, rk_bot, add_zero, Indep.rk_inf ⟨Wᶜ, by unfold img; in_class, by rwa [compl_compl]⟩] at this
      rw [img_sup, Stable.img_inf lc oY (by rwa [compl_compl]), this, Op.rk_ker, ← (perm g).rk_eq (img _ Y), ← img_smul, la.fixed f, mul_comm]
    have := le_ciSup bdd ⟨_, h.sup ((y.moved f).inf (value (fun _ _ _ _ _ _ => rk_tens) (On.mono oW dW)))⟩
    have one := e (a := 1) (.of_fixed smul_one)
    simp only [_root_.map_one, img_one] at one
    generalize (⨆ Y, F Y) = s at this ⊢
    simp only [F, irregularity, tilt, excess_bot₂, rk_bot, one, e l, e (Lies.mono M.p_mem.2 Set.subset_union_left),
      e (Lies.mono M.q_mem.2 Set.subset_union_left)] at this ⊢
    linarith
  rw [Op.rk_range]; linarith [mul_le_mul_of_nonneg_left (ciSup_le bound) (norm_nonneg p)]

end IsWild
end Kron
end FormsAsCovers.Labels
