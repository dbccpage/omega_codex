import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.ThinStems
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι a b : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] {U W : Set Site}

section
variable {Ω : Lin} [Tensor Ω]

omit [Tensor Ω] in
theorem left_inf (n : Type) [Finite n] (A B : Ω.Sub b) : (A ⊓ B).left n = A.left n ⊓ B.left n := by ext; simp [forall_and]

omit [Tensor Ω] in
theorem left_pow (n : Type) [Finite n] (N : Ω.Sub Unit) : (N.pow b).left n = N.pow _ := by ext; simpa using forall_comm

theorem excess_left₃ (n : Type) [Finite n] (A B : Ω.Sub b) : exc (A.left n) (B.left n) = Nat.card n * exc A B := by
  rw [excess_eq_rank_sub_rank_inf₂, ← left_inf, rk_left, rk_left, excess_eq_rank_sub_rank_inf₂]; ring

theorem exists_hall [Complete Ω] {k : SubField Ω} {B : Ω.Sub b} {T D : Ω.Sub Unit} {ρ ε : ℝ} (r : k.Rich) (cb : k B) (ct : k T) (cd : k D) (u : U.Countable)
    (w : W.Countable) (d : Disjoint U W) (ot : On U T) (ob : On W B) (z : 0 ≤ ρ) (p : 0 < ε) :
    ∃ Y ≤ B, k Y ∧ On Uᶜ Y ∧ rk Y ≤ ρ ∧ ∃ X ≤ T, k X ∧ On Wᶜ X ∧ ρ * exc T X + exc (B ⊓ X.pow b) (D.pow b) ≤ exc (Y ⊓ T.pow b) (D.pow b) + ε := by
  rcases le_or_gt (rk B) ρ with l | l
  · exact ⟨B, le_rfl, cb, by sites, l, T, le_rfl, ct, by sites, by simpa using p.le⟩
  have n : (0 : ℝ) < Nat.card b := (z.trans_lt l).trans_le (rk_le_card B)
  have := (Nat.card_pos_iff.1 (Nat.cast_pos.1 n)).1
  obtain ⟨V, v, od⟩ := exists_on D
  obtain ⟨Φ, h, c⟩ := r.packings b
  obtain ⟨g, o⟩ := exists_on_compl ((u.union w).union v) Φ
  replace h := h.perm g; replace c := k.perm_mem g c
  generalize perm g Φ = Φ at *
  obtain ⟨S, j, s, o⟩ := On.exists_countable o
  obtain ⟨Q, Y, P, y, e, dq, hall, near⟩ := exists_isHall (J := fun _ : Unit => D) (r := ρ / Nat.card b) r (w.union s) u (k.pack c cb)
    (Class.pack _ (On.inr o) (On.inl ob)) (by positivity) (by grw [h.rk_pack (by sites), l]) (half_pos (div_pos p n)) fun _ => le_baseConstantPart cd
  obtain ⟨-, J, m, near⟩ := near ()
  obtain ⟨κ, i, q⟩ := r.exists_cancel (le_baseConstantPart k.bot) (k.packBase c) (bot_lt_iff_ne_bot.2 h.base_ne_bot) s (Class.bot _) (Class.packBase _ o)
    (((u.union w).union v).union (hall.countable.union s))
  have on : On (W ∪ S ∪ Q) (unpack Φ Y) := Class.unpack _ (by sites) hall.on_sites
  have ox := hallSub_off (S := W ∪ S) (N := pack Φ B) (r := rk Y) (X := T) (J := D) (by sites)
  refine ⟨κ.down (unpack Φ Y), by grw [h.packs.gc _ _ |>.2 hall.le, κ.down_off (by sites)], i.down k.bot (k.unpack c y), by sites [κ.on_down on], ?_,
    _, hallSub_le, hallSub_mem (k.pack c cb) ct cd, On.mono ox (by simp), ?_⟩
  · rw [κ.rk_down_of_le (by sites) (by simp) (h.packs.unpack_le _), h.packs.rk_unpack, e, h.rk_base]; simp [rk_bot, -Nat.card_eq_fintype_card, n.ne']
  have := hall.near (X := T) (by sites) m D
  rw [hallRank, ← excess_of_ge₂ hallSub_le] at this
  generalize hallSub _ _ _ T D = X at *
  have e₁ : exc (X ⊓ (pack Φ B).pow Unit) D = exc (B ⊓ X.pow b) (D.pow b) / Nat.card b := by
    rw [← h.excess_pack_eq_div_card (by sites) (by sites), h.packs.pack_inf_pow (by sites), h.packs.pack_pow (by sites), inf_comm]; simp
  have e₂ : exc (T ⊓ Y.pow Unit) D = exc (unpack Φ Y ⊓ T.pow b) (D.pow b) := by
    rw [← h.packs.unpack_inf_pow (by sites), ← excess_inf_eq_of_le₂ (h.packs.unpack_le _), ← h.packs.unpack_pack, h.packs.exc_unpack_unpack, h.packs.pack_pow (by sites),
      inf_comm]; simp
  rw [← κ.down_inf_off (by sites) (by simp), κ.excess_down_left_eq_div (by sites) (by sites), inf_eq_left.2 (inf_le_of_left_le (h.packs.unpack_le _)), h.rk_base]
  grw [e₁, e₂, e, rk_le_one, near] at this
  simp only [pow_bot, sup_bot_eq, rk_bot, sub_zero, div_inv_eq_mul]
  field_simp at this; linarith

end

namespace Stage.Root
variable {X : Stage G ι}

theorem spans (M T : X.Root) {f : Matrix a b (Op X.Big)} (m : ∀ p q, X.field (f p q).graph) : ∃ t : X.Star ι, t.width = M.width ∧
    (∀ p q, On t.pad.sitesᶜ (f p q).graph) ∧ ∃ (r : ℕ) (h : Matrix b (Fin r) (Op X.Big)), f * h = 0 ∧ (∀ p q, h p q ∈ forms t.pad.ev t.pad.space) ∧
      M.size (mat f).ker ≤ T.len h := by
  obtain ⟨U, u, -, g, e, k⟩ := exists_reps (f := fun _ : Unit => f) (fun _ => m) (by simp) Set.countable_empty
  obtain rfl := congrFun e ()
  replace k (i p q) := (k () i p q).2
  clear m e; generalize g () = f at k
  wlog dm : Disjoint M.sites U generalizing M
  · obtain ⟨g, d⟩ := M.exists_move u
    simpa only [size_move] using! this _ d
  wlog dt : Disjoint T.sites (M.sites ∪ U) generalizing T
  · obtain ⟨g, d⟩ := T.exists_move (M.countable.union u)
    simpa only [len_move] using this _ d
  have oa (i) : On U (mat (f i)).ker := (hasMap_mat (k i)).preimage (Class.bot _)
  have pos (i : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := i)
  obtain ⟨β, ⟨j, see⟩, t, of, d⟩ := Star.exists_of M ((M.eventually_off u dm oa).and (X.eventually_thin.1 (.of_forall fun i =>
    (tendsto_pi.2 fun j => Cell.tendsto_star_thin.comp (tendsto_eval_pi _ j)).eventually ((X.vars i).rk_le_share (T.mem i) (pos i))))) (T.countable.union u) (by sites)
  obtain ⟨B, j, e, ob⟩ := j _ T.countable dt
  have s := t.sees (R := T) (by sites)
  have V : 0 < widthVolume G T.width := prod_pos fun _ _ => G.vol_pos (T.width_pos _)
  obtain ⟨r, hr⟩ := exists_nat_ge (Nat.card b * widthVolume G M.width / widthVolume G T.width)
  choose ε z small using fun i => exists_pos_mul_lt (pos i) (t.pad.n i)
  obtain ⟨D, cd, -, eq⟩ := X.exists_const s.const
  choose W dw w ow using fun i => On.exists_countable (ob i)
  choose Y le cy oy ry Z lz cz oz hall using fun i => exists_hall (ρ := r / t.pad.n i) (X.vars i).rich (j.const i) (T.const_tuple i) (cd i) T.countable
    ((w i).union M.countable) (by sites [dw i]) (On.mono (Tuple.on_space _) (T.subset i)) (On.inl (ow i)) (by positivity) (z i)
  obtain ⟨ξ, x, g, h⟩ := Pad.exists_range (P := t.pad) (b := Fin r) (Y := fun i => (Y i).left _) T.countable fun i =>
    ⟨Class.left _ (cy i), Class.left _ (oy i), by grw [le, j.le, of.space]; intro; simp +contextual⟩
  replace k (i p q) : On t.pad.sitesᶜ (f i p q).graph := by sites [k i p q]
  refine ⟨t, of.width, fun p q => on_limOp (.of_forall (k · p q)), r, x, g.mul_eq_zero k (squeeze_zero (by simp) (fun i => by
    grw [(h i).1, le, excess_left₃, Nat.card_fin]) (of.tendsto_excess₂ j)), g.mem g.le, le_of_mul_le_mul_right ?_ T.unit_pos⟩
  rw [ker_limMat, M.size_eq (On.compl (on_ultralimit (.of_forall oa)) dm), ← e]
  refine (le_of_tendsto_of_tendsto (((of.tendsto.mul (tendsto_rk_ultralimit _ B)).mul T.tendsto_unit).sub (X.tendsto_inv.const_mul (r + 1 : ℝ))) (s.tendsto_len g) ?_).trans_eq'
    (by ring)
  filter_upwards [see, eq, t.pad.eventually_pos] with i see eq n
  have := of.pos i; have := rk_nonneg (B i)
  obtain ⟨C, cc, oc, lc, rc, ec⟩ := exists_general_off (A := (X.vars i).K (T.tuple i) (β i · |>.star)) (X.vars i).rich ((w i).union M.countable)
    ((X.vars i).le_old (Class.finsetSup _ fun j _ => (X.vars i).field_K _ (T.mem i j) _)) (cz i) (On.compl (Vars.on_K ..) (by sites [dw i, T.subset i])) (oz i)
    (exc_nonneg _ ((X.vars i).K (T.tuple i) (β i · |>.star))) (excess_le_rk₂ ..)
  have inj := (X.vars i).inf_knots (M.mem i) (fun j => by sites [M.subset i, T.subset i, (T.tuple i).subset_sites j]) cc (of.relations_eq_thinStems (T := T) i ▸ eq ▸ cd i)
    (Root.off (by sites)) (rk_eq_zero.1 (by rw [min_self, ← rc, GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at ec; exact sub_eq_self.1 ec))
  have low : rk (B i) * rk C ≤ exc (B i ⊓ (Z i).pow b) ((D i).pow b) := by
    grw [← lc, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, rk_inf_pow (Q := C) (by sites [ow i]), le_sub_self_iff, j.le, ← ShareLe.pow_inf, ← ShareLe.pow_inf, eq, of.relations_eq_thinStems, inj]; simp [rk_bot]
  have big : t.pad.n i * areas (β i) * rk (B i) ≤ r * widthVolume G T.width := by
    grw [j.le, rk_pow, Tuple.rk_space, ← (div_le_iff₀ V).1 hr, ← mul_le_of_le_one_right (a := _ * widthVolume G M.width)
      (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => (G.vol_pos (M.width_pos _)).le)) (t.le_one univ i), of.size]
    simp only [M.width_eq, widthVolume]; exact le_of_eq (by ring)
  replace see := see _ (cz i) (lz i)
  dsimp only [Function.comp, Function.eval] at see
  rw [Vars.share, bot_sup_eq, pow_unit, show areas _ = areas (β i) by simp [areas], ← rc, ← sub_sub_cancel (rk (T.tuple i).space) (rk (Z i)), ← excess_of_ge₂ (lz i),
    Tuple.rk_space] at see
  simp only [T.width_eq, ← widthVolume.eq_1] at see
  rw [(h i).2 (by grw [rk_left, ry]; simp [mul_div_cancel₀ _ n.ne', -Pad.prod_n]), ← left_pow, ← left_pow, ← left_inf, excess_left₃, Nat.card_fin]
  replace hall := mul_le_mul_of_nonneg_left ((add_le_add le_rfl low).trans (hall i)) n.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ n.ne'] at hall
  replace see := mul_le_mul_of_nonneg_left see (show 0 ≤ t.pad.n i * areas (β i) * rk (B i) by positivity)
  replace big := mul_le_mul_of_nonneg_right big (add_nonneg (exc_nonneg (T.tuple i).space (Z i)) (pos i).le)
  refine le_of_mul_le_mul_left ?_ V
  rw [← eq]
  linear_combination see + big + widthVolume G T.width * (hall + small i) + t.pad.n i * rk (B i) * widthVolume G T.width * mul_div_cancel₀ (rk C) (of.pos i).ne'

end Stage.Root
end SteinbergForms.Twigs
