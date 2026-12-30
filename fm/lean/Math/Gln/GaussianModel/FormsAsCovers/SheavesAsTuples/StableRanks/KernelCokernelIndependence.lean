import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.RankRules

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Stable

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M M' N : Mod k} {j : SitedFieldEmbedding k L} {P P' : L.Sub Unit}
  {f f' : Op k} {S : Set Site}

namespace Stable
variable {x x' y : Op L}

theorem column_bounds (c : Commute x x') (d : Commute y x') :
    1 - rk (x.ker ⊓ x'.ker) ∈ Set.Icc (‖x * y * x‖ + ‖x'‖ - ‖x * x'‖) (‖x‖ + ‖x'‖ - ‖x * x'‖) := by
  constructor
  · have a := exc_img_eq_exc_pre x (y * x).range ⊥
    rw [pre_bot, excess_bot₂, img_range, ← mul_assoc, exc] at a
    have b := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl (exc_img_img_le x' ⊤ ((y * x).range ⊔ x.ker)))
    rw [img_sup, excess_of_ge₂ le_top, img_range, d.symm.left_comm, ← c.eq] at b
    have := rk_sup_le (y * (x * x')).range (img x' x.ker)
    rw [rk_img] at this; simp at a b this; linarith [rank_mul_le_right y (x * x')]
  · have l (x x' : Op L) : x.ker ≤ (x' * x).ker := fun _ => by simp +contextual
    have := rk_mono (sup_le (c.eq ▸ l x x') (l x' x)); have e := rk_sup_add_inf x.ker x'.ker
    simp only [Op.rk_ker] at this e; linarith

theorem row_bounds (c : Commute x x') (d : Commute y x') :
    rk (x.range ⊔ x'.range) ∈ Set.Icc (‖x * y * x‖ + ‖x'‖ - ‖x * x'‖) (‖x‖ + ‖x'‖ - ‖x * x'‖) := by
  constructor
  · have := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl (exc_img_img_le (x * y) x.range x'.range))
    simp only [img_range, exc, Op.rk_range, d.right_comm] at this; linarith [rank_mul_le_left (x * x') y]
  · have := rk_mono (le_inf Op.range_mul_le (c.eq ▸ Op.range_mul_le : (x * x').range ≤ x'.range)); have e := rk_sup_add_inf x.range x'.range
    simp only [Op.rk_range] at this e; linarith

variable {E : Bool → Bool → Op L} (u : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (o : ∀ i j, Lies Sᶜ (E i j)) (l : Lies S x)
  (l' : Lies S x')
include u o l l'

theorem norm_column : ‖E false false * x + E true false * x'‖ = ‖E false false‖ * (1 - rk (x.ker ⊓ x'.ker)) := by
  have k : On S (x.ker ⊓ x'.ker) := by have := Op.lies_iff.1 l; have := Op.lies_iff.1 l'; unfold Op.ker; in_class
  have c {x : Op L} (l : Lies S x) v : x (E false false v) = E false false (x v) := congr($((Apart.commute ⟨S, l, o ..⟩).eq) v)
  have u i j k l v : E i j (E k l v) = if j = k then E i l v else 0 := by rw [← Op.mul_apply, u]; split <;> rfl
  have e : (E false false * x + E true false * x').ker = pre (E false false) (x.ker ⊓ x'.ker) := by
    ext v; simp only [mem_pre, mem_inf, Op.mem_ker, c l, c l']
    exact ⟨fun h => ⟨by simpa [u] using congrArg (E false false) h, by simpa [u] using congrArg (E false true) h⟩,
      fun h => by simpa [u, h.1] using congrArg (E true false) h.2⟩
  have := exc_img_eq_exc_pre (E false false) ⊤ (x.ker ⊓ x'.ker)
  rw [← e, excess_of_ge₂ le_top, excess_eq_rank_sub_rank_inf₂, inf_comm, Stable.rk_inf k (on_img (o ..) (Class.top _))] at this
  simp at this; linarith

theorem norm_row : ‖E false false * x + E false true * x'‖ = ‖E false false‖ * rk (x.range ⊔ x'.range) := by
  have k : On S (x.range ⊔ x'.range) := by have := Op.lies_iff.1 l; have := Op.lies_iff.1 l'; unfold Op.range; in_class
  have c {x : Op L} (l : Lies S x) i j a := (Apart.commute ⟨S, l, o i j⟩).right_comm a
  rw [← rk_img_off k (o ..), img_sup, img_range, img_range, ← Op.rk_range]
  refine congrArg rk (le_antisymm (Op.range_add_le.trans (sup_le_sup_left ?_ _)) (sup_le ?_ ?_))
  · simpa [c l', u] using Op.range_mul_le (x := E false false * x') (y := E false true)
  · simpa [add_mul, c l, c l', u] using Op.range_mul_le (x := E false false * x + E false true * x') (y := E false false)
  · simpa [add_mul, c l, c l', u] using Op.range_mul_le (x := E false false * x + E false true * x') (y := E true false)

end Stable

namespace Mod.IsSub
variable (h : M.IsSub j P) (h' : M'.IsSub j P') (e : N.ring = M.ring ⊓ M'.ring) (s : M.sites ⊆ S) (s' : M'.sites ⊆ Sᶜ) (m : f ∈ M.ring)
  (m' : f' ∈ M'.ring) (l : Lies S f) (l' : Lies Sᶜ f')
include h h' e s s' m m' l l'

theorem exists_split {T : Set Site} (t : T.Countable) (d : M.sites ∪ M'.sites ⊆ Tᶜ) (o : Lies Tᶜ f) (o' : Lies Tᶜ f') {a b : Op k} (la : Lies T a)
    (lb : Lies T b) {ε : ℝ} (pos : 0 < ε) : ∃ x x' y : Op L, Lies Tᶜ x ∧ Lies Tᶜ x' ∧ Commute x x' ∧ Commute y x' ∧
      |‖up j a * x + up j b * x'‖ - N.rank j (P ⊓ P') (a * f + b * f')| ≤ ε ∧
      ∀ r ∈ Set.Icc (‖x * y * x‖ + ‖x'‖ - ‖x * x'‖) (‖x‖ + ‖x'‖ - ‖x * x'‖),
        |r - (M.rank j P f * rk P' + rk P * M'.rank j P' f' - M.rank j P f * M'.rank j P' f')| ≤ 3 * ε := by
  classical
  obtain ⟨N', e', sites, H⟩ := h.inf_of_ring h'
  rw [show N.rank j = N'.rank j by unfold rank; rw [e, e']]
  have sub := Set.subset_compl_comm.1 s'; have sub' := Set.compl_subset_compl.2 s
  have n : f ∈ N'.ring := e' ▸ ⟨m, M'.mem_of_lies (l.mono sub)⟩
  have n' : f' ∈ N'.ring := e' ▸ ⟨M.mem_of_lies (l'.mono sub'), m'⟩
  have off {a} (l : Lies T a) : a ∈ N'.ring := N'.mem_of_lies (l.mono (sites ▸ Set.subset_compl_comm.1 d))
  obtain ⟨G, lies, -, near⟩ := H.exists_fine (F := {f, f', f * f', a * f + b * f'})
    (by simpa using ⟨n, n', mul_mem n n', add_mem (mul_mem (off la) n) (mul_mem (off lb) n')⟩) pos t
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at near
  have r' := h'.rank_inf h (e'.trans (inf_comm ..)) (s'.trans sub') m' (l'.mono sub')
  rw [inf_comm] at r'
  rw [h.rank_inf h' e' (s.trans sub) m (l.mono sub), h.rank_mul h' e' s s' m m' l l', r'] at near
  have lies i : Lies Tᶜ (G.e i) := (lies i).mono (by simpa [sites] using d)
  have lg {f} (o : Lies Tᶜ f) : Lies Tᶜ (G.gr (up j f)) :=
    (lying _ _).sum_mem fun i _ => mul_mem (mul_mem (lies i) ((up j).lies_iff.2 o)) (lies i)
  have mul {a b} (m : a ∈ N'.ring) (n : b ∈ N'.ring) : G.gr (up j (a * b)) = G.gr (up j a) * G.gr (up j b) := by
    rw [map_mul, G.gr_mul ⟨a, m, rfl⟩ ⟨b, n, rfl⟩]
  have const {a} (l : Lies T a) f : G.gr (up j (a * f)) = up j a * G.gr (up j f) := by
    simp only [Grading.gr, map_mul, Finset.mul_sum, ← mul_assoc, fun i => (Apart.commute ⟨T, (up j).lies_iff.2 l, lies i⟩).eq]
  obtain ⟨U, in', u, lu⟩ := l'.exists_countable
  have in' := Set.subset_compl_comm.1 (Set.union_subset s' in')
  obtain ⟨γ, g, lγ, le⟩ := h.exists_pow m (M'.countable.union u) (s.trans in') (l.mono in') (2 * G.n) pos
  have g : γ ∈ N'.ring := e' ▸ ⟨g, M'.mem_of_lies (lγ.mono (by simp))⟩
  have low := G.rk_mul_pow_le (fun _ => G.keeps_step ⟨γ, g, rfl⟩) ⟨_, mul_mem (mul_mem n g) n, rfl⟩ le_rfl
  have y := (up j).lies_iff.2 (pow_mem ((lying _ _).mul_mem lγ (l.mono in')) (2 * G.n))
  have p := On.mono h.lies (s.trans in')
  have p' : On (M'.sites ∪ U)ᶜᶜ P' := On.mono h'.lies (by rw [compl_compl]; simp)
  rw [← map_mul, ← map_pow, show γ * (f * γ * f) = (γ * f) ^ 2 by simp [sq, mul_assoc], ← pow_mul, img_inf y p p', Stable.rk_inf (on_img y p) p',
    mul (mul_mem n g) n, mul n g] at low
  rw [mul n n', map_add, G.gr_add, const la, const lb] at near
  refine ⟨_, _, G.gr (up j γ), lg o, lg o', ?_, ?_, near.2.2.2, fun r b => ?_⟩
  · rw [commute_iff_eq, ← mul n n', ← mul n' n, (Apart.commute ⟨S, l, l'⟩).eq]
  · rw [commute_iff_eq, ← mul g n', ← mul n' g, (Apart.commute ⟨_, lu.mono Set.subset_union_right, lγ⟩).eq]
  simp only [abs_le] at near ⊢
  constructor <;> linarith [b.1, b.2, mul_le_mul_of_nonneg_right le (rk_nonneg P'), mul_le_of_le_one_right pos.le (rk_le_one P')]

variable {E : Bool → Bool → Op k} (u : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (one : ∑ i, E i i = 1)
  (o : ∀ i j, Lies (M.sites ∪ M'.sites)ᶜ (E i j)) (a : ∀ i j, E i j ⫫ f) (a' : ∀ i j, E i j ⫫ f')
include u one o a a'

theorem rank_col_and_row : let r := (M.rank j P f * rk P' + rk P * M'.rank j P' f' - M.rank j P f * M'.rank j P' f') / 2
    N.rank j (P ⊓ P') (E false false * f + E true false * f') = r ∧ N.rank j (P ⊓ P') (E false false * f + E false true * f') = r := by
  obtain ⟨T, t, lf, lE⟩ := (pi_apart.2 fun i => pi_apart.2 fun j => apart_prod.2 ⟨a i j, a' i j⟩).symm.exists_countable
  have lE i j := ((lE.apply i).apply j).inter (o i j)
  obtain ⟨lf, lf'⟩ := lies_prod.1 (lf.mono (Set.compl_subset_compl.2 (Set.inter_subset_left (t := (M.sites ∪ M'.sites)ᶜ))))
  have H i j' {ε : ℝ} (pos : 0 < ε) := h.exists_split h' e s s' m m' l l' (T := T ∩ (M.sites ∪ M'.sites)ᶜ) (t.mono Set.inter_subset_left)
    (fun _ m n => n.2 m) lf lf' (lE false false) (lE i j') (ε := ε / 3) (by positivity)
  have le i j : ‖E i i‖ ≤ ‖E j j‖ := by simpa [u] using rank_mul_le_mid (E i j) (E j j) (E j i)
  have half : ‖up j (E false false)‖ = 2⁻¹ := by
    have := rank_one_sub (e := E false false) (by simp [u])
    rw [← one] at this; simp at this ⊢; linarith [le true false, le false true]
  have u' a b c d : up j (E a b) * up j (E c d) = if b = c then up j (E a d) else 0 := by rw [← map_mul, u]; split <;> simp
  constructor <;> refine eq_of_forall_dist_le fun ε pos => ?_
  · obtain ⟨x, x', y, lx, lx', c, d, p, q⟩ := H true false pos
    rw [norm_column u' (fun _ _ => by simpa only [compl_compl, OpHom.lies_iff] using lE ..) lx lx', half] at p
    have q := q _ (column_bounds c d); simp only [Real.dist_eq, abs_le] at p q ⊢; constructor <;> linarith
  · obtain ⟨x, x', y, lx, lx', c, d, p, q⟩ := H false true pos
    rw [norm_row u' (fun _ _ => by simpa only [compl_compl, OpHom.lies_iff] using lE ..) lx lx', half] at p
    have q := q _ (row_bounds c d); simp only [Real.dist_eq, abs_le] at p q ⊢; constructor <;> linarith

theorem rank_col : N.rank j (P ⊓ P') (E false false * f + E true false * f') =
    (M.rank j P f * rk P' + rk P * M'.rank j P' f' - M.rank j P f * M'.rank j P' f') / 2 := (h.rank_col_and_row h' e s s' m m' l l' u one o a a').1

theorem rank_row : N.rank j (P ⊓ P') (E false false * f + E false true * f') =
    (M.rank j P f * rk P' + rk P * M'.rank j P' f' - M.rank j P f * M'.rank j P' f') / 2 := (h.rank_col_and_row h' e s s' m m' l l' u one o a a').2

end Mod.IsSub
end FormsAsCovers.Tuples
