import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.Basic
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.MengerRankBound

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset Stable

variable {k : Lin} [Tensor k] [Complete k] [Products k] {M : Mod k} {p q : Op k} {r ε : ℝ}

theorem exists_finite_shrunk (h : ∀ x ∈ M.ring, ‖q * x * p‖ ≤ r) (pos : 0 < ε) (F : Finset M.ring) :
    ∃ B C : k.Sub Unit, (∀ x ∈ F, img (q * x.1 * p) B ≤ C) ∧ 1 + rk C ≤ rk B + r + ε := by
  let a (x : F) := q * x.1.1 * p
  obtain ⟨S, s, t, l⟩ : ∃ S : Set Site, S.Countable ∧ M.sites ⊆ S ∧ Lies S (a, p) :=
    let ⟨_, s, l⟩ := exists_lies (a, p); ⟨_, M.countable.union s, Set.subset_union_left, l.mono Set.subset_union_right⟩
  obtain ⟨l, o⟩ := lies_prod.1 l
  obtain ⟨c, _, B, C, lc, -, le, H⟩ := exists_hall () s (fun _ _ => ()) (a := fun _ (x : Option F) => x.elim 0 a)
    (fun _ x => by cases x; exacts [.of_fixed smul_zero, l.apply _]) pos
  refine ⟨B (), C (), fun x m => le () (some ⟨x, m⟩), ?_⟩
  have h := h (∑ x : F, x.1.1 * c () (some x)) <| sum_mem fun x _ =>
    mul_mem x.1.2 (M.mem_of_lies ((lc ..).mono (Set.compl_subset_compl.2 t)))
  have e : q * (∑ x : F, x.1.1 * c () (some x)) * p = ∑ x : F, a x * c () (some x) := by
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun x _ => by rw [← mul_assoc]; exact ((Apart.commute ⟨S, o, lc ..⟩).right_comm _).symm
  have H := H 1 rfl
  simp only [Fintype.sum_unique, Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add, Pi.one_apply, mul_one,
    Fintype.card_unique, Nat.cast_one, ← e] at H
  linarith

theorem exists_shrunk (mp : p ∈ M.ring) (mq : q ∈ M.ring) (h : ∀ x ∈ M.ring, ‖q * x * p‖ ≤ r) (pos : 0 < ε) :
    ∃ B C : k.Sub Unit, Definable M.ring B ∧ (∀ x ∈ M.ring, img (q * x * p) B ≤ C) ∧ 1 + rk C - rk B ≤ r + ε := by
  choose B C u w using exists_finite_shrunk h (half_pos pos)
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (atTop : Filter (Finset M.ring))
  obtain ⟨n, b⟩ := exists_nat_gt (8 / ε)
  have p : 0 < n := Nat.cast_pos.1 (lt_trans (by positivity) b)
  let φ X (s : ℕ) := level (M.ring : Set (Op k)) 𝒰 X ((s : ℝ) / n)
  obtain ⟨F, H⟩ := ((sum_level (M.ring : Set (Op k)) 𝒰 B p).and (sum_level (M.ring : Set (Op k)) 𝒰 C p)).exists
  obtain ⟨s, -, le⟩ : ∃ s ∈ range n, 1 + rk (φ C s) - rk (φ B s) ≤ r + ε := by
    refine exists_le_of_sum_le ⟨0, by simpa⟩ ?_
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, φ, abs_lt] at H ⊢
    linear_combination (n : ℝ) * w F + ((div_lt_iff₀ pos).1 b).le / 2 + H.1.1.le + H.2.2.le
  refine ⟨φ B s, φ C s, (level_spec _ _ _ _).mem, fun a k => ?_, le⟩
  exact img_level _ (SetLike.mem_coe.2 (mul_mem (mul_mem mq k) mp)) <|
    Eventually.filter_mono l ((eventually_ge_atTop {⟨a, k⟩}).mono fun F b => u F ⟨a, k⟩ (b (mem_singleton_self _)))

theorem exists_obstruction (mp : p ∈ M.ring) (mq : q ∈ M.ring) (i : p * p = p) (h : ∀ x ∈ M.ring, ‖q * x * p‖ ≤ r) (pos : 0 < ε) :
    ∃ Z, Good M Z ∧ ‖p‖ + rk (img q Z) - rk (img p Z) ≤ r + ε := by
  obtain ⟨B, C, d, u, w⟩ := exists_shrunk mp mq h pos
  obtain ⟨Z, z, a, b⟩ := exists_span (Y := pre q C) (d.img mp) fun x m => by rw [← img_le_iff, ← img_mul, ← img_mul]; exact u x m
  have a := rk_mono (img_mono (a := p) a)
  rw [← img_mul, i] at a
  have c := exc_img_img_le p ⊤ B
  rw [excess_of_ge₂ le_top, excess_of_ge₂ (img_mono le_top), img_top, Op.rk_range] at c
  exact ⟨Z, z, by linarith [rk_mono (img_le_iff.2 b), rk_le_one (⊤ : k.Sub Unit)]⟩

end FormsAsCovers.Labels
