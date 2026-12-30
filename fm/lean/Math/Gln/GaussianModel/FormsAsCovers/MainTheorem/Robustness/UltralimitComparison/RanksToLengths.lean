import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.GeneratingVector
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeSlopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SmallImage

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology MulOpposite Set
open FormsAsCovers.Blur.True (Close)
open FormsAsCovers.Summit.Diagonal.Seeds (tens_lmul single_tens exists_real exists_ann)
open Submodule (span subset_span)
open scoped ENNReal Pointwise
variable (k K : Type) {L F α : Type} [OpField k] [OpField K] [OpField L] [OpField F] [Consts k F] [Consts K F] {S S' S'' : Set F} {δ δ' r r' η : ℝ}

structure Widens (l : Filter α) (μ : α → ℝ) (B : α → Set F) : Prop where
  finite (a) : (B a).Finite
  pos (a) : 0 < μ a
  low : ∃ c > 0, ∀ a, c ≤ μ a
  ranks (c : K) : ∃ (e : K) (e' : k), emb K F e = emb k F e' ∧ ‖e‖ = ‖c‖
  few : ∀ ε > 0, ∀ᶠ a in l, Close k ε (μ a * (1 + ε)) (B a) ∅
  keeps (c : K) : ∀ ε > 0, ∀ᶠ a in l, Close k ε (μ a * ε) (tens {emb K F c} (B a)) (od '' B a)

def Long (l : Filter α) (μ : α → ℝ) (B : α → Set F) (δ r : ℝ) (S S' : Set F) : Prop := ∀ η > 0, ∀ᶠ a in l, Close k (δ + η) (μ a * (r + η)) (tens S (B a)) (tens S' (B a))

variable {k K} {l : Filter α} {μ : α → ℝ} {B : α → Set F}

theorem tens_union (S S' B : Set F) : tens (S ∪ S') B = tens S B ∪ tens S' B := by simp only [tens, image_union, union_mul]

theorem Long.trans (h : Long k l μ B δ r S S') (g : Long k l μ B δ' r' S' S'') : Long k l μ B (δ + δ') (r + r') S S'' := fun η p =>
  ((h _ (half_pos p)).and (g _ (half_pos p))).mono fun _ h => (h.1.trans h.2).weaken (by linarith) (by linarith)

theorem Long.union (h : Long k l μ B δ r S S') : Long k l μ B δ r (S' ∪ S) S' := fun η p => (h η p).mono fun _ h => tens_union S' S _ ▸ h.union

theorem Long.subset {T T'} (h : Long k l μ B δ r S S') (a : T ⊆ S) (b : S' ⊆ T') : Long k l μ B δ r T T' := fun η p =>
  (h η p).mono fun _ h => h.subset (mul_subset_mul_right (image_mono a)) (mul_subset_mul_right (image_mono b))

theorem close_of_dvd {y : F} (n : ‖y‖ ≤ δ) (p : 0 ≤ r) (h : ∀ s ∈ S, ∃ t ∈ insert 0 S', y ∣ s - t) (B) : Close k δ r (tens S B) (tens S' B) :=
  ⟨p, ev y, by simpa, (Rk.eq_zero (Submodule.span_le.2 (Diagonal.Seeds.tens_share (fun s m => Diagonal.Seeds.mem_share.2
    ((h s m).imp fun _ => .imp_left fun i => Submodule.span_insert_zero.le (subset_span i))) B))).trans_le bot_le⟩

namespace Widens
variable (h : Widens k K l μ B)
include h

theorem of_dvd {y : F} (n : ‖y‖ ≤ δ) (dvd : ∀ s ∈ S, ∃ t ∈ insert 0 S', y ∣ s - t) : Long k l μ B δ 0 S S' := fun η p =>
  .of_forall fun a => close_of_dvd (by linarith) (by have := h.pos a; positivity) dvd _

theorem of_mem {s} (m : s ∈ span Kᵐᵒᵖ S) : Long k l μ B 0 0 {s} S := by
  induction m using Submodule.span_induction with
  | mem s m => exact h.of_dvd norm_zero.le fun _ e => ⟨s, .inr m, by simp [show _ = s from e]⟩
  | zero => exact h.of_dvd norm_zero.le (by simp)
  | add s t _ _ a b =>
    refine fun η p => ((a.union.trans (h.of_dvd (S' := S) norm_zero.le fun s m => ⟨s, .inr m, by simp⟩) |> (b.subset le_rfl subset_union_left).union.trans) η p).mono fun _ c =>
      (c.mono ?_ subset_span).weaken (by simp) (by simp)
    rintro _ ⟨_, ⟨_, rfl, rfl⟩, u, m, rfl⟩
    simp only [map_add, add_mul]; exact add_mem (subset_span ⟨_, ⟨s, by simp, rfl⟩, u, m, rfl⟩) (subset_span ⟨_, ⟨t, by simp, rfl⟩, u, m, rfl⟩)
  | smul c s _ a =>
    refine add_zero (0 : ℝ) ▸ Long.trans (fun η p => (h.keeps c.unop η p).mono fun _ g => ?_) a
    simpa only [← tens_lmul, ← single_tens, image_singleton, zero_add, smul_eq] using g.lmul (ev s)

theorem single [Serves k F] {s} (p : 0 ≤ r) (le : Rk (Kᵐᵒᵖ ∙ s) (span Kᵐᵒᵖ S) ≤ .ofReal r) : Long k l μ B 0 r {s} S := fun η z => by
  have := (Rk_span ..).ge.trans_lt (le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (q := r + η / 2) (by positivity)).2 (by linarith)))
  simp only [iInf_lt_iff] at this
  obtain ⟨c, m, lt⟩ := this
  obtain ⟨c', i⟩ := OpField.regular c
  obtain ⟨e, e', same, rank⟩ := h.ranks (1 - c * c')
  obtain ⟨u, v, eq⟩ := exists_factor rank.ge
  rw [rank_one_sub (by rw [← mul_assoc, i]), rank_mul_quasi i, ← (emb K F).rank_map, same, OpHom.rank_map] at rank
  have small : Long k l μ B 0 ‖e'‖ {s * emb K F u * emb k F e'} ∅ := fun ε z => (h.few ε z).mono fun a g => by
    obtain ⟨_, w, n, b⟩ := (show Diagonal.Seeds.HasFewFunctions k _ _ _ by simpa [Close, Diagonal.Seeds.HasFewFunctions, tens] using g.const e' : Diagonal.Seeds.HasFewFunctions k (‖e'‖ * ε) (‖e'‖ * (μ a * (1 + ε))) (tens (B a) {emb k F e'})).of
      ((Diagonal.Seeds.Under.lmul (ev (s * emb K F u)) _).left (.comm (finite_singleton _) (h.finite a)))
    have one := h.pos a; have := Laurent.rank_le_one e'
    rw [← tens_lmul, image_singleton] at b
    exact ⟨by positivity, w, by nlinarith, (Rk.anti_right le_sup_right).trans (b.trans (ENNReal.ofReal_le_ofReal (by nlinarith [show 0 ≤ μ a * ε by positivity])))⟩
  have mem : s ∈ span Kᵐᵒᵖ (S ∪ {s * emb K F u * emb k F e'}) := Submodule.span_union (R := Kᵐᵒᵖ) S _ ▸ Submodule.mem_sup.2 ⟨_, Submodule.smul_mem _ (op c') m, _,
    Submodule.mem_span_singleton.2 ⟨op v, rfl⟩, by simp only [smul_eq, MulOpposite.unop_op, ← same, mul_assoc s, ← map_mul, eq]; simp [mul_sub]⟩
  refine ((h.of_mem mem).trans (small.subset le_rfl (empty_subset S)).union _ (half_pos z)).mono fun a g => g.weaken (by linarith)
    (mul_le_mul_of_nonneg_left ?_ (by linarith [h.pos a]))
  linarith [show 1 - ‖c‖ < _ from (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1]

theorem long [Serves k F] (fin : S.Finite) (c : Close K δ r S S') : Long k l μ B (2 * δ) r S S' := by
  have key {S} (fin : Set.Finite S) (S' : Set F) : Long k l μ B 0 (Rk.real (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ S')) S S' := by
    induction S, fin using Set.Finite.induction_on with
    | empty => simpa using h.of_dvd norm_zero.le (by simp)
    | @insert s S _ f g =>
      have := ((h.single (s := s) (S := S' ∪ S) (Rk.real_nonneg ..) (Rk.ofReal_real (Rk_ne_top (Submodule.fg_span_singleton s) _)).ge).union.trans g.union).subset
        (T := insert s S) (by grind) le_rfl
      rwa [add_zero, add_comm, Submodule.span_union, sup_comm, ← Rk.real_sup_left _ _ _ (Rk_ne_top ((Submodule.fg_span f).sup (Submodule.fg_span_singleton s)) _), sup_comm,
        ← Submodule.span_insert] at this
  obtain ⟨p, y, n, le⟩ := c
  obtain ⟨w, i⟩ := OpField.regular y
  have dvd (s) : y ∣ s - (1 - y * w) * s := ⟨w * s, by noncomm_ring⟩
  replace le := (Rk.map_le (lmul K (1 - y * w)) ..).trans le
  rw [Submodule.map_sup, Diagonal.Seeds.map_ideal, show (1 - y * w) * y = 0 by simp [sub_mul, i], ideal_zero, sup_bot_eq, Submodule.map_span, Submodule.map_span] at le
  exact fun η z => (((h.of_dvd (S := S) (S' := ((1 - y * w) * ·) '' S) n fun s m => ⟨_, .inr ⟨s, m, rfl⟩, dvd s⟩).trans ((key (fin.image ((1 - y * w) * ·)) _).trans (h.of_dvd (S := ((1 - y * w) * ·) '' S') n
    (forall_mem_image.2 fun s m => ⟨s, .inr m, dvd_sub_comm.1 (dvd s)⟩)))) η z).mono fun a g => g.weaken (by linarith)
      (mul_le_mul_of_nonneg_left (by simpa using! ENNReal.toReal_le_of_le_ofReal p le) (by linarith [h.pos a]))
end Widens

theorem le_excess_tens [Consts L F] [Consts k L] (tower : ∀ a, emb L F (emb k L a) = emb k F a) (A : Finset F) {C : Set L} {Λ m ε : ℝ} (pΛ : 0 < Λ) (pm : 0 < m) (pε : 0 ≤ ε)
    (rich : 1 - ε ≤ excess k m C ∅) : excess L Λ (A : Set F) ∅ - A.card * ε / Λ ≤ excess k (Λ * m) ((A : Set F) * emb L F '' C) ∅ := by
  classical
  have key (y : F) : .ofReal (m * (Rk.real (span Lᵐᵒᵖ (A : Set F)) (ideal L y) - A.card * ε)) ≤ Rk (span kᵐᵒᵖ ((A : Set F) * emb L F '' C)) (ideal k y) := by
    induction A using Finset.induction with
    | empty => simp
    | insert a A new h =>
      rw [Finset.coe_insert, Finset.card_insert_of_notMem new, ← union_singleton, union_mul, Submodule.span_union, Submodule.span_union, Rk.sup_left,
        Rk.real_sup_left _ _ _ (Rk_ne_top ((Submodule.fg_span A.finite_toSet).sup (Submodule.fg_span_singleton a)) _)]
      let Y := span Lᵐᵒᵖ (A : Set F) ⊔ ideal L y
      let φ : L →ₗ[Lᵐᵒᵖ] F := ⟨⟨(a * emb L F ·), by simp [mul_add]⟩, by simp [mul_assoc]⟩
      obtain ⟨w, -, eq⟩ := saturated_iff_img.1 ((show Saturated Y by simpa only [Y, sup_comm] using (Free.saturated_ideal (K := L) y).sup_of_field (Submodule.fg_span A.finite_toSet)).comap φ)
      have size : Rk.real (Lᵐᵒᵖ ∙ a) Y = 1 - ‖w‖ := by
        rw [← rkOf_field, ← Rk_real_top_img, ← eq, ← Rk.real_map_left, ← img_one, QuaternionForms.img, Submodule.map_span]; simp [φ]
      let ψ : L →ₗ[kᵐᵒᵖ] F := ⟨φ.toAddHom, by simp [φ, mul_assoc, tower]⟩
      have := Diagonal.Seeds.le_Rk_mul_image_of_excess pm rich 1 w
      simp only [one_mul, image_id', norm_one] at this
      refine le_trans (le_trans (le_of_eq (congrArg _ ?_)) ENNReal.ofReal_add_le) (add_le_add h (this.trans ?_))
      · rw [size]; push_cast; ring
      rw [singleton_mul, image_image, ← show _ = span kᵐᵒᵖ ((a * emb L F ·) '' C) from Submodule.map_span ψ C, Rk.map_left]
      refine Rk.anti_right fun c m => mem_img.1 (eq.le ?_)
      obtain ⟨s, i, t, j, e⟩ := Submodule.mem_sup.1 m
      refine Submodule.mem_sup.2 ⟨s, Submodule.span_le.2 ?_ (Diagonal.Seeds.span_tower (L := L) (range_subset_iff.2 fun c => ⟨_, tower c⟩) i), t, j, e⟩
      rintro _ ⟨s, i, _, ⟨c, -, rfl⟩, rfl⟩; exact Submodule.smul_mem _ (op c) (subset_span i)
  refine le_excess fun y r p le => ?_
  rw [Submodule.span_empty, bot_sup_eq] at le
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((key y).trans le)
  have := excess_le (K := L) (Λ := Λ) (S := A) (T := ∅) (y := y) (r := r + A.card * ε / Λ) (by positivity) <| by
    rw [Submodule.span_empty, bot_sup_eq, ← Rk.ofReal_real (Rk_ne_top (Submodule.fg_span A.finite_toSet) _), mul_add, mul_div_cancel₀ _ pΛ.ne']
    exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (by linarith) pm)
  linarith

end FormsAsCovers.Summit.Robustness.Bridge
