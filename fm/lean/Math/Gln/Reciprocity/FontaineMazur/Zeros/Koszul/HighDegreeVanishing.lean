import Gln.Reciprocity.FontaineMazur.Zeros.Koszul.LowDegreeVanishing

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros.Koszul.Setting

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K} {ι : Type} [DecidableEq ι] [Fintype ι]
  {s J J' X : Finset ι} {P : ι → Pt K → ℝ} {m : ℤ} {α w : ℝ} (S : Setting G Q ι)

theorem high_of_nonpos {L} (spare : S.spare ∉ s) (hm : m ≤ 0) : S.excess fewer 1 m L s P 0 0 ≤ 0 :=
  S.coords.excess_nonpos ⟨fun _ => S.on_space.mono (by simpa), fun T => (S.neutral_terms T).1⟩ alternates_fewer
    fun T _ => .inl (if_neg (by omega))

theorem high_of_ample (spare : S.spare ∉ s) (sub : X ⊆ s) (hP : ∀ l, IsTestDivisor (P l))
    (lt : ∀ l ∈ s, deg (P l) + (if l ∈ X then 2 * S.half l else 0) + #s * S.β < 1) (hm : m ≤ #X) :
    S.excess fewer 1 m (X ×ˢ univ) s P 0 0 ≤ 0 := by
  have fit : ∀ {X : Finset ι} {P : ι → Pt K → ℝ}, (∀ l, IsTestDivisor (P l)) →
      (∀ l ∈ s, deg (P l) + (if l ∈ X then 2 * S.half l else 0) + #s * S.β < 1) → S.Fit 0 0 (X ×ˢ univ) s P 0 := fun hP lt =>
    S.fit_of_deg_add_lt_one spare hP fun l hl => (lt l hl).trans_le' (by split_ifs <;> linarith [S.half_nonneg l])
  induction X using Finset.induction generalizing P m with
  | empty => exact S.high_of_nonpos spare hm
  | insert j X out ih =>
    rw [insert_subset_iff] at sub
    rw [card_insert_of_notMem out] at hm
    have hP' := test_add_single hP (S.test_both j) j
    have lt' : ∀ l ∈ s, deg ((P + Pi.single j (S.both j) : ι → Pt K → ℝ) l) + (if l ∈ X then 2 * S.half l else 0) + #s * S.β < 1 :=
      fun l hl => (lt l hl).trans_eq' <| by
        rw [deg_add_single hP (S.test_both j), deg_both]
        by_cases h : l = j <;> simp [h, out]
    have := (fit hP lt).excess_both (m := m) alternates_fewer zero_le_one sub.1 (letters_of_mem (mem_insert_self j X))
    rw [away_product, erase_insert out] at this
    exact (this ((fit hP' lt').sections_terms_eq_mul_rank zero_le_one)).trans (ih sub.2 hP' lt' (by omega))

theorem weighted_rank (sub : J ⊆ s) (hP : ∀ l, IsTestDivisor (P l)) (m : ℤ) :
    (weighted ((-1) ^ ·) m (J ×ˢ univ) fun T => S.rank s (S.shift P T)) =
      (-1) ^ (#J - m) * S.χ.rank s fun l => 1 - (deg (P l) + if l ∈ J then 2 * S.half l else 0) := by
  induction J using Finset.induction generalizing P m with
  | empty => simp [weighted, rank]
  | insert j J out ih =>
    rw [insert_subset_iff] at sub
    have letters := letters_of_mem (mem_insert_self j J)
    rw [weighted_vertex letters, weighted_congr fun T => S.rank_both sub.1 hP letters, ← weighted_add, away_product, erase_insert out,
      ih sub.2 hP, ih sub.2 hP, ih sub.2 (test_add_single hP (S.test_both j) j), ← add_assoc, ← add_mul,
      show (-1 : ℝ) ^ (#J - m) + (-1) ^ (#J - (m - 1)) = 0 by rw [← sub_add, zpow_add_one₀ (by norm_num)]; ring,
      zero_mul, zero_add, card_insert_of_notMem out]
    refine congrArg₂ (· * ·) (by congr 1; omega) (S.χ.rank_congr fun l _ => ?_)
    rw [deg_add_single hP (S.test_both j), deg_both]
    by_cases h : l = j <;> simp [h, out]

structure Bipartite (X J : Finset ι) (α w : ℝ) : Prop where
  apart : Disjoint X J
  spare : S.spare ∉ X ∪ J
  empty : ∀ j ∈ J, ∀ l ∈ J, S.E j l = 0
  w_nonneg : 0 ≤ w
  w_le : w ≤ S.β
  deg_le : ∀ j ∈ J, ∀ i ∈ X, deg (S.E j i) ≤ w
  large : 2 * #X * S.β < α
  small : α + 4 * (#X + #J) * S.β < 1
  half : ∀ l, 2 * S.half l = 1 - if l ∈ X then #J * w + α else 0

variable {S}

structure Stage (X J : Finset ι) (w : ℝ) (J' s : Finset ι) (P : ι → Pt K → ℝ) : Prop where
  ge : X ∪ J' ⊆ s
  le : s ⊆ X ∪ J
  test : ∀ l, IsTestDivisor (P l)
  left : ∀ l ∈ X, deg (P l) ≤ (#X + #J - #s) * w
  right : ∀ l ∈ J, deg (P l) ≤ if l ∈ J' then 0 else 1 / 2

namespace Bipartite

variable (h : S.Bipartite X J α w)
include h

theorem room (st : Stage X J w J' s P) : #s * S.β < 1 / 4 ∧ 0 ≤ #J * w ∧ #J * w < 1 / 4 ∧ 0 < α ∧ ∀ l ∈ X, deg (P l) ≤ #J * w := by
  have pos := h.w_nonneg
  have pos' := S.edges.pos
  have h₁ : (#s : ℝ) ≤ #X + #J := mod_cast (card_le_card st.le).trans (card_union_le X J)
  have h₂ : (#X : ℝ) ≤ #s := mod_cast card_le_card (union_subset_left st.ge)
  have h₃ : 0 ≤ #X * S.β := by positivity
  have h₄ : #J * w ≤ #J * S.β := by gcongr; exact h.w_le
  exact ⟨by nlinarith [h.large, h.small], by positivity, by linarith [h.large, h.small], by linarith [h.large],
    fun l hl => by nlinarith [st.left l hl]⟩

theorem fit_of_stage (st : Stage X J w J' s P) : S.Fit 0 0 ((X ∪ J') ×ˢ univ) s P 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.room st
  refine S.fit_of_deg_add_lt_one (notMem_mono st.le h.spare) st.test fun l hl => ?_
  have half := h.half l
  by_cases mem : l ∈ X
  · simp only [mem_union, mem, true_or, if_true] at half ⊢
    linarith [h₅ l mem]
  · have := st.right l ((mem_union.1 (st.le hl)).resolve_left mem)
    simp only [mem_union, mem, false_or, if_false] at half ⊢
    split_ifs at this ⊢ <;> linarith

theorem high (sub : J' ⊆ J) (st : Stage X J w J' s P) (hm : m + #s ≤ 2 * #X + #J') :
    S.excess fewer 1 m ((X ∪ J') ×ˢ univ) s P 0 0 ≤ 0 := by
  induction J' using Finset.induction generalizing s P m with
  | empty =>
    obtain nonpos | pos := le_or_gt m 0
    · exact S.high_of_nonpos (h.fit_of_stage st).spare nonpos
    obtain ⟨h₁, -, -, -, h₅⟩ := h.room st
    have ge := union_subset_left st.ge
    have card := card_le_card ge
    rw [card_empty] at hm
    have few : #s * S.β ≤ 2 * #X * S.β := mul_le_mul_of_nonneg_right (by norm_cast; omega) S.edges.pos.le
    rw [union_empty]
    refine S.high_of_ample (h.fit_of_stage st).spare ge st.test (fun l hl => ?_) (by omega)
    rw [h.half]
    split_ifs with mem
    · linarith [h₅ l mem, h.large]
    · have := st.right l ((mem_union.1 (st.le hl)).resolve_left mem)
      rw [if_neg (notMem_empty l)] at this
      linarith
  | insert j J' out ih =>
    rw [insert_subset_iff] at sub
    rw [card_insert_of_notMem out] at hm
    have fit := h.fit_of_stage st
    have outX : j ∉ X := disjoint_right.1 h.apart sub.1
    have out' : j ∉ X ∪ J' := by simp [out, outX]
    obtain ⟨hj, ge⟩ := insert_subset_iff.1 (union_insert j X J' ▸ st.ge)
    rw [union_insert] at fit ⊢
    have eq : away (insert j (X ∪ J') ×ˢ univ) j = (X ∪ J') ×ˢ univ := by rw [away_product, erase_insert out']
    have letters := letters_of_mem (mem_insert_self j (X ∪ J'))
    refine (S.excess_letter (fit.off P) (letters true) (fit.ne hj)).trans (add_nonpos ?_ ?_)
    · refine (fit.mono (erase_subset ..)).excess_nonpos_of_fibre_erase (a := (j, false)) alternates_fewer (mem_erase.2 ⟨by simp, letters _⟩) hj
        ((erase_both ..).trans eq) ((away_erase ..).trans eq) fun x => ?_
      have test := fun l => (S.edges.bounded j l).toIsTestDivisor.left x
      refine ih sub.2 ⟨subset_erase.2 ⟨ge, out'⟩, (erase_subset ..).trans st.le, fun l => (st.test l).add (test l), fun l hl => ?_,
        fun l hl => ?_⟩ (by have := card_erase_add_one hj; dsimp only; omega)
      · rw [Pi.add_apply, (st.test l).deg_add (test l), deg_left, cast_card_erase_of_mem hj]
        linarith [st.left l hl, h.deg_le j sub.1 l hl]
      · rw [Pi.add_apply, (st.test l).deg_add (test l), deg_left, h.empty j sub.1 l hl, deg_zero, add_zero]
        exact (st.right l hl).trans (by by_cases h : l = j <;> simp [h, out])
    · rw [eq]
      refine ih sub.2 ⟨ge, st.le, test_add_single st.test (S.test _) j, fun l hl => ?_, fun l hl => ?_⟩ (by omega)
      · simpa [ne_of_mem_of_not_mem hl outX] using st.left l hl
      · have := st.right l hl
        have half := h.half j
        rw [deg_add_single st.test (S.test _), deg_div]
        clear * - this half out outX
        grind

theorem rank_nonneg : 0 ≤ (-1) ^ #J * S.χ.rank (X ∪ J) fun l => if l ∈ X then #J * w + α else 0 := by
  have card := card_union_of_disjoint h.apart
  have st : Stage X J w J (X ∪ J) (0 : ι → Pt K → ℝ) :=
    ⟨subset_rfl, subset_rfl, fun _ => .zero, fun _ _ => by simp [card], fun _ hl => by simp [hl]⟩
  have fit := h.fit_of_stage st
  have := S.coords.euler_nonneg (m := #X) (fit.off 0) (fit.antitone fit.top.bounded le_rfl)
    (fit.low_union subset_rfl h.apart ⟨h.empty, fun j hj => by simp [h.half, disjoint_right.1 h.apart hj]⟩ (by omega))
    (h.high subset_rfl st (by omega))
  rw [weighted_congr (fit.sections_terms_eq_mul_rank zero_le_one), weighted_mul, one_mul, S.weighted_rank subset_rfl st.test] at this
  exact this.trans_eq (congrArg₂ (· * ·) (by simp [card]) (S.χ.rank_congr fun l hl => by rw [if_pos hl, h.half]; simp))

end Bipartite

end FontaineMazurTheory.Zeros.Koszul.Setting
