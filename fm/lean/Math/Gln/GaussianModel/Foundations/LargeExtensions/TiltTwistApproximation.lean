import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
import Gln.GaussianModel.Foundations.Slopes.Degree
import Gln.GaussianModel.Foundations.Defs.Code
import Gln.GaussianModel.Foundations.CodesAndCurves.Length

noncomputable section
namespace GaussianFoundations.Collect
open Lin.Sub Filter Topology Probe
variable {L : Lin} {ι : Type} [Finite ι] {A X Y : L.Sub ι}

def lift (A X : L.Sub ι) : L.Sub (ι ⊕ ι) := X.comap .fst ⊓ A.comap (.snd - .fst)

theorem lift_eq_map (A X : L.Sub ι) : lift A X = (X.prod A).map (.pair .fst (.fst + .snd)) := by
  refine le_antisymm (fun x h => mem_map.2 ⟨(Mat.pair .fst (.snd - .fst)).app x, ?_, ?_⟩) (map_le_iff.2 fun x h => ?_)
  · simpa [lift, Pi.sub_def] using h
  · simp [funext_iff]
  · simpa [lift, Pi.sub_def] using h

theorem lift_inf (A X Y : L.Sub ι) : lift A (X ⊓ Y) = lift A X ⊓ lift A Y := inf_inf_distrib_right (X.comap .fst) (Y.comap .fst) _
theorem lift_mono (A : L.Sub ι) (h : X ≤ Y) : lift A X ≤ lift A Y := inf_le_inf_right _ (comap_mono _ h)
@[simp] theorem map_lift {K : Lin} (φ : Hom L K) (A X : L.Sub ι) : φ (lift A X) = lift (φ A) (φ X) := by simp [lift]

theorem lift_of_le (h : X ≤ A) : lift A X = X.prod A := Lin.Sub.ext fun _ => and_congr_right fun m => by
  simpa [sub_eq_add_neg] using add_mem_cancel_right (neg_mem (h m))

theorem map_fst_lift (A X : L.Sub ι) : (lift A X).map .fst = X :=
  le_antisymm (map_le_iff.2 inf_le_left) fun x h => mem_map.2 ⟨Sum.elim x x, by simpa [lift]⟩

theorem lift_map_fst {Z} (l : lift A X ≤ Z) (l' : Z ≤ lift A Y) : lift A (Z.map .fst) = Z := by
  rw [lift, Lin.Sub.comap_map, sup_inf_assoc_of_le _ (l'.trans inf_le_right)]
  exact sup_eq_left.2 ((lift_mono A bot_le).trans l)

variable [World L]

@[simp] theorem rk_lift (A X : L.Sub ι) : rk (lift A X) = rk X + rk A := by
  rw [lift_eq_map, rk_map_eq (by simp +contextual [funext_iff]), rk_prod]

@[simp] theorem excess_lift₂ (A X Y : L.Sub ι) : exc (lift A X) (lift A Y) = exc X Y := by simp [excess_eq_rank_sub_rank_inf₂, ← lift_inf]

theorem lift_sup (A X Y : L.Sub ι) : lift A (X ⊔ Y) = lift A X ⊔ lift A Y :=
  .symm <| eq_of_le_of_rk_le (sup_le (lift_mono A le_sup_left) (lift_mono A le_sup_right)) <| by
    have := excess_lift₂ A X Y
    simp only [exc, rk_lift] at this ⊢; linarith

variable (D : ι → L.Div) {U V : L.Div}

def len (V : L.Div) (A X : L.Sub ι) : ℝ := vol (Sum.elim D D) (lift A X) - vol (Sum.elim D (D · + -V)) (lift A X) - ddeg V * rk A

theorem deg_lift (V : L.Div) (a : Bdl A) (x : Bdl X) :
    deg (Sum.elim D (D · + -V)) (lift A X) = deg D X - len D V A X + (deg D A - ddeg V * rk A) := by
  have := deg_map_eq (D := Sum.elim D D) (.pair .fst (.add .fst .snd)) (.pair .fst (.sub .snd .fst)) (Bdl.prod x a) (by simp [funext_iff])
  rw [← lift_eq_map, deg_prod _ _ x a] at this
  simp only [deg, len] at this ⊢; linarith

private theorem gain (p : 0 ≤ V) (Z Z' : L.Sub (ι ⊕ ι)) :
    vol (Sum.elim D D) Z - vol (Sum.elim D (D · + -V)) Z - (vol (Sum.elim D D) Z' - vol (Sum.elim D (D · + -V)) Z') ≤ ddeg V * exc Z Z' :=
  (vol_sub_sub_le (U := 0) (V := V) (by simp [p]) (by simp [p]) Z Z').trans (by simp)

theorem len_le_add (p : 0 ≤ V) (A X Y : L.Sub ι) : len D V A X ≤ len D V A Y + ddeg V * exc X Y := by
  unfold len; linarith [excess_lift₂ A X Y ▸ gain D p (lift A X) (lift A Y)]

theorem len_of_le (h : X ≤ A) : len D V A X = 0 := by simp [len, lift_of_le h, vol_prod, vol_add_const, mul_comm]
theorem len_le (p : 0 ≤ V) (A X : L.Sub ι) : len D V A X ≤ ddeg V * exc X A := by simpa [len_of_le] using len_le_add D p A X A
theorem len_nonneg (p : 0 ≤ V) (A X : L.Sub ι) : 0 ≤ len D V A X := by simpa [len_of_le, excess_eq_zero₂.2 bot_le] using len_le_add D p A ⊥ X

theorem len_sup (p : 0 ≤ V) (A X : L.Sub ι) : len D V A (X ⊔ A) = ddeg V * exc X A := by
  refine le_antisymm (by simpa [exc] using len_le D p A (X ⊔ A)) ?_
  have := gain D p ((X ⊔ A).map (.pair (1 : Mat ι ι) 1)) (lift A (X ⊔ A))
  rw [vol_diag, vol_diag, inf_idem, inf_eq_right.2 (fun i => by simpa), vol_add_const, map_neg,
    excess_eq_zero₂.2 (map_le_iff.2 fun x h => by simpa [lift])] at this
  unfold len exc; linarith

theorem len_add (p : 0 ≤ U) (q : 0 ≤ V) (d : U ⊓ V = 0) (A X : L.Sub ι) : len D (U + V) A X = len D U A X + len D V A X := by
  have e (E : ι → L.Div) V : Sum.elim D E + Sum.elim (fun _ => 0) (fun _ => -V) = Sum.elim D (E · + -V) := by simp [funext_iff]
  have l {V : L.Div} (p : 0 ≤ V) : ∀ i : ι ⊕ ι, |Sum.elim (fun _ => 0) (fun _ => -V) i| ≤ V := by simp [p, abs_of_nonneg]
  have := vol_local (Sum.elim D D) (l p) (l q) d (lift A X)
  simp only [e] at this
  simp only [len, neg_add, map_add, ← add_assoc]; linarith

theorem len_sum {V : ℕ → L.Div} (p : ∀ i, 0 ≤ V i) (d : Pairwise fun i j => V i ⊓ V j = 0) (s : Finset ℕ) (A X : L.Sub ι) :
    len D (∑ i ∈ s, V i) A X = ∑ i ∈ s, len D (V i) A X := by
  induction s using Finset.cons_induction with
  | empty => simp [len]
  | cons i s n h =>
    rw [Finset.sum_cons, Finset.sum_cons, ← h]
    exact len_add D (p i) (s.sum_nonneg fun i _ => p i) (by simpa using sum_inf_sum (s := {i}) (t := s) p p fun a _ b _ => d (by grind)) ..

theorem exists_divisor (π : PrimeDivisors L ℕ) (S : Super (L.Sub ι)) (bdl : ∀ X, S.P X → Bdl X)
    (super : ∀ X Y, S.P X → S.P Y → deg D (X ⊔ Y) + deg D (X ⊓ Y) - deg D X - deg D Y ≤ S.d (X ⊔ Y) + S.d (X ⊓ Y) - S.d X - S.d Y)
    (a : Bdl A) (b : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ V, 0 ≤ V ∧ ddeg V = |b| ∧ ∀ w X, S.P X → S.d X - len D V A X + w * rk X ≤ (S.price A b).H w + ε := by
  obtain rfl | hb := eq_or_ne b 0
  · exact ⟨0, le_rfl, by simp, fun w X x => le_add_of_le_of_nonneg (by simpa [len, Super.price, Super.subContinuous] using (S.price A 0).le_H x w) e.le⟩
  obtain ⟨n, hn, k⟩ := S.width_steps_sum_le A (abs_pos.2 hb) e
  obtain ⟨V, p, d, c⟩ : ∃ V : ℕ → L.Div, (∀ i, 0 ≤ V i) ∧ (Pairwise fun i j => V i ⊓ V j = 0) ∧ ∀ i, ddeg (V i) = |b| / n :=
    have p : 0 ≤ |b| / n := by positivity
    ⟨fun i => (|b| / n) • π.div i, fun i => smul_nonneg p (π.div_nonneg i), fun _ _ h => smul_inf_smul p p (π.div_inf h), by simp [π.divisorDegree_div]⟩
  have key (s : Finset ℕ) {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) :
      ∑ i ∈ s, (len D (V i) A (X ⊔ Y) + len D (V i) A (X ⊓ Y) - len D (V i) A X - len D (V i) A Y) ≤ deg D (X ⊔ Y) + deg D (X ⊓ Y) - deg D X - deg D Y := by
    have := deg_sup_add_inf (Sum.elim D (D · + -∑ i ∈ s, V i)) (X := lift A X) (Y := lift A Y) (by unfold lift; in_class) (by unfold lift; in_class)
    simp only [← lift_sup, ← lift_inf, deg_lift, a, x, y, Bdl.sup x y, Bdl.inf x y] at this
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← len_sum D p d]; linarith
  obtain ⟨s, rfl, h⟩ := k (fun i => len D (V i) A) (fun i => len_nonneg D (p i) A) (fun i => c i ▸ len_le_add D (p i) A) (fun X x => by
    have : Summable fun i => |b| / n * exc X A - len D (V i) A X := summable_of_sum_le (fun i => sub_nonneg.2 (c i ▸ len_le D (p i) A X))
      fun s => le_of_eq_of_le (s.sum_congr rfl fun i _ => by simp [len_sup, len_of_le, p, c]) (key s (bdl X x) a)
    simpa using this.tendsto_atTop_zero.const_sub (|b| / n * exc X A)) fun s X Y x y => (key s (bdl X x) (bdl Y y)).trans (super X Y x y)
  refine ⟨∑ i ∈ s, V i, s.sum_nonneg fun i _ => p i, by simp [c]; field_simp, ?_⟩
  simpa only [len_sum D p d, Super.price, abs_abs] using h

end GaussianFoundations.Collect
