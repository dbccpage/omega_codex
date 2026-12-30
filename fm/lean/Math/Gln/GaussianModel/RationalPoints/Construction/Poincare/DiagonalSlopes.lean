import Gln.GaussianModel.RationalPoints.Construction.Reading.LabelledDegrees
import Gln.GaussianModel.RationalPoints.Construction.Reading.PencilEmbedding
import Gln.GaussianModel.RationalPoints.Construction.Poincare.PullbackSlopes
import Gln.GaussianModel.RationalPoints.Construction.Poincare.LineBundleQuotients
import Gln.GaussianModel.RationalPoints.Construction.Poincare.WeightMatrices

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open Lin.Sub Zeros MeasureTheory Filter Topology Herm
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ E Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k (Fin 2 → E) K} {e : S.N} (P : Pair W e Ω) {B B' : Set Ω} {H : ℕ+} {s : Fin 2 → ℝ}

theorem cls_quot_pencil {σ : Type} [Fintype σ] {k : Type} [Field k] [Ground k] (a : σ → GaussianInt) :
    (QuotientVectorBundle.quot (pencil_bundle (k := k) a)).cls = Vect.L k (square a) := cls_quot_row a

theorem exists_square {d : ℤ} {r c : ℝ} (l : d * r < c) : ∃ (n : ℕ+) (q : ℤ), (n : ℤ) ^ 2 * d ≤ q * |q| ∧ (q * |q| : ℤ) * r / (n : ℝ) ^ 2 < c := by
  obtain ⟨x, e⟩ : ∃ x : ℝ, x * |x| = d := by
    rcases le_total (0 : ℝ) d with p | p
    exacts [⟨√d, by simp [abs_of_nonneg, p]⟩, ⟨-√(-d), by simp [abs_of_nonneg, p]⟩]
  obtain ⟨y, p, s⟩ := exists_Ico_subset_of_mem_nhds ((isOpen_lt (f := fun x : ℝ => x * |x| * r) (by fun_prop) continuous_const).mem_nhds
    (show x * |x| * r < c from e ▸ l)) (exists_gt x)
  obtain ⟨q, a, b⟩ := exists_rat_btwn p
  have key : (q.num * |q.num| : ℤ) / (q.den : ℝ) ^ 2 = q * |(q : ℝ)| := by rw [Rat.cast_def, abs_div, Nat.abs_cast]; push_cast; ring
  refine ⟨⟨q.den, q.pos⟩, q.num, ?_, by rw [mul_div_right_comm]; exact key ▸ s ⟨a.le, b⟩⟩
  have : (d : ℝ) ≤ q * |(q : ℝ)| := by rw [← e]; rcases abs_cases x with h | h <;> rcases abs_cases (q : ℝ) with k | k <;> rw [h.1, k.1] <;> nlinarith [h.2, k.2]
  rw [← key, le_div_iff₀' (by positivity)] at this
  exact_mod_cast this

namespace Pair

def on (B : Set Ω) (H : ℕ+) : LPoint (Four → M k) K := (P.z.div H).restrict ((P.invariant B).preserves H)

theorem on_apply (F : (Four → M k) → Submodule k (ι → k)) : P.on B H F = P.z.div H F ⊓ (P.Λ B).pow ι := rfl
theorem exact (B H x) : W.Exact x (P.on B H) := (P.invariant B).exact H x
theorem fin_on (B H x) (F : (Four → M k) → Submodule k (ι → k)) : W.Fin x (P.on B H F) := (P.exact B H x).fin.mem F
omit [Uncountable k] in
theorem neutral (B x) : W.Neutral x ((P.Λ B).pow ι) := Class.pow _ ((P.invariant B).neutral x)
@[simp] theorem on_base : (P.on B H).base = P.Λ B := rfl
theorem on_top : P.on B H (fun _ => ⊤) = (P.Λ B).pow ι := (P.on B H).top

theorem on_scale (n : ℕ+) {F : (Four → M k) → Submodule k (ι → k)} (b : Subbundle F) : P.on B H F = P.on B (H * n) fun p => F fun j => (n : ℕ) • p j := by
  rw [on_apply, on_apply, P.z.div_apply H n b]

omit [Uncountable k] in
theorem pow_mono (b : MeasurableSet B') (l : B ⊆ B') : (P.Λ B).pow ι ≤ (P.Λ B').pow ι := fun _ h => mem_pow.2 fun i => P.Λ.mono b l (mem_pow.1 h i)

theorem on_inf (b : MeasurableSet B') (l : B ⊆ B') (F : (Four → M k) → Submodule k (ι → k)) : P.on B' H F ⊓ (P.Λ B).pow ι = P.on B H F := by
  rw [on_apply, inf_assoc, inf_eq_right.2 (P.pow_mono (ι := ι) b l), on_apply]

theorem rk_on (b : MeasurableSet B) (V : QuotientVectorBundle (Four → M k)) : rk (P.on B H V.top) - rk (P.on B H V.bot) = Vect.rank V.cls * P.Λ.law.real B := by
  rw [LPoint.rk_eq _ V.top_bundle 0, LPoint.rk_eq _ V.bot_bundle 0, Vect.rank_cls, ← P.Λ.rk_eq b]; simp [on]; ring

def Below (i : Fin 2) (B : Set Ω) (H : ℕ+) (N : Herm Four) (c : ℝ) : Prop := (P.exact B H (P.axis i)).pullbackH0 (-c) (Vect.L k N) ≤ 0

variable {P} {i : Fin 2} {N : Herm Four} {c : ℝ}

theorem Below.mono (h : P.Below i B' H N c) (b : MeasurableSet B') (l : B ⊆ B') : P.Below i B H N c := by
  refine le_trans ?_ h
  induction Vect.L k N with | cls V =>
  simpa only [P.on_inf b l, FlatSheaf.Exact.pullbackH0_class] using W.h0_inf_le ((P.exact B' H (P.axis i)).subquotient_pullback_vectorBundle V) (W.fin_of_neutral (P.neutral B _)) (-c)

theorem below_scale (n : ℕ+) : P.Below i B H N c ↔ P.Below i B (H * n) ((n : ℕ) ^ 2 • N) c := by
  rw [Below, Below, ← pull_nsmul]
  induction Vect.L k N with | cls V =>
  rw [Vect.pull_cls, FlatSheaf.Exact.pullbackH0_class, FlatSheaf.Exact.pullbackH0_class, P.on_scale n V.top_bundle, P.on_scale n V.bot_bundle]

variable (P)

omit [Uncountable k] in
@[fun_prop] theorem measurable_height (a) : Measurable fun ω => rowHeight a (P.gram ω) := (continuous_rowHeight a).measurable.comp P.measurable

theorem below_square (a) (q : ℤ) : P.Below i {ω | (q * |q| : ℤ) * rowHeight a (P.gram ω) < H ^ 2 * c} H ((q * |q|) • square (onAxis i a)) c := by
  have h m : rowHeight ((q : GaussianInt) • a) m = q * q * rowHeight a m := by simp [rowHeight]; ring
  have s : square (onAxis i ((q : GaussianInt) • a)) = (q * q) • square (onAxis i a) := by simp only [onAxis_smul, sq_smul, Zsqrtd.norm_intCast]
  generalize (q : GaussianInt) • a = b at h s
  have step (t : ℝ) := P.labelled.step H i b t
  have pt : P.z.point H i b pencil = P.z.div H fun p => pencil (M.row (onAxis i b) p) := by
    simp only [row_onAxis]; exact LPoint.point_apply _ Subbundle.pencil
  have m (t : ℝ) : MeasurableSet {m | rowHeight b m ≤ t} := measurableSet_le (continuous_rowHeight b).measurable measurable_const
  simp only [pt, Galois.Label.map_apply _ (m _)] at step
  rcases le_total 0 q with p | p
  · rw [abs_of_nonneg p, ← s]
    refine Below.mono ?_ (P.measurable (m (H ^ 2 * c))) fun ω l => by simp [h] at l ⊢; exact l.le
    rw [Below, ← cls_quot_pencil, FlatSheaf.Exact.pullbackH0_class, on_top]; exact (step c).h0_sub.le
  · rw [abs_of_nonpos p, mul_neg, neg_smul, ← s]
    have b' := P.measurable (m (H ^ 2 * -c))
    refine Below.mono ?_ b'.compl fun ω l => by simp [h] at l ⊢; linarith
    have f := (P.z.fin H (P.axis i)).mem fun p => pencil (M.row (onAxis i b) p)
    rw [Below, ← Vect.of_pencil, Vect.of_eq (pencil_bundle _), FlatSheaf.Exact.pullbackH0_class, LPoint.bot, ← (step (-c)).h0_quot]
    refine le_of_eq_of_le ?_ (W.h0_inf_le ⟨P.fin_on _ H _ _, f, inf_le_left⟩ (W.fin_of_neutral (P.neutral (P.gram ⁻¹' {m | rowHeight b m ≤ H ^ 2 * -c})ᶜ _)) _)
    rw [on_apply, on_apply, inf_assoc, (P.Λ.isCompl_pow (ι := Fin 2) b').inf_eq_bot, inf_bot_eq]

theorem exists_below (i H a) {d : ℤ} {r : ℝ} (l : d * (r / (H : ℕ+) ^ 2) < c) :
    ∃ V : Set ℝ, IsOpen V ∧ r ∈ V ∧ P.Below i {ω | rowHeight a (P.gram ω) ∈ V} H (d • square (onAxis i a)) c := by
  obtain ⟨n, q, le, lt⟩ := exists_square l
  obtain ⟨m, e⟩ := Int.le.dest le
  refine ⟨{x | (q * |q| : ℤ) * x < (H * n : ℕ+) ^ 2 * c}, isOpen_lt (by fun_prop) (by fun_prop), ?_, (below_scale n).2 ?_⟩
  · rw [← mul_div_assoc, div_div, div_lt_iff₀' (by positivity)] at lt; simpa [mul_pow] using lt
  · rw [show (n : ℕ) ^ 2 • d • square (onAxis i a) = (q * |q|) • square (onAxis i a) - m • square (onAxis i a) by rw [← e]; module]
    exact FlatSheaf.Exact.pullbackH0_sub_square_nonpos _ (P.below_square a q) _ m

theorem below_add {V : Fin 2 → Set ℝ} {d : Fin 2 → ℤ} {c : Fin 2 → ℝ} (v : ∀ j, MeasurableSet (V j))
    (h : ∀ j, P.Below i (P.η j ⁻¹' V j) H (d j • square (Pi.single (i, j) 1)) (c j)) :
    P.Below i (P.η 0 ⁻¹' V 0 ∩ P.η 1 ⁻¹' V 1) H (∑ j, d j • square (Pi.single (i, j) 1)) (c 0 + c 1) := by
  obtain ⟨C, ind, mem⟩ := P.apart
  have (j : Fin 2) : (C j).HasScalars k := by fin_cases j; exacts [ind.left, ind.right]
  have m j : MeasurableSet (P.η j ⁻¹' V j) := by simpa [η, Set.preimage] using P.measurable_height (Pi.single j 1) (v j)
  let A j : QuotientVectorBundle (Four → M k) := (Vect.L k (d j • square fun _ : Unit => 1)).out.pull (fun p _ => p (i, j)) (by fun_prop)
  have cls j : Vect.L k (d j • square (Pi.single (i, j) 1)) = (A j).cls := by
    rw [← Vect.pull_cls, Vect.cls_out, ← Vect.L_push fun _ : Unit => (i, j), map_zsmul, push_eq, pull_sq]; simp
  have side j {ι : Type} [Finite ι] {F : (Unit → M k) → Submodule k (ι → k)} (b : Subbundle F) : C j (P.on (P.η j ⁻¹' V j) H fun p => F fun _ => p (i, j)) := by
    have : ((P.z.div H).map fun p (_ : Unit) => p (i, j)).In (C j) := ⟨by simp, fun _ => by rw [LPoint.map_lines]; exact (mem j).1 H i⟩
    exact Class.inf _ (by simpa [b] using this.mem F) (Class.pow _ ((mem j).2 _ (v j)))
  have tens {ι κ : Type} [Finite ι] [Finite κ] {F : _ → Submodule k (ι → k)} {G : _ → Submodule k (κ → k)} (a : Subbundle F) (b : Subbundle G) :
      (P.on (P.η 0 ⁻¹' V 0 ∩ P.η 1 ⁻¹' V 1) H fun p => tensor (F p) (G p)) = (P.on (P.η 0 ⁻¹' V 0) H F).tens (P.on (P.η 1 ⁻¹' V 1) H G) := by
    rw [LPoint.tensor_eq _ a b]; ext; simp only [on_apply, P.Λ.inter (m 0) (m 1), mem_tens, Lin.Sub.mem_inf, mem_pow]
    exact ⟨fun h => ⟨fun b => ⟨(h.1 b).1, fun a => ((h.1 b).2 a).1⟩, fun a => ⟨(h.2 a).1, fun b => ((h.2 a).2 b).2⟩⟩,
      fun h => ⟨fun b => ⟨(h.1 b).1, fun a => ⟨(h.1 b).2 a, (h.2 a).2 b⟩⟩, fun a => ⟨(h.2 a).1, fun b => ⟨(h.1 b).2 a, (h.2 a).2 b⟩⟩⟩⟩
  have q j := (P.exact (P.η j ⁻¹' V j) H (P.axis i)).subquotient_pullback_vectorBundle (A j)
  simp only [Below, Fin.sum_univ_two, Vect.L_add, cls, Vect.cls_mul, FlatSheaf.Exact.pullbackH0_class] at h ⊢
  have ae j := (W.h0_eq_zero_iff (q j)).1 ((h j).antisymm (W.h0_nonneg (q j) _))
  refine ((W.h0_eq_zero_iff ((P.exact _ H _).subquotient_pullback_vectorBundle ((A 0).mul (A 1)))).2 ?_).le
  rw [LPoint.sup_eq _ ((A 0).bot_bundle.tensor (A 1).top_bundle) ((A 0).top_bundle.tensor (A 1).bot_bundle) (QuotientVectorBundle.mul_bundle ..),
    tens (A 0).bot_bundle (A 1).top_bundle, tens (A 0).top_bundle (A 1).bot_bundle, tens (A 0).top_bundle (A 1).top_bundle,
    ind.slopes _ (side 0 (QuotientVectorBundle.bot_bundle _)) (side 0 (QuotientVectorBundle.top_bundle _)) (q 0).le (side 1 (QuotientVectorBundle.bot_bundle _)) (side 1 (QuotientVectorBundle.top_bundle _)) (q 1).le,
    Measure.conv, ae_map_iff (by fun_prop) measurableSet_Iic]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae 0), Measure.quasiMeasurePreserving_snd.ae (ae 1)] with x a b
  linarith

def Predicts (i : Fin 2) (H : ℕ+) (N : Herm Four) : Prop := ∀ m c, slope i m N / H ^ 2 < c → ∃ U, IsOpen U ∧ m ∈ U ∧ P.Below i (P.gram ⁻¹' U) H N c

variable [Complete K]

theorem deg_on (b : MeasurableSet B) {V : QuotientVectorBundle (Four → M k)} {n : ℕ} (h : V.cls = n * Vect.L k N) (H) (ξ : Fin 2 → ℝ) :
    W.ht (ξ · • P.u) (P.on B H V.bot) - W.ht (ξ · • P.u) (P.on B H V.top) = n * ∫ ω in B, weight ξ (P.gram ω) N / H ^ 2 ∂P.Λ.law := by
  rw [integral_div, ← mul_div_assoc]; exact P.labelled.deg_eq_of_map P.invariant b h H ξ

theorem deg_axis (b : MeasurableSet B) {V : QuotientVectorBundle (Four → M k)} {n : ℕ} (h : V.cls = n * Vect.L k N) (H i) :
    W.ht (P.axis i) (P.on B H V.bot) - W.ht (P.axis i) (P.on B H V.top) = n * ∫ ω in B, slope i (P.gram ω) N / H ^ 2 ∂P.Λ.law := by
  rw [← P.deg_on b h, show P.axis i = fun j => (Pi.single i 1 : Fin 2 → ℝ) j • P.u by ext; simp [Pi.single_apply]]

variable {P} in
theorem Predicts.add (h : P.Predicts i H N) {i'} (ne : i' ≠ i) (a) (d : ℤ) : P.Predicts i H (N + d • square (onAxis i' a)) := by
  have z m : slope i m (square (onAxis i' a)) = 0 := by simp [slope_square, ne]
  intro m c l
  obtain ⟨U, o, mem, h⟩ := h m c (by simpa [z] using l)
  have b := P.measurable o.measurableSet
  refine ⟨U, o, mem, ?_⟩
  clear l
  induction d with
  | zero => simpa
  | pred d ih => simpa only [Below, sub_smul, one_smul, add_sub_assoc] using FlatSheaf.Exact.pullbackH0_sub_square_nonpos _ ih (onAxis i' a) 1
  | succ d ih =>
    rw [add_smul, one_smul, ← add_assoc]
    refine FlatSheaf.Exact.pullbackH0_add_square_nonpos (c := (∫ ω in P.gram ⁻¹' U, slope i (P.gram ω) N / H ^ 2 ∂P.Λ.law) + -c * P.Λ.law.real (P.gram ⁻¹' U)) _ ih fun n => ?_
    generalize e : Vect.L k (_ : Herm Four) = w
    induction w with | cls V =>
    refine (W.h0_sub_h1 ((P.exact ..).subquotient_pullback_vectorBundle V) _).trans ?_
    rw [P.deg_axis b (n := 1) (by rw [Nat.cast_one, one_mul]; exact e.symm), P.rk_on b, ← e]; simp [z]

theorem predicts_diag (i H d) : P.Predicts i H (diag d) := by
  have h : P.Predicts i H (∑ j, d (i, j) • square (onAxis i (Pi.single j 1))) := fun m c l => by
    simp only [Fin.sum_univ_two, map_add, map_zsmul, slope_square, if_true, rowHeight_single, zsmul_eq_mul, add_div, mul_div_assoc] at l
    obtain ⟨t, p, q⟩ := exists_between (lt_sub_iff_add_lt.2 l)
    choose V o mem b using fun j => P.exists_below i H (Pi.single j 1) (d := d (i, j)) (r := (m j j).re) (c := ![t, c - t] j) (by fin_cases j <;> simp <;> linarith)
    simp only [rowHeight_single, onAxis_single] at b ⊢
    refine ⟨{m | (m 0 0).re ∈ V 0} ∩ {m | (m 1 1).re ∈ V 1}, ((o 0).preimage (by fun_prop)).inter ((o 1).preimage (by fun_prop)), ⟨mem 0, mem 1⟩, ?_⟩
    exact add_sub_cancel t c ▸ P.below_add (fun j => (o j).measurableSet) b
  rw [diag_four, Fin.sum_univ_two]
  fin_cases i
  · simpa [add_assoc] using (h.add one_ne_zero (Pi.single 0 1) (d (1, 0))).add one_ne_zero (Pi.single 1 1) (d (1, 1))
  · rw [add_comm]; simpa [add_assoc] using (h.add zero_ne_one (Pi.single 0 1) (d (0, 0))).add zero_ne_one (Pi.single 1 1) (d (0, 1))

theorem predicts_squares (i H) (a : Fin 2 → Fin 2 → GaussianInt) (d : Fin 2 → ℤ) : P.Predicts i H (∑ j, d j • square (onAxis j (a j))) := by
  have h : P.Predicts i H (d i • square (onAxis i (a i))) := fun m c l =>
    let ⟨V, o, h⟩ := P.exists_below i H (a i) (d := d i) (r := rowHeight (a i) m) (c := c) (by simpa [slope_square, mul_div_assoc] using l)
    ⟨_, o.preimage (continuous_rowHeight (a i)), h⟩
  rw [Fin.sum_univ_two]
  fin_cases i
  exacts [h.add one_ne_zero _ _, add_comm (G := Herm Four) .. ▸ h.add zero_ne_one _ _]

end Pair
end GaussianFoundations.Points.Construction.Poincare
