import Gln.GaussianModel.MaassForms.Curve.Places.Presentations

namespace Maass.Curve.Actual

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology MeasureTheory Places Set

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {ι : Type} [Finite ι] {F H : Ω.Sheaf ι} {I I' : ℕ → Ω.Sheaf Unit} {J J' d : Ω.Place → ℝ} {ε : ℝ}

theorem Close.lenMod_le (c : Close ε F H) (i : Integrable J) : lenMod J F ≤ lenMod J H + ε := by
  have s : sat (F ⊔ H) = sat H := by simp [c.1]
  have : lenMod J (F ⊔ H) - lenMod J H ≤ ∫ p, locLen H p - locLen (F ⊔ H) p := by
    rw [lenMod_sub i]
    refine integral_mono_ae ((integrable_lenTo _ i).sub (integrable_lenTo _ i)) ((integrable_locLen _).sub (integrable_locLen _)) ?_
    filter_upwards [ae_integrableOn_tail H, ae_integrableOn_tail (F ⊔ H)] with p a b
    rw [lenTo, lenTo, locLen, locLen, ← integral_sub a b, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
    have := a.sub' b
    simp only [sheafCorank, s, sub_sub_sub_cancel_left, sub_sub_sub_cancel_right] at this ⊢
    exact setIntegral_mono_set this (.of_forall fun a => sub_nonneg.2 (tail_anti le_sup_right p a)) Ioc_subset_Ioi_self.eventuallyLE
  rw [integral_sub (integrable_locLen _) (integrable_locLen _), integral_locLen, integral_locLen] at this
  have l : height H - _ ≤ ε := c.len_le
  linarith [hiddenLength_anti (le_sup_right (a := F) (b := H)) s.le, lenMod_mono i (le_sup_left (a := F) (b := H))]

theorem exists_sharp (t : TendsTo I J) (i : Integrable d) (pos : 0 ≤ d) (z : 0 < ε) : ∃ n e, Integrable e ∧ ∫ p, e p ≤ ε ∧ ∀ᵐ p, 0 ≤ e p ∧
    (∀ a ≥ 0, a + d p ≤ J p → d p * (1 - tail (I n) p a) ≤ e p) ∧ d p * tail (I n) p (J p + d p) ≤ e p := by
  obtain ⟨n, h⟩ := (((t.waste.add t.lenMod).add (t.cork.mul_const (∫ p, d p))).eventually_le_const (by simpa using z)).exists
  have i₁ := integrable_locLen (I n)
  have i₂ := integrable_lenTo (I n) t.integrable
  have i₃ := t.integrable
  refine ⟨n, fun p => locLen (I n) p + 2 * lenTo (I n) p (J p) - rk (sat (I n)) * J p + sheafCorank (I n) * d p, by fun_prop, ?_, ?_⟩
  · rw [integral_add (by fun_prop) (by fun_prop), integral_sub (by fun_prop) (by fun_prop), integral_add i₁ (by fun_prop)]
    simp only [integral_const_mul, integral_locLen, waste, lenMod] at h ⊢
    linarith [hiddenDegree_nonneg (I n)]
  filter_upwards [t.nonneg, ae_rk_mul_le (I n)] with p (j : 0 ≤ J p) l
  have c := mul_nonneg (sheafCorank_nonneg (I n)) (pos p)
  have q := lenTo_nonneg (I n) p
  have pos : 0 ≤ d p := pos p
  refine ⟨by linarith [l (J p), q (J p)], fun a x y => ?_, ?_⟩
  · have := le_lenTo_sub (I n) p x (b := J p) (by linarith)
    rw [Nat.card_unique, Nat.cast_one] at this
    nlinarith [l (J p), q a, tail_le_one (I n) p a]
  · have := lenTo_sub_le (I n) p j (le_add_of_nonneg_right pos)
    rw [Nat.card_unique, Nat.cast_one] at this
    rw [sheafCorank_unit]; linarith [l (J p + d p), q (J p)]

theorem exists_share {F H : Ω.Sheaf Unit} (f : images ⊤ F) (h : images ⊤ H) : ∃ (κ : Type) (_ : Finite κ) (K : Ω.Sheaf κ) (r : ℝ), images ⊤ K ∧
    ∀ᵐ p, ∀ a, share K p - r ∈ Icc (tail H p a - tail F p a) (1 - tail F p a + tail H p a) := by
  obtain ⟨κ, _, Y, f, -, b, rfl⟩ := f
  obtain ⟨g, s⟩ := exists_apart (sheaf Y) H
  refine ⟨κ, ‹_›, sheaf Y ⊓ (move g H).comap f, Nat.card κ - rk Y, Class.inf _ (images_sheaf trivial) (Class.comap _ (images_move (fun _ => id) h)), ?_⟩
  filter_upwards [tail_inf_comap f b s.symm, ae_tail_zero (sheaf Y ⊓ (move g H).comap f)] with p e z a
  rw [← z, e, add_sub_cancel_left, law_move]
  have k {s t u : Set (ENNReal × ENNReal)} (l : s ⊆ t ∪ u) :=
    (measureReal_mono (μ := (law ((sheaf Y).map f) p).prod (law H p)) l).trans (measureReal_union_le t u)
  constructor
  · simpa [tail] using k (s := univ ×ˢ Ioi (.ofReal a)) (t := {e | e.1 < e.2}) (u := Ioi (.ofReal a) ×ˢ univ) fun e m =>
      (lt_or_ge e.1 e.2).imp_right fun l => ⟨lt_of_lt_of_le m.2 l, trivial⟩
  · simpa [tail, -compl_Ioi, probReal_compl_eq_one_sub] using k (s := {e | e.1 < e.2}) (t := (Ioi (.ofReal a))ᶜ ×ˢ univ) (u := univ ×ˢ Ioi (.ofReal a))
      fun e m => (em' (.ofReal a < e.1)).imp (⟨·, trivial⟩) fun l => ⟨trivial, l.trans m⟩

variable {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {E : Divisor G P}

include W in
theorem exists_untwisted (t : TendsTo I J) : ∃ I' : ℕ → Ω.Sheaf Unit, (∀ n, images ⊤ (I' n) ∧ sat (I' n) = sat (I n)) ∧ TendsTo I' J := by
  obtain ⟨u, -, pos, z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose I' i c using fun n => exists_close W (I n) (pos n)
  exact ⟨I', fun n => ⟨i n, (c n).1.symm⟩, tendsTo_of_height_le t.integrable t.nonneg (t.cork.congr fun n => by rw [sheafCorank, (c n).1, sheafCorank])
    (squeeze_zero (by simp) (fun n => (c n).symm.lenMod_le t.integrable) (by simpa using t.lenMod.add z)) (by simpa using t.height.add z)
    fun n => (c n).symm.height_le⟩

theorem exists_lattices (E : Divisor G P) : ∃ I : ℕ → Ω.Sheaf Unit, (∀ n, images ⊤ (I n) ∧ sat (I n) = ⊤) ∧ TendsTo I (order (W.div E)) := by
  have p := W.div_nonneg E
  simpa using exists_untwisted W (I := fun _ => ideal (W.div E)) ⟨integrable_order (W.div E), .of_forall (order_nonneg _), by simp [sheafCorank],
    by simp [lenMod_order p], by simp [height_ideal p, integral_order p]⟩

theorem exists_compare (d : v.Div E) (t : TendsTo I J) (t' : TendsTo I' J') (z : 0 < ε) : ∃ A e, Integrable e ∧ ∫ p, e p ≤ ε ∧ ∀ᵐ p, 0 ≤ e p ∧
    order (W.div A) p ≤ order (W.div E) p ∧ (J p + 2 * order (W.div E) p ≤ J' p → order (W.div E) p - order (W.div A) p ≤ e p) ∧
      (J' p + 2 * order (W.div E) p ≤ J p → order (W.div A) p ≤ e p) := by
  have := W.isRich
  obtain ⟨I, i, t⟩ := exists_untwisted W t
  obtain ⟨I', i', t'⟩ := exists_untwisted W t'
  obtain ⟨n, e, j, l, h⟩ := exists_sharp t (integrable_order (W.div E)) (order_nonneg _) (half_pos z)
  obtain ⟨n', e', j', l', h'⟩ := exists_sharp t' (integrable_order (W.div E)) (order_nonneg _) (half_pos z)
  obtain ⟨κ, _, _, r, ⟨_, _, X, f, -, b, rfl⟩, s⟩ := exists_share (i n).1 (i' n').1
  let c (y : P) := max (min (Nat.card κ - rk ((v.val y X).map f) - r) 1) 0
  let A : Divisor G P := ⟨fun y => E y * c y, fun y => mul_nonneg (E.nonneg y) (le_max_right ..), fun y => (E.continuous_orbit y).mul (by
    have : Continuous fun Y => max (min (Nat.card κ - rk (Lin.Sub.map (L := Ω) f Y) - r) 1) 0 := by fun_prop
    exact this.comp (v.continuous_val (W.field X) y)), E.eventually_zero.mono fun y h => by simp [h]⟩
  refine ⟨A, fun p => e p + e' p, j.add j', by rw [integral_add j j']; linarith, ?_⟩
  have : ∀ᵐ p, order (W.div A) p = order (W.div E) p * max (min (share ((sheaf X).map f) p - r) 1) 0 := by
    filter_upwards [ae_over W E, ae_mul W A E, ae_mono W (A := A) (B := E) fun y => mul_le_of_le_one_right (E.nonneg y) (by simp [c])] with p o m l
    obtain z | z := (order_nonneg (W.div E) p).eq_or_lt
    · rw [← z, zero_mul]; exact (l.trans z.ge).antisymm (order_nonneg ..)
    obtain ⟨y, o, q⟩ := o z
    rw [share_map p f b, o.val_eq (d y q.ne'), ← val_map p f (W.neutral_iff.2 (v.const_val (d y q.ne') (W.field X))), Spec.rk_eq]
    exact mul_right_cancel₀ q.ne' ((m y o).trans (by simp only [A, c, Divisor.coe_mk]; ring))
  filter_upwards [this, s, h, h', t.nonneg, t'.nonneg] with p a s ⟨x, lo, hi⟩ ⟨x', lo', hi'⟩ (j : 0 ≤ J p) (j' : 0 ≤ J' p)
  have o := order_nonneg (W.div E) p
  rw [a]
  refine ⟨add_nonneg x x', mul_le_of_le_one_right o (by simp), fun l => ?_, fun l => ?_⟩
  · have := mul_le_mul_of_nonneg_left (le_max_of_le_left (c := 0) (le_min (s (J p + order (W.div E) p)).1
      ((sub_le_self _ (tail_nonneg ..)).trans (tail_le_one ..)))) o
    linarith [lo' _ (add_nonneg j o) (by linarith)]
  · have := mul_le_mul_of_nonneg_left (max_le ((min_le_left _ 1).trans (s (J' p + order (W.div E) p)).2)
      (add_nonneg (sub_nonneg.2 (tail_le_one ..)) (tail_nonneg ..))) o
    linarith [lo _ (add_nonneg j' o) (by linarith)]

theorem exists_near_div (d : v.Div E) (t : TendsTo I J) (z : 0 < ε) : ∃ A ≤ E, ∫ p, |min (J p) (order (W.div E) p) - order (W.div A) p| ≤ ε := by
  obtain ⟨n, small, pos⟩ := (((tendsto_const_div_atTop_nhds_zero_nat E.mass).eventually_le_const (show 0 < ε / 6 by positivity)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨D, d, m, s⟩ : ∃ D, v.Div D ∧ D.mass ≤ ε / 6 ∧ ∀ᵐ p, order (W.div E) p = n * order (W.div D) p :=
    ⟨(n : ℝ)⁻¹ • E, d.smul _, by simpa [inv_mul_eq_div], (ae_smul W (c := (n : ℝ)⁻¹) (by simp) E).mono fun p h => by rw [h]; field_simp⟩
  have key (k : ℕ) : ∀ ε > 0, ∃ A e, Integrable e ∧ ∫ p, e p ≤ ε ∧ ∀ᵐ p, 0 ≤ e p ∧ order (W.div A) p ≤ k * order (W.div D) p ∧
      order (W.div A) p ∈ Icc (min (J p - 2 * order (W.div D) p) (k * order (W.div D) p) - e p) (J p + 3 * order (W.div D) p + e p) := by
    induction k with
    | zero =>
      refine fun ε z => ⟨0, 0, integrable_zero .., by simpa using z.le, ?_⟩
      filter_upwards [ae_zero W, t.nonneg] with p h (j : 0 ≤ J p)
      have := order_nonneg (W.div D) p
      rw [h]; simp; positivity
    | succ k ih =>
      intro ε z
      obtain ⟨A, e, i, l, h⟩ := ih _ (half_pos z)
      obtain ⟨I', -, t'⟩ := exists_lattices W ((k : ℝ) • D)
      obtain ⟨B, e', i', l', h'⟩ := exists_compare W d t' t (half_pos z)
      refine ⟨A + B, fun p => e p + e' p, i.add i', by rw [integral_add i i']; linarith, ?_⟩
      filter_upwards [h, h', ae_add W A B, ae_smul W k.cast_nonneg D] with p h h' a b
      have := order_nonneg (W.div B) p
      simp only [a, b, mem_Icc, Nat.cast_succ, add_one_mul] at h h' ⊢
      generalize k * order (W.div D) p = x at h h'
      clear * - h h' this; grind
  obtain ⟨A, e, i, l, h⟩ := key n _ (half_pos z)
  have j := (integrable_order (W.div D)).const_mul 3
  refine ⟨A ⊓ E, inf_le_right, (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (j.add i) ?_).trans ?_⟩
  · filter_upwards [h, s, ae_inf W A E] with p h s a
    have := order_nonneg (W.div D) p
    simp only [a, ← s, mem_Icc, Pi.add_apply] at h ⊢
    clear * - h this; grind
  · rw [integral_add' j i, integral_const_mul, integral_div W d]; linarith

end Maass.Curve.Actual
