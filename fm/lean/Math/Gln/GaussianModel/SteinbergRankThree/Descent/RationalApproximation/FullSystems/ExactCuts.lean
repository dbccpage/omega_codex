import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.FullSystems.Basic
import Gln.GaussianModel.RankTwo.TameSystems.Quotient.TaylorFormula
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.FrameIndependence

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology Real

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Z V C Q : ∀ n, Sys (Ω n)} {a b : Fin 2 → ℝ} {σ Λ τ : ℝ} {i : Fin 2} {j : I → ℕ} {κ : I → ℝ}

namespace Full

theorem exists_base {W : ℕ → ∀ n, Sys (Ω n)} (x : 𝓕.Over X) (w : ∀ r, 𝓕.Over (W r)) (l : 0 ≤ Λ) :
    ∃ O κ, 𝓕.Box O 0 ∧ (∀ n, 0 < κ n) ∧ (∀ r, 𝓕.Absorbed (O * W r) κ) ∧ 𝓕.hull X Λ ≤ 𝓕.hullIn (O * X) κ Λ := by
  choose T width ab using fun m : ℕ => exists_pad (a := fun _ => 1 / (m + 1)) w fun _ => by positivity
  obtain ⟨k, b, a, h, t⟩ := ((Stable.box_diag (b := 0) (.of_forall fun m => (T m).box) fun _ => by
    simpa only [width] using! tendsto_one_div_add_atTop_nhds_zero_nat).and ((eventually_countable_forall.2 fun r =>
      Stable.absorbed_diag (ab · r) fun m => (T m).κ_pos).and ((slow_of_eventually (.of_forall fun m : ℕ =>
        (tendsto_hullIn ((T m).over.mul x) (T m).κ_pos l).eventually_const_le
          ((sub_lt_self _ (m.one_div_pos_of_nat)).trans_le ((T m).isPad.hull_le x l)))).and slow_tendsto))).exists
  have p (n) := (T (k n)).κ_pos n
  exact ⟨_, _, b, p, a, by simpa using le_of_tendsto_of_tendsto ((Stable.tendsto_inv t).const_sub _) (tendsto_hullIn (b.even.over.mul x) p l) h⟩

theorem hullIn_cut (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) (s : 0 < σ) (x : 𝓕.Even X b) (v : 𝓕.Even V a) (o : 𝓕.Absorbed X κ)
    (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : 𝓕.hullIn C κ Λ ≤ 𝓕.hullIn C κ (∏ i, (b i - τ * a i)) := by
  have c := h.over_left s
  obtain le | le := le_total Λ (∏ i, (b i - τ * a i))
  · exact hullIn_mono c p l le
  refine Degree.le_of_small (𝓕.hullIn C κ (∏ i, (b i - τ * a i)) + · * (Λ - ∏ i, (b i - τ * a i))) fun δ d => ?_
  refine (o.sub p x.over (half_pos s) (h.half s)).hullIn_le p c d (fun K k => ?_) le_rfl le
    (Finset.prod_nonneg fun i _ => (deg_nonneg C i).trans (h.deg_le t s x v i))
  obtain ⟨r, le, k⟩ := h.sub k
  have r0 := (mul_pos d s).trans_le le
  exact ⟨k.rational r0 x.rational, k.deg_le t r0 x v⟩

theorem exists_best {c : ℝ} (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (c0 : 0 < c)
    (h : ∀ d > 0, d < c → ∃ σ > 0, ∃ C, 𝓕.IsCut V j σ C X ∧ d < σ * 𝓕.hullIn C κ Λ) : ∃ σ > 0, ∃ C, 𝓕.IsCut V j σ C X ∧ c ≤ σ * 𝓕.hullIn C κ Λ := by
  have (η) (e : 0 < η) : ∀ᶠ n in 𝓕.𝒰, ∃ C, Sys.IsCut (𝓕.const n) (V n) (j n) η C (X n) ∧
      c - η ≤ C.rank / (X n).rank * (C.hull (𝓕.const n) (Λ * κ n) / κ n) := by
    obtain ⟨d, lo, hi⟩ := exists_between (max_lt c0 (sub_lt_self c e))
    rw [max_lt_iff] at lo
    obtain ⟨σ, s, C, h, lt⟩ := h d lo.1 hi
    filter_upwards [h.cut η e, (h.share.mul (tendsto_hullIn (h.over_left s) p l)).eventually_const_le (lo.2.trans lt)] with n a b using ⟨_, a, b⟩
  obtain ⟨η, -, e, h⟩ := exists_slow_pos this
  obtain ⟨σ, C, h, le⟩ := x.exists_isCut h e
  have s : c - 0 ≤ σ * Λ := le_of_tendsto_of_tendsto (e.const_sub c) (h.share.mul_const Λ) <| by
    filter_upwards [le, h.isSub, x] with n le ⟨K, N, A, k, _, eC, eX⟩ x
    obtain z | z := (C n).rank_nonneg.eq_or_lt
    · simpa [← z] using le
    have o : (C n).Over (𝓕.const n) (𝓕.field n) := by
      rw [← eC, Sys.over_sys]
      exact ⟨k, (Sys.over_sys.1 (eX ▸ x)).2.1, by simpa [← eC] using z⟩
    exact le.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (p n)).2 (o.hull_le (mul_nonneg l (p n).le))) (div_pos z x.pos).le)
  replace s : 0 < σ := pos_of_mul_pos_left (by linarith) l
  exact ⟨σ, s, C, h, by simpa using le_of_tendsto_of_tendsto (e.const_sub c) (h.share.mul (tendsto_hullIn (h.over_left s) p l)) le⟩

theorem exists_cut (x : 𝓕.Even X b) (t : 𝓕.Timed V j τ) (v : 𝓕.Even V a) (axis : a 0 * a 1 = 0) (p : ∀ n, 0 < κ n)
    (o : ∀ r : ℕ, 𝓕.Absorbed (X * V ^ r) κ) (full : ∏ i, b i ≤ 𝓕.hullIn X κ (∏ i, b i)) (lt : ∀ i, 0 < b i - τ * a i) :
    ∃ C, 𝓕.IsCut V j (exp (-τ)) C X ∧ BoxLike 𝓕 C ∧ 𝓕.deg C = fun i => b i - τ * a i := by
  have e (r : ℕ) : 𝓕.Even (X * V ^ r) fun i => b i + r * a i := by
    induction r with
    | zero => simpa
    | succ r e => convert e.mul v using 1; exacts [by rw [pow_succ, mul_assoc], by ext; simp; ring]
  have ab : 𝓕.Absorbed X κ := by simpa using o 0
  have u0 := Finset.prod_pos (s := .univ) fun i _ => lt i
  have b0 := Finset.prod_nonneg (s := .univ) fun i _ => x.nonneg i
  obtain ⟨P, P0, line⟩ : ∃ P ≥ 0, ∀ z, ∏ i, (b i + z * a i) = ∏ i, b i + z * P := ⟨a 0 * b 1 + a 1 * b 0,
    add_nonneg (mul_nonneg (v.nonneg 0) (x.nonneg 1)) (mul_nonneg (v.nonneg 1) (x.nonneg 0)), fun z => by
      simp only [Fin.prod_univ_two]; linear_combination z ^ 2 * axis⟩
  have eu : ∏ i, (b i - τ * a i) = ∏ i, b i - τ * P := by simpa only [neg_mul, ← sub_eq_add_neg] using line (-τ)
  obtain ⟨σ, s, C, c, le⟩ := exists_best (V := V) (j := j) x.over p u0.le (mul_pos (exp_pos (-τ)) u0) fun d d0 hi => by
    by_contra! n
    have q := Quotients.le_of_cuts x.over p t (D := ∏ i, b i + P + 1) (f := fun r => if r = 0 then d else exp (-τ) * (∏ i, b i + (r - τ) * P))
      (fun r Λ l => by
        refine ((hullIn_mono (e r).over p l (le_max_left ..)).trans ((o r).even p (e r) (le_max_right ..)).le).trans_lt ?_
        grw [line, Varieties.hullIn_le (e r).over p (by positivity), show (4 : ℝ) = 1 + 3 by norm_num, ← one_add_mul_le_pow (by norm_num)]
        rw [← sub_pos]; ring_nf; positivity)
      (fun r σ C c Λ l => by
        have z : 0 ≤ ∏ i, b i + (r - τ) * P := by linarith [mul_nonneg r.cast_nonneg P0]
        obtain rfl | s := c.nonneg.eq_or_lt
        · rw [zero_mul]; positivity
        split
        · simp only [‹r = 0›, pow_zero, mul_one] at c
          grw [hullIn_cut c t s x v ab p l, n σ s C c]
        · grw [c.hullIn_le t s (e r) v (o r) p l, ← c.share_le t]
          simp only [add_sub_assoc, ← sub_mul, line, le_rfl])
      ((((Cut.hasSum_poly τ (∏ i, b i) P 0 0).mul_left (exp (-τ))).sub (hasSum_ite_eq 0 (exp (-τ) * (∏ i, b i - τ * P) - d))).congr_fun
        fun r => by by_cases h : r = 0 <;> simp [h] <;> ring) b0
    have w : exp (-τ) * exp τ = 1 := by simp [← exp_add]
    exact hi.not_ge (by linear_combination q + full + (∏ i, b i) * w + exp (-τ) * eu)
  have y := c.rational s x.rational
  obtain rfl := (c.share_le t).antisymm (le_of_mul_le_mul_right (by grw [le, Varieties.hullIn_le y.over p u0.le]) u0)
  refine ⟨C, c, boxLike_of_hull y lt (c.deg_le t s x v) ((le_of_mul_le_mul_left le s).trans ?_)⟩
  refine (ab.sub p x.over (half_pos s) (c.half s)).hullIn_le_of_hull p y.over (fun Λ =>
    hull_le_of_vol (f := fun w => ∏ i, ((b + w) i - τ * a i)) y (by fun_prop) (by rw [add_zero]) u0.le fun T K δ d k => ?_) u0.le
  obtain ⟨r, le, k⟩ := (c.mul_right T.over).sub k
  have r0 := (mul_pos d s).trans_le le
  exact vol_le_of_deg (k.rational r0 (x.mul T.even).rational) (k.deg_le t r0 (x.mul T.even) v)

variable (𝓕) in
structure IsQuot (Q X : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓕.Rational Q
  share : ∃ σ > 0, ∀ᶠ n in 𝓕.𝒰, Cut.IsQuot (Q n) (X n) ∧ σ * (X n).rank ≤ (Q n).rank

omit [∀ n, Complete (Ω n)] in
theorem IsQuot.mul_right (h : IsQuot 𝓕 Q X) (v : 𝓕.Rational V) : IsQuot 𝓕 (Q * V) (X * V) :=
  ⟨h.1.mul v, h.2.imp fun σ k => ⟨k.1, k.2.mono fun n k =>
    ⟨k.1.mul_right _, by simpa [mul_assoc] using mul_le_mul_of_nonneg_right k.2 (V n).rank_nonneg⟩⟩⟩

theorem IsQuot.exists_cut (h : IsQuot 𝓕 Q X) (c : 𝓕.IsCut V j (exp (-τ)) C X) (t : 𝓕.Timed V j τ) : ∃ D, 𝓕.IsCut V j (exp (-τ)) D Q ∧ IsQuot 𝓕 D C := by
  obtain ⟨q, σ, s, l⟩ := h
  obtain ⟨η, p, e, h⟩ := exists_slow_pos c.cut
  obtain ⟨r, D, d, g⟩ := q.over.exists_isCut (V := V) (j := j) (η := (η · / σ))
    (P := fun n D => Cut.IsQuot D (C n) ∧ (C n).rank - (1 - (V n).rank) ^ j n * ((X n).rank - (Q n).rank) - η n * (X n).rank ≤ D.rank) (by
      filter_upwards [h, c.over, l] with m c x ⟨⟨N, A, B, l, eQ, eX⟩, le⟩
      simp only [← eQ, ← eX, Sys.rank_sys, Sys.over_sys] at c x le ⊢
      have ⟨_, _, _, _, b, _⟩ := c
      obtain ⟨S, J, ⟨n, a, w⟩, b, o⟩ := b.exists_apart fun S => On S N ∧ On S A ∧ On S B
      have i {Z : (Ω m).Sub Unit} (z : On S Z) (l) := On.indep_compl z (o l)
      obtain ⟨K, h, eC⟩ := c.exists_on b (i n) (i a)
      exact ⟨_, ⟨J, K, N, B, b, (h.quot x.1 l (i w)).mono (by have := p m; grw [← le]; field_simp; rfl), rfl, rfl⟩,
        ⟨K, A, B, (inf_le_inf_right _ h.le).trans l, rfl, eC⟩,
        by simpa [← eC, Hulls.excess_inf_right_of_le₂ h.le] using (h.quot x.1 le_rfl (i (Class.inf _ n a))).share_quot b l (i w)⟩) (by simpa using e.div_const σ)
  obtain rfl : r = exp (-τ) := (d.share_le t).antisymm <| le_of_eq_of_le (by simp) <|
    le_of_tendsto_of_tendsto (t.tendsto_pow.sub (((t.tendsto_pow.add e).sub c.share).div_const σ)) d.share <| by
      filter_upwards [h, c.over, l, g, q.over] with n c x l g q
      have a := mul_le_mul_of_nonneg_left ((le_div_iff₀' s).2 l.2) (sub_nonneg.2 ((div_le_iff₀ x.pos).2 c.share_le))
      rw [le_div_iff₀ q.pos]
      linear_combination g.2 + a + div_mul_cancel₀ (C n).rank x.pos.ne'
  refine ⟨D, d, d.rational (exp_pos _) q, exp (-τ) / 2 * σ, by positivity, ?_⟩
  filter_upwards [g, l, c.isSub, d.half (exp_pos _)] with n g l c d using ⟨g.1, by grw [c.rank_le, mul_assoc, l.2, d.2]⟩

theorem IsQuot.exists_step (q : IsQuot 𝓕 Q Z) (z : BoxLike 𝓕 Z) (a) (a0 : ∀ i, 0 ≤ a i) (ne : a ≠ 0) (axis : a 0 * a 1 = 0) (lt : ∀ i, a i < 𝓕.deg Z i) :
    ∃ C D, IsQuot 𝓕 D C ∧ BoxLike 𝓕 C ∧ 𝓕.deg C = 𝓕.deg Z - a ∧ 𝓕.cls D + ∑ i, a i • 𝓕.ruling i ≤ 𝓕.cls Q := by
  obtain ⟨V, v⟩ := 𝓕.exists_box a0
  obtain ⟨j, t⟩ := exists_timed v.even.over (v.even.thin ne) zero_le_one
  obtain ⟨O, κ, o, p, ab, full⟩ := exists_base z.rational.over (fun r => z.rational.over.mul (v.even.over.pow r))
    (Finset.prod_nonneg (s := .univ) fun i _ => 𝓕.deg_nonneg Z i)
  simp only [z.hull_prod, ← mul_assoc, mul_comm O Z] at full ab
  obtain ⟨C, c, box, deg⟩ := Full.exists_cut (by simpa using z.even.mul o.even) t v.even axis p ab full (by simpa only [one_mul, sub_pos])
  have r := q.mul_right o.even.rational
  obtain ⟨D, d, h⟩ := r.exists_cut c t
  exact ⟨C, D, h, box, by simpa using! deg, by simpa [cls_mul q.1 o.even.rational, o.cls_eq, v.cls_eq] using d.cls_le t r.1 v.even.rational⟩

end Full

theorem BoxLike.cls_le_quot (z : BoxLike 𝓕 Z) (q : Full.IsQuot 𝓕 Q Z) : 𝓕.cls Z ≼ 𝓕.cls Q := fun α n => by
  rw [z.dot_eq]
  refine le_of_eq_of_le (one_mul _).symm (le_of_tendsto (x := 𝓝[<] 1) ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _) ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨t0, t1⟩
  have p := z.deg_pos
  obtain ⟨C, D, d, c, e, h⟩ := q.exists_step z ![t * 𝓕.deg Z 0, 0] (by simp [p, t0.le]) (by simp [t0.ne', (p _).ne']) (by simp) (by simp [p, t1])
  obtain ⟨-, E, -, -, -, k⟩ := d.exists_step c ![0, t * 𝓕.deg Z 1] (by simp [p, t0.le]) (by simp [t0.ne', (p _).ne']) (by simp) (by simp [e, p, t1])
  replace h := n.dot_mono h
  replace k := n.dot_mono k
  simp at h k ⊢
  linarith [n.dot_nonneg (.cls E)]

end SteinbergRankThree.Descent
