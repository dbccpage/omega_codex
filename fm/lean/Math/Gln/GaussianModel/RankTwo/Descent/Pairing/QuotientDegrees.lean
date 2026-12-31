import Gln.GaussianModel.RankTwo.Descent.Pairing.TwistedSections

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology Cut

theorem Sys.IsCut.exists_isQuot {Ω : Lin} [Tensor Ω] {k : SubField Ω} {V X C Q : Sys Ω} {j η η'} (c : IsCut k V j η C X) (x : k X.source)
    (q : IsQuot Q X) (e : η * X.rank ≤ η' * Q.rank) :
    ∃ D, IsCut k V j η' D Q ∧ IsQuot D C ∧ C.rank - (1 - V.rank) ^ j * (X.rank - Q.rank) - η * X.rank ≤ D.rank := by
  obtain ⟨N, A, B, l, rfl, rfl⟩ := q
  have ⟨_, _, _, _, b, _⟩ := c
  obtain ⟨S, J, ⟨n, a, p⟩, b, o⟩ := b.exists_apart fun S => On S N ∧ On S A ∧ On S B
  have i {Z : Ω.Sub Unit} (z : On S Z) (l) := On.indep_compl z (o l)
  obtain ⟨C, h, rfl⟩ := c.exists_on b (i n) (i a)
  rw [Sys.source_mem_sys] at x
  exact ⟨_, ⟨J, C, N, B, b, (h.quot x l (i p)).mono (by simpa using e), rfl, rfl⟩, ⟨C, A, B, (inf_le_inf_right _ h.le).trans l, rfl, rfl⟩,
    by simpa [Hulls.excess_inf_right_of_le₂ h.le] using (h.quot x le_rfl (i (Class.inf _ n a))).share_quot b l (i p)⟩

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y V Q : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {i : Fin 2} {b e δ θ σ Λ : ℝ}

variable (𝓕) in
def IsQuotient (σ : ℝ) (Q X : ∀ n, Sys (Ω n)) : Prop := ∀ᶠ n in 𝓕.𝒰, IsQuot (Q n) (X n) ∧ σ * (X n).rank ≤ (Q n).rank

variable (𝓕) in
def SlopesAbove (X : ∀ n, Sys (Ω n)) (b e : ℝ) : Prop :=
  ∀ M Q σ, 0 < σ → 𝓕.Over M → 𝓕.Rational Q → 𝓕.IsQuotient σ Q (M * X) → b - e / σ ≤ 𝓕.dot 𝓕.rulings (𝓕.cls Q)

theorem IsQuotient.deficit_le (h : 𝓕.IsQuotient σ Q X) (x : 𝓕.Over X) (q : 𝓕.Over Q) (l : 0 ≤ Λ) :
    σ * (Λ - 𝓕.hullOver .univ Q Λ) ≤ Λ - 𝓕.hullOver .univ X Λ := by
  have lim {X} (x : 𝓕.Over X) := (tendsto_curry_hullOver .univ x (.of_forall fun _ => l) tendsto_const_nhds).const_sub Λ
  refine le_of_tendsto_of_tendsto ((lim q).const_mul σ) (lim x) (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [h, x, q, T.over] with n ⟨⟨N, A, B, le, e, f⟩, r⟩ x q t
  have u := T.unit_pos .univ n
  have m := sub_nonneg.2 ((q.mul t).hull_le (mul_nonneg l u.le))
  simp only [mul_comm (T.sys n), ← e, ← f, Sys.over_sys, Sys.rank_sys] at x r m ⊢
  have := Sys.deficit_mul_quot x.1 t (mul_nonneg l u.le) le
  rw [Sys.hull_mul_congr (A := N ⊓ A) (A' := A) x.1 t.source (by positivity) (by simp), Hulls.excess_self_inf₃] at this
  grw [← r] at this
  have p := x.2.2
  rw [sub_div' u.ne', sub_div' u.ne', ← mul_div_assoc]; gcongr ?_ / _
  exact le_of_mul_le_mul_left (by linarith) p

theorem Extremal.slopesAbove (x : 𝓕.Extremal X θ) : 𝓕.SlopesAbove X (2 - 2 * θ) (4 * θ ^ 2) ∧ 𝓕.SlopesAbove X (2 + 2 * θ) (2 * θ + 5 * θ ^ 2) := by
  simp only [SlopesAbove, ← forall_and]
  intro M Q σ s m q k
  obtain ⟨c, ⟨c0, c1⟩, chord, under⟩ := exists_under x.pos x.small
  have def' (r : ℝ) := (k.deficit_le (m.mul x.rational.over) q.over (sq_nonneg r)).trans
    (sub_le_sub_left (mul_comm X _ ▸ hullOver_le_mul x.rational.over m (sq_nonneg r)) _)
  have bog := bogomolov q under.nonneg under.le
  simp only [Fintype.card_fin, volume_eq_vol (.cls Q), vol_eq_dot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← hullOver_univ q.over (sq_nonneg _)] at bog
  replace bog := (abs_le_of_sq_le_sq' (b := 𝓕.dot 𝓕.rulings (𝓕.cls Q) / 2) (bog.trans (by linarith [two_mul_dot_self_le (𝓕.cls Q)]))
    (div_nonneg (Nef.cls Q).total_nonneg zero_le_two)).2
  simp only [sub_le_comm (b := _ / σ), le_div_iff₀ s]
  constructor
  · have := hullOver_mono (s := .univ) (Λ' := (1 + θ) ^ 2) q.over (sq_nonneg (1 - θ)) (by linarith [x.pos])
    linear_combination 2 * σ * (bog - chord) + σ * this + (2 * c + 1) * (def' (1 - θ) + x.lower) + 2 * θ ^ 2 * c1
  · linear_combination 2 * σ * (bog - chord) + 2 * c * (def' (1 - θ) + x.lower) + def' (1 + θ) + x.upper + 2 * θ ^ 2 * c1

theorem SlopesAbove.mul_axis (h : 𝓕.SlopesAbove X b e) (x : 𝓕.Over X) (v : 𝓕.Box V (Pi.single i δ)) : 𝓕.SlopesAbove (X * V) (b + δ) e := by
  intro M Q σ s m q k
  have d : 0 ≤ δ := by simpa [v.even.deg_eq] using 𝓕.deg_nonneg V i
  suffices h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b + δ - e / (σ - ε) - 2 * ε ≤ 𝓕.dot 𝓕.rulings (𝓕.cls Q) by
    simpa using le_of_tendsto (ContinuousAt.tendsto (x := 0) (by fun_prop (disch := simp [s.ne'])) |>.mono_left nhdsWithin_le_nhds) h
  filter_upwards [Ioo_mem_nhdsGT s] with ε ⟨ε0, lt⟩
  obtain ⟨W, w⟩ := 𝓕.exists_axis i zero_le_one
  obtain ⟨T, width, o⟩ := exists_pad (a := fun _ => ε) (fun r : ℕ => v.even.over.mul (w.even.over.pow r)) fun _ => ε0
  obtain ⟨j, t⟩ := exists_timed w.even.over (w.even.thin (by simp)) d
  obtain ⟨C, c⟩ := ((T.isPad_mul v (by simpa using o 0)).hasCut_exact t w.even (by simpa only [mul_assoc]) (by simpa using T.width_pos i)).exact t
  have c' := c.mul_right (m.mul x)
  have q' := q.mul T.rational
  replace k : 𝓕.IsQuotient σ (Q * T.sys) (T.sys * V * (M * X)) := k.mono fun n ⟨a, b⟩ => by
    rw [show T.sys * V * (M * X) = M * (X * V) * T.sys by ac_rfl, Pi.mul_apply, Pi.mul_apply _ T.sys]
    exact ⟨a.mul_right _, by simpa only [Sys.rank_mul _ (T.sys n), mul_assoc σ] using mul_le_mul_of_nonneg_right b (T.sys n).rank_nonneg⟩
  obtain ⟨η, p, lim, cut⟩ := exists_slow_pos fun η e => (c'.cut η e).and (c'.over.and k)
  obtain ⟨r, D, dc, g⟩ := q'.over.exists_isCut (η := (η · / σ))
    (cut.mono fun n ⟨c, x, q, l⟩ => c.exists_isQuot x.source q (by have := p n; grw [← l]; field_simp; rfl)) (by simpa using lim.div_const σ)
  obtain rfl : r = Real.exp (-δ) := (dc.share_le t).antisymm <| le_trans (by simp)
    (le_of_tendsto_of_tendsto (t.tendsto_pow.sub (((t.tendsto_pow.add lim).sub c'.share).div_const σ)) dc.share (by
      filter_upwards [cut, g, q'.over] with n ⟨c, x, _, l⟩ g q
      have a := mul_le_mul_of_nonneg_left ((le_div_iff₀' s).2 l) (sub_nonneg.2 ((div_le_iff₀ x.pos).2 c.share_le))
      rw [le_div_iff₀ q.pos]
      linear_combination g.2 + a + div_mul_cancel₀ ((C * (M * X)) n).rank x.pos.ne'))
  have a := h (C * M) D (σ - ε) (sub_pos.2 lt) ((c.over_left (Real.exp_pos _)).mul m) (dc.rational (Real.exp_pos _) q') <| by
    filter_upwards [g, k, c'.over, q'.over, (c'.share.const_mul (σ - ε)).eventually_lt (dc.share.const_mul σ) (by gcongr; linarith)] with n g k x q l
    rw [mul_assoc]
    refine ⟨g.1, ?_⟩
    have := (D n).rank_nonneg; have x := x.pos
    grw [← k.2] at l
    rw [← mul_div_assoc, ← mul_div_assoc, mul_div_mul_left _ _ s.ne'] at l
    exact ((div_lt_div_iff_of_pos_right x).1 l).le
  have := (𝓕.nef_rulings).dot_mono (dc.cls_le t q' w.even.rational)
  have one : 𝓕.dot 𝓕.rulings (𝓕.cls W) = 1 := by rw [dot_rulings_cls w.even.rational]; fin_cases i <;> simp [w.even.deg_eq]
  simp [cls_mul q T.rational, one, dot_rulings_cls T.rational, T.even.deg_eq, width] at this
  linarith

theorem SlopesAbove.mul_box (h : 𝓕.SlopesAbove X b e) (x : 𝓕.Over X) (v : 𝓕.Box V a) : 𝓕.SlopesAbove (X * V) (b + a 0 + a 1) e := by
  obtain ⟨F, G, f, g, eq⟩ := v.exists_axes
  refine fun M Q σ s m q k => (h.mul_axis x f).mul_axis (x.mul f.even.over) g M Q σ s m q ?_
  filter_upwards [k, eq] with n k eq
  simpa only [Pi.mul_apply, mul_assoc, eq] using k

end Varieties
end Maass
