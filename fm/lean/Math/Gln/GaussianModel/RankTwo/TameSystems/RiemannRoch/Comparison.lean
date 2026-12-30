import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.Basic

namespace Maass.Varieties.Rate
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N M X Y Z V W B C C' E K : ∀ n, Sys (Ω n)} {j : I → ℕ} {b c f m m' q q' s t σ σ' τ θ η Λ D : ℝ}

theorem DegreeDimensionBound.hasCut (h : DegreeDimensionBound 𝓕 B m q) (v : 𝓕.Box V fun _ => t) (t0 : 0 < t) (time : 𝓕.Timed B j τ)
    (lt : 2 * τ * t ^ 2 + 4 * (τ * m) ^ 2 + 3 * τ * q < θ * t ^ 2) : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, 𝓕.HasCut B j (1 - θ) (T.sys * V) := by
  obtain ⟨ε, e, lt⟩ := Degree.exists_small (fun ε => 2 * τ * t ^ 2 + 4 * (τ * m) ^ 2 + 3 * τ * q + 2 * ε * (τ + 1 + 2 * t + 2 * ε)) (by simpa using lt)
  filter_upwards [(v.mild.mul h.mild).choose_spec.late e, eventually_width_le_of_mem .univ e] with T late small
  obtain ⟨σ, C, cut, le⟩ := time.exists_cut_of_le (T.over.mul v.even.over) T.κ_pos (by simpa only [mul_assoc] using late)
  refine ⟨σ, C, ?_, cut⟩
  have a := T.isPad.hull_le_sub v.even.over (sq_nonneg t) (cut.isSub.and (le _ (lt_add_of_pos_right _ e))) cut.share
  have b := cut.hull_le_spread time (T.even.mul v.even).spread h.lower t (sq_nonneg t)
  simp only [v.hull_eq (sq_nonneg t), Finset.prod_const, Finset.card_univ, Fintype.card_fin, min_self] at a
  simp only [(T.even.mul v.even).deg_eq, Pi.add_apply, Real.sq_sqrt h.nonneg] at b
  have τ0 := time.nonneg
  have q0 := h.nonneg
  have sq (i) : (T.width i - τ * 𝓕.deg B i) ^ 2 ≤ ε ^ 2 + (τ * m) ^ 2 := by
    have := T.width_pos i
    have := 𝓕.deg_nonneg B i
    calc _ ≤ T.width i ^ 2 + (τ * 𝓕.deg B i) ^ 2 := by nlinarith [show 0 ≤ T.width i * (τ * 𝓕.deg B i) by positivity]
      _ ≤ _ := by gcongr; exacts [small i (by simp), h.deg i]
  have c := mul_le_of_le_one_left (by positivity : 0 ≤ (t / 2 + T.width 0 - τ * 𝓕.deg B 0) ^ 2 + (t / 2 + T.width 1 - τ * 𝓕.deg B 1) ^ 2 + τ * q)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 τ0))
  refine le_of_mul_le_mul_left ?_ (pow_pos t0 2)
  linarith [sq 0, sq 1, mul_le_mul_of_nonneg_left (add_le_add (small 0 (by simp)) (small 1 (by simp))) t0.le, mul_le_mul_of_nonneg_left (h.dim_le v) τ0]

theorem newton_box (x : 𝓕.Over X) (w : 𝓕.Box W fun _ => s) (l : 0 ≤ Λ) :
    𝓕.hull X Λ + s * (𝓕.hullOver {0} X Λ + 𝓕.hullOver {1} X Λ) ≤ 𝓕.hull (X * W) (Λ + s * Λ + s * Λ) := by
  obtain ⟨V, v, e⟩ := w.exists_factors
  have s0 : 0 ≤ s := w.even.nonneg 0
  have box (i) := (v i).box (i := i) fun j h => Pi.single_eq_of_ne h _
  have a := newton (s := .univ) (Finset.mem_univ 0) x (box 0) l l
  have b := newton (s := .univ) (Finset.mem_univ 1) (x.mul (v 0).over) (box 1) (by positivity : 0 ≤ Λ + s * Λ) l
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide] at a
  rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, hullOver_congr (X := X * V 0 * V 1) (Y := X * W) (e.mono fun n h => by simp [← h, mul_assoc])] at b
  rw [← hullOver_univ x l, ← hullOver_univ (x.mul w.even.over) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (hullOver_le_mul (s := {0}) x (v 0).over l) s0]

theorem cut_mono (c : 𝓕.IsCut B j σ C X) (c' : 𝓕.IsCut B j σ' C' X) (p : 0 < σ') (h : ∀ᶠ n in 𝓕.𝒰, (C n).IsSub (𝓕.const n) (C' n)) (o : 𝓕.Over M) (s)
    (l : 0 ≤ Λ) : σ * 𝓕.hullOver s (C * M) Λ ≤ σ' * 𝓕.hullOver s (C' * M) Λ := by
  have o' := (c'.over_left p).mul o
  obtain rfl | q := c.nonneg.eq_or_lt
  · simpa using mul_nonneg p.le (hullOver_nonneg o' l)
  have := hullOver_tail (s := s) (K := C * M) (σ := σ / σ') o' ((h.and o).mono fun _ h => h.1.mul_right h.2.1)
    (((c.mul_right o).share.div (c'.mul_right o).share p.ne').congr' (Eventually.mono (c.over.mul o) fun n h => div_div_div_cancel_right₀ h.pos.ne' ..)) le_rfl l
  rwa [hullOver_zero o', hullOver_zero ((c.over_left q).mul o), sub_zero, sub_zero, div_mul_eq_mul_div, div_le_iff₀' p] at this

theorem two_cuts (c : 𝓕.IsCut B j σ C (X * M)) (c' : 𝓕.IsCut B j σ' C' X) (p : 0 < σ') (time : 𝓕.Timed B j τ) (o : 𝓕.Over M) (w : 𝓕.Box W fun _ => s)
    (l : 0 ≤ Λ) : σ * 𝓕.hullOver .univ C Λ + σ' * (s * (𝓕.hullOver {0} M Λ + 𝓕.hullOver {1} M Λ) + τ * 𝓕.hull (M * W * B) Λ) ≤
      𝓕.hullOver .univ (X * M * W) (Real.exp (-τ) * (Λ + s * Λ + s * Λ + τ * Λ)) := by
  obtain ⟨ρ, D, d, -, le, sub⟩ := c.sup (c'.mul_right o)
  have r := p.trans_le le
  have s0 : 0 ≤ s := w.even.nonneg 0
  have oD := d.over_left r
  have oW := w.even.over
  have a := (d.mul_right oW).hullOver_le (p := fun r => if r = 0 then Λ + s * Λ + s * Λ else Λ) (Λ := Real.exp (-τ) * (Λ + s * Λ + s * Λ + τ * Λ))
    time .univ 2 (fun _ _ => by positivity) (by simp [Finset.sum_range_succ])
  simp [Finset.sum_range_succ] at a
  rw [hullOver_univ (oD.mul oW) (by positivity)] at a
  have b := cut_mono c d r (sub.mono fun _ h => h.1) .one .univ l
  have e {E} (e : 𝓕.Over E) (s) : σ' * 𝓕.hullOver s (M * E) Λ ≤ ρ * 𝓕.hullOver s (D * E) Λ := by
    grw [← cut_mono (c'.mul_right o) d r (sub.mono fun _ h => h.2) e s l, hullOver_le_mul (o.mul e) (c'.over_left p) l, mul_comm _ C', mul_assoc]
  have e₀ := add_le_add (e .one {0}) (e .one {1})
  have e₁ := e (oW.mul time.over) .univ
  simp only [mul_one, ← mul_assoc] at b e₀ e₁
  rw [hullOver_univ oD l] at b
  rw [hullOver_univ ((o.mul oW).mul time.over) l] at e₁
  linarith [mul_le_mul_of_nonneg_left (newton_box oD w l) r.le, mul_le_mul_of_nonneg_left e₀ s0, mul_le_mul_of_nonneg_left e₁ time.nonneg]

variable (𝓕) in
def Cuttable (X B : ∀ n, Sys (Ω n)) (c D : ℝ) : Prop := ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ᶠ Λ in atTop, ∀ᶠ n in 𝓕.𝒰, ∃ K : Sys (Ω n),
  K.IsSub (𝓕.const n) (T.sys n * X n) ∧ (T.sys n * X n).size - K.size ≤ (T.sys n * X n).rank * (c * T.κ n) ∧
    K.rank * (K * B n).hull (𝓕.const n) (Λ * T.κ n) ≤ (T.sys n * X n).rank * (D * T.κ n)

theorem cuttable_self (x : Mild 𝓕 X) (b : Mild 𝓕 B) (h : 𝓕.dim (X * B) < D) : Cuttable 𝓕 X B 0 D :=
  (eventually_counting.1 ((x.mul b).count.eventually_le_const h)).mono fun T h => h.mono fun Λ h => (h.and (T.over.mul x.over)).mono fun n ⟨h, o⟩ =>
    ⟨_, .refl o.1, by simp, mul_le_mul_of_nonneg_left (by simpa only [Pi.mul_apply, mul_assoc] using (div_le_iff₀ (T.κ_pos n)).1 h) o.pos.le⟩

theorem Cuttable.exists_cut (h : Cuttable 𝓕 X B c D) (x : 𝓕.Over X) (time : 𝓕.Timed B j τ) : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ,
    ∃ σ C, 𝓕.IsCut B j σ C (T.sys * X) ∧ ∀ Λ, 0 ≤ Λ → 𝓕.hull X Λ ≤ σ * 𝓕.hullOver .univ C Λ + (c + τ * D) := by
  filter_upwards [h] with T h
  obtain ⟨k, h, pos, top⟩ := ((slow_of_eventually (tendsto_natCast_atTop_atTop.eventually h)).and (slow_pos.and slow_tendsto)).exists
  obtain ⟨σ, C, cut, le⟩ := (T.over.mul x).exists_isCut (V := B) (j := j) (η := fun n => j n * (B n).rank * D / k n)
    (P := fun n C => (T.sys n * X n).size - C.size ≤ (c + j n * (B n).rank * D) * T.κ n * (T.sys n * X n).rank) (by
      filter_upwards [h, time.over] with n ⟨K, s, a, b⟩ o
      obtain ⟨C, cut, le⟩ := Rate.exists_cut (𝓕.term n).rich s o (mul_pos (Nat.cast_pos.2 (pos n)) (T.κ_pos n)) (j n) b
      rw [← mul_assoc, mul_div_mul_right _ _ (T.κ_pos n).ne'] at cut
      exact ⟨C, cut, by linarith⟩) ((time.time.mul_const D).div_atTop (tendsto_natCast_atTop_atTop.comp top))
  refine ⟨σ, C, cut, fun Λ l => le_of_forall_pos_le_add fun ε e => ?_⟩
  rw [← hullOver_univ x l, add_assoc]
  refine T.hullOver_le_sub x l (cut.isSub.and ?_) cut.share
  filter_upwards [le, ((time.time.mul_const D).const_add c).eventually_le_const (lt_add_of_pos_right _ e)] with n a b
  have := T.κ_pos n
  have := (T.sys n * X n).rank_nonneg
  grw [a, b, Pad.unit_univ]

theorem Cuttable.hull_le (h : Cuttable 𝓕 (V * M) B c D) (time : 𝓕.Timed B j τ) (first : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, 𝓕.HasCut B j σ (T.sys * V))
    (p : 0 < σ) (v : Mild 𝓕 V) (o : Mild 𝓕 M) (w : 𝓕.Box W fun _ => s) (l : 0 ≤ Λ) :
    𝓕.hull (V * M) Λ - (c + τ * D) + σ * (s * (𝓕.hullOver {0} M Λ + 𝓕.hullOver {1} M Λ) + τ * 𝓕.hull (M * W * B) Λ) ≤ 𝓕.dim (V * M * W) := by
  have s0 : 0 ≤ s := w.even.nonneg 0
  have τ0 := time.nonneg
  have l' : 0 ≤ Real.exp (-τ) * (Λ + s * Λ + s * Λ + τ * Λ) := by positivity
  have all := (v.mul o).mul w.mild
  refine (ge_of_tendsto (tendsto_hullOver_pad .univ all.over l') ?_).trans ((hullOver_univ all.over l').trans_le (all.hull_le l'))
  filter_upwards [h.exists_cut (v.mul o).over time, first] with T ⟨σ₀, C, cut, a⟩ ⟨σ', C', le, cut'⟩
  simp only [← mul_assoc] at cut ⊢
  have := hullOver_nonneg (s := {0}) o.over l
  have := hullOver_nonneg (s := {1}) o.over l
  have := hull_nonneg ((o.mul w.mild).over.mul time.over) l
  grw [← two_cuts cut cut' (p.trans_le le) time o.over w l, a Λ l, le, add_sub_cancel_right]

theorem Cuttable.dim_le (h : Cuttable 𝓕 (V ^ 2 * Z * E) B c (f * m * m')) (z : DegreeDimensionBound 𝓕 Z m q) (b : DegreeDimensionBound 𝓕 B m' q') (v : 𝓕.Box V fun _ => t)
    (e : Mild 𝓕 E) (unit : ∀ X, Mild 𝓕 X → 𝓕.dim (X * E) ≤ 𝓕.dim X) (t0 : 0 < t) (η0 : 0 < η) (η1 : η ≤ 1 / 5) (f1 : f ≤ 8)
    (tm : t ≤ η ^ 2 * m) (tm' : t ≤ η ^ 2 * m') (qm : q ≤ η ^ 2 * t * m) (qm' : q' ≤ η ^ 2 * t * m') (cm : c ≤ 8 * η ^ 2 * t * m) :
    𝓕.dim (V ^ 4 * Z * B) < (f + 120 * η) * m * m' := by
  have m0 : 0 < m := pos_of_mul_pos_right (t0.trans_le tm) (sq_nonneg η)
  have m0' : 0 < m' := pos_of_mul_pos_right (t0.trans_le tm') (sq_nonneg η)
  obtain ⟨τ, τ0, w⟩ : ∃ τ > 0, τ * m' = η * t := ⟨η * t / m', by positivity, by field_simp⟩
  obtain ⟨j, time⟩ := exists_timed b.mild.over b.thin τ0.le
  have sq : η ^ 2 ≤ η / 5 := by nlinarith
  have σ1 : 3 / 4 ≤ 1 - 6 * η ^ 2 := by linarith
  have σ0 : 0 < 1 - 6 * η ^ 2 := by linarith
  have first := b.hasCut (θ := 6 * η ^ 2) v t0 time (by
    have a : τ * t ^ 2 ≤ η ^ 2 * t * (τ * m') := by linarith [mul_le_mul_of_nonneg_left tm' (mul_pos τ0 t0).le]
    have b : τ * q' ≤ η ^ 2 * t * (τ * m') := by linarith [mul_le_mul_of_nonneg_left qm' τ0.le]
    rw [w] at a b ⊢
    have : 0 < η ^ 2 * t ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left η1 this.le])
  have vz := v.mild.mul z.mild
  have o := vz.mul e
  rw [show V ^ 2 * Z * E = V * (V * Z * E) by simp only [pow_two, mul_assoc]] at h
  have key : 𝓕.dim (V * (V * Z * E)) - (c + τ * (f * m * m')) + (1 - 6 * η ^ 2) * (3 * (t * (𝓕.deg Z 0 + 𝓕.deg Z 1) - q) + τ * 𝓕.dim (V * Z * E * V ^ 3 * B)) ≤
      𝓕.dim (V * (V * Z * E) * V ^ 3) := by
    refine le_of_tendsto (((v.mild.mul o).tendsto.sub_const _).add (((((o.mul (v.mild.pow 3)).mul b.mild).tendsto.const_mul _).const_add _).const_mul _)) ?_
    filter_upwards [eventually_all.2 fun i => z.lower.le_fibre z.mild.choose_spec v t0 i t0, eventually_ge_atTop 0] with Λ fib l
    grw [← h.hull_le time first σ0 v.mild o (box_pow v 3) l, ← hullOver_le_mul vz.over e.over l, ← hullOver_le_mul vz.over e.over l, ← fib, ← fib]
    rw [Real.sq_sqrt z.nonneg]
    apply le_of_eq; push_cast; field_simp; ring
  rw [show V * (V * Z * E) * V ^ 3 = V ^ 5 * Z * E by simp only [pow_succ, pow_zero, one_mul]; ac_rfl,
    show V * Z * E * V ^ 3 * B = V ^ 4 * Z * B * E by simp only [pow_succ, pow_zero, one_mul]; ac_rfl,
    show V * (V * Z * E) = V ^ 2 * Z * E by simp only [pow_two, mul_assoc]] at key
  grw [unit _ ((v.mild.pow 5).mul z.mild), ← ((v.mild.pow 2).mul z.mild).dim_le_mul e, ← (((v.mild.pow 4).mul z.mild).mul b.mild).dim_le_mul e,
    z.dim_le (box_pow v 5), ← z.lower.le_dim_box z.mild.choose_spec (box_pow v 2), Real.sq_sqrt z.nonneg] at key
  by_contra! big
  grw [← big] at key
  rw [show τ * (f * m * m') = f * m * (τ * m') by ring, show τ * ((f + 120 * η) * m * m') = (f + 120 * η) * m * (τ * m') by ring, w] at key
  push_cast at key
  have u : 0 < η ^ 2 * t * m := by positivity
  linarith [mul_le_mul_of_nonneg_left tm t0.le, mul_le_mul_of_nonneg_left (add_le_add (z.deg 0) (z.deg 1)) (by positivity : 0 ≤ η ^ 2 * t),
    mul_nonneg (sq_nonneg η) z.nonneg, mul_le_mul_of_nonneg_left σ1 u.le, mul_le_mul_of_nonneg_left f1 (mul_pos η0 u).le, mul_le_mul_of_nonneg_left η1 u.le]

end
end Maass.Varieties.Rate
