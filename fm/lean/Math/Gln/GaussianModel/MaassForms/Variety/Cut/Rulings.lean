import Gln.GaussianModel.MaassForms.Variety.Cut.PoissonLemma
import Gln.GaussianModel.MaassForms.Variety.Cut.Existence

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Real
open scoped Nat
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X V W M Q : ∀ n, Sys (Ω n)} {a : ι → ℝ} {i : ι} {s : Finset ι} {δ Λ Λ' D E : ℝ}

theorem exists_axis [DecidableEq ι] (𝓕 : Varieties Ω ι) (i) (d : 0 ≤ D) : ∃ V, 𝓕.Box V (Pi.single i D) :=
  𝓕.exists_box fun l => by by_cases e : l = i <;> simp [e, d]

private theorem cls_le_axis [DecidableEq ι] (v : 𝓕.Even V (Pi.single i D)) (w : 𝓕.Even W (Pi.single i E)) (d : 0 < D) (e : 0 < E) :
    (D / E) • 𝓕.cls W ≤ 𝓕.cls V := by
  obtain ⟨T, -, o⟩ := exists_pad (a := 1) (fun p : ℕ × ℕ => (v.over.pow p.1).mul (w.over.pow p.2)) (by simp)
  have b (m : ℕ) : 𝓕.Box (V ^ m) (m • Pi.single i D) := by
    induction m with
    | zero => simpa using Box.one
    | succ m h => rw [pow_succ, succ_nsmul]; exact h.mul (v.box (i := i) (by simp +contextual))
  refine le_of_forall_le_add (𝓕.cls T.sys) fun ε p => ?_
  obtain ⟨m, lt⟩ := exists_nat_one_div_lt p
  obtain ⟨j, t⟩ := exists_timed (τ := (m + 1) * (D / E)) w.over (w.thin (by simp [e.ne'])) (by positivity)
  have h := ((T.isPad_mul (b (m + 1)) (by simpa using o (m + 1, 0))).hasCut_exact t w (fun r => by simpa [mul_assoc] using o (m + 1, r))
    (by simpa [mul_assoc, e.ne'] using T.width_pos i)).cls_le t (T.rational.mul (v.rational.pow _)) w.rational
  rw [cls_mul T.rational (v.rational.pow _), cls_pow v.rational, mul_smul, ← le_inv_smul_iff_of_pos (by positivity), smul_add, Nat.cast_succ,
    inv_smul_smul₀ (by positivity), add_comm] at h
  exact h.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right (by simpa using lt.le) (Nef.cls _).nonneg))

theorem Even.cls_axis [DecidableEq ι] (v : 𝓕.Even V (Pi.single i D)) : 𝓕.cls V = D • 𝓕.ruling i := by
  obtain rfl | d := (show 0 ≤ D by simpa [v.deg_eq] using 𝓕.deg_nonneg V i).eq_or_lt
  · simpa using cls_eq_zero (by simp [v.deg_eq])
  obtain ⟨W, w, e⟩ : ∃ W, 𝓕.Box W (Pi.single i 1) ∧ 𝓕.cls W = 𝓕.ruling i := by
    obtain rfl : ‹DecidableEq ι› = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
    exact ⟨_, Classical.epsilon_spec (𝓕.exists_box fun l => by by_cases e : l = i <;> simp [e]), rfl⟩
  rw [← e]
  exact le_antisymm ((inv_smul_le_iff_of_pos d).1 (by simpa using cls_le_axis w.even v one_pos d)) (by simpa using cls_le_axis v w.even d one_pos)

theorem Box.cls_eq (v : 𝓕.Box V a) : 𝓕.cls V = ∑ i, a i • 𝓕.ruling i := by
  classical
  obtain ⟨W, w, e⟩ := v.exists_factors
  have (s : Finset ι) : 𝓕.Rational (∏ i ∈ s, W i) ∧ 𝓕.cls (∏ i ∈ s, W i) = ∑ i ∈ s, a i • 𝓕.ruling i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ h => rw [prod_cons, sum_cons, cls_mul (w i).rational h.1, h.2, (w i).cls_axis]; exact ⟨(w i).rational.mul h.1, rfl⟩
  exact (cls_congr (by simpa [eq_comm] using e)).trans (this _).2

theorem up_ruling (𝓕 : Varieties Ω ι) (i) : ∀ᶠ k in 𝓕.slow, 𝓕.up k (𝓕.ruling i) = (𝓕.scale k).ruling i := by
  classical
  obtain ⟨V, v⟩ := 𝓕.exists_axis i zero_le_one
  filter_upwards [up_cls v.even.rational, v.slow] with k h w using by simpa [v.even.cls_axis, w.even.cls_axis] using h

theorem cls_le_of_roots {R : ℕ → ∀ n, Sys (Ω n)} {σ : ℝ} (r : ∀ m > 0, 𝓕.Even (R m) ((m : ℝ)⁻¹ • a))
    (root : ∀ m > 0, ∀ l > 0, ∀ᶠ n in 𝓕.𝒰, R (m * l) n ^ l = R m n) (o : 𝓕.Over M) (q : 𝓕.Rational Q) (s : 0 < σ)
    (h : ∀ᶠ n in 𝓕.𝒰, Cut.IsQuot (Q n) (R 1 n * M n) ∧ σ * (R 1 n * M n).rank ≤ (Q n).rank) : 𝓕.cls (R 1) ≤ 𝓕.cls Q := by
  obtain rfl | a0 := eq_or_ne a 0
  · rw [cls_eq_zero (by simp [(r 1 one_pos).deg_eq])]; exact (Nef.cls _).nonneg
  obtain ⟨α, le⟩ := Finite.exists_le a
  refine le_of_forall_le_add (𝓕.rulings + 𝓕.cls (R 1)) fun x x0 => ?_
  obtain ⟨m, lt⟩ := exists_nat_one_div_lt x0
  obtain ⟨T, κ, t, ab⟩ := exists_isPad (a := fun _ => x) (fun p : ℕ+ × ℕ => (r p.1 p.1.2).over.pow p.2) fun _ => x0
  have w := t.box.even.rational
  have c : 𝓕.Covers (Q * T) (R (m + 1) ^ m) := fun ε e => by
    have z (c : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_lt_const (lt_min one_pos (half_pos e))
    obtain ⟨l, ⟨l0, l1, l2⟩, l3⟩ := (((eventually_gt_atTop 0).and ((z (cutConst (Fintype.card ι) * (α / x) ^ 2 / (m + 1) / σ)).and (z (m + 1)))).and
      ((tendsto_const_div_atTop_nhds_zero_nat (α / (m + 1))).eventually_le_const x0)).exists
    have p : 0 < (m + 1) * l := by positivity
    have v := r _ p
    obtain ⟨j, time⟩ := exists_timed v.over (v.thin (smul_ne_zero (by positivity) a0)) ((m + 1) * l).cast_nonneg
    have big : (((m + 1) * l : ℕ) : ℝ)⁻¹ * α ≤ x := le_of_eq_of_le (by push_cast; field_simp) l3
    have := ((t.hasCut time v (fun r => (ab (⟨_, p⟩, r)).1) (fun i => mul_le_mul_of_nonneg_left (le i) (by positivity)) big).mul_right o).quot time
      (q.over.mul w.over) s <| by
        filter_upwards [h, root 1 one_pos _ p] with n h e
        rw [one_mul] at e
        simp only [Nat.floor_natCast, Pi.mul_apply, Pi.pow_apply, e, mul_rotate (T n)]
        exact ⟨h.1.mul_right _, by simpa only [Sys.rank_mul _ (T n), mul_assoc σ] using mul_le_mul_of_nonneg_right h.2 (T n).rank_nonneg⟩
    rw [lt_min_iff] at l1 l2
    filter_upwards [this.covers (m := l * m) (ε := ε) time (lt_of_eq_of_lt (by push_cast; field_simp) l1.1) (Nat.cast_lt.2 (by linarith))
      (lt_of_eq_of_lt (by push_cast; field_simp; ring) ((add_lt_add l1.2 l2.2).trans_eq (add_halves ε))), root _ m.succ_pos l l0] with n h e
    rwa [pow_mul, e] at h
  have v := (r _ m.succ_pos).rational
  have e : 𝓕.cls (R (m + 1) ^ (m + 1)) = 𝓕.cls (R 1) := cls_congr (by simpa using root 1 one_pos _ m.succ_pos)
  have := c.cls_le (q.mul w) (v.pow _)
  rw [cls_mul q w, t.box.cls_eq, ← smul_sum, ← rulings, cls_pow v, ← sub_nonneg] at this
  rw [← e, cls_pow v, ← sub_nonneg]
  convert add_nonneg this (smul_nonneg (sub_nonneg.2 ((div_le_iff₀ (by positivity)).1 lt.le)) (Nef.cls (𝓕 := 𝓕) (R (m + 1))).nonneg) using 1
  push_cast; module

theorem cls_le_quotient (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ (M : ∀ n, Sys (Ω n)) (N A B : ∀ n, (Ω n).Sub Unit), 𝓕.Over M →
    (∀ᶠ n in 𝓕.𝒰, sys (N n) (A n) = X n ^ k n * M n) → (∃ σ > 0, ∀ᶠ n in 𝓕.𝒰, σ * exc (N n) (A n) ≤ exc (N n) (A n ⊔ B n)) →
      (𝓕.scale k).Rational (fun n => sys (N n) (A n ⊔ B n)) →
        (𝓕.scale k).cls (fun n => X n ^ k n) ≤ (𝓕.scale k).cls fun n => sys (N n) (A n ⊔ B n) := by
  filter_upwards [x.slow_ray, slow_pos, slow_tendsto] with k ray pos big M N A B o e ⟨σ, s, share⟩ q
  obtain ⟨p, h⟩ := exists_diagonal_nat (l := (𝓕.𝒰 : Filter I)) (p := fun m n (p : ℕ × ℕ) => m ! ∣ p.1 ∧ p.1 + p.2 = k n ∧ m * p.2 ≤ k n) fun c =>
    (big.eventually_ge_atTop (c * c !)).mono fun n l => ⟨(c ! * (k n / c !), k n % c !), fun m le =>
      ⟨(Nat.factorial_dvd_factorial le).mul_right _, Nat.div_add_mod .., (Nat.mul_le_mul le (Nat.mod_lt _ c.factorial_pos).le).trans l⟩⟩
  have pos' (n) : (0 : ℝ) < k n := Nat.cast_pos.2 (pos n)
  have dvd {m} (z : 0 < m) := (h m).mono fun _ h => (Nat.dvd_factorial z le_rfl).trans h.1
  have rest : Tendsto (fun n => ((p n).2 / k n : ℝ)) 𝓕.𝒰 (𝓝 0) := tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (by positivity), fun ε e =>
    let ⟨m, l⟩ := exists_nat_one_div_lt e
    (h (m + 1)).mono fun n h => l.trans_le' ((div_le_div_iff₀ (pos' n) (by positivity)).2 (by norm_cast; linarith [h.2.2]))⟩
  have z := ray _ _ rest
  have r (m : ℕ) (z : 0 < m) := ray (fun n => (p n).1 / m) (m : ℝ)⁻¹ <| .congr' (f₁ := fun n => (1 - (p n).2 / k n : ℝ) / m)
    (by filter_upwards [h 0, dvd z] with n h d
        rw [Nat.cast_div_charZero d, one_sub_div (pos' n).ne', div_right_comm, ← h.2.1]; simp) (by simpa using (rest.const_sub 1).div_const (m : ℝ))
  refine le_of_eq_of_le ?_ (cls_le_of_roots r (fun m a l b => ?_) (z.over.mul o) q s ?_)
  · rw [← add_zero (cls _ fun n => X n ^ ((p n).1 / 1)), ← cls_eq_zero (X := fun n => X n ^ (p n).2) (by simp [z.deg_eq]),
      ← cls_mul (r 1 one_pos).rational z.rational]
    exact cls_congr ((h 0).mono fun n h => by simp [← pow_add, h.2.1])
  · exact (dvd (Nat.mul_pos a b)).mono fun n d => by rw [← pow_mul, ← Nat.div_div_eq_div_mul, Nat.div_mul_cancel (Nat.dvd_div_of_mul_dvd d)]
  · refine (e.and (share.and (h 0))).mono fun n ⟨e, s, h⟩ => ?_
    rw [Nat.div_one, Pi.mul_apply, ← mul_assoc, ← pow_add, h.2.1, ← e]
    exact ⟨⟨_, _, _, inf_le_right.trans le_sup_left, rfl, rfl⟩, by simpa⟩

variable [DecidableEq ι]

theorem newton (m : i ∈ s) (x : 𝓕.Over X) (v : 𝓕.Box V (Pi.single i δ)) (l : 0 ≤ Λ) (l' : 0 ≤ Λ') :
    𝓕.hullOver s X Λ + δ * 𝓕.hullOver (s.erase i) X Λ' ≤ 𝓕.hullOver s (X * V) (Λ + δ * Λ') := by
  have d : 0 ≤ δ := by simpa [v.even.deg_eq] using 𝓕.deg_nonneg V i
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨η, η0, small⟩ := hullOver_mul_le (Λ := Λ + δ * Λ') s (x.mul v.even.over) (by positivity) e
  refine le_of_eq_of_le (by simp) (le_of_tendsto (((tendsto_id (α := ℝ)).const_div_atTop δ).neg.rexp.mul_const
    (𝓕.hullOver s X Λ + δ * 𝓕.hullOver (s.erase i) X Λ')) ((eventually_gt_atTop 0).mono fun D p => ?_))
  obtain ⟨W, w⟩ := 𝓕.exists_axis i p.le
  obtain ⟨T, width, o⟩ := exists_pad (a := fun _ => η) (fun r : ℕ => v.even.over.mul (w.even.over.pow r)) fun _ => η0
  obtain ⟨j, t⟩ := exists_timed w.even.over (w.even.thin (by simp [p.ne'])) (div_nonneg d p.le)
  obtain ⟨C, c⟩ := ((T.isPad_mul v (by simpa using o 0)).hasCut_exact t w.even (by simpa only [mul_assoc]) (by simpa [p.ne'] using T.width_pos i)).exact t
  have h := ((c.mul_right x).hullOver_le (p := fun r => if r = 0 then Λ else D * Λ') (Λ := Λ + δ * Λ') t s 2 (fun _ _ => by positivity)
    ((mul_le_of_le_one_left (by positivity) (by simpa using t.nonneg)).trans (by simp [sum_range_succ, ← mul_assoc, p.ne']))).trans
      (le_of_eq_of_le (by congr 1; ac_rfl) (small _ T.rational (by simp [T.even.deg_eq, width])))
  refine (mul_le_mul_of_nonneg_left ?_ (exp_nonneg _)).trans h
  have y := c.over_left (exp_pos _)
  have a := hullOver_le_mul (s := s) x y l
  have b := mul_le_mul_of_nonneg_left ((mul_hullOver_erase_le m x w l').trans (hullOver_le_mul (x.mul w.even.over) y (by positivity))) t.nonneg
  simpa [sum_range_succ, ← mul_assoc, p.ne', mul_comm _ C] using add_le_add a b

end
end Maass.Varieties
