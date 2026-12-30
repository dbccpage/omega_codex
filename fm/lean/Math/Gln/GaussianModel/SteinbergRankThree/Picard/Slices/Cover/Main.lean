import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.LangtonFixedScale
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Roots.Main

namespace SteinbergRankThree.Picard.Slices.Nets
open Filter Finset Topology

variable {κ S : Type} [Fintype κ] [DecidableEq κ] [CommRing S] {N : Nets κ S} {b v D : κ → ℝ}

private noncomputable def scaled (b : κ → ℝ) (s : ℕ) (j : κ) : ℕ := ⌊s * b j⌋₊

omit [Fintype κ] [DecidableEq κ] in
private theorem tendsto_scaled {j} (p : 0 < b j) (c : ℕ) : Tendsto (fun s : ℕ => ((scaled b s j + c : ℕ) / s : ℝ)) atTop (𝓝 (b j)) := by
  simpa [scaled, add_div, mul_comm] using
    ((tendsto_nat_floor_mul_div_atTop p.le).comp tendsto_natCast_atTop_atTop).add (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))

omit [DecidableEq κ] in
private theorem scaled_atTop (p : ∀ j, 0 < b j) : Tendsto (scaled b) atTop atTop := tendsto_atTop.2 fun _ => eventually_all.2 fun j =>
  (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (p j))).eventually_ge_atTop _

private theorem Cover.eventually_sum_le (X : N.Cover) (p : ∀ j, 0 < v j) (q : ∀ j, 0 < b j) (h : 2000 * ∑ j, N.n j * v j / b j ≤ 1) (c : κ → ℕ) :
    ∀ᶠ s in atTop, 1000 * ∑ i, ((scaled v s + c) (X.π i) / scaled b s (X.π i) : ℝ) ≤ 1 := by
  refine ((tendsto_finsetSum _ fun i _ => ((tendsto_scaled (p (X.π i)) (c (X.π i))).div (tendsto_scaled (q (X.π i)) 0) (q _).ne').congr'
    ((eventually_ne_atTop 0).mono fun s o => div_div_div_cancel_right₀ (by positivity) ..)).const_mul _).eventually_le_const ?_
  rw [← sum_fiberwise' univ X.π fun j => v j / b j]
  simp only [sum_const, X.card_fibre, nsmul_eq_mul, ← mul_div_assoc]
  linarith

theorem Cover.frequently_slices (X : N.Cover) {P} (h : N.IsHilbert P) {f} (m : f ∈ gridPolys N.n) (cont : Continuous f)
    (e : ∀ a : κ → ℕ, f (a ·) = P a) (pb : ∀ j, 0 < b j) (pv : ∀ j, 0 < v j) (pD : ∀ j, 0 < D j) (narrow : 2000 * ∑ j, N.n j * v j / b j ≤ 1)
    (short : 2000 * ∑ j, N.n j * D j / v j ≤ 1) {T : Finset ((κ → ℕ) × S)} (t : ∀ s ∈ T, s.2 ∈ N.sec s.1) (n : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ᶠ s : ℕ in atTop, ∃ Y : List (Graded N.sec fun j => ⌊s * D j⌋₊), (∀ E ∈ Y, E.Regular N.x ∧ E.Kills 0 N.ϖ ∧ E.IsPrime T n) ∧
      ∃ u > 0, ∀ a : κ → ℕ, (∀ j, a j ≤ s * D j) → |(Y.map (·.rank a)).sum / u - (f fun j => a j / s + b j + v j * Complex.I).re| ≤ ε := by
  obtain ⟨c, c', d, cut⟩ := X.exists_slices t n
  let z (w : (κ → ℝ) × (κ → ℝ)) (a : κ → ℝ) (j) : ℂ := a j + w.1 j + w.2 j * Complex.I
  let w (s : ℕ) : (κ → ℝ) × (κ → ℝ) := (fun j => (scaled b s j + c j : ℕ) / s, fun j => scaled v s j / s)
  have lim : Tendsto w atTop (𝓝 (b, v)) :=
    (tendsto_pi_nhds.2 fun j => tendsto_scaled (pb j) _).prodMk_nhds (tendsto_pi_nhds.2 fun j => tendsto_scaled (pv j) 0)
  obtain ⟨C, -, grid⟩ := exists_grid_bound N.n
    ((lim.isCompact_insert_range.prod (isCompact_Icc (a := 0) (b := D))).image (f := fun p => z p.1 p.2 - 1) (by fun_prop))
  have close : ∀ᶠ w in 𝓝 (b, v), ∀ a ∈ Set.Icc 0 D, ‖f (z w a) - f (z (b, v) a)‖ < ε / 2 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun a _ => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨δ, p, small⟩ := (eventually_mul_le (2 * C + 1) (half_pos p)).exists
  let M (j) := N.n j + 1 + 3 * ⌈b j⌉₊
  refine (h (M + 1) δ p).mp ?_
  filter_upwards [(scaled_atTop pD).eventually cut, (scaled_atTop pb).eventually_ge_atTop 1, (scaled_atTop pv).eventually_ge_atTop 1,
    X.eventually_sum_le pv pb narrow 0, X.eventually_sum_le pD pv short d, lim.eventually close, eventually_ne_atTop 0,
    eventually_all.2 fun j => eventually_ge_atTop (c j + c' j)] with s cut lb lv narrow short close o large h
  obtain ⟨η, p, cut⟩ := cut (scaled b s) (scaled v s) (s • M) ⟨fun _ => ⟨lv _, lb _⟩, narrow, short⟩ (fun j => by
    have : scaled b s j ≤ s * ⌈b j⌉₊ := Nat.floor_le_of_le (by push_cast; gcongr; exact Nat.le_ceil _)
    show 3 * _ ≤ s * (_ + _); nlinarith) δ p
  obtain ⟨r, h, near⟩ := h η p
  obtain ⟨Q, q, val, Y, good, u, p, sum⟩ := cut r (h.mono fun j => by show s * M j + c' j ≤ s * (M j + 1); grind)
  refine ⟨Y, good, u, p, fun a l => ?_⟩
  have box : (fun j => a j / s : κ → ℝ) ∈ Set.Icc 0 D := ⟨fun j => by dsimp; positivity, fun j => (div_le_iff₀' (by positivity)).2 (l j)⟩
  have key := grid _ (sub_mem (affine_mem_gridPolys q s fun j => s - c j) (affine_mem_gridPolys m 1 1)) (δ + δ) (fun a l => ?_) _
    ⟨(w s, _), ⟨.inr ⟨s, rfl⟩, box⟩, rfl⟩
  · have e (j) : s * (z (w s) (fun j => a j / s) j - 1) + (s - c j) = scaled b s j + a j + scaled v s j * Complex.I := by
      simp only [z, w]; push_cast; field_simp; ring
    simp only [Pi.sub_apply, Pi.one_apply, one_mul, sub_add_cancel, e] at key
    have k := (Complex.abs_re_le_norm _).trans ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add key (close _ box).le))
    simp only [z, Complex.ofReal_div, Complex.ofReal_natCast] at k
    exact (abs_sub_le ..).trans ((add_le_add (sum a fun j => Nat.le_floor (l j)) k).trans (by linarith))
  · obtain ⟨k, t⟩ := exists_add_of_le (show c ≤ s • (a + 1) from fun j => by show _ ≤ s * (a j + 1); grind)
    have u (j) : s * (a j + 1) = c j + k j := congrFun t j
    have l : a + 1 ≤ M := fun j => le_add_right (Nat.succ_le_succ (l j))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (r (c + k) : ℂ) _).trans (add_le_add ?_ ?_)
    · have e (j) : (s * a j + (s - c j) : ℂ) = k j := by linear_combination (norm := (push_cast; ring)) congrArg (Nat.cast (R := ℂ)) (u j)
      simpa only [e] using val k fun j => le_add_self.trans ((u j).ge.trans (Nat.mul_le_mul_left s (l j)))
    · have := near _ (le_add_right l)
      rw [← Real.norm_eq_abs, ← Complex.norm_real, t] at this
      simpa [← e] using this

end SteinbergRankThree.Picard.Slices.Nets

namespace SteinbergRankThree.Picard.Cox
open Filter MvPolynomial

variable {Λ S κ : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S} {P : Λ → ℝ} [Fintype κ] [DecidableEq κ] {l : κ → Λ} {n : κ → ℕ}
  {x : ∀ j, Fin (n j) → S}

theorem IsHilbert.exists_slices (h : C.IsHilbert P) (nets : ∀ j, C.IsNet (l j) (x j)) : ∃ p : MvPolynomial κ ℝ,
    (∀ a : κ → ℕ, P (∑ j, a j • l j) = eval (fun j => (a j : ℝ)) p) ∧ ∀ b v D : κ → ℝ, (∀ j, 0 < b j ∧ 0 < v j ∧ 0 < D j) →
      2000 * ∑ j, n j * v j / b j ≤ 1 → 2000 * ∑ j, n j * D j / v j ≤ 1 → ∀ (T : Finset ((κ → ℕ) × S)) (r : ℕ),
        (∀ t ∈ T, t.2 ∈ C.sec (∑ j, t.1 j • l j)) → ∀ ε > 0, ∃ᶠ s : ℝ in atTop,
          ∃ Y : List (Graded (fun a => C.sec (∑ j, a j • l j)) fun j => ⌊s * D j⌋₊), (∀ E ∈ Y, E.Regular x ∧ E.Kills 0 C.ϖ ∧ E.IsPrime T r) ∧
            ∃ u > 0, ∀ a : κ → ℕ, (∀ j, a j ≤ s * D j) →
              |(Y.map (·.rank a)).sum / u - (aeval (fun j => (a j / s + b j + v j * Complex.I : ℂ)) p).re| ≤ ε := by
  obtain ⟨p, d, e⟩ := (h.toNets nets).exists_poly
  refine ⟨p, e, fun b v D o narrow short T r t ε pos => ?_⟩
  obtain k | ⟨m, k⟩ := p.support.eq_empty_or_nonempty
  · exact .of_forall fun s => ⟨[], nofun, 1, one_pos, by simp [support_eq_empty.1 k, pos.le]⟩
  obtain ⟨X⟩ := Slices.Nets.nonempty_cover fun j => Nat.ne_zero_of_lt (d m k j)
  exact tendsto_natCast_atTop_atTop.frequently <| X.frequently_slices (h.toNets nets) (Slices.aeval_mem_gridPolys fun m k j => (d m k j).le)
    (by simpa only [aeval_def, eval₂_eq_eval_map] using MvPolynomial.continuous_eval _) (fun a => by rw [Slices.aeval_natCast, e])
    (fun j => (o j).1) (fun j => (o j).2.1) (fun j => (o j).2.2) narrow short t r pos

end SteinbergRankThree.Picard.Cox
