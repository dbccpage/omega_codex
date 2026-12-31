import Gln.GaussianModel.MaassForms.Variety.StableHull.Existence

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Yomdin Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] {T X : Sys Ω} {k F : SubField Ω} {a b c η : ℝ}

theorem Values.hull_sub_le (r : k.Rich) (t : T.Over k F) (x : X.Over k F) (a0 : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) :
    (b - a) * (T.hull k c - T.hull k b) ≤ (c - b) * ((T * X).hull k b - (T * X).hull k a) := by
  obtain ⟨N, A, M, B, S, -, oN, oA, oM, oB, rfl, rfl⟩ := T.exists_pair X
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 t
  obtain ⟨m, -, q⟩ := Sys.over_sys.1 x
  have b0 := a0.trans ab
  have j := isMinimiser n b0 A
  have oJ := on_minimiser (k := k) b0 oN oA
  generalize minimiser k b N A = J at j oJ
  have h₁ := j.tangent (b0.trans bc)
  have h₂ := unnormalisedHull_sub_le_of_le (k.inf j.mem m) (k.inf n m) a0 ab (inf_le_inf_right M j.le) (A ⊔ B)
  have h₃ := le_unnormalisedHull_inf_sup r b0 j.mem m oJ oA oM oB
  have h₄ := unnormalisedHull_le_mul (A := A ⊔ B) (k.inf j.mem m) a0
  rw [j.unnormalisedHull_self b0 le_rfl le_rfl] at h₃
  rw [excess_inf_sup_of_on_compl₂ oJ oA oM oB] at h₄
  simp only [sys_mul oN oA oM oB, Sys.hull_sys, excess_inf_sup_of_on_compl₂ oN oA oM oB, ← sub_div]
  calc _ ≤ (b - a) * ((c - b) * exc J A / exc N A) := by gcongr <;> linarith
    _ = (c - b) * ((b - a) * exc J A * exc M B / (exc N A * exc M B)) := by field_simp
    _ ≤ _ := by gcongr _ * (?_ / _) <;> linarith

theorem _root_.Maass.Variety.exists_absorbing (V : Variety Ω ι) (x : X.Over V.const V.field) (e : 0 < η) (two : Fintype.card ι = 2) :
    ∃ (T : Sys Ω) (μ : ℝ), T.Over V.const V.field ∧ 0 < μ ∧ (1 - η) * μ ≤ T.hull V.const μ ∧ (T * X).hull V.const (2 * μ) ≤ (1 + η) * μ := by
  have x' : V.family.Over fun _ => X := .of_forall fun _ => x
  obtain ⟨T, κ, t, h⟩ := exists_isPad (α := Unit) (a := fun _ => 1) (fun _ => x') fun _ => one_pos
  have p := t.unit_pos
  obtain ⟨W, s, v, f⟩ := exists_boxes (𝓕 := V.family) fun ε e => ((h ()).1 ε e).mono fun n => Exists₂.imp fun W t h =>
    ⟨h.1, h.2.1, (div_le_iff₀ (mul_pos (p n) (Finset.prod_pos fun i _ => h.1 i))).2 (sub_le_iff_le_add'.2 h.2.2)⟩
  have w := v.axes .univ
  have o := w.mul t.box.even.over
  have u := w.unit p
  have y := yomdin_at (b := fun _ => 1) .univ t.box.even.over p one_pos (by simpa using t.full) (fun _ _ => one_pos) (fun i _ => t.box.even.tilt_le i)
    (fun n i _ => v.pos n i) v.box
  simp only [div_one, two, Pi.mul_apply, mul_right_comm _ X] at y f
  norm_num1 at y
  have H {Λ} := tendsto_hullIn (Λ := Λ) o u
  have G {Λ} := tendsto_hullIn (Λ := Λ) (o.mul x') u
  have g := f (by simpa only [one_mul, sub_div] using! (G zero_le_two).sub (G zero_le_one))
  obtain ⟨b, b1, b2, be⟩ : ∃ b : ℝ, 1 < b ∧ b ≤ 2 ∧ b ≤ 1 + η := ⟨min 2 (1 + η), by simpa, by simp, by simp⟩
  have b0 : 0 < b := by linarith
  have hb := le_of_tendsto_of_tendsto (((H zero_le_three).sub (H b0.le)).const_mul (b - 1)) (((G zero_le_two).sub (G zero_le_one)).const_mul (3 - b)) <|
    o.mono fun n o => by
      have := u n
      simp only [← sub_div, ← mul_div_assoc]
      gcongr ?_ / _
      refine le_of_mul_le_mul_left ?_ this
      have h := Values.hull_sub_le (k := V.const) ⟨V.packings, V.swaps.mono le_rfl V.le⟩ o x (mul_nonneg zero_le_one this.le)
        (mul_le_mul_of_nonneg_right b1.le this.le) (mul_le_mul_of_nonneg_right (show b ≤ 3 by linarith) this.le)
      have m := Sys.hull_mono (k := V.const) (X := (T n * ∏ i, W n i) * X) (mul_nonneg b0.le this.le) (mul_le_mul_of_nonneg_right b2 this.le)
      have := mul_le_mul_of_nonneg_left m (mul_nonneg this.le (show 0 ≤ 3 - b by linarith))
      simp only [Varieties.const, Variety.family_term, Pi.mul_apply]
      linarith
  replace hb := nonpos_of_mul_nonpos_right (hb.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) g)) (sub_pos.2 b1)
  have lo := (H b0.le).eventually_const_le (show (1 - η) * b < _ by linarith [mul_lt_mul_of_pos_left b1 e])
  obtain ⟨n, o, lo, hi⟩ := (o.and (lo.and (((G zero_le_two).sub (G zero_le_one)).eventually_le_const (g.trans_lt e)))).exists
  have u := u n
  refine ⟨_, _, o, mul_pos b0 u, by rw [← mul_assoc]; exact (le_div_iff₀ u).1 lo, ?_⟩
  rw [← sub_div, div_le_iff₀ u] at hi
  rw [mul_left_comm, mul_left_comm (1 + η)]
  refine (Sys.hull_mul_le (by positivity) b1.le).trans (mul_le_mul_of_nonneg_left ?_ b0.le)
  have := Sys.hull_le (o.mul x).source (mul_nonneg zero_le_one u.le)
  simp only [Varieties.const, Variety.family_term, Pi.mul_apply] at this hi
  linarith

end RankTwoForms
