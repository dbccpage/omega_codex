import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Generic

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology
open QuaternionForms hiding red ulim len
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {a b r r' : ℝ} {D D' : ℝ × ℝ}

namespace Square
variable {X Y Z : ℝ → Submodule S.Λ S.Amb}

theorem len_Γ (dim : S.d ≠ 0) (a) (p : 0 < b) : S.G (S.Γ (a, b)) ⊥ = .ofReal (S.vol * max a 0 ^ S.d * b ^ S.d) := by
  obtain q | q := lt_or_ge 0 a
  · rw [S.len_eq q p, max_eq_left q.le, mul_pow, mul_assoc]
  rw [max_eq_right q]
  refine le_antisymm (ge_of_tendsto (x := 𝓝[>] 0) (ENNReal.tendsto_ofReal ((Continuous.tendsto (f := fun a => S.vol * a ^ S.d * b ^ S.d) (by fun_prop) 0).mono_left
    nhdsWithin_le_nhds)) (eventually_mem_nhdsWithin.mono fun c (l : 0 < c) => ?_)) (by simp [dim])
  obtain ⟨m, τ, -, e⟩ := IsDenom.theta (S := S) (D := (c, b) - (a, b)) (sub_nonneg.2 ⟨q.trans l.le, le_rfl⟩)
  rw [mul_assoc, ← mul_pow, ← S.len_eq l p]
  exact (S.G.mono (X' := (S.Γ (c, b)).map (S.act τ)) (fun ξ x => ⟨_, sub_add_cancel (c, b) (a, b) ▸ S.smul_mem m x, (mul_smul ..).symm.trans (by rw [e, one_smul])⟩)
    (by simp)).trans (S.G.map_le _ _ ⊥)

variable (S) in
def RankLe (X Y : ℝ → Submodule S.Λ S.Amb) (r : ℝ) : Prop := 0 ≤ r ∧ ∀ ε > 0, ∀ᶠ b in atTop, S.G (X b) (Y b) ≤ .ofReal ((r + ε) * b ^ S.d)

theorem RankLe.trans (h : S.RankLe X Y r) (k : S.RankLe Y Z r') : S.RankLe X Z (r + r') := ⟨add_nonneg h.1 k.1, fun ε p => by
  filter_upwards [h.2 _ (half_pos p), k.2 _ (half_pos p), eventually_ge_atTop 0] with b x y q
  have := h.1; have := k.1
  grw [S.G.triangle, x, y, ← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩

theorem RankLe.of_tendsto (fin : ∀ b, S.G (X b) (Y b) ≠ ∞) (h : Tendsto (fun b => (S.G (X b) (Y b)).toReal / b ^ S.d) atTop (𝓝 r)) : S.RankLe X Y r :=
  have pos := ge_of_tendsto (b := 0) h ((eventually_ge_atTop 0).mono fun _ _ => by positivity)
  ⟨pos, fun _ p => ((h.eventually_le_const (lt_add_of_pos_right r p)).and (eventually_gt_atTop 0)).mono fun b ⟨l, q⟩ =>
    (ENNReal.le_ofReal_iff_toReal_le (fin b) (by positivity)).2 ((div_le_iff₀ (by positivity)).1 l)⟩

theorem tendsto_Γ (dim : S.d ≠ 0) (a) : Tendsto (fun b => (S.G (S.Γ (a, b)) ⊥).toReal / b ^ S.d) atTop (𝓝 (S.vol * max a 0 ^ S.d)) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun b p => by
    have := S.vol_pos
    dsimp only; rw [len_Γ dim a p, ENNReal.toReal_ofReal (by positivity), mul_div_cancel_right₀ _ (by positivity)])

theorem toReal_sub {X Y : Submodule S.Λ S.Amb} (h : Y ≤ X) (k : X ≤ S.Γ D) : (S.G X Y).toReal = (S.G X ⊥).toReal - (S.G Y ⊥).toReal := by
  rw [← S.G.add_of_le h bot_le, ENNReal.toReal_add (ne_top k) (ne_top (h.trans k)), add_sub_cancel_right]

variable (dim : S.d ≠ 0) (nested : Monotone S.Γ)
include dim nested

theorem rankLe_shift {ι : Type} [Fintype ι] (f : ι → S.R) (t u v : ι → ℝ) : S.RankLe (fun b => ⨆ j, S.im (f j) (t j, u j + b)) (fun b => ⨆ j, S.im (f j) (t j, v j + b)) 0 := by
  refine ⟨le_rfl, fun ε p => ?_⟩
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (Fintype.card ι)
  have this (j) : S.RankLe (fun b => S.Γ (t j, max (u j) (v j) + b)) (fun b => S.Γ (t j, v j + b)) 0 := .of_tendsto (fun _ => ne_top le_rfl) <| by
    have e (b) := toReal_sub (nested (show (t j, v j + b) ≤ (t j, max (u j) (v j) + b) by simp)) le_rfl
    simpa only [e, sub_div, sub_self] using (tendsto_shift (tendsto_Γ dim (t j)) (max (u j) (v j))).sub (tendsto_shift (tendsto_Γ dim (t j)) (v j))
  filter_upwards [eventually_all.2 fun j => (this j).2 δ q, eventually_ge_atTop 0] with b l pb
  refine (S.G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => (S.G.anti_right (le_iSup (fun j => S.im (f j) (t j, v j + b)) j)).trans
    ((S.G.map_le ..).trans ((S.G.mono_left (nested (by simp))).trans (l j)))).trans ?_)
  rw [← ENNReal.ofReal_nsmul, zero_add, zero_add, nsmul_eq_mul, ← mul_assoc, Finset.card_univ]; gcongr

end Square

open Square in
theorem Fibre.Bounds.agrees {K : Fibre S} (h : K.Bounds) (dim : S.d ≠ 0) (nested : Monotone S.Γ) (grows : S.Grows) : K.Agrees := fun {ι _ f D} t m => by
  have sub (b) : ⨆ j, S.im (f j) ((t, b) - D j) ≤ S.Γ (t, b) := iSup_le fun j => by simpa using im_le (m j) ((t, b) - D j)
  have sub' : ⨆ j, (K.Γ (t - (D j).1)).map (K.act (f j)) ≤ K.Γ t := iSup_le fun j => by simpa using K.map_le (m j) (t - (D j).1)
  have pv := S.vol_pos
  obtain ⟨c, lim⟩ : ∃ c, Tendsto (fun b => (S.G (⨆ j, S.im (f j) ((t, b) - D j)) ⊥).toReal / b ^ S.d) atTop (𝓝 c) := by
    obtain ⟨c, lub⟩ := Real.exists_isLUB ((Set.nonempty_Ioi (a := 0)).image fun b => (S.G (⨆ j, S.im (f j) ((t, b) - D j)) ⊥).toReal / b ^ S.d)
      ⟨S.vol * max t 0 ^ S.d, Set.forall_mem_image.2 fun b (p : 0 < b) => (div_le_iff₀ (by positivity)).2
        (ENNReal.toReal_le_of_le_ofReal (by positivity) ((S.G.mono_left (sub b)).trans (Square.len_Γ dim t p).le))⟩
    refine ⟨c, tendsto_order.2 ⟨fun a l => ?_, fun a l => (eventually_gt_atTop 0).mono fun b p => (lub.1 ⟨b, p, rfl⟩).trans_lt l⟩⟩
    obtain ⟨c, ⟨b, p, e⟩, l, -⟩ := lub.exists_between l
    obtain ⟨w, le⟩ := Finite.exists_le fun j => (D j).2
    have lim := tendsto_shift (f := fun b => c * b ^ S.d) (d := S.d)
      (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun b p => (mul_div_cancel_right₀ _ (by positivity)).symm)) (-w)
    filter_upwards [lim.eventually_const_lt l, eventually_gt_atTop 0, eventually_gt_atTop w] with b' l x y
    replace y : 0 < -w + b' := by linarith
    have := e.ge.trans (grows t m le p y)
    rw [add_neg_cancel_left, le_div_iff₀ (by positivity)] at this
    exact l.trans_le (by gcongr)
  have up {ι ι' : Type} [Fintype ι] [Fintype ι'] {f : ι → S.R} {g : ι' → S.R} {t : ι → ℝ} {t' : ι' → ℝ} {r}
      (k : S.RankLe (fun b => ⨆ j, S.im (f j) (t j, 0 + b)) (fun b => ⨆ j, S.im (g j) (t' j, 0 + b)) r) :
      (K.G (⨆ j, (K.Γ (t j)).map (K.act (f j))) (⨆ j, (K.Γ (t' j)).map (K.act (g j)))).toReal ≤ r := le_of_forall_pos_le_add fun ε p =>
    ENNReal.toReal_le_of_le_ofReal (add_nonneg k.1 p.le) (h (add_nonneg k.1 p.le) (by simpa only [zero_add] using k.2 ε p))
  have x := RankLe.of_tendsto (Y := fun _ => ⊥) (fun b => Square.ne_top (sub b)) lim
  have y := RankLe.of_tendsto (X := fun b => S.Γ (t, b)) (Y := fun b => ⨆ j, S.im (f j) ((t, b) - D j)) (r := S.vol * max t 0 ^ S.d - c) (fun _ => Square.ne_top le_rfl)
    (by simpa only [toReal_sub (sub _) le_rfl, sub_div] using (tendsto_Γ dim t).sub lim)
  have e (b j) : (t, b) - D j = (t - (D j).1, -(D j).2 + b) := by rw [neg_add_eq_sub]; rfl
  have one (D) : S.im 1 D = S.Γ D := by ext; simp [im]
  simp only [e] at x y
  replace x := up (f := f) (g := Empty.elim) (t := fun j => t - (D j).1) (t' := 0) (r := 0 + c) (by simpa only [iSup_of_empty] using (rankLe_shift dim nested f _ (fun _ => 0) _).trans x)
  replace y := up (f := fun _ : Unit => 1) (g := f) (t := fun _ => t) (t' := fun j => t - (D j).1) (r := S.vol * max t 0 ^ S.d - c + 0)
    (by simpa only [iSup_const, one, zero_add] using y.trans (rankLe_shift dim nested f _ _ fun _ => 0))
  rw [iSup_of_empty (ι := Empty)] at x
  rw [iSup_const, show (K.Γ t).map (K.act 1) = K.Γ t by ext; simp, K.len_sub le_rfl (K.G.eq_zero sub'),
    show K.len (K.Γ t) = S.vol * max t 0 ^ S.d from (lt_or_ge 0 t).elim (fun p => by rw [K.len_Γ p, max_eq_left p.le]) fun p => by simp [Fibre.len, K.eq_bot, p, dim]] at y
  convert lim; exact le_antisymm (x.trans (zero_add _).le) (by linarith)

end FormsAsCovers.Blur.Diagonal
