import Gln.GaussianModel.RankTwo.Points.Balance.Frames.ChangeOfBasis

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {N C : K.Sub Unit} {Y Z : K.Mod Unit} {d d₁ d₂ m Θ ε : ℝ}

def Tight (w : Weight P) (A : P → K.Sub Unit) : Prop := ∀ C, Tendsto (fun θ => w fun z => excMod θ C (A z)) atTop (𝓝 (w.share A C))

theorem Tight.frequently (h : Tight w A) (l : Y ≤ lat C) (v : lat C ≲ Y) (t : 0 < Θ) (e : 0 < ε) :
    ∃ᶠ k in atTop, Θ * (w.share A C - ε) < w (gap A Y (twist Θ Y ⊔ ball k)) := by
  intro H
  obtain ⟨k, H⟩ := eventually_atTop.1 H
  obtain ⟨j, v⟩ := v
  have step (u) : w (gap A Y (ball (Θ + u))) = w (gap A Y (twist Θ Y ⊔ ball (Θ + u))) + w (gap A Y (ball u)) := by
    rw [← gap_twist (Z := ball u) Θ (by within), twist_ball, ← w.map_add]
    exact w.congr fun z => by rw [gap, gap, gap, sup_assoc, len_eq_of_le_left (twist_le Y t.le) _ (by within)]
  have all (n : ℕ) : w (gap A Y (ball (n * Θ + k))) ≤ w (gap A Y (ball k)) + n * Θ * (w.share A C - ε) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := not_lt.1 (H (Θ + (n * Θ + k)) (by nlinarith [n.cast_nonneg (α := ℝ)]))
      rw [show (n + 1 : ℕ) * Θ + k = Θ + (n * Θ + k) by push_cast; ring, step]; push_cast; linarith
  have T : Tendsto (fun n : ℕ => n * Θ + (k - j)) atTop atTop := (tendsto_natCast_atTop_atTop.atTop_mul_const t).atTop_add tendsto_const_nhds
  have := le_of_tendsto_of_tendsto ((h C).comp T) ((T.const_div_atTop (w (gap A Y (ball k)) - (k - j) * (w.share A C - ε))).add_const (w.share A C - ε)) <|
    (T.eventually_gt_atTop 0).mono fun n p => by
      have : w (gap A (twist j (lat C)) (twist j (ball (n * Θ + (k - j))))) ≤ w (gap A Y (ball (n * Θ + k))) := by
        rw [twist_ball, show j + (n * Θ + (k - j)) = n * Θ + k by ring]
        exact w.mono (fun z => len_mono_left v _ (by within)) (bdd_gap (by within)) (bdd_gap (by within))
      rw [gap_twist _ (by within)] at this
      simp only [Function.comp, excMod, Weight.div_const]
      rw [div_add' _ _ _ p.ne']; gcongr
      simp only [sup_comm (sub _)]; exact (this.trans (all n)).trans (by linarith)
  linarith

namespace Nets
variable {𝒩 : Nets K w} [HasLim A]

theorem AllDeg.surplus_add_le (h : 𝒩.AllDeg (sampledSystem₂ N A) d) (g : Tight w A) (i : C ≤ N) (y : Y ≤ lat C) (y' : lat C ≲ Y) (z : Z ≤ lat N) (z' : lat N ≲ Z)
    (t : 0 < Θ) : 𝒩.surplus A Y Θ Θ + 𝒩.surplus (fun z => A z ⊔ C) Z Θ Θ ≤ d * Θ := by
  have sy : span Y = C := le_antisymm (by simpa using span.mono y) (by simpa using y'.span_le)
  have sz : span Z = N := le_antisymm (by simpa using span.mono z) (by simpa using z'.span_le)
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨k, a, k0⟩ := ((g.frequently y y' t (ε := ε / Θ ^ 2) (by positivity)).and_eventually (eventually_ge_atTop Θ)).exists
  have v : Y ⊔ twist (k - Θ) Z ≲ twist Θ (Y ⊔ twist (k - Θ) Z) := within_twist ..
  have u := le_sup_left.trans_within v
  have top := 𝒩.allDeg_samp_iff.1 h (Y ⊔ twist (k - Θ) Z) (sup_le (y.trans (lat_mono i)) ((twist_le _ (by linarith)).trans z)) (by within) Θ t.le Θ t.le
  have split := 𝒩.line_mono (fun y => y.len (fun z => A z ⊔ C) (twist (k - Θ) Z) (twist (k - Θ) (twist Θ Z)) 0 Θ +
      y.len A Y (twist Θ (Y ⊔ twist (k - Θ) Z)) 0 Θ) (Row.len A (Y ⊔ twist (k - Θ) Z) (twist Θ (Y ⊔ twist (k - Θ) Z)) 0 Θ) (.of_forall fun x r π => by
    have c := y.trans (lat_le_sub C)
    have c' : twist Θ Y ≤ sub C := twist_le_sub.2 c
    have v := v.trans_le (x.le_row A _ r (seg π 0 Θ))
    simp only [Row.len, Net.rowLen, ← mul_add]
    rw [len_eq_of_le_left le_sup_left _ v]
    refine mul_le_mul_of_nonneg_left (add_le_add_left (ValuedField.len_mono le_sup_right (sup_le (Finset.le_inf fun _ _ => ?_)
      (x.row_le_row (fun _ => ?_) ..)) (v.trans_le le_sup_right)) _) x.unit_pos.le
    all_goals simp only [Net.cell, Hom.map_sup, twist_comm Θ (k - Θ)]; order)
    ((Row.bdd_len' (by within)).add (Row.bdd_len' u)) (Row.bdd_len' v)
  have low := 𝒩.len_sub_le (A := A) (A' := A) (Z := twist Θ Y) (fun _ => sup_le_sup_right (twist_le_twist le_rfl le_sup_left) _) (by within) t.le (by within) u
  have b : w (gap A Y (twist Θ Y ⊔ ball k)) ≤ w (gap A Y (twist Θ (Y ⊔ twist (k - Θ) Z))) := by
    refine w.mono (fun _ => len_mono_right _ ?_ (u.trans_le le_sup_left)) (bdd_gap (by within)) (bdd_gap u)
    grw [Hom.map_sup, z, lat_le_ball]; simp
  have s : w.share A N = w.share (fun z => A z ⊔ C) N + w.share A C := by
    simp only [Weight.share, ← w.map_add]
    exact w.congr fun z => by simp only [exc]; rw [show N ⊔ (A z ⊔ C) = N ⊔ A z by order, sup_comm C]; ring
  rw [Hom.map_sup span, span_twist, sy, sz, sup_eq_right.2 i, s] at top
  rw [Weight.map_add, line_len, line_len, line_len, 𝒩.len_twist _ (by within)] at split
  rw [mean_gap_self t.le (by within), sy] at low
  have := mul_le_mul_of_nonneg_left (a.le.trans b) t.le
  rw [show Θ * (Θ * (w.share A C - ε / Θ ^ 2)) = Θ * (Θ * w.share A C) - ε by field_simp] at this
  rw [surplus, surplus, sy, sz]; linarith

theorem eventually_of_not_degLE (h : ¬𝒩.ElementaryDivisorCountLE A Y d) (b : Y ≲ ball 0) : ∀ᶠ T in atTop, d < 𝒩.surplus A Y T T / T := by
  simp only [ElementaryDivisorCountLE, not_forall, not_le] at h
  obtain ⟨Θ, t, m, p, h⟩ := h
  obtain rfl | t := t.eq_or_lt
  · simp [len, show Row.len A Y Y 0 m = fun _ => 0 from funext fun y => by simp [Row.len, Net.rowLen, len_of_le (y.1.le_row ..)]] at h
  · exact 𝒩.eventually_lt b t p (by rw [lt_div_iff₀ t, surplus]; linarith)

theorem AllDeg.split (h : 𝒩.AllDeg (sampledSystem₂ N A) d) (g : Tight w A) (i : C ≤ N) (y : Y ≤ lat C) (y' : lat C ≲ Y) (z : Z ≤ lat N) (z' : lat N ≲ Z)
    (l : d ≤ d₁ + d₂) : 𝒩.ElementaryDivisorCountLE A Y d₁ ∨ 𝒩.ElementaryDivisorCountLE (fun z => A z ⊔ C) Z d₂ := by
  by_contra! n
  obtain ⟨T, ⟨a, b⟩, t⟩ := (((eventually_of_not_degLE n.1 (by within)).and (eventually_of_not_degLE n.2 (by within))).and (eventually_gt_atTop 0)).exists
  rw [lt_div_iff₀ t] at a b
  nlinarith [h.surplus_add_le g i y y' z z' t]

omit [HasLim A] in
theorem degLE_of_forall (h : ∀ d' > d, 𝒩.ElementaryDivisorCountLE A Y d') : 𝒩.ElementaryDivisorCountLE A Y d := fun Θ t m p =>
  ge_of_tendsto (x := 𝓝[>] d) (f := fun d => _ + d * Θ) (((tendsto_id.mul_const Θ).const_add _).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ l => h _ l Θ t m p)

theorem AllDeg.sub (h : 𝒩.AllDeg (sampledSystem₂ N A) d) (g : Tight w A) (i : C ≤ N) (q : ∀ d, 𝒩.ElementaryDivisorCountLE (fun z => A z ⊔ C) (lat N) d → d₂ ≤ d) :
    𝒩.AllDeg (sampledSystem₂ C A) (d - d₂) := 𝒩.allDeg_samp_iff.2 fun _ y y' => degLE_of_forall fun d' l =>
  (h.split g i y y' le_rfl .rfl (add_sub_cancel d' d).ge).resolve_right fun k => by linarith [q _ k]

theorem AllDeg.quotient (h : 𝒩.AllDeg (sampledSystem₂ N A) d) (g : Tight w A) (i : C ≤ N) (q : ∀ d, 𝒩.ElementaryDivisorCountLE A (lat C) d → d₁ ≤ d) :
    𝒩.AllDeg (sampledSystem₂ N fun z => A z ⊔ C) (d - d₁) := 𝒩.allDeg_samp_iff.2 fun _ z z' => degLE_of_forall fun d' l =>
  (h.split g i le_rfl .rfl z z' (sub_add_cancel d d').ge).resolve_left fun k => by linarith [q _ k]

end Nets
end RankTwoForms.Points.Balance
