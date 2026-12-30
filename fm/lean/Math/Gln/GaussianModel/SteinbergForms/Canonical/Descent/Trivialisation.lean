import Gln.GaussianModel.SteinbergForms.Canonical.Descent.FewSections

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {θ ρ μ : ℝ} {L : Set Site} {ι κ m : Type} [Finite ι] [Finite κ] [Finite m]

theorem len_le_rk {M : K.Mod ι} (i : M ≤ ball (-1)) (p : 0 < θ) : len M (ball θ) ≤ (θ + 1) * rk (span M) :=
  (len_le_mul_gens (t := θ + 1) (by positivity) (by grw [i]; simp)).trans (by grw [gens_le_rk])

theorem len_comp_le (f : K.Map ι κ) {M} (i : f.act (ball 0) ≤ ball 0) (m : M ≤ ball (-1)) : len (f.act M) (ball θ) ≤ len M (ball θ) := by
  rw [len_image f M _ (torsion ((act_mono f m).trans (act_ball_le i _)) le_rfl)]; exact len_mono_right M (act_le_iff.1 (act_ball_le i θ)) (torsion m le_rfl)

theorem le_len_comp (f : K.Map ι κ) {M} (i : f.act (ball 0) ≤ ball 0) (m : M ≤ ball 0) (p : 0 < θ) :
    len M (ball θ) + len (f.act (ball 0)) (ball θ) ≤ len (f.act M) (ball θ) + θ * Nat.card ι := by
  have := len_le_add_lost m (act_le_iff.1 (act_ball_le i θ))
  rw [← len_image f M _ (torsion ((act_mono f m).trans i) le_rfl), ← len_image f _ _ (torsion i le_rfl), len_ball_ball p.le] at this; linarith

def rows (ι : Type) [Finite ι] (t : K.Map κ Unit) : K.Map (ι × κ) ι := (Lin.Map.ofMat (.pull (·, ()))).comp (t.right ι)

def cols (κ : Type) [Finite κ] (τ : K.Map Unit ι) : K.Map κ (ι × κ) := (τ.left κ).comp (.ofMat (.pull (·.2)))

theorem act_rows (t : K.Map κ Unit) (M : K.Mod κ) : (rows ι t).act (M.right ι) ≤ (t.act M).pow ι := by
  rw [rows, act_comp, act_right, act_le_iff]; exact fun x h => (mem_preact _).2 (by simpa using h)

theorem rows_le {t : K.Map κ Unit} (i : t.act (ball 0) ≤ ball 0) : (rows ι t).act (ball 0) ≤ ball 0 := by grw [← ball_right, act_rows, i, ball_pow]

theorem cols_le {τ : K.Map Unit ι} (i : τ.act (ball 0) ≤ ball 0) : (cols κ τ).act (ball 0) ≤ ball 0 := by
  grw [cols, act_comp, show (Lin.Map.ofMat (.pull (·.2)) : K.Map κ (Unit × κ)).act (ball 0) ≤ (ball 0).left κ by simpa using map_le_iff.2 (ball_le_comap ..),
    act_left, i, ball_left]

structure Evaluates (L : Set Site) (θ ρ : ℝ) (π : K.Map ι Unit) (τ : K.Map Unit ι) (A : K.Sub Unit) (q : K.Map Unit Unit) (t : K.Map κ Unit) (B : K.Sub κ) : Prop where
  pos : 0 < θ ∧ 0 < ρ ∧ ρ ≤ 1
  on : On Lᶜ π.graph ∧ On Lᶜ τ.graph ∧ On Lᶜ A ∧ On L t.graph ∧ On L B
  le : π.act (ball 0) ≤ ball (-ρ) ∧ τ.act (ball 0) ≤ ball 0 ∧ q.act (ball 0) ≤ ball 0 ∧ t.act (ball 0) ≤ ball 0
  rank : Nat.card ι * exc ⊤ A ≤ 1

namespace Evaluates
variable {π : K.Map ι Unit} {τ : K.Map Unit ι} {A : K.Sub Unit} {q : K.Map Unit Unit} {t : K.Map κ Unit} {B : K.Sub κ} (h : Evaluates L θ ρ π τ A q t B)
include h

theorem pole : π.act (ball 0) ≤ ball (-1) := by grw [h.le.1, h.pos.2.2]

theorem bound : (q.comp (π.comp (rows ι t))).act (ball 0) ≤ ball (-ρ) := by grw [act_comp, act_comp, rows_le h.le.2.2.2, h.le.1, act_ball_le h.le.2.2.1]

theorem bound' : (q.comp (π.comp (rows ι t))).act (ball 0) ≤ ball (-1) := by grw [h.bound, h.pos.2.2]

theorem kill (D) : len ((q.comp (π.comp (rows ι t))).act (ball 0 ⊓ (ball θ ⊔ sub D))) (ball θ) ≤
    ρ + (θ + 1) * (exc D ((B ⊔ A.pow κ).right ι) + dist t.ker B + dist π.graph (along τ (A.pow ι))) := by
  obtain ⟨pθ, pρ, -⟩ := h.pos; obtain ⟨-, -, oA, ot, oB⟩ := h.on
  have b := h.bound; have b' := h.bound'
  have r : rk ((q.comp (π.comp (rows ι t))).image D) ≤ exc D ((B ⊔ A.pow κ).right ι) + dist t.ker B + dist π.graph (along τ (A.pow ι)) := by
    have i : (rows ι t).image ((B ⊔ A.pow κ).right ι) ≤ (t.image B ⊔ A).pow ι := by
      have := (act_rows (ι := ι) t (sub (B ⊔ A.pow κ))).trans (pow_mono (by grw [Hom.map_sup, act_sup, act_pow_le t A]))
      simpa using span.mono this
    have a₁ := (excess_mono₃ le_rfl i).trans ((rows ι t).excess_image_le₄ D _)
    have a₂ := excess_triangle₄ ((rows ι t).image D) ((t.image B ⊔ A).pow ι) (A.pow ι)
    have a₃ : exc (t.image B ⊔ A) A = rk (t.image B) * exc ⊤ A := by simpa [exc] using exc_pow_eq_rk_mul_one_sub (X := t.image B) (Q := A) (by sites)
    have a₄ : rk (t.image B) ≤ dist t.ker B := by linarith [t.rk_exact B, excess_eq_rank_sub_rank_inf₂ B t.ker, excess_le_dist₂ B t.ker, dist_comm B t.ker]
    rw [excess_pow, a₃] at a₂
    have := rk_nonneg (t.image B)
    grw [Lin.Map.image_comp, Lin.Map.image_comp, q.rk_image_le, ← rk_le_dist_along, ← le_sup_right (a := (π.comp τ - 1).range), rk_mono (le_sup_left (b := π.image (A.pow ι)))]
    have a₅ := π.excess_image_le₄ ((rows ι t).image D) (A.pow ι)
    rw [exc] at a₅; linear_combination a₁ + a₂ + a₄ + a₅ + rk (t.image B) * h.rank
  generalize q.comp (π.comp (rows ι t)) = P at *
  have i := (act_mono P (inf_le_left (b := ball θ ⊔ sub D))).trans b'
  have a := len_sub_le (P.act (ball 0 ⊓ (ball θ ⊔ sub D))) (ball (θ - ρ)) ⊥ (P.image D) (t := θ + 1) (by positivity) (by grw [i, twist_ball]; gcongr; linarith)
  rw [len_of_le (Z := _ ⊔ sub (P.image D)) (by grw [inf_le_right, act_sup, act_ball, b]; simp [sub_eq_add_neg])] at a
  grw [len_triangle _ (ball (θ - ρ)) _ (torsion i le_rfl), len_ball_ball (by linarith), ← r]; simp at a ⊢; linarith

theorem back : (q.comp t - (q.comp (π.comp (rows ι t))).comp (cols κ τ)).act (ball 0) ≤ ball (-1) ∧
    len ((q.comp t - (q.comp (π.comp (rows ι t))).comp (cols κ τ)).act (ball 0)) (ball θ) ≤ (θ + 1) * dist π.graph (along τ (A.pow ι)) := by
  have i : (q.comp t - (q.comp (π.comp (rows ι t))).comp (cols κ τ)).act (ball 0) ≤ ball (-1) :=
    (act_sub_le ..).trans (sup_le (le_pole (by grw [act_comp, h.le.2.2.2, h.le.2.2.1])) (by grw [act_comp, cols_le h.le.2.1, h.bound']))
  have pθ := h.pos.1
  refine ⟨i, (len_le_rk i pθ).trans ?_⟩
  have e x : rows ι t (cols κ τ x) = τ (t x) := funext fun j => by simpa [rows, cols] using congrFun (left_right τ t h.on.2.2.2.1 h.on.2.1 (x ·.2)) (j, ())
  rw [show q.comp t - (q.comp (π.comp (rows ι t))).comp (cols κ τ) = q.comp ((π.comp τ - 1).comp (-t)) by ext1; simp [e]; abel]
  grw [span_act, Lin.Map.image_comp, Lin.Map.image_comp, q.rk_image_le, ← rk_le_dist_along, ← le_sup_left (b := π.image (A.pow ι)), le_top (a := (-t).image _)]

theorem ker : len (ball 0 ⊓ (q.comp (π.comp (rows ι t))).submodulePreimage (ball θ)) (ball θ ⊔ sub ((B ⊔ A.pow κ).right ι)) ≤
    ρ + 2 * (θ + 1) * (dist t.ker B + dist π.graph (along τ (A.pow ι))) + (2 * θ - len (q.act (ball 0)) (ball θ) - len (t.act (ball 0)) (ball θ)) := by
  obtain ⟨pθ, pρ, -⟩ := h.pos; obtain ⟨-, -, oA, ot, oB⟩ := h.on; obtain ⟨-, iτ, iq, it⟩ := h.le
  have k := h.kill ((B ⊔ A.pow κ).right ι); have b := h.bound'; have ⟨i, back⟩ := h.back
  generalize q.comp (π.comp (rows ι t)) = P at *
  have r : exc ⊤ ((B ⊔ A.pow κ).right ι) ≤ 1 + dist t.ker B := by
    have e := excess_sup_pow₂ (X := ⊤) (X' := B) (Q := A) (by sites) (by sites)
    have r := h.rank
    have := exc_nonneg ⊤ B
    rw [excess_of_ge₂ le_top] at r; simp at e r
    rw [← right_top, excess_right₃, e]
    have x := excess_range₂ t ⊥; rw [excess_bot₂] at x
    linear_combination exc ⊤ B * r + excess_triangle₄ ⊤ t.ker B + excess_le_dist₂ t.ker B - x + rk_le_one t.range
  generalize (B ⊔ A.pow κ).right ι = D at *
  have w : ball 0 ≲ P.submodulePreimage (ball θ) := torsion (θ := θ + 1) le_rfl (by grw [← act_le_iff, act_ball, b]; simp)
  have a₁ := len_eq_of_le_right (ball 0) (inf_le_left : P.submodulePreimage (ball θ) ⊓ (ball θ ⊔ sub D) ≤ _) (within_inf_iff.2 ⟨w, by within⟩)
  have a₂ := len_eq_of_le_right (ball 0) (inf_le_right : P.submodulePreimage (ball θ) ⊓ (ball θ ⊔ sub D) ≤ _) (within_inf_iff.2 ⟨w, by within⟩)
  rw [len_inf_of_le (inf_le_right : ball 0 ⊓ (ball θ ⊔ sub D) ≤ _), ← len_image P _ _ (torsion ((act_mono P inf_le_left).trans b) le_rfl)] at a₂
  conv_rhs at a₁ => rw [inf_comm (P.submodulePreimage _), len_inf_of_le inf_le_right, ← len_image P _ _ (torsion b le_rfl)]
  have a₃ := len_sub_le (ball 0) (ball θ) D ⊤ pθ.le (by simp)
  have j : (P.comp (cols κ τ)).act (ball 0) ≤ P.act (ball 0) := by grw [act_comp, cols_le iτ]
  have a₄ := len_add_maps (θ := θ) _ _ i (j.trans b)
  have a₅ := le_len_comp q iq it pθ
  rw [sub_add_cancel, act_comp] at a₄; simp at a₃ a₅ k
  linear_combination a₂ - a₁ + a₃ + θ * r + k + a₄ + back + len_mono_left j _ (torsion (θ := θ) b le_rfl) + a₅ + dist_nonneg (x := t.ker) (y := B)

theorem inside {S : K.Mod κ} {I} (s : S ≤ ball 0) (l : ball θ ≤ I) (o : Lies L I) :
    len (π.act ((rows ι t).act (S.right ι))) I ≤ Nat.card ι * len (t.act S) (I ⊔ sub A) + ρ + (θ + 1) * dist π.graph (along τ (A.pow ι)) := by
  obtain ⟨pθ, pρ, -⟩ := h.pos; have oπ := h.on.1
  have i := (act_mono t s).trans h.le.2.2.2
  have j : π.act ((t.act S).pow ι) ≤ ball (-1) := by grw [i, ball_pow, h.pole]
  have l' := l.trans (le_twist I (neg_nonpos.2 pρ.le))
  have a₁ := len_sub_le (π.act ((t.act S).pow ι)) (twist (-ρ) I) ⊥ (π.image (A.pow ι)) (t := θ + 1) (by positivity) (by grw [j]; simpa)
  have a₂ : len (π.act ((t.act S).pow ι)) (twist (-ρ) I ⊔ sub (π.image (A.pow ι))) ≤ Nat.card ι * len (t.act S) (I ⊔ sub A) := by
    have w := torsion i (le_sup_of_le_left (b := sub A) l)
    rw [len_image _ _ _ (torsion j (le_sup_of_le_left l')), ← len_pow (w := w)]
    refine len_mono_right _ (act_le_iff.1 ?_) (w.imp fun _ k => by rw [Lax.map_pow]; exact pow_mono k)
    rw [pow_sup, act_sup, ← Lax.map_pow, act_sub]; gcongr
    simpa using (act_times π (ball 0) I o).trans_le (smul_le_right h.le.1)
  have a₃ : len (twist (-ρ) I) I ≤ ρ := by grw [len_le_mul_gens pρ.le (by simp), gens_le_rk, rk_le_one, mul_one]
  grw [len_mono_left (act_mono π (act_rows t S)) I (torsion j l), len_triangle _ (twist (-ρ) I) I (torsion j l'), ← rk_le_dist_along, ← le_sup_right (a := (π.comp τ - 1).range)]
  simp only [Lax.map_bot, sup_bot_eq, excess_bot₂] at a₁; linear_combination a₁ + a₂ + a₃

end Evaluates
end SteinbergForms.Canonical
