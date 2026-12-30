import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.IntegralMatrices
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.PolynomialMatrix

noncomputable section
namespace SteinbergForms.Sheets
open Maass Filter Topology SteinbergRankThree Matrix Polynomial
open SteinbergRankThree.Half (Cl Coef)
open SteinbergForms.Local (PolyMat)
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {ρ κ : σ → Type} [∀ i, Fintype (κ i)] {D : ℝ} {a : Cl → ∀ i, Matrix (ρ i) (κ i) Cl}

def IsSlowLine (D : ℝ) (a : Cl → ∀ i, Matrix (ρ i) (κ i) Cl) : Prop := ∃ _ : ∀ i, Fintype (ρ i),
  (∃ 𝕜 : Coef, ∀ i u v, ∃ f : Cl[X], (∀ n, f.coeff n ∈ 𝕜.int) ∧ ∀ w, f.eval w = a w i u v) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝 (0 : Cl), ∀ o, ‖o‖ ≤ 1 → ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, ∃ (E : Finset (ρ i)) (B : Matrix (ρ i) (ρ i) Cl[X]),
    E.card ≤ ε * card (κ i) ∧ (∀ u v n, (B u v).coeff n ∈ 𝕜.int) ∧
    ∀ x, ‖x‖ ≤ 1 → ∀ u ∉ E, ∀ v, ‖a (o + r * x) i u v - a o i u v - ∑ t, x * (B u t).eval x * a o i t v‖ ≤ Local.small D i

omit [SteinbergRankThree.Datum] in
theorem coeff_aeval_mem {α R : Type} [CommRing R] (S : Subring R) {f : MvPolynomial α R} {g : α → R[X]} (h : ∀ d, f.coeff d ∈ S) (k : ∀ v n, (g v).coeff n ∈ S) (n) :
    (f.aeval g).coeff n ∈ S := by
  have L {f : R[X]} : f ∈ lifts S.subtype ↔ ∀ n, f.coeff n ∈ S := by simp [lifts_iff_coeff_lifts]
  exact L.1 (MvPolynomial.eval₂_mem (fun d _ => C_mem_lifts S.subtype ⟨_, h d⟩) fun v => L.2 (k v)) n

theorem eval_mvAeval {α : Type} (f : MvPolynomial α Cl) (g : α → Cl[X]) (x) : (f.aeval g).eval x = f.eval fun v => (g v).eval x := by
  induction f using MvPolynomial.induction_on <;> simp [*]

theorem IsSlowLine.of_slowOn {α : Type} [Fintype α] [∀ i, Fintype (ρ i)] {m : PolyMat σ α ρ κ} {W} (h : m.IsInt) (s : m.SlowOn W D)
    (l : ∀ w : Cl, ‖w‖ ≤ 1 → (fun _ => w) ∈ W) : IsSlowLine D fun w => m.eval fun _ => w := by
  refine ⟨‹_›, h.imp fun 𝕜 h i u v => ⟨(m i u v).aeval fun _ => X, coeff_aeval_mem _ (h i u v) fun _ _ => by rw [coeff_X]; exact Zeros.ite_mem ..,
    by simp [eval_mvAeval, PolyMat.eval]⟩, fun ε p => ?_⟩
  obtain ⟨R, pR, b, 𝕜, c, mem, H⟩ := s ε p
  obtain ⟨π, pπ, lπ⟩ := NormedField.exists_norm_lt Cl pR
  have t := (continuous_id.div_const π).norm.tendsto' 0 0 (by simp)
  filter_upwards [t.eventually_le_const one_pos, (t.const_mul c).eventually_le_const (u := 1) (by simp)] with r (l₁ : ‖r / π‖ ≤ 1) (l₂ : c * ‖r / π‖ ≤ 1) o lo
  obtain ⟨𝕜, le, mo, mπ, mr⟩ := ((eventually_ge_atTop 𝕜).and ((Coef.eventually_mem o).and ((Coef.eventually_mem π).and (Coef.eventually_mem r)))).exists
  refine ⟨𝕜, H.mono fun i ⟨E, card, H⟩ => ?_⟩
  replace H (x) (k : ‖x‖ ≤ 1) := H _ (l o lo) (fun _ => o + π * x) (fun _ => o)
    ((pi_norm_le_iff_of_nonneg pR.le).2 fun _ => by simpa using norm_mul_le_of_le lπ.le k) (by simpa using pR.le)
  let B (u v) : Cl[X] := (b i u v).aeval (Sum.elim (fun _ => C o + C π * X) fun _ => C o + C 0 * X)
  have e (x u v) : (B u v).eval x = b.eval (Sum.elim (fun _ => o + π * x) fun _ => o) i u v :=
    (eval_mvAeval ..).trans (congrArg (MvPolynomial.eval · _) (by ext (_ | _) <;> simp))
  simp only [← e] at H
  refine ⟨E, .of fun u v => ((B u v).comp (C (r / π) * X)).divX, card, fun u v n => ?_, fun x k u n v => ?_⟩
  · rw [of_apply, coeff_divX, comp_C_mul_X_coeff]
    refine Coef.mem_int'.2 ⟨mul_mem (coeff_aeval_mem 𝕜.field.toSubring (fun d => le (mem i u v d))
      (Sum.rec (fun _ => Zeros.linear_mem mo mπ) fun _ => Zeros.linear_mem mo (zero_mem _)) _) (pow_mem (div_mem mr mπ) _), ?_⟩
    exact (norm_mul_le_of_le (Zeros.norm_coeff_le (fun x k => (H x k).1 u v) _) ((norm_pow ..).trans_le (pow_le_of_le_one (norm_nonneg _) l₁ (by simp)))).trans l₂
  · have d (f : Cl[X]) : x * f.divX.eval x = f.eval x - f.eval 0 := by
      nth_rw 2 [← X_mul_divX_add f]; simp [coeff_zero_eq_eval_zero, -X_mul_divX_add]
    convert Zeros.add_le ((H (r / π * x) (by grw [norm_mul, l₁, k, mul_one])).2 u n v) ((norm_neg _).trans_le ((H 0 (by simp)).2 u n v)) using 2
    simp only [of_apply, d]
    simp [← mul_assoc, mul_div_cancel₀ _ (norm_pos_iff.1 pπ), sub_mul]; ring

theorem IsSlowLine.onFactor {β : Type} [Fintype β] [DecidableEq β] {κ : β → σ → Type} [∀ b i, Fintype (κ b i)] {b} {a : Cl → ∀ i, Matrix (ρ i) (κ b i) Cl}
    (h : IsSlowLine D a) : IsSlowLine D fun w => Local.onFactor κ b (a w) := by
  classical
  obtain ⟨_, ⟨𝕜, h⟩, s⟩ := h
  refine ⟨inferInstance, ⟨𝕜, fun i u v => ?_⟩, fun ε p => (s ε p).mono fun r H o l => (H o l).imp fun 𝕜 H => H.mono fun i ⟨E, B, c, m, H⟩ => ?_⟩
  · simp only [Local.onFactor, of_apply]; split; exacts [h .., ⟨0, by simp⟩]
  refine ⟨E ×ˢ .univ, .of fun u t => if u.2 = t.2 then B u.1 t.1 else 0, ?_, fun u v n => by rw [of_apply]; split <;> simp [m], fun x k u n v => ?_⟩
  · rw [Fintype.card_congr (Equiv.piSplitAt b _), Fintype.card_prod, Finset.card_product, Finset.card_univ]
    push_cast; grw [c, mul_assoc]
  · rw [Fintype.sum_prod_type_right, Fintype.sum_eq_single u.2 fun t n => by simp [n.symm]]
    simp only [Local.onFactor, of_apply]; split
    · simpa using H x k u.1 (by simpa using n) (v b)
    · simpa using (Local.Lengths.small_gt D i).le

theorem IsSlowLine.isInt (h : IsSlowLine D a) {w} (l : ‖w‖ ≤ 1) : Local.IsInt (a w) := by
  obtain ⟨_, ⟨𝕜, h⟩, -⟩ := h
  obtain ⟨𝕜, le, m⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_mem w)).exists
  refine ⟨𝕜, fun i u v => ?_⟩
  obtain ⟨f, k, e⟩ := h i u v
  rw [← e, eval_eq_sum_range]; exact sum_mem fun n _ => mul_mem (Zeros.int_mono le (k n)) (pow_mem (Coef.mem_int'.2 ⟨m, l⟩) _)

theorem IsSlowLine.mono {D'} (l : D' ≤ D) : IsSlowLine D a → IsSlowLine D' a
  | ⟨f, h, s⟩ => ⟨f, h, fun ε p => (s ε p).mono fun _ H o k => (H o k).imp fun _ H => H.mono fun i ⟨E, B, c, m, H⟩ =>
    ⟨E, B, c, m, fun x k u n v => (H x k u n v).trans (Local.Lengths.small_le_small l i)⟩⟩

theorem IsSlowLine.comp_mul {t : Cl} (l : ‖t‖ ≤ 1) : IsSlowLine D a → IsSlowLine D fun w => a (t * w) := by
  rintro ⟨f, ⟨𝕜, h⟩, s⟩
  obtain ⟨𝕜, le, m⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_mem t)).exists
  refine ⟨f, ⟨𝕜, fun i u v => ?_⟩, fun ε p => (((continuous_const_mul t).tendsto' 0 0 (mul_zero _)).eventually (s ε p)).mono fun r H o k => ?_⟩
  · obtain ⟨f, k, e⟩ := h i u v
    exact ⟨f.comp (C t * X), fun n => by rw [comp_C_mul_X_coeff]; exact mul_mem (Zeros.int_mono le (k n)) (pow_mem (Coef.mem_int'.2 ⟨m, l⟩) _), by simp [e]⟩
  · simpa only [mul_add, mul_assoc] using H (t * o) (by grw [norm_mul, l, k, mul_one])

end SteinbergForms.Sheets
