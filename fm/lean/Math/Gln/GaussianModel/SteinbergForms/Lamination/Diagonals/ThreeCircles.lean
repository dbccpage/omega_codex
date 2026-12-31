import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorAlongGraph
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles

namespace SteinbergForms.Lam.Diag
open SteinbergRankThree.Half SteinbergRankThree.Lam Filter Function
open SteinbergRankThree (ℓ)
open scoped NNReal

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {R : ℕ} {D ε : ℝ≥0}

theorem coeff_le_of_taylorPoly {x : P} {n f B} (a : x ∈ region P R) (h : ∀ y ∈ region P R, ‖taylorPoly n x f y‖₊ ≤ B) {d : Var P →₀ ℕ}
    (l : d.degree < n) : ‖(taylor x f).coeff d‖₊ * ((ℓ : ℝ≥0)⁻¹ ^ (R + 1)) ^ n ≤ B := by
  obtain ⟨_, o⟩ := exists_isFn_taylorPoly n x f
  have r := inv_pow_mul_height_lt a R.lt_succ_self
  have k := (o.cauchy r).1 (fun y b => h y (by rwa [mem_region_iff_height, height_eq_of_mem_disc r b, ← mem_region_iff_height])) d
  rw [coeff_taylorPoly, ite_eq_left l] at k
  grw [← k, pow_le_pow_right_of_le_one' ((le_mul_of_one_le_right' (one_le_height x)).trans r.le) l.le]

theorem exists_gain (h : (region P R).Nonempty) (d : 0 < D) (e : 0 < ε) : ∃ S : Finset P, ↑S ⊆ region P R ∧ ∃ η > 0, ∀ 𝕜, ∀ n > 0, ∀ B > 0,
    ∀ f ∈ Sec 𝕜 (region P (R + 1)) fun _ => B * D ^ n, (∀ x ∈ S, ∀ y ∈ region P R, ‖taylorPoly n x f y‖₊ ≤ B * η ^ n) →
      ∀ z ∈ region P R, ‖f z‖₊ ≤ B * ε ^ n := by
  have p : (0 : ℝ≥0) < ℓ := ell_pos
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (div_pos e (mul_pos p d)) (inv_lt_one_of_one_lt₀ (one_lt_ell : (1 : ℝ≥0) < ℓ))
  obtain ⟨δ, q, S, s, h⟩ := exists_small_of_jets h.some_mem k
  refine ⟨S, fun x m => (s x m).1, D * δ * (ℓ : ℝ≥0)⁻¹ ^ (R + 1), by positivity, fun 𝕜 n n₀ B b f ⟨o, u⟩ j z r => ?_⟩
  obtain ⟨a, lo, hi⟩ := NNReal.exists_mem_Ioc_zpow (x := B * D ^ n) (by positivity) (one_lt_ell : (1 : ℝ≥0) < ℓ)
  have C : IsFn 𝕜 fun _ : P => (ℓ : Cl) ^ (a + 1) := isFn_const (zpow_mem (natCast_mem 𝕜 ℓ) _)
  have c (x : Cl) (B : ℝ≥0) : ‖(ℓ : Cl) ^ (a + 1) * x‖₊ ≤ B ↔ ‖x‖₊ ≤ (ℓ : ℝ≥0) ^ (a + 1) * B := by rw [← inv_mul_le_iff₀ (zpow_pos p _), ← zpow_neg]; simp
  have h := h 𝕜 n ((fun _ => (ℓ : Cl) ^ (a + 1)) * f)
  simp only [mem_Integral, Pi.mul_apply, C.taylor_mul o, taylor_const, MvPowerSeries.coeff_C_mul, c, mul_one] at h
  refine (h ⟨C.mul o, fun y m => (u y m).trans hi⟩ (fun x m d l => ?_) z r).trans ?_
  · refine le_of_mul_le_mul_right ((coeff_le_of_taylorPoly (s x m).1 (j x m) l).trans ?_) (by positivity)
    grw [← hi]; exact le_of_eq (by ring)
  calc _ ≤ B * D ^ n * (ℓ : ℝ≥0) ^ n * (ε / (ℓ * D)) ^ n := by
        rw [zpow_add_one₀ p.ne', pow_mul]; gcongr; exact le_self_pow₀ one_lt_ell.le n₀.ne'
    _ = _ := by rw [div_pow, mul_pow]; field_simp

theorem exists_gain₂ (h : (region P R).Nonempty) (d : 1 ≤ D) (e : 0 < ε) : ∃ S : Finset (P × P), ∃ η > 0, ∀ 𝕜, ∀ a > 0, ∀ b ≥ a, ∀ B > 0,
    ∀ f ∈ Sec 𝕜 (region (P × P) (R + 1)) fun _ => B * (D ^ a * D ^ b),
      (∀ x ∈ S, ∀ y ∈ region (P × P) R, ‖taylorPoly b x.2 (fun v => taylorPoly a x.1 (fun u => f (u, v)) y.1) y.2‖₊ ≤ B * η ^ b) →
        ∀ z ∈ region (P × P) R, (∀ u ∈ region P (R + 1), ‖f (u, z.2)‖₊ ≤ B * D ^ a) → ‖f z‖₊ ≤ B * ε ^ a := by
  have p : (0 : ℝ≥0) < ℓ := ell_pos
  obtain ⟨S, s, δ, q, small⟩ := exists_gain h (one_pos.trans_le d) e
  obtain ⟨T, -, η, r, large⟩ := exists_gain (D := D * D * ℓ ^ (2 * (R + 1) + 1)) h (by positivity) (lt_min q one_pos)
  refine ⟨S ×ˢ T, η, r, fun 𝕜 a a₀ b l B c f ⟨o, u⟩ j z m v => ?_⟩
  have slice (v : P) : ∃ 𝕜, IsFn 𝕜 fun u => f (u, v) := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has v)).exists.imp fun _ h =>
    (o.mono h.1).comp (isFn_id.prodMk (isFn_point h.2))
  rw [mem_region_prod] at m
  refine small _ a a₀ B c (fun u => f (u, z.2)) ⟨(slice _).choose_spec, v⟩ (fun x x₁ y y₁ => ?_) z.1 m.1
  obtain ⟨𝕜', k, x₂, y₂⟩ := ((eventually_ge_atTop 𝕜).and ((Coef.eventually_has x).and (Coef.eventually_has y))).exists
  refine (large 𝕜' b (a₀.trans_le l) B c (fun v => taylorPoly a x (fun u => f (u, v)) y) ⟨?_, fun v w => ?_⟩
    (fun x' t y' w => j (x, x') (Finset.mk_mem_product x₁ t) (y, y') (mem_region_prod.2 ⟨y₁, w⟩)) z.2 m.2).trans ?_
  · exact .sum fun d _ => (isFn_coeff_taylor (F := fun v u => f (u, v)) ((o.mono k).comp (isFn_snd.prodMk isFn_fst)) (isFn_point x₂) d.1).mul
      (.prod fun v _ => (isFn_const (sub_mem (y₂ v) (x₂ v))).pow _)
  · refine (taylorPoly_le (f := fun u => f (u, v)) ⟨(slice v).choose_spec, fun _ t => u _ (mem_region_prod.2 ⟨t, w⟩)⟩
      (region_mono R.le_succ (s x₁)) (region_mono R.le_succ y₁) a).trans ?_
    grw [pow_le_pow_right₀ d l, pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) l]; simp only [mul_pow, mul_assoc]; rfl
  grw [pow_le_pow_right_of_le_one' (min_le_right ..) l, min_le_left]

end SteinbergForms.Lam.Diag
