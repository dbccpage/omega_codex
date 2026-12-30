import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Degrees
import Gln.GaussianModel.RankTwo.Heights.Frames.PolynomialRates
import Gln.GaussianModel.RankTwo.Heights.Basic

noncomputable section
namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set Real Points

variable {i k : Fin 2} {a b r w δ ζ L σ : ℝ} {m : ℕ} {s t : Multiset Member}

@[simp] theorem along_self : along i a b i = a := ite_eq_left rfl
@[simp] theorem along_rev : along i a b i.rev = b := ite_eq_right (by revert i; decide)

theorem forall_fin (i : Fin 2) {p : Fin 2 → Prop} : (∀ k, p k) ↔ p i ∧ p i.rev := by fin_cases i <;> simp [Fin.rev, and_comm]

theorem mul_fin (i : Fin 2) (a : Fin 2 → ℝ) : a 0 * a 1 = a i * a i.rev := by fin_cases i <;> simp [Fin.rev, mul_comm]

def bar (i : Fin 2) (r a : ℝ) (m : ℕ) : Multiset Member := .replicate (m + 1) (.axis i (a / (m + 1)) (a / (m + 1) / r))

theorem sum_bar (p : 0 < a) (q : 0 < r) : ((bar i r a m).map (·.scale k)).sum = along i a (a / r) k := by
  rw [bar, Multiset.map_replicate, Multiset.sum_replicate, Member.axis_scale (by positivity) (by positivity), along, nsmul_eq_mul]
  split_ifs <;> push_cast <;> field_simp

theorem skew_bar (p : 0 < a) (q : 1 ≤ r) : ∀ x ∈ bar i r a m, x.skew = log r := fun x h => by
  rw [Multiset.eq_of_mem_replicate h, Member.skew_axis (by positivity) (by positivity), div_div_cancel₀ (by positivity), abs_of_nonneg (log_nonneg q)]

theorem plain_bar (i) (p : 0 < a) (d : 0 < δ) : ∀ᶠ m in atTop, ∀ r ≥ 1, Plain (a * ((1 + log r) / r)) δ (along i a 0) (bar i r a m) := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat a |>.comp (tendsto_add_atTop_nat 1)).eventually_le_const d] with m l r o
  have e : ((m : ℝ) + 1) * (a / (m + 1)) = a := by field_simp
  have h := plain_blocks (δ := a / (m + 1)) (by positivity) o
  refine .mono ?_ le_rfl l
  fin_cases i
  · convert h (m + 1) 0 using 1 <;> simp [e, bar, blocks, Member.axis, funext_iff, along]
  · convert h 0 (m + 1) using 1 <;> simp [e, bar, blocks, Member.axis, funext_iff, along]

theorem hasSeed_bar (p : 0 < σ) : HasSeed r σ (bar 0 r σ m + bar 1 r σ m) :=
  ⟨σ / (m + 1), by positivity, m + 1, by push_cast; field_simp; rfl, by simp [bar, blocks, Member.axis, -Multiset.replicate_succ]⟩

theorem hasSeed_add (h : HasSeed r σ s) (t) : HasSeed r σ (s + t) := let ⟨d, p, n, a, b⟩ := h; ⟨d, p, n, a, b.trans (by simp)⟩

theorem one_add_log_le (p : 0 < w) : 1 + 10 * log w⁻¹ ≤ 10 / w := by grw [log_le_sub_one_of_pos (inv_pos.2 p), div_eq_mul_inv]; linarith

theorem eventually_bar (i) (w0 : 0 < w) (w1 : w ≤ 1 / 100) (p : 0 < a) (l : a ≤ w⁻¹) (d : 0 < δ) :
    ∀ᶠ m in atTop, Plain (w ^ 7 / 10) δ (along i a 0) (bar i (w⁻¹ ^ 10) a m) ∧ ∀ x ∈ bar i (w⁻¹ ^ 10) a m, x.skew ≤ 10 * log w⁻¹ := by
  have o : 1 ≤ w⁻¹ ^ 10 := one_le_pow₀ ((one_le_inv₀ w0).2 (by linarith))
  refine (plain_bar i p d).mono fun m h => ⟨(h _ o).mono ?_, fun x h => by rw [skew_bar p o x h, log_pow]; rfl⟩
  grw [log_pow, Nat.cast_ofNat, one_add_log_le w0, l]
  field_simp; linarith

theorem eventually_seed (w0 : 0 < w) (w1 : w ≤ 1 / 100) (d : 0 < δ) : ∀ᶠ m in atTop,
    let s := bar 0 (w⁻¹ ^ 10) (w ^ 2) m + bar 1 (w⁻¹ ^ 10) (w ^ 2) m
    Plain (w ^ 7 / 5) δ (fun _ => w ^ 2) s ∧ HasSeed (w⁻¹ ^ 10) (w ^ 2) s ∧ ∀ x ∈ s, x.skew ≤ 10 * log w⁻¹ := by
  have h (i) := eventually_bar (a := w ^ 2) i w0 w1 (by positivity) (by field_simp; grw [w1]; norm_num) d
  filter_upwards [h 0, h 1] with m a b
  exact ⟨(a.1.add b.1).near (by simp [along]; linarith), hasSeed_bar (by positivity), fun x h => (Multiset.mem_add.1 h).elim (a.2 x) (b.2 x)⟩

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝒮 : Sizes S j)

theorem sum_sizeIn_le (h : ∀ x ∈ s, x.skew ≤ L) : (s.map (·.sizeIn i)).sum ≤ (s.map (·.scale i)).sum * (1 + L) := by
  rw [← Multiset.sum_map_mul_right]
  exact Multiset.sum_map_le_sum_map _ _ fun x m => by have := x.pos i; grw [Member.sizeIn, h x m]

theorem flat (h : PlainFlat S j) : Moderate fun ε w => ∀ H, ∀ z ≤ w ^ 3, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ a s Z, (∀ i, a i ∈ Icc (w ^ 2) H) → Plain (w ^ 3) δ a s →
    HasSeed (w⁻¹ ^ 10) (w ^ 2) s → Degrees S j (fun _ => w ^ 3) Z → ∀ᶠ p in 𝒮.late y z z, ∀ Λ ≥ a 0 * a 1,
      (p.1 * (Z * prod S j s)).hull (surface S j).const (Λ * p.2) ∈ Icc ((1 - ε) * (a 0 * a 1) * p.2) ((a 0 * a 1 + ε * Λ) * p.2) := by
  refine h.seeded.step 40 1 fun ε ξ w e0 e1 x0 x1 small w0 wx h H z zw y y0 => ?_
  have w1 : w ≤ 1 := by linarith
  filter_upwards [h H (w ^ 2) (by positivity) (w⁻¹ ^ 10) (le_self_pow₀ ((one_le_inv₀ w0).2 w1) (by simp)) y y0] with δ h a s Z mem plain seed deg
  filter_upwards [𝒮.eventually_isBaseAt {Z * prod S j s}] with ⟨O, κ⟩ b Λ l
  have pos (i) : 0 < a i := (mem i).1.trans_lt' (by positivity)
  have := pos 0; have := pos 1; have k : 0 < κ := b.pos
  have zx : z ≤ ξ := zw.trans ((pow_le_of_le_one w0.le w1 (by simp)).trans wx)
  have lo {Λ} (l : a 0 * a 1 ≤ Λ) : (1 - 2 * ξ) * (a 0 * a 1) * κ ≤ (O * (Z * prod S j s)).hull (surface S j).const (Λ * κ) := by
    have x := (h a s mem (plain.mono (by linarith)) seed).trans (b.lower (over_prod S j s) (fun _ => ⟨y0, le_rfl⟩) (by positivity))
    grw [← l, mul_comm Z, ← mul_assoc O, ← Sys.hull_le_mul (surface S j).rich (b.over.mul (over_prod S j s)).source deg.over (by positivity), ← le_div_iff₀ k]
    linear_combination x + a 0 * a 1 * zx
  have near (i) : w ^ 3 + (a i + w ^ 3) + z ≤ (1 + 3 * ξ) * a i := by linear_combination zw + 3 * w ^ 2 * wx + 3 * ξ * (mem i).1
  have z0 := b.isUpperBaseAt_of_isBaseAt.degree_pos
  have L0 : 0 < Λ := l.trans_lt' (by positivity)
  refine ⟨le_trans (by gcongr; linarith) (lo l), (b.isUpperBaseAt_of_isBaseAt.hull (μ := (1 + 15 * ξ) * (a 0 * a 1)) (η := 17 * ξ) (by simp) (deg.mul plain.degrees) ?_
    (le_trans ?_ (lo (le_mul_of_one_le_left (by positivity) (by linarith)))) L0.le).trans ?_⟩
  · grw [near, near]; linear_combination 9 * ξ * a 0 * a 1 * ((x1.trans e1).trans one_half_lt_one.le)
  · linear_combination 255 * ξ * a 0 * a 1 * κ * x0
  · linear_combination κ * (15 * ξ * l + 2 * Λ * zx + Λ * small + 6 * Λ * x0)

end RankTwoForms.Heights.Poles
