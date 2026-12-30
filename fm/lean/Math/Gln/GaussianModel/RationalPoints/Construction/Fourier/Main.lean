import Gln.GaussianModel.RationalPoints.Construction.Fourier.SumsOfLineBundles
import Gln.GaussianModel.RationalPoints.Construction.Fourier.LineBundleSums

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module Filter
open Herm (Effective)
variable {k : Type} [Field k] [Ground k] [CharZero k]

structure Scaled (t : Poincare.Params) (ρ : ℝ) (n : ℕ) (Q : Herm (Fin 2)) : Prop where
  pos : 0 < ρ
  ℓ : ρ * t.ℓ = n ^ 2
  q₁ : ρ * t.q₁ = 2 * (Q 0 0).re
  q₂ : ρ * t.q₂ = 2 * (Q 1 1).re
  v : ρ * t.v = 2 * Q 0 1

structure Between (t : Poincare.Params) (c : ℝ) : Prop where
  pos : 0 < t.q₁
  lt : t.q₁ < t.ℓ
  det : Complex.normSq t.v < t.q₁ * t.q₂
  det' : Complex.normSq t.v < (t.ℓ - t.q₁) * (t.ℓ - t.q₂)
  le : t.q₁ + t.q₂ ≤ c * (t.q₁ * t.q₂ - Complex.normSq t.v)
  le' : t.ℓ - t.q₁ + (t.ℓ - t.q₂) ≤ c * ((t.ℓ - t.q₁) * (t.ℓ - t.q₂) - Complex.normSq t.v)

section
variable {ι : Type} [Finite ι] {t : Poincare.Params} {ρ c H : ℝ} {n K m : ℕ} {Q Q' : Herm (Fin 2)} {E : (Fin 2 → M k) → Submodule k (ι → k)}

def opposite (t : Poincare.Params) : Poincare.Params := { t with q₁ := t.ℓ - t.q₁, q₂ := t.ℓ - t.q₂, v := -t.v }

theorem Between.symm (b : Between t c) : Between (opposite t) c := by cases b; constructor <;> simpa [opposite]

namespace Scaled
variable (s : Scaled t ρ n Q)
include s

theorem det_eq : ρ ^ 2 * (t.q₁ * t.q₂ - Complex.normSq t.v) = 4 * det Q := by
  have := congrArg Complex.normSq s.v
  have q := congr($s.q₁ * $s.q₂)
  simp [det] at this q ⊢; linear_combination q - this

theorem det_pos (b : Between t c) : 0 < det Q := by
  have := mul_pos (pow_pos s.pos 2) (sub_pos.2 b.det); rw [s.det_eq] at this; simpa

theorem ample (b : Between t c) : Ample Q := ample_of_det (by have := mul_pos s.pos b.pos; rw [s.q₁] at this; norm_cast at this; omega) (s.det_pos b)

theorem smul {h : ℕ} (pos : 0 < h) : Scaled t (h ^ 2 * ρ) (h * n) (h ^ 2 • Q) := by
  refine ⟨by have := s.pos; positivity, by simp [mul_assoc, s.ℓ, mul_pow], ?_, ?_, ?_⟩ <;> simp [mul_assoc, s.q₁, s.q₂, s.v, sq] <;> ring

theorem symm {l : ℕ} (e : n ^ 2 = 2 * l) : Scaled (opposite t) ρ n (l • 1 - Q) := by
  rify at e; refine ⟨s.pos, s.ℓ, ?_, ?_, ?_⟩ <;> simp [opposite, mul_sub, s.ℓ, s.q₁, s.q₂, s.v, e]

theorem le (b : Between t c) (e : ρ * H ^ 2 = (2 * n * K) ^ 2) (h : m * det Q = (n * K) ^ 2 * trace Q) : m ≤ c * H ^ 2 / 2 := by
  have d := s.det_pos b; rw [trace] at h; rify at h d
  refine le_of_mul_le_mul_right ?_ d
  linear_combination mul_le_mul_of_nonneg_left b.le (by positivity : 0 ≤ H ^ 2 * ρ ^ 2 / 8) + h + c * H ^ 2 / 8 * s.det_eq -
    H ^ 2 * ρ / 8 * (s.q₁ + s.q₂) - (((Q 0 0).re : ℝ) + (Q 1 1).re) / 4 * e

end Scaled

omit [CharZero k] in
theorem Small.subbundle (h : Small E m) : Subbundle E := let ⟨_, _, s, _⟩ := h; s.subbundle

omit [CharZero k] in
theorem Small.low (h : Small E m) : (Vect.of E).Low m := let ⟨_, _, s, a, b⟩ := h; low_of_eq (s.of_eq a) b

omit [CharZero k] in
theorem Small.high (h : Small (fun p => perp (E p)) m) (e : Subbundle E) : (QuotientVectorBundle.quot e).cls.High m := let ⟨_, _, s, a, b⟩ := h; high_of_eq (s.quot_eq a e) b

def denominator (Q : Herm (Fin 2)) : ℕ := (Q 0 0).re.toNat * (Q 1 1).re.toNat * (det Q).toNat

theorem bundles [NeZero n] {ξ} (f : Fits k (n ^ 2) (n ^ 2) Q Q') (τ : Tame (k := k) ξ n Q) (s : Scaled t ρ n Q) (s' : Scaled (opposite t) ρ n Q') (b : Between t c)
    (eff : Effective Q) (eff' : Effective Q') (v : denominator Q ∣ K) (v' : denominator Q' ∣ K) (e : ρ * H ^ 2 = (2 * n * K) ^ 2) :
    Poincare.Bundles (P₁ ξ n K) (P₂ ξ n K) t H (1 / ρ ^ 2) c := by
  have := Fintype.ofFinite (torsion k n)
  obtain ⟨m, q, a₁, a₂, a₃⟩ := exists_small f τ (s.det_pos b) eff v (one_pow 2)
  obtain ⟨m', q', b₁, b₂, b₃⟩ := exists_small f.symm (τ.dual f) (s'.det_pos b.symm) eff' v' neg_one_sq
  have h := hasMatrix_twisted τ.1 n K 1
  have d (p) : dual (grid k n) (grid k n) (twisted ξ n K 1 p) = twisted (dual (grid k n) (grid k n) ξ) n K (-1) p := by
    simp only [twisted, dual, box, zpow_neg, map_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  have p₁ (p) := d p ▸ perp_rows (grid k n) (grid k n) (h p) (f.big.pos 0) f.card.lt
  have p₂ (p) := d p ▸ perp_columns (grid k n) (grid k n) (h p) (f.big.pos 1) f.card.lt'
  have w {E F} (h : Small F m') (e : ∀ p, E p = scaled (weights (grid k n) (grid k n)) (F p)) : Small E (m + m') :=
    let ⟨r, N, s, a⟩ := h.mono (Nat.le_add_left m' m); ⟨r, N, (s.map _ (weights_injective _ _)).congr e, a⟩
  have c₃ := w (E := fun p => perp (P₁ ξ n K p ⊔ P₂ ξ n K p)) b₃ fun p => by
    rw [perp_sup', P₁_eq, P₂_eq, p₁, p₂]; exact (Submodule.map_inf _ (weights_injective _ _)).symm
  obtain ⟨r₁, _, R₁, -, S₁⟩ := splits_rows f τ (dvd_of_mul_right_dvd (dvd_of_mul_right_dvd v)) (one_pow 2)
  obtain ⟨r₂, m₂, R₂, M₂, S₂⟩ := splits_columns f τ (dvd_of_mul_left_dvd (dvd_of_mul_right_dvd v)) (one_pow 2)
  obtain ⟨r₃, m₃, R₃, M₃, S₃⟩ := splits_inf f τ (s.det_pos b) (dvd_of_mul_left_dvd v) (one_pow 2)
  have l := s.le b e q; have l' := s'.le b.symm e q'; have pos := s.pos
  have l₂ : m₂ ≤ m := by
    zify; rw [← mul_le_mul_iff_left₀ (mul_pos (f.big.pos 1) (s.det_pos b)), ← mul_assoc, M₂, mul_left_comm, q, mul_left_comm, det, trace]
    gcongr _ * ?_; nlinarith [(Q 0 1).norm_nonneg, mul_self_nonneg (Q 1 1).re]
  have V₂ := S₂.of_eq (.nsmul (.square _) _)
  rw [P₁_eq, P₂_eq] at c₃ ⊢
  refine ⟨a₁.subbundle, a₂.subbundle, a₃.subbundle, by simpa only [perp_perp] using c₃.subbundle.perp, fun p q e => by simp only [rows_twisted, e],
    ⟨r₂, m₂, by rify at l₂; linarith [m.cast_nonneg (α := ℝ)], V₂⟩, fun p => ?_, ⟨m + m', by push_cast; linarith, (a₁.mono (by simp)).low, (a₃.mono (by simp)).low,
      (w b₁ p₁).high _, (w b₂ p₂).high _, c₃.high _⟩, fun χ r' a' b' θ' c' add val => ?_⟩
  · rify at R₁; rw [S₁.rank, R₁, ← s.ℓ, ← s.q₁]; field_simp
  rw [V₂, S₃.of_eq ((effective_adj eff).nsmul _), add.natCast_mul, add.natCast_mul, val, val]
  have re := congrArg Complex.re s.v; have im := congrArg Complex.im s.v
  have e₁ := s.q₁; have e₂ := s.q₂; have e₃ := s.ℓ
  clear * - re im e₁ e₂ e₃ e R₂ M₂ R₃ M₃
  obtain ⟨a, b, ⟨x, y⟩, rfl⟩ := exists_herm Q
  simp [Zsqrtd.norm_def, GaussianInt.toComplex_def₂] at re im e₁ e₂ R₂ M₂ R₃ M₃
  rify at R₂ M₂ R₃ M₃
  simp [Herm.det, Poincare.Params.rank, Complex.normSq_apply, GaussianInt.toComplex_def₂, R₂, R₃, sq (_ : ℂ)]
  have rank : ((t.ℓ - t.q₁) * t.q₂ + (t.v.re * t.v.re + t.v.im * t.v.im)) * ρ ^ 2 = n ^ 2 * (2 * b) - 4 * (a * b - (x * x + y * y)) := by
    linear_combination congr(($e₃ - $e₁) * $e₂ + $re ^ 2 + $im ^ 2)
  have u : 4 * (m₃ * (a * b - (x * x + y * y))) = ρ * H ^ 2 := by linear_combination 4 * M₃ - e
  linear_combination -r' * rank + (a' * b + b' * a - θ'.re * x + θ'.im * y) * u - b' * n ^ 2 / 2 * (4 * M₂ - e) - c' / 4 * congr($u ^ 2) -
    ρ * H ^ 2 / 2 * (a' * e₂ + b' * (e₁ - e₃) - θ'.re * re + θ'.im * im)

theorem eventually_quarterKernelsImages {P : Herm (Fin 2) → Prop} (h : ∀ R, ∀ᶠ n : ℕ in atTop, P (n • Q + R)) (R : ℕ → Herm (Fin 2)) : ∀ᶠ n : ℕ in atTop, P ((n / 4) • Q + R (n % 4)) :=
  Eventually.atTop_of_arithmetic four_ne_zero fun r l => (h (R r)).mono fun n h => by convert h <;> omega

end

variable (k) in
theorem eventually_bundles {t ρ₀ n₀ Q₀ c} (s : Scaled t ρ₀ n₀ Q₀) (b : Between t c) : ∀ᶠ h : ℕ in atTop, ∀ (n : ℕ) [NeZero n], Even n → n = h * n₀ →
    ∃ K₀ > 0, ∀ K : ℕ, K₀ ∣ K → ∀ H : ℝ, ρ₀ * H ^ 2 = (2 * n₀ * K) ^ 2 → ∀ ξ : LineBundle (Fin 2 → M k), ξ.cls = Pic.L k (h ^ 2 • Q₀) →
      Poincare.Bundles (P₁ ξ n K) (P₂ ξ n K) t H (1 / (h ^ 2 * ρ₀) ^ 2) c := by
  have a := s.ample b
  have a' := ((s.smul two_pos).symm (l := 2 * n₀ ^ 2) (by ring)).ample b.symm
  filter_upwards [eventually_gt_atTop 0, (tendsto_pow_atTop two_ne_zero).eventually <| ((a.big k 0).and (a.effective 0)).and <|
    eventually_quarterKernelsImages (P := fun Q => Big k Q ∧ Effective Q) (fun R => (a'.big k R).and (a'.effective R)) fun r => (r * n₀ ^ 2 / 2) • 1 - r • Q₀] with h pos ⟨B, B'⟩ n _ even e
  have l : n ^ 2 = 2 * (h ^ 2 / 4 * (2 * n₀ ^ 2) + h ^ 2 % 4 * n₀ ^ 2 / 2) := by
    have a := Nat.even_iff.1 (even.pow_of_ne_zero two_ne_zero)
    have b : n ^ 2 = 2 * (h ^ 2 / 4 * (2 * n₀ ^ 2)) + h ^ 2 % 4 * n₀ ^ 2 := by rw [e]; linear_combination n₀ ^ 2 * (Nat.div_add_mod (h ^ 2) 4).symm
    omega
  replace s := e ▸ s.smul pos
  have s' := s.symm l
  rw [add_zero] at B
  rw [show (h ^ 2 / 4) • _ + _ = (h ^ 2 / 4 * (2 * n₀ ^ 2) + h ^ 2 % 4 * n₀ ^ 2 / 2) • 1 - h ^ 2 • Q₀ by
    linear_combination (norm := module) -congr($(Nat.div_add_mod (h ^ 2) 4) • Q₀)] at B'
  generalize h ^ 2 / 4 * (2 * n₀ ^ 2) + h ^ 2 % 4 * n₀ ^ 2 / 2 = m at *
  generalize h ^ 2 • Q₀ = Q at *
  have f : Fits k (n ^ 2) (n ^ 2) Q (m • 1 - Q) := ⟨B.1, B'.1, by simp, by simp [l], by simp [l]⟩
  have d {Q} (b : Big k Q) (d : 0 < det Q) : 0 < denominator Q := by simp [denominator, b.pos, d]
  exact ⟨_, mul_pos (d B.1 (s.det_pos b)) (d B'.1 (s'.det_pos b.symm)), fun K v H q ξ x => bundles f ⟨.of_cls x, by rw [x]⟩ s s' b B.2 B'.2
    (dvd_of_mul_right_dvd v) (dvd_of_mul_left_dvd v) (by rw [e]; push_cast; linear_combination (h : ℝ) ^ 2 * q)⟩

end GaussianFoundations.Points.Construction.Fourier
