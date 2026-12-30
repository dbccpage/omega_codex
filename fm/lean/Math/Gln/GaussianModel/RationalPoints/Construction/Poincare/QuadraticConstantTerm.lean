import Gln.GaussianModel.RationalPoints.Construction.Poincare.SectionDegree
import Gln.GaussianModel.RationalPoints.Construction.Poincare.DeterminantalForms
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare.Pair
open Zeros MeasureTheory Filter Topology Herm
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ E Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k (Fin 2 → E) K} {e : S.N} (P : Pair W e Ω) {B B' : Set Ω} {H : ℕ+} {s : Fin 2 → ℝ} [Complete K]

def poly (B : Set Ω) (H : ℕ+) (N : Herm Four) : ℝ := P.χ B H (Vect.L k N)

variable {P}

theorem Bounded.poly_bounds (h : P.Bounded B s) {c : Fin 2 → ℕ} {r : ℝ} (p : 0 ≤ r) (l : ∀ j, c j ^ 2 * s j ≤ H ^ 2 * r) :
    (∀ n : ℕ, 0 ≤ P.poly B H (-stretch c (n • 1))) ∧
      ∀ N (m : ℕ), Effective N → Effective (m • 1 - N) → P.poly B H (-stretch c N) ≤ m ^ 2 * (4 * r ^ 2 * P.Λ.law.real B) := by
  have e (m : ℕ) : stretch c (m • 1) = diag fun j => m * c j.2 ^ 2 := ext' fun j l => by by_cases e : j = l <;> simp [e]; grind
  refine ⟨fun n => ?_, fun N m a b => (h.χ_le (a := 2 * m * r) (d := fun j => m * c j.2 ^ 2) (N := stretch c N) (fun i => ?_) (by positivity) (a.pull _)
    (by rw [← e, ← map_sub]; exact b.pull _)).trans_eq (by ring)⟩
  · rw [e, ← map_neg, poly, h.χ_diag]; exact integral_nonneg fun ω => by simp only [slope_diag]; exact mul_self_nonneg _
  · simp; nlinarith [l 0, l 1, m.cast_nonneg (α := ℝ)]

variable (P) in
theorem exists_poly_le (N : Herm Four) : ∃ C : ℝ, ∀ {B s}, P.Bounded B s → ∀ (H : ℕ+) (c : Fin 2 → ℕ), ∀ r ≥ 0, (∀ j, c j ^ 2 * s j ≤ H ^ 2 * r) →
    |P.poly B H (stretch c N)| ≤ C * r ^ 2 * P.Λ.law.real B := by
  obtain ⟨C, b⟩ := exists_abs_le (-N)
  refine ⟨4 * C, fun {B s} h H c r p l => ?_⟩
  have := b (fun N => P.poly B H (-stretch c N)) _ ((h.adds H).determinantal.comp_neg.comp_pull _) (by positivity) (h.poly_bounds p l).1 (h.poly_bounds p l).2
  rw [map_neg, neg_neg] at this; linarith

namespace Bounded
variable (h : P.Bounded B s)
include h

theorem poly_scale (H : ℕ+) (N) : P.poly B H ((H : ℕ) ^ 2 • N) = P.poly B 1 N := by simpa only [one_mul] using! h.χ_scale 1 H N

theorem degreeLe (H) : DegreeLe (P.poly B H) 2 := fun N => by
  obtain ⟨low, high⟩ := h.poly_bounds (H := H) (c := fun _ => 1) (r := ‖s‖ / H ^ 2) (by positivity) fun j => by
    push_cast; field_simp; exact (le_abs_self _).trans (norm_le_pi_norm s j)
  simp only [stretch_const, one_pow, one_smul] at low high
  generalize 4 * _ * P.Λ.law.real B = r at high
  have det : Determinantal (P.poly B H) := (h.adds H).determinantal
  simpa using det.comp_neg.neg.degreeLe (p := 2) (fun N e => (eventually_effective (-N)).exists.elim fun m e' => ⟨-(m ^ 2 * r), .of_forall fun n => by
    have := high _ (n * m) (e.nsmul n) (by convert e'.nsmul n using 1; module)
    push_cast at this; linarith⟩) ⟨0, .of_forall (by simpa)⟩ (-N)

theorem quadratic (H) : IsQuadratic (P.poly B H) := by
  have det H : Determinantal (P.poly B H) := (h.adds H).determinantal
  refine ⟨det H, h.degreeLe H, by simpa [product, poly] using h.χ_diag H 0, fun N => ?_⟩
  have odd (n : ℕ+) : P.poly B H (-N) - P.poly B H N = n ^ 2 * P.poly B (H * n) (-N) - n ^ 2 * P.poly B (H * n) N := by
    have e N := (det (H * n)).quadratic (h.degreeLe _) N
    have a := e ((n : ℕ) ^ 2 • N); have b := e ((n : ℕ) ^ 2 • -N); have c := e (-N)
    rw [show P.poly B (H * n) (_ • _) = P.poly B H _ from h.χ_scale ..] at a b
    simp only [Herm.nsmul_apply, Herm.neg_apply, map_neg, map_mul, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, map_natCast] at a b c
    simp only [mul_assoc ((_ : ℕ) : ℂ), ← Finset.mul_sum] at a b
    refine Complex.ofReal_injective ?_
    push_cast at a b ⊢; linear_combination b - a - (n : ℂ) ^ 2 * (c - e N)
  have lim N : Tendsto (fun n : ℕ+ => n ^ 2 * P.poly B (H * n) N) atTop (𝓝 0) := by
    obtain ⟨C, b⟩ := P.exists_poly_le N
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds (x := C * (‖s‖ / H ^ 2) ^ 2 * P.Λ.law.real B)).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)))
    have := b h (H * n) (fun _ => 1) (‖s‖ / H ^ 2 / n ^ 2) (by positivity) fun j => by push_cast; field_simp; exact (le_abs_self _).trans (norm_le_pi_norm s j)
    simp only [stretch_const, one_pow, one_smul] at this
    grw [Real.norm_eq_abs, abs_mul, this, abs_sq]; apply le_of_eq; simp; field_simp
  simpa [← odd, sub_eq_zero] using (lim (-N)).sub (lim N)

theorem coef_eq (j l p q) : coef (P.poly B 1) (0, j) (0, l) (1, p) (1, q) = ∫ ω in B, P.gram ω j l * P.gram ω p q ∂P.Λ.law :=
  coef_axes (ae_restrict_of_ae (P.posSemidef.mono fun _ h => h.1)) (fun f c => h.integrable f c) h.χ_squares j l p q

theorem poly_block (H : ℕ+) (N a) : P.poly B H (block N ((H : ℕ) ^ 2 • -square a)) =
    N.det * (∫ ω in B, P.η 0 ω ^ 2 ∂P.Λ.law) / H ^ 4 + pairing (cross (P.poly B 1) (-square a)) N / H ^ 2 := by
  have e := h.poly_scale H (block N ((H : ℕ) ^ 2 • -square a))
  have z (n : ℕ) (N : Herm (Fin 2)) : (n • N).det = n ^ 2 * N.det := by simp [Herm.det]; ring
  rw [(h.quadratic H).nsmul, (h.quadratic 1).block_eq N (by rw [z, det_neg]; simp), h.coef_eq, cross_nsmul,
    integral_congr_ae (g := fun ω => ((P.η 0 ω ^ 2 : ℝ) : ℂ)) (ae_restrict_of_ae (P.posSemidef.mono fun ω p => by
      simp only [η, sq, Complex.ofReal_mul, Complex.conj_eq_iff_re.1 (p.1.apply 0 0)])), integral_complex_ofReal] at e
  simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, Complex.smul_re, smul_eq_mul, Complex.ofReal_re, Nat.cast_pow] at e ⊢
  field_simp; linear_combination e

end Bounded

variable (P)

theorem integrable_gram (j l) : Integrable (P.gram · j l) P.Λ.law := (P.labelled.integrable j l).comp_measurable P.measurable
theorem integrable_η (j) : Integrable (P.η j) P.Λ.law := (P.integrable_gram j j).re

structure IsDensity (B : Set Ω) (a : Fin 2 → GaussianInt) (c : Ω → ℝ × ℝ × ℂ) : Prop where
  integrable : Integrable c P.Λ.law
  eq {A s} : MeasurableSet A → A ⊆ B → (∀ ω ∈ A, P.η 0 ω ≤ s) → cross (P.poly A 1) (-square a) = ∫ ω in A, c ω ∂P.Λ.law

theorem exists_cross_le (a b) (t : ℝ) : ∃ C : ℝ, ∀ B, ∀ s > 0, P.Bounded B ![s, t] → |P.poly B 1 (block (square b) (-square a))| ≤ C * s * P.Λ.law.real B := by
  obtain ⟨C, l⟩ := P.exists_poly_le (block (square b) (-square a))
  refine ⟨2 * C * (1 + |t|) ^ 2, fun B s p h => ?_⟩
  obtain ⟨n, H, x, y⟩ : ∃ (n : ℕ) (H : ℕ+), H ^ 2 ≤ n ^ 2 * (2 * s) ∧ n ^ 2 * s ≤ H ^ 2 := by
    obtain ⟨q, pos, x, y⟩ := exists_rat_pow_btwn (K := ℝ) two_ne_zero (show 1 / (2 * s) < 1 / s by gcongr; linarith) (by positivity)
    obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 pos).le
    rw [Rat.cast_def, div_pow, e, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at x y
    exact ⟨n, ⟨q.den, q.pos⟩, x.le, y.le⟩
  have := l h H ![n, H] (1 + |t|) (by positivity) (by simp; constructor <;> nlinarith [abs_nonneg t, le_abs_self t, sq_nonneg (H : ℝ)])
  rw [show stretch ![n, H] (block (square b) (-square a)) = block (square ((n : GaussianInt) • b)) ((H : ℕ) ^ 2 • -square a) from
    ext' fun ⟨_, j⟩ ⟨_, l⟩ => by fin_cases j <;> fin_cases l <;> simp [block_apply] <;> grind, h.poly_block,
    show ∀ c, pairing c (square ((n : GaussianInt) • b)) = n ^ 2 * pairing c (square b) by intro c; simp [pairing]; ring] at this
  rw [(h.quadratic 1).block_eq _ (by simp [det_neg])]
  simp only [det_square, zero_mul, zero_div, zero_add, abs_div, abs_mul, abs_sq] at this ⊢
  rw [div_le_iff₀ (by positivity)] at this
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < H ^ 2)
  nlinarith [abs_nonneg (pairing (cross (P.poly B 1) (-square a)) (square b))]

variable {P} in
theorem Bounded.cross_eq (h : P.Bounded B s) (a) : cross (P.poly B 1) (-square a) = ofValues fun r => P.poly B 1 (block (square (fourRows r)) (-square a)) := by
  simp [(h.quadratic 1).block_eq, det_neg, ofValues_pairing]

omit [Uncountable k] [Complete K] in
theorem bounded {s t : ℝ} (b : MeasurableSet B) (h : ∀ ω ∈ B, P.η 0 ω ≤ s) (h' : ∀ ω ∈ B, P.η 1 ω ≤ t) : P.Bounded B ![s, t] :=
  ⟨b, .of_forall (by simp +contextual [h, h'])⟩

theorem exists_isDensity (b : MeasurableSet B) {t : ℝ} (l : ∀ ω ∈ B, P.η 1 ω ≤ t) (a) : ∃ c, P.IsDensity B a c := by
  have bd {A s} (m : MeasurableSet A) (h : ∀ ω ∈ A, P.η 0 ω ≤ s) := P.bounded (m.inter b) (fun ω x => h ω x.1) fun ω x => l ω x.2
  choose C le using fun r => P.exists_cross_le a (fourRows r) t
  choose d i e using fun r => exists_density (F := fun A => P.poly (A ∩ B) 1 (block (square (fourRows r)) (-square a))) (C := |C r|) (P.measurable_η 0) (P.integrable_η 0)
    (fun A A' s m m' d h => by
      have := bd (m.union m') h
      rw [Set.union_inter_distrib_right] at this ⊢; exact this.χ_union (m.inter b) (m'.inter b) (d.mono inf_le_left inf_le_left) ..)
    fun A m s p h => (le r _ s p (bd m h)).trans (mul_le_mul (by grw [← le_abs_self]) (measureReal_mono Set.inter_subset_left) measureReal_nonneg (by positivity))
  have j : Integrable (fun ω r => d r ω) P.Λ.law := .of_eval i
  refine ⟨_, ofValues.integrable_comp j, fun {A s} m sub h => ?_⟩
  rw [(P.bounded m h fun ω x => l ω (sub x)).cross_eq, ofValues.integral_comp_comm j.integrableOn]
  congr 1 with r
  rw [eval_integral fun r => (i r).integrableOn, ← e r A s m h, Set.inter_eq_left.2 sub]

theorem isDensity_zero {t : ℝ} (l : ∀ ω ∈ B, P.η 1 ω ≤ t) (z : ∀ᵐ ω ∂P.Λ.law, P.η 0 ω = 0) (a) : P.IsDensity B a 0 := by
  refine ⟨integrable_zero .., fun {A _} m sub _ => ?_⟩
  have bd s (p : 0 < s) : P.Bounded A ![s, t] := ⟨m, z.mono fun ω e x => by simp [e, p.le, l ω (sub x)]⟩
  rw [(bd 1 one_pos).cross_eq, integral_zero', ← ofValues.map_zero]
  congr 1 with r
  obtain ⟨C, le⟩ := P.exists_cross_le a (fourRows r) t
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨s, p, lt⟩ := exists_pos_mul_lt p (C * P.Λ.law.real A)
  linarith [le A s p (bd s p)]

end GaussianFoundations.Points.Construction.Poincare.Pair
