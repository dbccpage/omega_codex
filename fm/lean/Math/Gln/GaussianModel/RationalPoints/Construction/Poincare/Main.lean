import Gln.GaussianModel.RationalPoints.Construction.Poincare.WidthBounds

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open Zeros MeasureTheory Filter Topology Herm ComplexConjugate
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ E Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k (Fin 2 → E) K} {e : S.N} (P : Pair W e Ω) {B B' : Set Ω} {H : ℕ+} {s : Fin 2 → ℝ} [Complete K] {g : Ω → Chern} {c : Ω → ℝ × ℝ × ℂ}
  {a : Fin 2 → GaussianInt}

theorem eq_zero_of_bdd {z : ℂ} (C : ℝ) (h : ∀ v : GaussianInt, C ≤ (z * v).re) : z = 0 := by
  have key {x : ℝ} (h : ∀ n : ℕ, C ≤ x * n) : 0 ≤ x := not_lt.1 fun l =>
    ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg l).eventually_lt_atBot C).exists.elim fun n => (h n).not_gt
  have (v : GaussianInt) : 0 ≤ (z * v).re := key fun n => by simpa [← mul_assoc] using h (v * n)
  exact Complex.ext (le_antisymm (by simpa using this (-1)) (by simpa using this 1))
    (le_antisymm (by simpa [GaussianInt.toComplex_def'] using this ⟨0, 1⟩) (by simpa [GaussianInt.toComplex_def'] using this ⟨0, -1⟩))

namespace Pair
variable {P}

theorem polar_eq (b : MeasurableSet B) {t : ℝ} (l : ∀ ω ∈ B, P.η 1 ω ≤ t) {c : ℕ → Ω → ℝ × ℝ × ℂ} (d : ∀ r, P.IsDensity B ![1, ⟨0, 1⟩ ^ r] (c r)) :
    ∑ r ∈ .range 4, Complex.I ^ r * (∫ ω in B, c r ω ∂P.Λ.law).2.2 = 8 * (∫ ω in B, ‖P.gram ω 0 1‖ ^ 2 ∂P.Λ.law : ℝ) := by
  have i r := (d r).integrable.snd.snd.const_mul (Complex.I ^ r)
  have sum A : ∑ r ∈ .range 4, Complex.I ^ r * (∫ ω in A, c r ω ∂P.Λ.law).2.2 = ∫ ω in A, ∑ r ∈ .range 4, Complex.I ^ r * (c r ω).2.2 ∂P.Λ.law := by
    rw [integral_finsetSum _ fun r _ => (i r).restrict]
    simp only [integral_const_mul, snd_integral (d _).integrable.restrict, snd_integral (d _).integrable.snd.restrict]
  rw [sum, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae ?_
  rw [show B = ⋃ n : ℕ, B ∩ {ω | P.η 0 ω ≤ n} by ext; simp [exists_nat_ge], ae_eq_restrict_iUnion_iff]
  intro n
  have m := b.inter (measurableSet_le (P.measurable_η 0) (measurable_const (a := (n : ℝ))))
  have h := P.bounded m (fun _ x => x.2) fun _ x => l _ x.1
  refine (Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_finsetSum _ fun r _ => i r).restrict (h.integrable fun m => 8 * (m 0 1 * m 1 0))
    fun A a _ => ?_).trans (ae_restrict_of_ae (P.posSemidef.mono fun ω p => by simp [← p.1.apply 1 0, Complex.mul_conj']))
  have k := h.mono (a.inter m) Set.inter_subset_right
  rw [Measure.restrict_restrict a, ← sum, integral_const_mul, ← k.coef_eq, ← (k.quadratic 1).polar]
  simp only [(d _).eq (a.inter m) (fun _ x => x.2.1) fun _ x => x.2.2]

theorem HasLaw.variables {ν ν'} (h : P.HasLaw B g ν ν') [IsProbabilityMeasure ν] (m : MemLp id 2 ν) (i : Integrable c P.Λ.law) :
    ∃ s, Variables (P.Λ.law.restrict B) g (P.η 0) (P.η 1) c s := by
  obtain ⟨s, l⟩ := h.bounded
  have := h.finite
  refine ⟨s, h.measurable, P.measurable_η 0, P.measurable_η 1, ?_, (P.integrable_η 0).restrict, i.restrict,
    (ae_restrict_iff' h.event).2 (P.nonneg.mono fun ω z x => ⟨z 0, (abs_of_nonneg (z 1)).trans_le (l ⟨ω, x, rfl⟩)⟩)⟩
  exact MemLp.comp_of_map (g := Prod.fst) (h.law ▸ m.comp_fst ν') (h.measurable.prodMk (P.measurable_η 1)).aemeasurable

variable [S.Growth]

theorem HasLaw.isValue {ν ν'} (h : P.HasLaw B g ν ν') (d : P.IsDensity B a c) (φ : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ (v : ℂ) (x : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ β,
      P.IsTotal (B ∩ good g (P.η 0) ε n) g (1 / n ^ 3) (params C φ v n) (n • a) (x / n ^ 2) β →
        IsValue (P.Λ.law.restrict B) g (P.η 0) (P.η 1) c (params C φ v 1) (‖e‖ ^ 2) (a 0) (a 1) ε n β := by
  obtain ⟨s, z, le⟩ := h.bounded.exists_ge 0
  refine (eventually_roomy e a φ z).mono fun C k v x => (k v x).mono fun ε k => (k.and (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨⟨_, -, -, roomy⟩, big⟩ _ ⟨r, T, b, mr, near, rfl, test⟩
  have mG := measurableSet_good h.measurable (P.measurable_η 0) ε n
  have m y := (h.event.inter mG).inter (mr (measurableSet_singleton y))
  refine ⟨r, mr, (ae_restrict_mem h.event).mono fun ω x y => (near ω ⟨x, y⟩).2, ?_⟩
  let f ω := (((params C φ v 1).scale (n ^ 2)).shift (‖e‖ ^ 2) (r ω)).value (‖e‖ ^ 2) (n * a 0) (n * a 1) (P.η 0 ω) (P.η 1 ω) ((n : ℝ) ^ 2 • c ω)
  have key y (mem : y ∈ T) : IntegrableOn f (B ∩ good g (P.η 0) ε n ∩ r ⁻¹' {y}) P.Λ.law ∧ b y = ∫ ω in B ∩ good g (P.η 0) ε n ∩ r ⁻¹' {y}, f ω ∂P.Λ.law := by
    obtain ⟨⟨ω, k, eq⟩, test⟩ := test y mem
    have bound : ‖y‖ ≤ ε * n ^ 2 + 1 := eq ▸ (norm_le_norm_add_const_of_dist_le (near ω k).2).trans
      (add_le_add k.2.1 (div_le_one_of_le₀ (one_le_pow₀ (mod_cast big)) (by positivity)))
    have := test.eq (P.bounded (m y) (fun _ x => x.1.2.2) fun ω x => le _ ⟨ω, x.1.1, rfl⟩) (roomy y bound) (d.integrable.fun_smul ((n : ℝ) ^ 2)) (by
      rw [integral_smul, ← d.eq (m y) (fun _ x => x.1.1) fun _ x => x.1.2.2, ← Nat.cast_pow, ← cross_nsmul]; congr 1; exact ext' fun _ _ => by simp; ring)
    refine (fun e : Set.EqOn _ f _ => ⟨this.1.congr_fun e (m y), this.2.trans (setIntegral_congr_fun (m y) e)⟩) fun ω x => ?_
    simp [f, show r ω = y from x.2, params, Params.scale, mul_comm]
  rw [Finset.sum_congr rfl fun y k => (key y k).2, ← integral_biUnion_finset T (fun y _ => m y)
    (fun _ _ _ _ ne => Set.disjoint_left.2 fun _ x y => ne (x.2.symm.trans y.2)) fun y k => (key y k).1, Measure.restrict_restrict mG]
  congr 2; ext ω; have := near ω; simp at this ⊢; tauto

variable {E₀ Ω₀ : Type} [MeasurableSpace Ω₀] [AddCommGroup E₀] [Module ℝ E₀] [ShiftRightModule S E₀] {K₀ : Lin} [Ranked K₀] [Complete K₀] [Module k K₀.M] [Linear k K₀]
  {W₀ : FlatSheaf k (Fin 2 → E₀) K₀} {P₀ : Pair W₀ e Ω₀} {B₀ : Set Ω₀} {γ : Ω₀ → Chern} {ν ν₀ : Measure Chern} {ν' : Measure ℝ} {D : ℝ}
  (h : P.Bell P₀ B B₀ g γ) (n : e ≠ 0) (l : P.HasLaw B g ν ν') (l₀ : P₀.HasLaw B₀ γ ν₀ ν') (m : Moments ν ν₀ D) (zero : ∀ᵐ ω ∂P₀.Λ.law, P₀.η 0 ω = 0)
include h n l l₀ m zero

theorem Bell.linear_eq (d : P.IsDensity B a c) (φ : ℝ) : (∫ ω in B, c ω ∂P.Λ.law).2.2 = (2 * φ * (∫ ω in B, P.η 0 ω ∂P.Λ.law - 2 * D * P.Λ.law.real B) +
    4 * D / ‖e‖ ^ 2 * (conj (a 0 : ℂ) * a 1).re * ∫ ω in B, P.η 1 ω ∂P.Λ.law : ℝ) := by
  have := m.prob; have := m.prob₀; have := l.finite
  have d₀ := l₀.bounded.elim fun _ b => P₀.isDensity_zero (fun ω x => b ⟨ω, x, rfl⟩) zero a
  obtain ⟨_, x⟩ := l.variables m.memLp d.integrable
  obtain ⟨_, x₀⟩ := l₀.variables m.memLp₀ d₀.integrable
  obtain ⟨C, h, p, q⟩ := ((h a φ).and_eventually ((l.isValue d φ).and (l₀.isValue d₀ φ))).exists
  let F (v : ℂ) := (params C φ v 1).linear (∫ ω in B, P.η 0 ω ∂P.Λ.law) (∫ ω in B, c ω ∂P.Λ.law) +
    D * ∫ ω in B, (params C φ v 1).gain (‖e‖ ^ 2) (a 0) (a 1) (P.η 1 ω) ∂P.Λ.law + 3
  refine (sub_eq_zero.1 (eq_zero_of_bdd (-2 * F 0) fun v => ?_)).symm
  obtain ⟨y, h⟩ := h v
  obtain ⟨ε, h, pos, p, q⟩ := (h.and_eventually (eventually_mem_nhdsWithin.and ((p v y).and (q v y)))).exists
  have le : 0 ≤ F v := le_of_eq_of_le (by simp [integral_eq_zero_of_ae (ae_restrict_of_ae zero), Params.linear]) <| m.le x x₀ l.law l₀.law (by simpa) pos <|
    (h.and_eventually (p.and q)).mono fun _ ⟨⟨β, β₀, x, y, z⟩, p, q⟩ => ⟨β, β₀, p β x, q β₀ y, z⟩
  have gain (t : Params) m x y : ∫ ω in B, t.gain m x y (P.η 1 ω) ∂P.Λ.law =
      P.Λ.law.real B * t.gain m x y 0 + (t.gain m x y 1 - t.gain m x y 0) * ∫ ω in B, P.η 1 ω ∂P.Λ.law := by
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_const_mul, ← integral_add (integrable_const _) ((P.integrable_η 1).restrict.const_mul _)]
    congr with ω; simp only [Params.gain]; ring
  rw [sub_mul, Complex.sub_re, Complex.re_ofReal_mul]
  simp only [F, gain] at le ⊢
  simp [Params.linear, Params.gain, params] at le ⊢
  linear_combination 2 * le

theorem Bell.identities : ∫ ω in B, P.η 0 ω ∂P.Λ.law = 2 * D * P.Λ.law.real B ∧
    ∫ ω in B, ‖P.gram ω 0 1‖ ^ 2 ∂P.Λ.law = D / ‖e‖ ^ 2 * ∫ ω in B, P.η 1 ω ∂P.Λ.law := by
  obtain ⟨t, b⟩ := l.bounded
  replace b := Set.forall_mem_image.1 b
  choose c d using fun r : ℕ => P.exists_isDensity l.event b ![1, ⟨0, 1⟩ ^ r]
  have eq r := h.linear_eq n l l₀ m zero (d r)
  refine ⟨by linarith [Complex.ofReal_injective ((eq 0 0).symm.trans (eq 0 1))], ?_⟩
  have := congrArg Complex.re (polar_eq l.event b d)
  simp only [eq _ 0, Complex.re_sum, Complex.re_mul_ofReal] at this
  simp [Finset.sum_range_succ, GaussianInt.toComplex_def'] at this
  linear_combination -this / 8

end Pair
end GaussianFoundations.Points.Construction.Poincare
