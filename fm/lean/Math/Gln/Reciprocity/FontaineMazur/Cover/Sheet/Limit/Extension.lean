import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Density
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Density

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {Z : (Pt K → ℝ) → E.Sub} {B : (ℝ → ℝ) → E.Sub} {L D D' : Pt K → ℝ} {δ ε : ℝ} {p : ℕ} {A : Set K}

theorem integrable_gap (h : IsDivisor D) (h' : IsDivisor D') : Integrable fun x => |D x - D' x| :=
  (h.integrable.sub h'.integrable).abs

theorem exists_bump_near (h : IsDivisor D) (pos : 0 < ε) : ∃ F, IsBump F ∧ ∫ x, |D x - F x| ≤ ε :=
  (h.exists_test_near pos).imp fun _ h => ⟨h.1.isBump, h.2⟩

variable (K) in
structure Divisors where
  toFun : Pt K → ℝ
  isDivisor : IsDivisor toFun

instance : PseudoMetricSpace (Divisors K) where
  dist a b := ∫ x, |a.1 x - b.1 x|
  dist_self := by simp
  dist_comm := by simp [abs_sub_comm]
  dist_triangle a b c := by
    rw [← integral_add (integrable_gap a.2 b.2) (integrable_gap b.2 c.2)]
    exact integral_mono (integrable_gap a.2 c.2) ((integrable_gap a.2 b.2).add (integrable_gap b.2 c.2))
      fun x => abs_sub_le ..

theorem exists_extension (lip : ∀ {D D'}, IsBump D → IsBump D' → dist (Z D) (Z D') ≤ ∫ x, |D x - D' x|) :
    ∃ S : (Pt K → ℝ) → E.Sub, (∀ {D}, IsBump D → S D = Z D) ∧
      ∀ {D D'}, IsDivisor D → IsDivisor D' → dist (S D) (S D') ≤ ∫ x, |D x - D' x| := by
  classical
  have dense : DenseRange fun D : {D : Pt K → ℝ // IsBump D} => (⟨D, D.2.isDivisor⟩ : Divisors K) :=
    Metric.denseRange_iff.2 fun D ε pos =>
      let ⟨F, hF, le⟩ := exists_bump_near D.2 (half_pos pos); ⟨⟨F, hF⟩, le.trans_lt (half_lt_self pos)⟩
  obtain ⟨f, hf, eq⟩ := dense.exists_lipschitzWith_extension (b := fun D : {D // IsBump D} => Z D.1) (C := 1)
    fun a b => (lip a.2 b.2).trans (one_mul _).ge
  refine ⟨fun D => if h : IsDivisor D then f ⟨D, h⟩ else ⊥, fun h => (dif_pos h.isDivisor).trans (eq ⟨_, h⟩),
    fun h h' => ?_⟩
  simp only [dif_pos h, dif_pos h']
  exact (hf.dist_le_mul _ _).trans (one_mul _).le

theorem exists_bumps_dominates {φ : Pt K} {d : ℝ} (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D')
    (adm : Admissible d (L + D')) (dom : Dominates φ δ D D') (pos : 0 < ε) :
    ∃ L₁ D₁ D₁', IsBump L₁ ∧ IsBump D₁ ∧ IsBump D₁' ∧ Admissible d (L₁ + D₁') ∧ Dominates φ δ D₁ D₁' ∧
      ∫ x, |(L + D) x - (L₁ + D₁) x| ≤ 3 * ε ∧ ∫ x, |(L + D') x - (L₁ + D₁') x| ≤ 3 * ε := by
  obtain ⟨M, hM, admM, nearM⟩ := (hL.add hD').exists_admissible_test_near adm pos
  replace hM := hM.isBump
  obtain ⟨L₀, hL₀, nearL⟩ := exists_bump_near hL pos
  obtain ⟨D₁, hD₁, nearD⟩ := exists_bump_near hD pos
  have hL₁ := hL₀.inf hM
  have rest := hM.sub hL₁ inf_le_right
  set m : Pt K → ℝ := fun x => δ / min x.freq (φ * x).freq
  have cont : Continuous m := continuous_const.div (by fun_prop) fun x => by positivity
  have hD₁' : IsBump ((M - L₀ ⊓ M) ⊓ fun x => max (D₁ (φ * x) - m x) 0) :=
    rest.of_le (rest.continuous.inf (by have := hD₁.continuous; fun_prop))
      (le_inf rest.nonneg fun _ => le_max_right ..) inf_le_left
  have bound {f : Pt K → ℝ} (ψ : Pt K)
      (le : ∀ x, |f x| ≤ |(L + D') x - M x| + |L x - L₀ x| + |D (ψ * x) - D₁ (ψ * x)|) : ∫ x, |f x| ≤ 3 * ε := by
    have a := integrable_gap (hL.add hD') hM.isDivisor
    have b := integrable_gap hL hL₀.isDivisor
    have c := (integrable_gap hD hD₁.isDivisor).comp_mul_left ψ
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((a.add b).add c) (.of_forall le)).trans ?_
    rw [integral_add' (a.add b) c, integral_add' a b, integral_mul_left_eq_self (fun x => |D x - D₁ x|)]
    linarith
  refine ⟨_, _, _, hL₁, hD₁, hD₁', admM.mono (le_sub_iff_add_le'.1 inf_le_left), fun x hx => ?_, bound 1 fun x => ?_,
    bound φ fun x => ?_⟩
  · change _ + m x ≤ _
    simp only [Pi.inf_apply, Pi.sub_apply] at hx ⊢
    clear_value m
    clear * - hx
    grind
  · have := hD'.apply_nonneg x
    simp only [Pi.inf_apply, Pi.add_apply, one_mul]
    clear * - this
    grind
  · have a : D' x ≤ max (D₁ (φ * x) - m x) 0 + |D (φ * x) - D₁ (φ * x)| := by
      have a : 0 < D' x → D' x + m x ≤ D (φ * x) := dom x
      clear_value m
      clear * - a
      grind
    have b := le_max_right (D₁ (φ * x) - m x) 0
    have c := abs_nonneg (D (φ * x) - D₁ (φ * x))
    simp only [Pi.inf_apply, Pi.add_apply, Pi.sub_apply]
    generalize max (D₁ (φ * x) - m x) 0 = w at a b ⊢
    generalize |D (φ * x) - D₁ (φ * x)| = e at a c ⊢
    clear * - a b c
    grind

variable (V) in
def LiesInNear (p : ℕ) (δ : ℝ) (g : K) (U U' : E.Sub) (ε : ℝ) : Prop := ∃ ρ > 0, ∀ A, MeasurableSet A →
  A ⊆ Metric.ball g ρ → lengthMod (δ • V.above p A) U U' ≤ ε * size (δ • V.above p A)

theorem red_le_of_liesInNear {U U' : E.Sub} (hδ : 0 < δ) (hA : MeasurableSet A)
    (loc : ∀ ε > 0, ∀ g ∈ A, LiesInNear V p δ g U U' ε) : U.red (δ • V.above p A) ≤ U'.red (δ • V.above p A) := by
  have int {A : Set K} (hA : MeasurableSet A) (a : ℝ) : Integrable (A.indicator fun _ => a) (law.weighted p) :=
    (integrable_const a).indicator hA
  have chart {A : Set K} (hA : MeasurableSet A) (a : ℝ) : V.chart p (A.indicator fun _ => a) = a • V.above p A := by
    rw [Places.above, ← (V.chart p).map_smul a (f := A.indicator 1) (int hA 1)]
    congr 1; ext g; by_cases h : g ∈ A <;> simp [h]
  have key : ∀ ε > 0, lengthMod (δ • V.above p A) U U' ≤ ε * ∫ _, δ ∂law.weighted p := fun ε pos => by
    choose! ρ hρ le using loc ε pos
    obtain ⟨s, sub, count, cover⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := A)
      fun g hg => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds g (hρ g hg))
    have := count.to_subtype
    rw [← chart hA, ← integral_const_mul]
    refine ((V.chart p).isPlacewise_lengthMod U U').le_integral_of_const (U := fun g : s => Metric.ball g.1 (ρ g))
      (fun _ => measurableSet_ball) (int hA δ) (integrable_const _) (indicator_nonneg fun _ _ => hδ.le)
      (fun _ => (mul_pos pos hδ).le) (.of_forall fun g hg => ?_) fun g a _ A' ball hA' _ lt => ?_
    · obtain ⟨k, hk, mem⟩ := mem_iUnion₂.1 (cover (mem_of_indicator_ne_zero hg.ne'))
      exact ⟨⟨k, hk⟩, mem⟩
    · rw [integral_const_mul, ← integral_indicator hA', ← (V.chart p).size_eq (int hA' δ), chart hA' δ]
      refine le_trans (lengthMod_mono ?_ le_rfl le_rfl) (le g (sub g.2) A' hA' ball)
      rw [← chart hA']
      exact (V.chart p).mono (int hA' a) (int hA' δ) fun x => indicator_le_indicator' fun hx =>
        (lt x hx).le.trans (indicator_apply_le' (fun _ => le_rfl) fun _ => hδ.le)
  rw [← lengthMod_nonpos_iff]
  exact ge_of_tendsto (x := 𝓝[>] 0) (((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall key)

variable (V) in
structure IsBumpCurve (B : (ℝ → ℝ) → E.Sub) (Z : (Pt K → ℝ) → E.Sub) : Prop where
  dim_eq : E.dim = 1
  isBaseCurve : IsBaseCurve P B
  map_base : ∀ {c}, Weil.IsTest c → 0 ≤ c → Z (base c) = B c
  dist_le : ∀ {D D'}, IsBump D → IsBump D' → dist (Z D) (Z D') ≤ ∫ x, |D x - D' x|
  map_sup : ∀ {D D'}, IsBump D → IsBump D' → Z (D ⊔ D') = Z D ⊓ Z D'
  fermat : ∀ {p : ℕ} {j : ℤ} {δ : ℝ} {g : K} {L D D'}, law.Good p → j ≠ 0 → 0 < δ → IsBump L → IsBump D → IsBump D' →
    Admissible 1 (L + D') → Dominates (Pt.frob p g ^ j) δ D D' → ∀ ε > 0, LiesInNear V p δ g (Z (L + D)) (Z (L + D')) ε

theorem IsBumpCurve.exists_precurve (h : IsBumpCurve V B Z) : ∃ S, IsPrecurve V 1 S ∧ ∀ {D}, IsBump D → S D = Z D := by
  obtain ⟨S, eq, lip⟩ := exists_extension h.dist_le
  have near {D F} (hD : IsDivisor D) (hF : IsBump F) : dist (S D) (Z F) ≤ ∫ x, |D x - F x| :=
    eq hF ▸ lip hD hF.isDivisor
  have hB := h.isBaseCurve
  have onBase {c} (hc : BaseCurve.IsDivisor c) : S (base c) = B c := eq_of_forall_dist_le fun ε pos => by
    obtain ⟨g, hg, g0, le⟩ := hc.exists_test_near (half_pos pos)
    have a := (near hc.base (isBump_base g0 hg.continuous hg.hasCompactSupport)).trans_eq
      (deg_base (K := K) fun u => |c u - g u|)
    simp only [h.map_base hg g0, Weil.deg, abs_sub_comm (c _)] at a
    linarith [hB.dist_le (.of_isTest hg g0) hc, dist_triangle (S (base c)) (B g) (B c)]
  refine ⟨S, ⟨one_pos, h.dim_eq, ?_, fun {D D'} hD hD' => eq_of_forall_dist_le fun ε pos => ?_,
    fun {D D'} hD hD' le => ?_, fun {p j δ A L D D'} good hj hδ hA hL hD hD' adm dom => ?_⟩, eq⟩
  · simp only [log_one, Pt.central_zero, right_one]
    refine ⟨hB.isNeutral, fun a => ?_, fun a b => ?_, fun hp a b c => ?_, fun hp a b c => ?_,
      hB.rough.imp fun _ k D a b => ?_⟩
    · rw [onBase a, hB.val_eq a]
    · rw [onBase a, onBase b, onBase (a.sup b), hB.map_sup a b]
    · rw [onBase (a.add b), onBase (a.add c)]; exact hB.fermat hp a b c
    · rw [onBase (a.add b), onBase (a.add c)]; exact hB.unramified hp a b c
    · rw [onBase (.of_isTest a b)]; exact k D a b
  · obtain ⟨F, hF, le⟩ := exists_bump_near hD (show 0 < ε / 4 by positivity)
    obtain ⟨F', hF', le'⟩ := exists_bump_near hD' (show 0 < ε / 4 by positivity)
    have i := integrable_gap hD hF.isDivisor
    have i' := integrable_gap hD' hF'.isDivisor
    have a := (near (hD.sup hD') (hF.sup hF')).trans (integral_mono (integrable_gap (hD.sup hD') (hF.sup hF').isDivisor)
      (i.add i') fun x => (abs_max_sub_max_le_max ..).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)))
    rw [integral_add' i i', h.map_sup hF hF'] at a
    linarith [near hD hF, near hD' hF', dist_inf_inf_le_add (S D) (Z F) (S D') (Z F'),
      dist_triangle_right (S (D ⊔ D')) (S D ⊓ S D') (Z F ⊓ Z F')]
  · have := lip hD hD'
    rw [← deg_sup_sub_deg_inf hD.integrable hD'.integrable, sup_of_le_right le, inf_of_le_left le] at this
    linarith [le_of_abs_le (abs_val_sub_val_le (S D) (S D'))]
  · refine red_le_of_liesInNear hδ hA fun ε pos g hg => ?_
    have pos' : 0 < ε / 7 := by positivity
    obtain ⟨L₁, D₁, D₁', a, b, c, adm, dom, le, le'⟩ := exists_bumps_dominates hL hD hD' adm (dom g hg) pos'
    obtain ⟨ρ, hρ, k⟩ := h.fermat good hj hδ a b c adm dom _ pos'
    refine ⟨ρ, hρ, fun A' hA' sub => ?_⟩
    have nn := smul_nonneg hδ.le (V.above_nonneg p hA')
    have := mul_le_mul_of_nonneg_left (add_le_add ((near (hL.add hD) (a.add b)).trans le)
      ((near (hL.add hD') (a.add c)).trans le')) (size_nonneg nn)
    linarith [k A' hA' sub, le_of_abs_le (abs_lengthMod_sub_le nn (S (L + D)) (S (L + D')) (Z (L₁ + D₁)) (Z (L₁ + D₁')))]

end FontaineMazurTheory.Cover.Sheet
