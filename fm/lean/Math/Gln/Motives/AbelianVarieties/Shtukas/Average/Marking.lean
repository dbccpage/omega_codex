import Gln.Motives.AbelianVarieties.Shtukas.Average.LowFlags
import Gln.Motives.AbelianVarieties.Shtukas.Average.Mean
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Grading
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
open Chart
namespace Average

theorem mean_le {I : Index} {α : Type*} [MeasurableSpace α] {μ : I → Measure α} [∀ i, IsProbabilityMeasure (μ i)]
    {f : I → α → ℝ} {u : I → ℝ} {a b K : ℝ} (hu : ∀ i, 0 < u i) (bdd : ∀ᶠ i in I.𝒰, ∀ᵐ x ∂μ i, f i x ≤ K * u i)
    (h : ∀ᶠ x in I.nearly μ, ∀ᶠ i in I.𝒰, f i (x i) ≤ a * u i) (l : a < b) :
    ∀ᶠ i in I.𝒰, Integrable (f i) (μ i) → ∫ x, f i x ∂μ i ≤ b * u i := by
  rcases I.𝒰.em fun i => Integrable (f i) (μ i) with m | m
  swap
  · exact m.mono fun _ a b => (a b).elim
  simp only [← div_le_iff₀ (hu _)] at bdd h ⊢
  filter_upwards [Index.integral_le_of_nearly (f := fun i x => f i x / u i) (m.mono fun _ m => m.div_const _) bdd h (sub_pos.2 l)] with i h _
  simpa [integral_div] using h

theorem mean_small {I : Index} {α : Type*} [MeasurableSpace α] {μ : I → Measure α} [∀ i, IsProbabilityMeasure (μ i)]
    (f : I → α → ℝ) {u : I → ℝ} {K : ℝ} (hu : ∀ i, 0 < u i) (bdd : ∀ᶠ i in I.𝒰, ∀ᵐ x ∂μ i, f i x ≤ K * u i)
    (h : ∀ᶠ x in I.nearly μ, ∀ ε > 0, ∀ᶠ i in I.𝒰, f i (x i) ≤ ε * u i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in I.𝒰, ∫ x, f i x ∂μ i ≤ ε * u i := by
  filter_upwards [mean_le hu bdd (h.mono fun _ h => h _ (half_pos hε)) (half_lt_self hε)] with i h
  by_cases m : Integrable (f i) (μ i)
  exacts [h m, (integral_undef m).trans_le (mul_pos hε (hu i)).le]

theorem size_le_of_cap {S : System} {Ω : Type} {y : S.Flag Ω} {B : ℝ} (hB : 0 ≤ B) (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B)) : ‖y‖ ≤ B := by
  simpa [FiniteCoverTheory.Flags.norm_eq_dist] using dist_le_of_shift (y := y) (z := 0) hB (h.2.trans_eq (FiniteCoverTheory.Flags.const_eq_shift _)) (le_shift_iff.2 ((FiniteCoverTheory.Flags.shift_origin _).trans_le h.1))

theorem d1_le_of_cap {S : System} {Ω : Type} {y z : S.Flag Ω} {B : ℝ} (hB : 0 ≤ B) (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B)) (k : z ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B)) :
    dist₁ y z ≤ 2 * B := by
  have := d1_le y z
  simp only [System.rate_eq, Real.sqrt_one] at this
  linarith [size_le_of_cap hB h, size_le_of_cap hB k, dist_le_size_add y z]

section
variable {W : HeightedPlaceSystem} {I : Index} {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {w : I → Weight} {s : I → ℝ}
  {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)} {z z' : ∀ i, W.Flag (Ω i)}

theorem marking_const (h : I.Tame z) : W.Marking w fun i _ => z i := ⟨.of_forall fun _ => .const _, fun _ _ => h⟩

theorem marking_move (h : W.Marking w C) (e : ∀ i, Ω i ≃ Ω' i) : W.Marking w fun i v => W.move (e i) (C i v) :=
  ⟨h.marks.mono fun _ m => m.comp _, fun v d => tame_move (S := fun _ => W.toSystem) (h.tame v d) e⟩

theorem marking_oplus [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {C' : ∀ i, AlgebraicPrime → W.Flag (Ω' i)} (h : W.Marking w C)
    (k : W.Marking w C') : W.Marking w fun i v => W.oplus (C i v) (C' i v) :=
  ⟨(h.marks.and k.marks).mono fun _ m => m.1.comp₂ m.2 _, fun v d => tame_oplus (S := fun _ => W.toSystem) (h.tame v d) (k.tame v d)⟩

theorem marking_large (h : W.Marking w C) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 →
    dist (C i v) (clip (C i v) (-(b * √(I.U i))) (b * √(I.U i))) ≤ ε * √(I.U i) := by
  let Q (b : ℝ) (i) (v : {v // (w i).d v ≠ 0}) := ∃ z, (z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) ∧ dist (C i v) z ≤ ε / 2 * √(I.U i)
  have mono {b b' i v} (le : b ≤ b') (q : Q b i v) : Q b' i v := q.imp fun _ a => ⟨inCap_mono a.1 le, a.2⟩
  obtain ⟨k, e⟩ : ∃ k : ℕ, ∀ᶠ i in I.𝒰, ∀ v, Q k i v := by
    by_contra n
    simp only [not_exists, ← Ultrafilter.eventually_not, not_forall] at n
    have _ (i) : Nonempty {v // (w i).d v ≠ 0} := nonempty_subtype.2 (w i).exists_ne_zero
    obtain ⟨v, e⟩ := I.saturated (P := fun k i v => ¬ Q k i v) fun k => (I.skolem (n k)).imp fun v e j le =>
      e.mono fun i e q => e (mono (Nat.cast_le.2 le) q)
    obtain ⟨b, hb, t⟩ := h.tame _ (fun i => (v i).2) _ (half_pos hε)
    obtain ⟨i, t, e⟩ := (t.and (e ⌈b⌉₊)).exists
    exact e (mono (Nat.le_ceil b) ⟨_, inCap_clip' _ hb _, t⟩)
  filter_upwards [eventually_ge_atTop (k : ℝ)] with b le
  filter_upwards [e] with i e v d
  obtain ⟨z, c, d⟩ := mono le (e ⟨v, d⟩)
  exact (dist_clip_le_two_mul_dist _ c).trans (by linarith)

theorem marking_bound (h : W.Marking w C) : ∃ K > 0, ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → ‖C i v‖ ≤ K * √(I.U i) := by
  obtain ⟨b, hb, e⟩ := ((eventually_gt_atTop 0).and (marking_large h one_pos)).exists
  refine ⟨1 + b, by positivity, e.mono fun i e v d => (FiniteCoverTheory.Flags.size_triangle _ _).trans ((add_le_add (e v d)
    (size_le_of_cap (by positivity) (inCap_clip' _ hb _))).trans (add_mul _ _ _).ge)⟩

theorem marking_nearly (h : W.Marking w C) : ∀ᶠ v in I.nearly fun i => (w i).law, I.Tame fun i => C i (v i) := by
  filter_upwards [Index.nearly_of_ae (p := fun i v => (w i).d v ≠ 0) (.of_forall fun i => (w i).ae_ne_zero)] with v d ε hε
  obtain ⟨b, hb, e⟩ := ((eventually_gt_atTop 0).and (marking_large h hε)).exists
  exact ⟨b, hb, (e.and d).mono fun _ a => a.1 _ a.2⟩

theorem le_pairing_avg₂ (h : W.Marking w C) (hs : ∀ᶠ i in I.𝒰, 0 < s i) (t : I.Tame z) (t' : I.Tame z')
    (n : ∀ i, W.height (z i) = 0) (n' : ∀ i, W.height (z' i) = 0) {a : ℝ}
    (le : ∀ᶠ v in I.nearly fun i => (w i).law,
      a ≤ (W.generic I).pairing (fun i => C i (v i)) z + (W.generic I).pairing (fun i => C i (v i)) z')
    (ta : I.Tame fun i => W.avg (w i) (s i) (C i)) :
    a ≤ (W.generic I).pairing (fun i => W.avg (w i) (s i) (C i)) z + (W.generic I).pairing (fun i => W.avg (w i) (s i) (C i)) z' := by
  refine le_of_forall_lt_imp_le_of_dense fun b l => ge_of_tendsto ((tendsto_generic ta t).add (tendsto_generic ta t')) ?_
  obtain ⟨c, l, r⟩ := exists_between l
  obtain ⟨K, hK, k⟩ := marking_bound h
  obtain ⟨A, p⟩ := Index.Tame.normed (S := fun _ => W.toSystem) t
  obtain ⟨B, q⟩ := Index.Tame.normed (S := fun _ => W.toSystem) t'
  have := mean_le (μ := fun i => (w i).law) (f := fun i v => -(GaussianFoundations.Flag.pair (C i v) (z i) + GaussianFoundations.Flag.pair (C i v) (z' i))) (K := K * (A + B))
    I.U_pos ?_ ?_ (neg_lt_neg l)
  · filter_upwards [this, hs, h.marks] with i e hs m
    have x := integrable_marks (m.comp (GaussianFoundations.Flag.pair · (z i)))
    have y := integrable_marks (m.comp (GaussianFoundations.Flag.pair · (z' i)))
    have e := e (x.add y).neg
    rw [integral_neg, integral_add x y] at e
    rw [← add_div, le_div_iff₀ (I.U_pos i)]
    linarith [le_pair_avg W hs m le_rfl ((n i).trans_le bot_le), le_pair_avg W hs m le_rfl ((n' i).trans_le bot_le), zero_div (s i)]
  · filter_upwards [k, p, q] with i k p q
    filter_upwards [(w i).ae_ne_zero] with v d
    have f {z : W.Flag (Ω i)} {A : ℝ} (p : ‖z‖ ≤ A * √(I.U i)) : -(K * A * I.U i) ≤ GaussianFoundations.Flag.pair (C i v) z :=
      (abs_le.1 ((GaussianFoundations.Flag.abs_pair_le _ _).trans ((mul_le_mul (k v d) p (GaussianFoundations.Flag.norm_nonneg _) (by positivity)).trans
        (by rw [mul_mul_mul_comm, ← sq, I.sq_sqrt])))).1
    linarith [f p, f q]
  · filter_upwards [le, marking_nearly h] with v le tv
    filter_upwards [((tendsto_generic tv t).add (tendsto_generic tv t')).eventually_const_le (r.trans_le le)] with i e
    rw [← add_div, le_div_iff₀ (I.U_pos i)] at e
    linarith

end

theorem marking_tame_avg {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)} :
    W.Marking w C → I.Tame (fun i => W.avg (w i) (s i) (C i)) := fun h => tame_of_cap fun ε hε => by
  obtain ⟨b, hb, e⟩ := ((eventually_gt_atTop 0).and (marking_large h hε)).exists
  refine ⟨b, ?_⟩
  filter_upwards [e, h.marks] with i e m
  rcases le_or_gt (s i) 0 with hs | hs
  · exact ⟨0, inCap_mono (b := 0) (by simp [Set.mem_Icc]) hb.le, by rw [Preworld.avg, dil_nonpos (inv_nonpos.2 hs), dist_self]; positivity⟩
  have m' := m.comp (clip · (-(b * √(I.U i))) (b * √(I.U i)))
  exact ⟨_, inCap_avg W hs m' fun _ _ => inCap_clip' _ hb _, dist_avg_le W hs m m' e⟩

theorem marking_light_avg {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)} :
    W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    W.Light (fun i => W.avg (w i) (s i) (C i)) fun i => s i * I.U i := fun h hs ε hε => by
  obtain ⟨b, hb, e⟩ := ((eventually_gt_atTop 0).and (marking_large h hε)).exists
  filter_upwards [e, h.marks, hs, (I.tendsto_sqrt.const_mul_atTop hε).eventually_ge_atTop (4 * b ^ 2)] with i e m hs l
  have m' := m.comp (clip · (-(b * √(I.U i))) (b * √(I.U i)))
  refine ⟨_, dist_avg_le W hs m m' e, (height_avg W hs m' fun _ _ => inCap_clip' _ hb _).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_pow, I.sq_sqrt]
  linarith [mul_le_mul_of_nonneg_left l (mul_pos hs (I.U_pos i)).le]

theorem light_avg_const {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {y : ∀ i, W.Flag (Ω i)} :
    W.Light y s → (∀ᶠ i in I.𝒰, 0 < s i) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) fun _ => y i) y := fun h hs => same_generic.2 fun ε hε => by
  have p : 0 < (ε / 3) ^ 2 / 2 := by positivity
  filter_upwards [light_iff.1 h (ε / 3) (by positivity) _ p, hs] with i ⟨z, d, l⟩ hs
  rw [← ENNReal.ofReal_mul p.le] at l
  have a : dist (W.avg (w i) (s i) fun _ => z) z ≤ ε / 3 * √(I.U i) := by
    refine le_of_sq_le_sq ((dist_avg_const W hs (by positivity) l).trans ?_) (by positivity)
    calc _ = (ε / 3) ^ 2 * √(I.U i) := by field_simp
      _ ≤ _ := by rw [mul_pow]; gcongr; nlinarith [I.one_le_sqrt i]
  have b := dist_avg_le W (w := w i) hs (.const (y i)) (.const z) fun _ _ => d
  rw [dist_comm] at d
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add b a) d).trans (by linarith))

theorem marking_same_avg {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)} :
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).Same (fun i => C i (v i)) (fun i => C' i (v i))) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) := fun h k hs e => same_generic.2 fun ε hε => by
  obtain ⟨A, hA, a⟩ := marking_bound h
  obtain ⟨B, hB, b⟩ := marking_bound k
  have := mean_small (μ := fun i => (w i).law) (fun i v => dist (C i v) (C' i v) ^ 2) (K := (A + B) ^ 2) I.U_pos ?_ ?_ (pow_pos hε 2)
  · filter_upwards [this, hs, h.marks, k.marks] with i e hs m m'
    exact le_of_sq_le_sq ((dist_avg_sq W hs m m').trans (by rwa [mul_pow, I.sq_sqrt])) (by positivity)
  · filter_upwards [a, b] with i a b
    filter_upwards [(w i).ae_ne_zero] with v d
    rw [← I.sq_sqrt, ← mul_pow, add_mul]
    exact pow_le_pow_left₀ dist_nonneg ((dist_le_size_add _ _).trans (add_le_add (a v d) (b v d))) 2
  · filter_upwards [e] with v e δ hδ
    filter_upwards [same_generic.1 e _ (Real.sqrt_pos.2 hδ)] with i e
    simpa only [mul_pow, I.sq_sqrt, Real.sq_sqrt hδ.le] using pow_le_pow_left₀ dist_nonneg e 2

theorem mor_of_same {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)}
    {C' : ∀ i, AlgebraicPrime → W.Flag (X' i)} {f : ∀ i, X i →+ X' i} (h : W.Marking w C) (k : W.Marking w C')
    (e : (W.generic I).Same (fun i => W.avg (w i) (s i) fun v => W.move (shear (f i)) (W.oplus (C i v) (C' i v)))
      fun i => W.avg (w i) (s i) fun v => W.oplus (C i v) (C' i v)) :
    (W.generic I).Mor (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) f :=
  same_generic.2 fun ε hε => by
    filter_upwards [same_generic.1 e ε hε, h.marks, k.marks] with i e m m'
    rwa [avg_move W _ (m.comp₂ m' W.oplus), avg_oplus W m m'] at e

theorem marking_mor_avg {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {C' : ∀ i, AlgebraicPrime → W.Flag (X' i)} {f : ∀ i, X i →+ X' i} :
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).Mor (fun i => C i (v i)) (fun i => C' i (v i)) f) →
    (W.generic I).Mor (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) f := fun h k hs e =>
  mor_of_same h k (marking_same_avg (marking_move (marking_oplus h k) _) (marking_oplus h k) hs e)

theorem sqrt_le_of_le {b u x δ : ℝ} (hb : 0 < b) (hu : 0 < u) (hδ : 0 < δ) (h : x ≤ δ ^ 2 / b * u) : √(b * u * x) ≤ δ * u :=
  Real.sqrt_le_iff.2 ⟨by positivity, (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by field_simp))⟩

theorem marking_same_avg_local {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {Δ : I → ℝ} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)} :
    W.Marking w C → W.Marking w C' →
    (∀ᶠ i in I.𝒰, 0 < s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) →
    (∀ᶠ ω in I.nearly fun i => W.weighted (w i), (W.fibre I ω Δ).Same (fun i => C i (W.pri (ω i))) (fun i => C' i (W.pri (ω i)))) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) := fun h k hs e => same_generic.2 fun ε hε => by
  have p : 0 < ε / 5 := by positivity
  obtain ⟨b, hb, a, a'⟩ := ((eventually_gt_atTop 0).and ((marking_large h p).and (marking_large k p))).exists
  let c (i) (y : W.Flag (Ω i)) := clip y (-(b * √(I.U i))) (b * √(I.U i))
  let Δ' (i) := 2 * b / √(I.U i) * Δ i
  have q : 0 < (ε / 5) ^ 2 / (2 * b) / 100 := by positivity
  have := mean_small (μ := fun i => W.weighted (w i)) (fun i ω =>
    dist₁ ((W.red ω (Δ' i)).flag (c i (C i (W.pri ω)))) ((W.red ω (Δ' i)).flag (c i (C' i (W.pri ω))))) (K := 2 * b) I.sqrt_pos ?_ ?_
    (div_pos (pow_pos q 2) hb)
  · filter_upwards [this, hs, h.marks, k.marks, a, a'] with i e ⟨hs, hΔ⟩ m m' a a'
    have z {C} (m : (w i).Marks C) : dist (W.avg (w i) (s i) fun v => c i (C v)) (c i (W.avg (w i) (s i) fun v => c i (C v))) ≤
        ε / 5 * √(I.U i) :=
      (dist_eq_zero.2 (FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc (inCap_avg W hs (m.comp (c i)) fun _ _ => inCap_clip' _ hb _)).symm).trans_le (by positivity)
    have d := d1_avg_local W (Δ := Δ' i) hs (mul_pos hb (I.sqrt_pos i)) (m.comp (c i)) (m'.comp (c i)) fun v _ =>
      ⟨inCap_clip' _ hb _, inCap_clip' _ hb _, le_trans (le_of_eq (by
        have := I.sqrt_pos i
        field_simp
        rw [I.sq_sqrt])) (mul_le_mul_of_nonneg_left (hΔ v) (a := 2 * b / √(I.U i)) (by positivity))⟩
    have d := dist_le_of_d1 hb p (z m) (z m') (d.trans (by linarith [sqrt_le_of_le hb (I.sqrt_pos i) q e]))
    exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add (dist_avg_le W hs m (m.comp (c i)) a) d)
      ((dist_comm _ _).trans_le (dist_avg_le W hs m' (m'.comp (c i)) a'))).trans (by linarith))
  · refine .of_forall fun i => .of_forall fun ω => ?_
    simp only [c, System.Hom.flag_truncate, mul_assoc]
    exact d1_le_of_cap (by positivity) (inCap_clip' _ hb _) (inCap_clip' _ hb _)
  · filter_upwards [e] with ω e δ hδ
    refine (sameAt_of_same (Δ' := Δ') e (fun c hc => ?_) δ hδ).mono fun i e => ?_
    · filter_upwards [hs, (I.tendsto_sqrt.const_div_atTop (2 * b)).eventually_le_const hc] with i ⟨hs, hΔ⟩ l
      exact mul_le_mul_of_nonneg_right l ((mul_nonneg (mul_nonneg hs.le ((w i).nonneg _)) (I.U_nonneg i)).trans (hΔ default))
    · simp only [c, System.Hom.flag_truncate]
      exact (distOne_clip_le _ _ _ _).trans ((d1_le _ _).trans (by simpa using e))

theorem marking_mor_avg_local {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {w : I → Weight} {s : I → ℝ} {Δ : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {C' : ∀ i, AlgebraicPrime → W.Flag (X' i)} {f : ∀ i, X i →+ X' i} :
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) →
    (∀ᶠ ω in I.nearly fun i => W.weighted (w i), (W.fibre I ω Δ).Mor (fun i => C i (W.pri (ω i))) (fun i => C' i (W.pri (ω i))) f) →
    (W.generic I).Mor (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) f := fun h k hs e =>
  mor_of_same h k (marking_same_avg_local (marking_move (marking_oplus h k) _) (marking_oplus h k) hs e)

def graded (W : HeightedPlaceSystem) {Ω : Type} (n : ℕ) (P : ℕ → W.L Ω) (ω : W.Place) (Δ : ℝ) (y z : W.Flag Ω) : ℝ :=
  gradedFlagDist n (fun k => (W.red ω Δ).sub ((Finset.range k).sup P)) ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)

theorem size_avg_sq (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s B : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} {n : ℕ}
    {P : ℕ → W.L Ω} (hs : 0 < s) (hB : 0 ≤ B) (m : w.Marks C) (m' : w.Marks C') (p : ∀ k < n, W.ht (P k) = 0)
    (top : (Finset.range n).sup P = ⊤) (one : ∑ k ∈ .range n, GaussianFoundations.rk (P k) = 1)
    (split : ∀ v t (X : W.L Ω), w.d v ≠ 0 → X = (C' v) t → W.ht X = 0 ∧ ∑ k ∈ .range n, GaussianFoundations.rk (X ⊓ P k) = GaussianFoundations.rk X) :
    ‖W.avg w s fun v => clip (C v) (-B) B‖ ^ 2 ≤ ‖W.avg w s fun v => clip (C' v) (-B) B‖ ^ 2 + 1000 * B * √(B *
      ∫ ω, graded W n P ω (2 * (s * w.d (W.pri ω) * B)) (clip (C (W.pri ω)) (-B) B) (clip (C' (W.pri ω)) (-B) B) ∂W.weighted w) := by
  have := W.size_harderNarasimhan (simple_dil (m.comp (clip · (-B) B)) s) (simple_dil (m'.comp (clip · (-B) B)) s) (simple_bound w s B)
    (inCap_dil hs fun _ _ => clip_mem_Icc_const _ (neg_le_self hB)) (inCap_dil hs fun _ _ => clip_mem_Icc_const _ (neg_le_self hB)) p top one ?_
  · simp only [integral_bound, System.Hom.flag_dil, grD1_smul _ _ (mul_nonneg hs.le (w.nonneg _))] at this
    have e (g : W.Place → ℝ) : √(s * B * ∫ ω, s * w.d (W.pri ω) * g ω) = s * √(B * ∫ ω, g ω ∂W.weighted w) := by
      simp only [mul_assoc, integral_const_mul, ← W.integral_weighted]
      rw [mul_left_comm B, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg s), Real.sqrt_mul_self hs.le]
    rw [e] at this
    simp only [Preworld.avg, GaussianFoundations.Flag.norm_smul _ (inv_pos.2 hs).le, mul_pow, graded]
    refine (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans (le_of_eq ?_)
    rw [mul_add, add_right_inj, ← mul_assoc, ← mul_assoc]
    congr 1
    field_simp
  let Q (X : W.L Ω) := W.ht X = 0 ∧ ∑ k ∈ .range n, GaussianFoundations.rk (X ⊓ P k) = GaussianFoundations.rk X
  have a : Q ⊤ := ⟨W.ht_top Ω, by simp only [top_inf_eq, one, System.len_top]⟩
  have b : Q ⊥ := ⟨W.ht_bot Ω, by simp⟩
  rintro v t _ rfl
  change Q _
  rcases (w.nonneg v).eq_or_lt' with e | e
  · rw [e, mul_zero, GaussianFoundations.Flag.zero_smul, GaussianFoundations.Flag.zero_apply]; split_ifs; exacts [a, b]
  · rw [GaussianFoundations.Flag.smul_apply _ (mul_pos hs e), clip_apply_eq_ite]; split_ifs; exacts [a, split v _ _ e.ne' rfl, b]

theorem marking_size_avg {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)} {n : I → ℕ} {P : ∀ i, ℕ → W.L (Ω i)} :
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ i in I.𝒰, (∀ k < n i, W.ht (P i k) = 0) ∧ (Finset.range (n i)).sup (P i) = ⊤ ∧ ∑ k ∈ .range (n i), GaussianFoundations.rk (P i k) = 1 ∧
      ∀ v t (X : W.L (Ω i)), (w i).d v ≠ 0 → X = (C' i v) t → W.ht X = 0 ∧ ∑ k ∈ .range (n i), GaussianFoundations.rk (X ⊓ P i k) = GaussianFoundations.rk X) →
    (∀ b ≥ 1, ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ ε > 0, ∀ᶠ i in I.𝒰,
      let v := W.pri (ω i); let r := W.red (ω i) (b * √(I.U i) * s i * (w i).d v)
      gradedFlagDist (n i) (fun k => r.sub ((Finset.range k).sup (P i))) (r.flag (C i v)) (r.flag (C' i v)) ≤ ε * √(I.U i)) →
    ∀ ε > 0, ∀ᶠ i in I.𝒰, ‖W.avg (w i) (s i) (C i)‖ ≤ ‖W.avg (w i) (s i) (C' i)‖ + ε * √(I.U i) := fun h k hs hP e ε hε => by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨b, one, a, a'⟩ := ((eventually_ge_atTop 1).and ((marking_large h p).and (marking_large k p))).exists
  have hb : 0 < b := by linarith
  let c (i) (y : W.Flag (Ω i)) := clip y (-(b * √(I.U i))) (b * √(I.U i))
  have q : 0 < (ε / 3) ^ 2 / (1000 * b) := by positivity
  have := mean_small (μ := fun i => W.weighted (w i)) (fun i ω => graded W (n i) (P i) ω (2 * (s i * (w i).d (W.pri ω) * (b * √(I.U i))))
    (c i (C i (W.pri ω))) (c i (C' i (W.pri ω)))) (K := 2 * b) I.sqrt_pos ?_ ?_ (div_pos (pow_pos q 2) hb)
  · filter_upwards [this, hs, h.marks, k.marks, a, a', hP] with i e hs m m' a a' ⟨p₁, p₂, p₃, p₄⟩
    have hB := mul_pos hb (I.sqrt_pos i)
    have x := GaussianFoundations.Flag.norm_nonneg (W.avg (w i) (s i) fun v => c i (C' i v))
    have d : ‖W.avg (w i) (s i) fun v => c i (C i v)‖ ≤ ‖W.avg (w i) (s i) fun v => c i (C' i v)‖ + ε / 3 * √(I.U i) := by
      refine le_of_sq_le_sq ((size_avg_sq W hs hB.le m m' p₁ p₂ p₃ p₄).trans ?_) (by positivity)
      rw [add_sq]
      exact add_le_add (le_add_of_nonneg_right (by positivity))
        ((mul_le_mul_of_nonneg_left (sqrt_le_of_le hb (I.sqrt_pos i) q e) (by positivity)).trans (le_of_eq (by field_simp)))
    linarith [(abs_le.1 ((abs_size_sub _ _).trans (dist_avg_le W hs m (m.comp (c i)) a))).2,
      (abs_le.1 ((abs_size_sub _ _).trans (dist_avg_le W hs m' (m'.comp (c i)) a'))).1]
  · refine hP.mono fun i hP => .of_forall fun ω => ?_
    simp only [graded, c, System.Hom.flag_truncate]
    generalize 2 * (s i * (w i).d (W.pri ω) * (b * √(I.U i))) = Δ
    rw [mul_assoc]
    let g := (W.red ω Δ).subFlagMap₂ (Ω := Ω i)
    refine (IsGrading.grD1_le_dist1 _ _ ⟨fun _ _ l => ?_, ?_, ?_⟩).trans (d1_le_of_cap (by positivity) (inCap_clip' _ hb _) (inCap_clip' _ hb _))
    exacts [g.mono (Finset.sup_mono (Finset.range_mono l)), g.bot, (congrArg g hP.2.1).trans g.top]
  · filter_upwards [e (2 * b) (by linarith)] with ω e δ hδ
    filter_upwards [e δ hδ] with i e
    rw [show 2 * (s i * (w i).d (W.pri (ω i)) * (b * √(I.U i))) = 2 * b * √(I.U i) * s i * (w i).d (W.pri (ω i)) by ring]
    simp only [graded, c, System.Hom.flag_truncate]
    exact (gradedDistOne_clip_le _ _ _ _).trans e

theorem marking_same_scale {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {s' : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)} :
    W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    Tendsto (fun i => s' i / s i) I.𝒰 (𝓝 1) → (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s' i) (C i)) := fun h hs t => same_generic.2 fun ε hε => by
  obtain ⟨K, hK, k⟩ := marking_bound h
  filter_upwards [k, hs, h.marks, t.eventually_const_lt one_pos,
    ((t.log one_ne_zero).abs.const_mul (2 * K)).eventually_le_const (u := ε) (by simpa)] with i k hs m p l
  refine (dist_avg_scale W hs ((div_pos_iff_of_pos_right hs).1 p) m k).trans ?_
  linarith [mul_le_mul_of_nonneg_right l (I.sqrt_pos i).le]

theorem marking_same_weight {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {w' : I → Weight} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)} :
    W.Marking w C → W.Marking w' C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ ε > 0, ∀ᶠ i in I.𝒰, ∫ v, dist (((w i).d v : ℝ) • C i v) (((w' i).d v : ℝ) • C' i v) ≤ ε * √(I.U i)) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w' i) (s i) (C' i)) := fun h k hs e => same_generic.2 fun ε hε => by
  obtain ⟨δ, hδ, d⟩ := tame_dist_of_d1 (marking_tame_avg (s := s) h) (marking_tame_avg (s := s) k) ε hε
  filter_upwards [d, e δ hδ, hs, h.marks, k.marks] with i d e hs m m' using d ((d1_avg_weight W hs m m').trans e)

theorem le_pairing_avg {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {w : I → Weight}
    {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)} {z : ∀ i, W.Flag (Ω i)} (h : W.Marking w C) (hs : ∀ᶠ i in I.𝒰, 0 < s i)
    (t : I.Tame z) (n : ∀ i, W.height (z i) = 0) {a : ℝ}
    (le : ∀ᶠ v in I.nearly fun i => (w i).law, a ≤ (W.generic I).pairing (fun i => C i (v i)) z) :
    a ≤ (W.generic I).pairing (fun i => W.avg (w i) (s i) (C i)) z := by
  simpa using le_pairing_avg₂ h hs t tame_zero n (fun _ => height_zero W) (a := a) (by simpa using le) (marking_tame_avg h)

theorem marking_state_avg {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {b : ℝ} :
    W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) → 0 < b →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).State (fun i => C i (v i)) ∧
      (W.generic I).Mor (fun i => C i (v i)) (fun i => W.whole (X i) (-b)) fun _ => .id _) → (W.generic I).State (fun i => W.avg (w i) (s i) (C i)) := fun h hs hb e => by
  obtain ⟨_, ⟨_, sm, -⟩, -⟩ := e.exists
  have t := tame_whole (S := fun _ => W.toSystem) sm
  refine ⟨inferInstance, sm, marking_tame_avg h, ?_, marking_mor_avg h h hs (e.mono fun _ e => e.1.self),
    (marking_mor_avg (marking_const tame_zero) h hs (e.mono fun _ e => e.1.zero)).congr
      (light_avg_const (light_of_neutral (.of_forall fun _ => height_zero W)) hs) (.refl _),
    ⟨b, hb, (marking_mor_avg h (marking_const (t (-b))) hs (e.mono fun _ e => e.2)).congr (.refl _)
      (light_avg_const (light_of_neutral (.of_forall fun _ => height_whole W _)) hs)⟩,
    (pairing_whole_le (W.generic I) (marking_tame_avg h) sm).antisymm (le_pairing_avg₂ h hs (t 1) (t (-1)) (fun _ => height_whole W _)
      (fun _ => height_whole W _) (e.mono fun _ e => e.1.cancel.ge) (marking_tame_avg h))⟩
  obtain ⟨K, -, k⟩ := marking_bound h
  refine (Index.tendsto_integral_of_nearly (μ := fun i => (w i).law) (f := fun i v => GaussianFoundations.Flag.mean (C i v) / √(I.U i)) (C := K)
    (h.marks.mono fun i m => (integrable_marks (m.comp (GaussianFoundations.Flag.mean · / √(I.U i)))).aemeasurable)
    (k.mono fun i k => (w i).ae_ne_zero.mono fun v d => ?_) (e.mono fun _ e => e.1.mean)).congr' ?_
  · rw [abs_div, abs_of_pos (I.sqrt_pos i), div_le_iff₀ (I.sqrt_pos i)]
    exact (abs_len_le _).trans (by simpa using k v d)
  · filter_upwards [hs, h.marks] with i hs m
    rw [integral_div, len_avg W hs m]

theorem marking_rk_avg_le {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {X' : I → Type} [∀ i, AddCommGroup (X' i)] {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {f : ∀ i, X i →+ X' i} {a : ℝ} :
    W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) → I.Sample X → (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).rk (fun i => C i (v i)) f ≤ a) →
    (W.generic I).rk (fun i => W.avg (w i) (s i) (C i)) f ≤ a := fun h hs sm e =>
  neg_le.1 (le_pairing_avg h hs (tame_quot (S := fun _ => W.toSystem) sm _) (fun _ => height_quot W _) (e.mono fun _ => neg_le.1))

theorem marking_rk_avg_id {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {a : ℝ} :
    W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).State (fun i => C i (v i)) ∧ (W.generic I).rk (fun i => C i (v i)) (fun _ => .id _) = a) →
    (W.generic I).rk (fun i => W.avg (w i) (s i) (C i)) (fun _ => .id _) = a := fun h hs e => by
  obtain ⟨_, ⟨_, sm, -⟩, -⟩ := e.exists
  refine (marking_rk_avg_le h hs sm (e.mono fun _ e => e.2.le)).antisymm ?_
  have := le_pairing_avg h hs (tame_whole (S := fun _ => W.toSystem) sm (-1)) (fun _ => height_whole W _) (a := a)
    (e.mono fun _ ⟨s, e⟩ => by rw [rk_id] at e; linarith [s.cancel])
  rw [rk_id]
  linarith [pairing_whole_le (W.generic I) (marking_tame_avg (s := s) h) sm]

end Average
end ShtukaTheory
