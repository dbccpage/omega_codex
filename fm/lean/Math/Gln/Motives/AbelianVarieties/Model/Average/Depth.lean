import Gln.Motives.AbelianVarieties.Model.Average.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Model.ReductionsAnyDepth
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open scoped ENNReal
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {m m' : PrimePlace L → GaussianFoundations.Flag (L.Sub Unit)}
  {b c : PrimePlace L → ℝ} {φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)}

section
open GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws Set
variable {v : L.Place} {N a B r θ : ℝ} {y z : L.SubspaceFlag}

attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
omit [Sheaves L] [Places L] in
private theorem dist_le_of_lawSupportedIn (h : y.LawSupportedIn (Icc (-B) B)) (k : z.LawSupportedIn (Icc (-B) B)) : dist y z ≤ 2 * B := by
  rw [GaussianFoundations.Flag.dist_def]
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const (2 * B)) ?_).trans_eq (by simp)
  filter_upwards [GaussianFoundations.Flag.ae_fst y z h, GaussianFoundations.Flag.ae_snd y z k] with x s t
  rw [abs_le]; constructor <;> linarith [s.1, s.2, t.1, t.2]

attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
omit [Sheaves L] [Places L] in
private theorem dist_clip_self_le_sub (h : y.LawSupportedIn (Icc (-B) B)) (p : 0 ≤ r) (l : r ≤ B) : dist (RampLaws.clip y r) y ≤ B - r := by
  rw [RampLaws.clip, GaussianFoundations.Flag.comp_comp, GaussianFoundations.Flag.dist_comp]
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const (B - r)) ?_).trans_eq (by simp)
  filter_upwards [h] with x s
  have := s.1; have := s.2
  simp only [max_def, min_def, abs_le]; split_ifs <;> constructor <;> linarith

attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
private theorem le_dist_of_isLattice {u u' : ∀ N, (Loc v N).SubspaceFlag} (h : IsLattice a B u) (k : IsLattice a B u') (p : 0 < N) (n : 0 ≤ r)
    (l : r ≤ N / (2 * a) - B) : 2 * r * (2 * a * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0) / N) ≤ dist (u N) (u' N) := by
  refine le_of_eq_of_le (by ring) (((integrates_box n).mul
    (2 * a * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0) / N)).le (integrates_dist ..) fun t => ?_)
  split_ifs with c
  · rw [← h.dist_eq (N := N) k (c.trans l)]; simp [p.ne']
  · simp

attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
private theorem mul_rampDist₁_le (g : RegularPlace v) (q : 0 < a) (h : y.LawSupportedIn (Icc (-B) B)) (k : z.LawSupportedIn (Icc (-B) B)) (θ : ℝ) :
    θ * rampDist₁ v a y z ≤ 2 * (θ * θ) * B + flagDist v (2 * B * a) y z := by
  have n := rampDist₁_nonneg v a y z
  have l := (rampDist₁_le_dist v a y z).trans (dist_le_of_lawSupportedIn h k)
  have f := flagDist_nonneg v (2 * B * a) y z
  have w : 0 ≤ B := by linarith
  obtain s | s := le_or_gt θ 0
  · nlinarith [mul_nonneg (mul_self_nonneg θ) w, mul_nonneg (neg_nonneg.2 s) n]
  obtain t | t := le_or_gt 1 θ
  · nlinarith [mul_le_mul_of_nonneg_left l s.le, mul_nonneg (mul_nonneg s.le (sub_nonneg.2 t)) w]
  obtain rfl | w := w.eq_or_lt
  · nlinarith [mul_le_mul_of_nonneg_left l s.le]
  have p : 0 < 2 * B * a := by positivity
  have o : 0 < (1 - θ) * B := mul_pos (sub_pos.2 t) w
  have e := le_dist_of_isLattice (r := θ * B) (isLattice_ramp_of_lawSupportedIn v q o (lawSupportedIn_clip₂ y o)) (isLattice_ramp_of_lawSupportedIn v q o (lawSupportedIn_clip₂ z o)) p
    (by positivity) (le_of_eq (by field_simp; ring))
  have d := (e.trans (dist_ramp_ramp_le_dist_hat ..)).trans (?_ : _ ≤ flagDist v (2 * B * a) y z)
  · have c := rampDist₁_eq v q o (lawSupportedIn_clip₂ y o) (lawSupportedIn_clip₂ z o)
    have i {y : L.SubspaceFlag} (h : y.LawSupportedIn (Icc (-B) B)) := (rampDist₁_le_dist v a _ y).trans (dist_clip_self_le_sub h o.le (by nlinarith))
    have j := rampDist₁_triangle v a y (RampLaws.clip y ((1 - θ) * B)) z
    have j' := rampDist₁_triangle v a (RampLaws.clip y ((1 - θ) * B)) (RampLaws.clip z ((1 - θ) * B)) z
    rw [rampDist₁_comm v a y (RampLaws.clip ..)] at j
    replace d : θ * rampDist₁ v a (RampLaws.clip y ((1 - θ) * B)) (RampLaws.clip z ((1 - θ) * B)) ≤ flagDist v (2 * B * a) y z :=
      le_of_eq_of_le (by rw [c]; field_simp) d
    have : rampDist₁ v a y z ≤ 2 * θ * B + rampDist₁ v a (RampLaws.clip y ((1 - θ) * B)) (RampLaws.clip z ((1 - θ) * B)) := by linarith [i h, i k]
    linarith [mul_le_mul_of_nonneg_left this s.le]
  · simp only [g.flagDist_eq p, GaussianFoundations.Flag.map_comp]
    exact RampLaws.dist_truncation_le₃ (hat v (2 * B * a) y) (hat v (2 * B * a) z)

attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
theorem Site.d1_red {S : Sites D} (ω : Site S) {Δ : ℝ} (p : 0 < Δ) (y z : GaussianFoundations.Flag (L.Sub Unit)) :
    dist₁ (GaussianFoundations.Flag.map y (ω.red Δ)) (GaussianFoundations.Flag.map z (ω.red Δ)) = flagDist ω.v (Δ * ω.ord) y z := by
  obtain ⟨e, i, r⟩ := ω.exists_toLoc p
  have s (y : GaussianFoundations.Flag (L.Sub Unit)) : (GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y (ω.red Δ)) e) = y.map (redMap ω.v (Δ * ω.ord)) := GaussianFoundations.Flag.ext fun t =>
    (GaussianFoundations.Flag.map_apply _ _ t).trans ((congrArg e (GaussianFoundations.Flag.map_apply y _ t)).trans (r _))
  rw [← i.dist, s, s]
  exact (ω.regular.flagDist_eq (mul_pos p ω.ord_pos) y z).symm

end

attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
open GaussianFoundations.Motives (flagDist rampDist₁ markOrder loads) in
theorem dist1_av (S : Sites D) (h : Marks D m) (h' : Marks D m') (k : Marks D b) (cap : ∀ᵐ ω ∂allPlaces D, (m ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω))))
    (cap' : ∀ᵐ ω ∂allPlaces D, (m' ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω)))) :
    dist₁ (av D m) (av D m') ≤ 100 * √((∫ ω, b ω ∂allPlaces D) * ∫ ω : Site S,
      dist₁ (GaussianFoundations.Flag.map (m ω.x) (ω.red (2 * b ω.x))) (GaussianFoundations.Flag.map (m' ω.x) (ω.red (2 * b ω.x)))) := by
  classical
  obtain ⟨T, z⟩ := h.supp
  obtain ⟨T', z'⟩ := h'.supp
  let G (ω : PrimePlace L) := flagDist ω.2 (2 * b ω * D.ord ω.1 ω.2) (m ω) (m' ω)
  have nG (ω) : 0 ≤ G ω := GaussianFoundations.Motives.flagDist_nonneg ..
  have o : Measurable fun ω : PrimePlace L => D.ord ω.1 ω.2 :=
    measurable_from_prod_countable_right fun p => GaussianFoundations.Places.measurable_order (D.div p)
  have iG : Integrable G (allPlaces D) := (h.map₂ h' (fun y z => dist y z) (by simp)).integrable.mono'
    ((k.marks.prod (h.marks.prod h'.marks)).measurable (fun x ω => flagDist ω.2 (2 * x.1 * D.ord ω.1 ω.2) x.2.1 x.2.2) fun x =>
      GaussianFoundations.Motives.measurable_flagDist _ _ measurable_snd (o.const_mul _)).aestronglyMeasurable
    (.of_forall fun ω => (Real.norm_of_nonneg (nG ω)).trans_le (GaussianFoundations.Motives.flagDist_le_dist ..))
  have l : ∀ᵐ ω ∂allPlaces D, dist (m ω) (m' ω) ≤ 2 * b ω :=
    (cap.and cap').mono fun ω c => dist_le_of_lawSupportedIn (inCap_iff_val.1 c.1) (inCap_iff_val.1 c.2)
  have nb : ∀ᵐ ω ∂allPlaces D, 0 ≤ b ω := l.mono fun ω c => by linarith [dist_nonneg (x := (m ω)) (y := (m' ω))]
  have e : ∫ ω : Site S, dist₁ (GaussianFoundations.Flag.map (m ω.x) (ω.red (2 * b ω.x))) (GaussianFoundations.Flag.map (m' ω.x) (ω.red (2 * b ω.x))) = ∫ ω, G ω ∂allPlaces D := by
    rw [← Site.integral_x (S := S)]
    refine integral_congr_ae ((Site.measurePreserving_x.quasiMeasurePreserving.ae l).mono fun ω c => ?_)
    obtain p | p := lt_or_ge 0 (2 * b ω.x)
    · exact ω.d1_red p ..
    · have q : m ω.x = m' ω.x := (dist_le_zero.1 (c.trans p))
      simp only [G, q, d1_self, GaussianFoundations.Motives.flagDist_self]
  have a := GaussianFoundations.Motives.dist_average_le (h.avg (T ∪ T')) (h'.avg (T ∪ T')).marks
  rw [← av_eq_average₂ h fun ω n => z ω fun c => n (Finset.mem_union_left _ c), ← av_eq_average₂ h' fun ω n => z' ω fun c => n (Finset.mem_union_right _ c)] at a
  have key (θ : ℝ) : θ * ∫ ω, rampDist₁ ω.2 (markOrder D (unitLoads (T ∪ T')) 1 ω) (m ω) (m' ω) ∂loads D (unitLoads (T ∪ T')) ≤
      2 * (θ * θ) * ∫ ω, b ω ∂allPlaces D + ∫ ω, G ω ∂allPlaces D := by
    have i := (k.integrable.const_mul (2 * (θ * θ))).fun_add iG
    have r : loads D (unitLoads (T ∪ T')) ≤ allPlaces D := loads_unitLoads D _ ▸ Measure.restrict_le_self
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (k.integrable.const_mul _) iG]
    refine (integral_mono_ae (((h.avg (T ∪ T')).marks.integrable_rampDist₁ (h'.avg (T ∪ T')).marks
      (GaussianFoundations.Motives.measurable_markOrder 1)).const_mul θ) (i.mono_measure r) ?_).trans (integral_mono_measure r
        (nb.mono fun ω c => add_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_self_nonneg θ)) c) (nG ω)) i)
    refine GaussianFoundations.Motives.ae_loads.2 fun p w => ((ae_allPlaces D).1 (S.conull.and (cap.and cap')) p).mono fun v c => ?_
    have u : unitLoads (T ∪ T') p = 1 := by
      by_cases x : p ∈ T ∪ T'
      · exact Finsupp.indicator_of_mem x _
      · exact absurd (Finsupp.indicator_of_notMem x _) w.ne'
    have g := S.liesOver c.1
    simpa only [markOrder, u, one_mul] using mul_rampDist₁_le g.regular g.pos (inCap_iff_val.1 c.2.1) (inCap_iff_val.1 c.2.2) θ
  rw [e]
  refine a.trans ?_
  have n := mul_nonneg (integral_nonneg_of_ae nb) (integral_nonneg (μ := allPlaces D) nG)
  generalize ∫ ω, b ω ∂allPlaces D = I, ∫ ω, G ω ∂allPlaces D = J,
    ∫ ω, rampDist₁ ω.2 (markOrder D (unitLoads (T ∪ T')) 1 ω) (m ω) (m' ω) ∂loads D (unitLoads (T ∪ T')) = X at key n ⊢
  have d := discrim_le_zero (a := 2 * I) (b := -X) (c := J) fun θ => by linarith [key θ]
  rw [discrim] at d
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt n]; linarith) (by positivity)

end ShtukaTheory.ModelOverPrimes
