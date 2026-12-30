import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Main

noncomputable section
namespace QuaternionForms.Walls.Product
open Set Filter Topology MeasureTheory Brackets
open scoped ENNReal
set_option linter.unusedSectionVars false

def meanOfMin (a b t : ℝ) : ℝ := ∫ u in 0..1, min t (a + (b - a) * u)

theorem integral_min_eq_mul_meanOfMin (a b t : ℝ) : ∫ s in a..b, min t s = (b - a) * meanOfMin a b t := by
  simpa [meanOfMin] using (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (min t) (b - a) a).symm

theorem concaveOn_meanOfMin (a b : ℝ) : ConcaveOn ℝ univ (meanOfMin a b) := by
  unfold meanOfMin
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact integral_concaveOn_of_integrand_ae convex_univ (.of_forall fun u => (concaveOn_id convex_univ).inf (concaveOn_const _ convex_univ))
    fun t _ => Continuous.integrableOn_Ioc (by fun_prop)

theorem abs_min_sub_meanOfMin_le (a b t : ℝ) : |min t a - meanOfMin a b t| ≤ |b - a| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := |b - a|)
    (f := fun u => min t a - min t (a + (b - a) * u)) fun u m => (abs_min_sub_min_le_max ..).trans <| by
      simpa [abs_of_pos (show 0 < u by simpa using m.1)] using mul_le_of_le_one_right (abs_nonneg (b - a)) (show u ≤ 1 by simpa using m.2)
  rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) ..)] at this
  simpa [meanOfMin] using this

theorem integral_min {a b t : ℝ} (l : a ≤ t) (m : t ≤ b) : ∫ s in a..b, min t s = -t ^ 2 / 2 + (b * t + -a ^ 2 / 2) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t) (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..),
    intervalIntegral.integral_congr (a := a) (g := fun s => s) fun s h => min_eq_right (uIcc_of_le l ▸ h).2,
    intervalIntegral.integral_congr (b := b) (g := fun _ => t) fun s h => min_eq_left (uIcc_of_le m ▸ h).1]
  simp; ring

variable {X κ α : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] (H : Set (X → ℝ≥0∞))

def inner (K : Set X) : Set X := {x | K ∈ boxes H x}

structure Inside (K : Set X) (φ : X → ℝ) : Prop where
  compact : IsCompact K
  continuous : Continuous φ
  box : tsupport φ ⊆ inner H K

variable {H} {d : ℕ} {μ : Multiset (X → ℝ) → Measure X} {K : Set X} {φ f g h : X → ℝ} {c : Multiset (X → ℝ)} {s : ℝ}

theorem isOpen_inner : IsOpen (inner H K) := isRegion_interior.isOpen

theorem Inside.testOn (t : Inside H K φ) : TestOn (inner H K) φ :=
  ⟨.of_continuous t.continuous (t.compact.of_isClosed_subset (isClosed_tsupport _) fun _ m => mem_of_mem_boxes (t.box m)), t.box⟩

theorem inner_subset (a : ∀ f ∈ c, PolyhedralLimitOn H f K) : inner H K ⊆ concaveSet H c := fun _ m f n => ⟨K, m, a f n⟩

theorem concOn_real {Φ : ℝ → ℝ} (k : IsCompact K) (a : AffineOn H h K) (p : ConcaveOn ℝ univ Φ) : PolyhedralLimitOn H (fun x => Φ (h x)) K :=
  concOn_comp (t := fun _ : Unit => h) (Φ := fun y => Φ (y ())) k (fun _ => a) isOpen_univ
    (p.comp_linearMap (LinearMap.proj () : (Unit → ℝ) →ₗ[ℝ] ℝ)) (by simp)

theorem concOn_sq (k : IsCompact K) (a : AffineOn H h K) : PolyhedralLimitOn H (fun x => -h x ^ 2 / 2) K :=
  ((concOn_real k a (Even.convexOn_pow even_two).neg).const_mul (r := 2⁻¹) (by simp)).congr fun x _ => by simp; ring

theorem concOn_wall (a : AffineOn H h K) (s : ℝ) : PolyhedralLimitOn H (fun x => min (h x) s) K := a.concOn.min affineOn_const.concOn

variable (W : IsWalls H d μ)
include W

theorem null_affine : μ (f ::ₘ c) {x | AffineAt H f x} = 0 := by
  have z : μ (0 ::ₘ c) = 0 := by simpa [affineAt_const.concaveAt, Pi.zero_def] using W.wall (fun _ => 1) c
  have := W.add (f := f) (g := -f) (c := c) (isRegion_affineAt (H := H) (f := f)).isOpen.measurableSet
    fun x a => ⟨AffineAt.concaveAt a, (AffineAt.neg a).concaveAt⟩
  rw [add_neg_cancel, z] at this
  exact (add_eq_zero.1 this.symm).1

theorem restrict_affine (a : PolyhedralLimitOn H f K) (b : AffineOn H h K) (e : ∀ x ∈ K, g x = f x + h x) :
    (μ (g ::ₘ c)).restrict (inner H K) = (μ (f ::ₘ c)).restrict (inner H K) := by
  ext S m
  have n := m.inter (isOpen_inner (H := H) (K := K)).measurableSet
  have z : μ (h ::ₘ c) (S ∩ inner H K) = 0 := measure_mono_null (fun x m => by exact ⟨K, m.2, b⟩) (null_affine W)
  rw [Measure.restrict_apply m, Measure.restrict_apply m, W.congr (g := f + h) n fun x m => mem_of_superset m.2 e,
    W.add n fun x m => ⟨⟨K, m.2, a⟩, K, m.2, b.concOn⟩, z, add_zero]

theorem restrict_family {f g : κ → X → ℝ} (e : ∀ i, PolyhedralLimitOn H (f i) K ∧ ∃ h, AffineOn H h K ∧ ∀ x ∈ K, g i x = f i x + h x) (m : Multiset κ) (c) :
    (μ (m.map g + c)).restrict (inner H K) = (μ (m.map f + c)).restrict (inner H K) := by
  induction m using Multiset.induction generalizing c with
  | empty => rfl
  | cons i m ih =>
    obtain ⟨a, h, b, e⟩ := e i
    simpa [restrict_affine W a b e] using ih (f i ::ₘ c)

theorem ae_wall (a : AffineOn H h K) (s : ℝ) (c) : ∀ᵐ x ∂μ ((fun x => min (h x) s) ::ₘ c), x ∈ inner H K → h x = s := by
  have n := (isOpen_inner (H := H) (K := K)).measurableSet
  have key {f l} (b : AffineOn H f K) (k : AffineOn H l K) (e : ∀ x ∈ K, min (h x) s = min (f x) 0 + l x) :
      ∀ᵐ x ∂μ ((fun x => min (h x) s) ::ₘ c), x ∈ inner H K → f x ≤ 0 := by
    rw [← ae_restrict_iff' n, restrict_affine W (concOn_wall b 0) k e, ae_restrict_iff' n]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (W.wall f c)] with x p m
    exact not_lt.1 fun l => p ⟨⟨K, m, b.concOn⟩, l⟩
  filter_upwards [key (a.add (affineOn_const (r := -s))) (affineOn_const (r := s)) (by grind),
    key ((a.const_mul (r := -1)).add (affineOn_const (r := s))) a (by grind)] with x p q m
  linarith [p m, q m]

theorem pair_wall_eq_zero (t : Inside H K φ) (a : AffineOn H h K) (n : s ∉ h '' K) : pair μ φ ((fun x => min (h x) s) ::ₘ c) = 0 :=
  integral_eq_zero_of_ae <| (ae_wall W a s c).mono fun x e =>
    image_eq_zero_of_notMem_tsupport fun m => n ⟨x, mem_of_mem_boxes (t.box m), e (t.box m)⟩

variable (t : Inside H K φ) (k : ∀ f ∈ c, PolyhedralLimitOn H f K)
include t k

theorem tendsto_family [Fintype κ] {l : Filter α} [l.IsCountablyGenerated] {f : α → κ → X → ℝ} {g : κ → X → ℝ} {δ : α → ℝ}
    (a : ∀ n i, PolyhedralLimitOn H (f n i) K) (z : Tendsto δ l (𝓝 0)) (e : ∀ n i, ∀ x ∈ K, |g i x - f n i x| ≤ δ n) :
    Tendsto (fun n => pair μ φ (Finset.univ.val.map (f n) + c)) l (𝓝 (pair μ φ (Finset.univ.val.map g + c))) :=
  tendsto_iff_seq_tendsto.2 fun u v => W.tendsto (fun n => a (u n))
    (fun i => Metric.tendstoUniformlyOn_iff.2 fun _ p => ((z.comp v).eventually_lt_const p).mono fun _ l x m => (e _ i x m).trans_lt l)
    t.continuous t.testOn.test.compact fun _ m => ⟨t.box m, inner_subset k (t.box m)⟩

theorem tendsto_pair {l : Filter α} [l.IsCountablyGenerated] {f : α → X → ℝ} {δ : α → ℝ}
    (a : ∀ n, PolyhedralLimitOn H (f n) K) (z : Tendsto δ l (𝓝 0)) (e : ∀ n, ∀ x ∈ K, |g x - f n x| ≤ δ n) :
    Tendsto (fun n => pair μ φ (f n ::ₘ c)) l (𝓝 (pair μ φ (g ::ₘ c))) := by
  simpa using tendsto_family W t k (f := fun n (_ : Unit) => f n) (g := fun _ => g) (fun n _ => a n) z fun n _ => e n

theorem continuous_walls [Fintype κ] {h : κ → X → ℝ} (a : ∀ i, AffineOn H (h i) K) :
    Continuous fun s : κ → ℝ => pair μ φ ((Finset.univ.val.map fun i x => min (h i x) (s i)) + c) :=
  continuous_iff_continuousAt.2 fun s => tendsto_family W t k (δ := fun u => dist s u) (fun _ i => concOn_wall (a i) _)
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)) fun u i x _ =>
      (abs_min_sub_min_le_max ..).trans (by simpa [Real.dist_eq] using dist_le_pi_dist s u i)

theorem integrable_walls [Fintype κ] {h : κ → X → ℝ} (a : ∀ i, AffineOn H (h i) K) :
    Integrable fun s : κ → ℝ => pair μ φ ((Finset.univ.val.map fun i x => min (h i x) (s i)) + c) := by
  refine (continuous_walls W t k a).integrable_of_hasCompactSupport <|
    .intro (isCompact_univ_pi fun i => t.compact.image_of_continuousOn (a i).concOn.continuousOn) fun s n => ?_
  obtain ⟨i, n⟩ := not_forall.1 (mem_univ_pi.not.1 n)
  obtain ⟨m, e⟩ := Multiset.exists_cons_of_mem (Finset.mem_univ_val i)
  rw [e, Multiset.map_cons, Multiset.cons_add, pair_wall_eq_zero W t (a i) n]

theorem pair_sq (a : AffineOn H h K) : pair μ φ ((fun x => -h x ^ 2 / 2) ::ₘ c) = ∫ s, pair μ φ ((fun x => min (h x) s) ::ₘ c) := by
  have i := inner_subset k
  have C (r s) := concOn_real t.compact a (concaveOn_meanOfMin r s)
  have D (r s x) (m : x ∈ inner H K) : DiffAt H ((s - r) • fun x => meanOfMin r s (h x)) x := by
    have p := splits_zero (H := H) ⟨K, m, C r s⟩
    obtain l | l := le_total r s
    · exact ⟨_, p.smul (sub_nonneg.2 l)⟩
    · simpa only [← neg_smul, neg_sub] using DiffAt.neg ⟨_, p.smul (sub_nonneg.2 l)⟩
  let A (r s) := pair μ φ ((fun x => meanOfMin r s (h x)) ::ₘ c)
  have S (r s) : slot H μ ((s - r) • fun x => meanOfMin r s (h x)) φ c = -((s - r) * A r s) := by
    rw [slot_smul W i t.testOn fun x m => ⟨_, splits_zero ⟨K, m, C r s⟩⟩, slot_concave W i t.testOn fun x m => ⟨K, m, C r s⟩, mul_neg]
  have add (q r s) : (s - q) * A q s - (r - q) * A q r = (s - r) * A r s := by
    have e : ((r - q) • fun x => meanOfMin q r (h x)) + ((s - r) • fun x => meanOfMin r s (h x)) = (s - q) • fun x => meanOfMin q s (h x) := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← integral_min_eq_mul_meanOfMin]
      apply intervalIntegral.integral_add_adjacent_intervals <;> exact Continuous.intervalIntegrable (by fun_prop) ..
    have := slot_add W i t.testOn (D q r) (D r s)
    rw [e, S, S, S] at this
    linarith
  have der (q r) : HasDerivAt (fun s => (s - q) * A q s) (pair μ φ ((fun x => min (h x) r) ::ₘ c)) r := by
    have := tendsto_pair W t k (l := 𝓝 r) (δ := fun s => |s - r|) (C r) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
      fun s x _ => abs_min_sub_meanOfMin_le r s (h x)
    refine hasDerivAt_iff_tendsto_slope.2 ((this.mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun s n => ?_))
    rw [slope_def_field, add, mul_div_cancel_left₀ _ (sub_ne_zero.2 n)]
  have con : Continuous fun s => pair μ φ ((fun x => min (h x) s) ::ₘ c) := by
    simpa [Function.comp_def] using (continuous_walls W t k fun _ : Unit => a).comp (continuous_pi fun _ => continuous_id)
  obtain ⟨R, p, b⟩ := (t.compact.image_of_continuousOn a.concOn.continuousOn).isBounded.exists_pos_norm_lt
  simp only [Real.norm_eq_abs, abs_lt] at b
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -R) (b := R)
    (Function.support_subset_iff'.2 fun s n => pair_wall_eq_zero W t a fun m => n ⟨(b s m).1, (b s m).2.le⟩),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => der (-R) r) (con.intervalIntegrable ..), sub_self, zero_mul, sub_zero,
    ← pair_smul W (by linarith), pair_eq_setIntegral t.box, pair_eq_setIntegral t.box]
  congr 1
  refine (restrict_affine W (concOn_sq t.compact a) ((a.const_mul (r := R)).add (affineOn_const (r := -(-R) ^ 2 / 2))) fun x m => ?_).symm
  exact (integral_min_eq_mul_meanOfMin ..).symm.trans (integral_min (b _ ⟨x, m, rfl⟩).1.le (b _ ⟨x, m, rfl⟩).2.le)

theorem pair_squares_fin {n} {h : Fin n → X → ℝ} (a : ∀ i, AffineOn H (h i) K) : pair μ φ ((Finset.univ.val.map fun i x => -h i x ^ 2 / 2) + c) =
    ∫ s : Fin n → ℝ, pair μ φ ((Finset.univ.val.map fun i x => min (h i x) (s i)) + c) := by
  induction n generalizing c with
  | zero => simp [measureReal_def, volume_pi]
  | succ n ih =>
    have e (f : Fin (n + 1) → X → ℝ) : Finset.univ.val.map f + c = f 0 ::ₘ ((Finset.univ.val.map fun i : Fin n => f i.succ) + c) := by
      simp [← Multiset.cons_coe]
    have m := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← m.integral_comp', e, pair_sq W t _ (a 0)]
    · refine .trans (integral_congr_ae (.of_forall fun r => ?_)) (integral_prod _ (m.integrable_comp_of_integrable (integrable_walls W t k a))).symm
      have := ih (Multiset.forall_mem_cons.2 ⟨concOn_wall (a 0) r, k⟩) fun i => a i.succ
      simp only [Function.comp_def, e]
      simpa using this
    · simp only [Multiset.mem_add, Multiset.mem_map]
      rintro f (⟨i, -, rfl⟩ | m)
      exacts [concOn_sq t.compact (a _), k f m]

theorem pair_squares [Fintype κ] {h : κ → X → ℝ} (a : ∀ i, AffineOn H (h i) K) : pair μ φ ((Finset.univ.val.map fun i x => -h i x ^ 2 / 2) + c) =
    ∫ s : κ → ℝ, pair μ φ ((Finset.univ.val.map fun i x => min (h i x) (s i)) + c) := by
  have σ := (Fintype.equivFin κ).symm
  rw [← (volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ).integral_comp', ← Multiset.map_univ_val_equiv σ]
  simpa only [Multiset.map_map, Function.comp_def, MeasurableEquiv.piCongrLeft_apply_apply] using pair_squares_fin W t k fun i => a (σ i)

end QuaternionForms.Walls.Product
