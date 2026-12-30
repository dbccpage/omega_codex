import Gln.GaussianModel.RankTwo.Arithmetic.PositionBoxes
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Basic

noncomputable section
namespace RankTwoForms.Arithmetic.Sampling
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory Set

variable {η m m' R t : ℝ} {P : LogLeg} {p : RayPrime} {M : ℕ}

def cubeAt (η : ℝ) (u : Fin datum.d → ℝ) : Set (Fin datum.d → ℝ) := {x | ∀ i, x i ∈ Ico (u i) (u i + η)}

open Classical in
def primesAt (η : ℝ) (P : LogLeg) : Finset RayPrime := {p ∈ primesIn η P.1 | p.leg.log.2.1 ∈ cubeAt η P.2.1 ∧ p.cls = P.2.2}

theorem mem_primesAt : p ∈ primesAt η P ↔ Real.log p ∈ Ico P.1 (P.1 + η) ∧ p.leg.log.2.1 ∈ cubeAt η P.2.1 ∧ p.cls = P.2.2 := by
  simp only [primesAt, Finset.mem_filter, mem_primesIn]

theorem primesAt_subset : primesAt η P ⊆ primesIn η P.1 := fun _ m => mem_primesIn.2 (mem_primesAt.1 m).1

theorem norm_le_of_mem (m : p ∈ primesAt η P) : ‖P - p.leg.log‖ ≤ η :=
  have key {x a : ℝ} (m : x ∈ Ico a (a + η)) : ‖a - x‖ ≤ η := abs_le.2 (by constructor <;> linarith [m.1, m.2])
  have h := mem_primesAt.1 m
  have n := (norm_nonneg _).trans (key h.1)
  max_le (key h.1) (max_le ((pi_norm_le_iff_of_nonneg n).2 fun i => key (h.2.1 i)) (by simpa [← h.2.2]))

theorem cls_eq_iff {c : RayClass} : p.cls = c.lift ↔ p.frob.2.2 = c := cls_eq_lift p ▸ (Function.LeftInverse.injective rayClass_lift).eq_iff

open Classical in
theorem sum_classes {A : Type*} [AddCommMonoid A] (f : RayPrime → A) (u) :
    ∑ c : RayClass, ∑ p ∈ primesAt η (t, u, c.lift), f p = ∑ p ∈ primesIn η t with p.leg.log.2.1 ∈ cubeAt η u, f p :=
  .trans (Finset.sum_congr rfl fun c _ => by congr 1; ext; simp only [mem_primesAt, cls_eq_iff, Finset.mem_filter, mem_primesIn, and_assoc])
    (Finset.sum_fiberwise _ (·.frob.2.2) f)

def corner (t : ℝ) (j : Fin M × (Fin datum.d → Fin M)) (c : RayClass) : LogLeg := (t + j.1 / M, fun i => -2⁻¹ + j.2 i / M, c.lift)

theorem step_subset (j : Fin M) : t ≤ t + j / M ∧ t + j / M + (M : ℝ)⁻¹ ≤ t + 1 := ⟨le_add_of_nonneg_right (by positivity), by
  grw [add_assoc, ← one_div, ← add_div, div_le_one_of_le₀ (mod_cast j.2) M.cast_nonneg]⟩

theorem primesAt_corner (j : Fin M × _) (c) : primesAt (M : ℝ)⁻¹ (corner t j c) ⊆ primesIn 1 t := fun _ m =>
  mem_primesIn.2 (Ico_subset_Ico (step_subset j.1).1 (step_subset j.1).2 (mem_primesAt.1 m).1)

theorem sum_tiles {A : Type*} [AddCommMonoid A] (pos : 0 < M) (f : RayPrime → A) (t : ℝ) :
    ∑ j : Fin M × _, ∑ c, ∑ p ∈ primesAt (M : ℝ)⁻¹ (corner t j c), f p = ∑ p ∈ primesIn 1 t, f p := by
  classical
  have q : (0 : ℝ) < M := mod_cast pos
  have iff {x a : ℝ} (j : Fin M) : x ∈ Ico (a + j / M) (a + j / M + (M : ℝ)⁻¹) ↔ ⌊(x - a) * M⌋ = j := by
    rw [Int.floor_eq_iff, ← div_le_iff₀ q, ← lt_div_iff₀ q]; simp only [mem_Ico, Int.cast_natCast]; grind
  have ex {x a : ℝ} (m : x ∈ Ico a (a + 1)) : ∃ j : Fin M, ⌊(x - a) * M⌋ = j :=
    have n : 0 ≤ (x - a) * M := by nlinarith [m.1]
    ⟨⟨_, (Nat.floor_lt n).2 (by nlinarith [m.2])⟩, (Int.natCast_floor_eq_floor n).symm⟩
  simp only [corner, sum_classes]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ((Finset.biUnion_subset.2 fun j _ p m => mem_primesIn.2 <|
      Ico_subset_Ico (step_subset j.1).1 (step_subset j.1).2 (mem_primesIn.1 (Finset.mem_filter.1 m).1)).antisymm fun p m => ?_) fun _ _ => rfl
    obtain ⟨a, e⟩ := ex (mem_primesIn.1 m)
    choose b h using fun i => ex (x := p.leg.log.2.1 i) (a := -2⁻¹) (Ico_subset_Ico_right (by norm_num) (datum.turn_mem p.out i))
    exact Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_univ _, Finset.mem_filter.2 ⟨mem_primesIn.2 ((iff a).2 e), fun i => (iff (b i)).2 (h i)⟩⟩
  refine fun j _ k _ n => Finset.disjoint_left.2 fun p a b => n ?_
  simp only [Finset.mem_filter, mem_primesIn, cubeAt, mem_ofPred, iff] at a b
  ext i
  exacts [mod_cast a.1.symm.trans b.1, mod_cast (a.2 i).symm.trans (b.2 i)]

variable {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Integers.Theta L) {g : RayPrime → ℝ}

def windowOn (s : Finset RayPrime) : Measure (PrimePlace L) := ∑ p ∈ s, ENNReal.ofReal (Real.log p / p) • (placesOver Θ.primes p).map (Prod.mk p)

theorem windowOn_apply (s S) : windowOn Θ s S = ∑ p ∈ s, .ofReal (Real.log p / p) * placesOver Θ.primes p {v | (p, v) ∈ S} := by
  simp only [windowOn, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]; rfl

instance (s) : IsFiniteMeasure (windowOn Θ s) := ⟨by simp [windowOn_apply]⟩

theorem windowOn_mono {s} {S S' : Set (PrimePlace L)} (h : ∀ x ∈ S, x.1 ∈ s → x ∈ S') : windowOn Θ s S ≤ windowOn Θ s S' := by
  rw [windowOn_apply, windowOn_apply]; exact Finset.sum_le_sum fun p l => mul_le_mul' le_rfl (measure_mono fun v m => h _ m l)

theorem windowOn_le {s ℓ} (h : s ⊆ primesIn ℓ t) (S) : windowOn Θ s S ≤ window Θ.primes ℓ t S := by
  rw [windowOn_apply, window_apply]; exact Finset.sum_le_sum_of_subset h

def Fits (g : RayPrime → ℝ) (m R t : ℝ) (M : ℕ) (B : Set (LogLeg × PrimePlace L)) (ξ : LogLeg) : Prop := ∃ j : Fin M × _,
  m * (M : ℝ)⁻¹ ^ (datum.d + 1) + R * ∑ c, (windowOn Θ (primesAt (M : ℝ)⁻¹ (corner t j c))).real {x | (corner t j c + ξ, x) ∈ B} ≤
    ∑ c, ∑ p ∈ primesAt (M : ℝ)⁻¹ (corner t j c), g p

theorem mul_volume_le (h : 0 < M) (pos : 0 < R) (big : m' ≤ ∑ p ∈ primesIn 1 t, g p) (B : Set (LogLeg × PrimePlace L)) :
    .ofReal ((m' - m) / R) * volume {ξ | Metric.closedBall ξ (M : ℝ)⁻¹ ⊆ box ∧ ¬Fits Θ g m R t M B ξ} ≤ legs Θ 1 t B := by
  obtain ⟨H, sub, meas, e⟩ := exists_measurable_superset (volume.prod (window Θ.primes 1 t)) (B ∩ {y | y.1 - y.2.1.leg.log ∈ box})
  let μ (j : Fin M × _) c := windowOn Θ (primesAt (M : ℝ)⁻¹ (corner t j c))
  let f (j c ξ) := μ j c (Prod.mk (corner t j c + ξ) ⁻¹' H)
  have mf j c : Measurable (f j c) := (measurable_measure_prodMk_left meas).comp (measurable_const_add _)
  have eq : ∫⁻ ξ, ∑ j : _ × _, f j.1 j.2 ξ = volume.prod (window Θ.primes 1 t) H := by
    rw [lintegral_finsetSum _ fun j _ => mf _ _,
      Finset.sum_congr rfl fun (j : _ × _) _ => lintegral_add_left_eq_self (fun σ => μ j.1 j.2 (Prod.mk σ ⁻¹' H)) (corner t j.1 j.2),
      ← lintegral_finsetSum _ fun _ _ => measurable_measure_prodMk_left meas, Measure.prod_apply meas]
    simp only [μ, windowOn_apply, window_apply, Fintype.sum_prod_type (α₂ := RayClass), sum_tiles h]
  refine le_trans ?_ ((eq.trans e).trans_le (Measure.le_restrict_apply ..))
  refine le_trans ?_ (mul_meas_ge_le_lintegral (Finset.measurable_sum _ fun j _ => mf _ _) (.ofReal ((m' - m) / R)))
  refine mul_le_mul' le_rfl (measure_mono fun ξ ⟨i, k⟩ => ENNReal.ofReal_le_of_le_toReal ((div_le_iff₀' pos).2 ?_))
  have := Finset.sum_le_sum (s := .univ) (f := fun j => ∑ c, ∑ p ∈ primesAt (M : ℝ)⁻¹ (corner t j c), g p)
    (g := fun j => m * (M : ℝ)⁻¹ ^ (datum.d + 1) + R * ∑ c, (f j c ξ).toReal) fun j _ => by
      refine (le_of_not_ge (not_exists.1 k j)).trans ?_
      gcongr
      exact ENNReal.toReal_mono (measure_ne_top _ _) (windowOn_mono Θ fun x m l => sub ⟨m, i (by
        rw [mem_closedBall_iff_norm, sub_right_comm, add_sub_cancel_right]; exact norm_le_of_mem l)⟩)
  have one : ∑ _ : Fin M × (Fin datum.d → Fin M), (M : ℝ)⁻¹ ^ (datum.d + 1) = 1 := by simp [← pow_succ', h.ne']
  simp only [sum_tiles h, Finset.sum_add_distrib, ← Finset.mul_sum, one] at this
  rw [ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, Fintype.sum_prod_type]
  linarith

theorem ae_interior : ∀ᵐ ξ, ξ ∈ box → box ∈ 𝓝 ξ := by
  have key {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
      {s : Set E} (c : Convex ℝ s) : ∀ᵐ x ∂μ, x ∈ s → s ∈ 𝓝 x := (measure_eq_zero_iff_ae_notMem.1 (c.addHaar_frontier μ)).mono fun _ n m =>
    mem_interior_iff_mem_nhds.1 (by_contra fun k => n ⟨subset_closure m, k⟩)
  rw [box_eq]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (key volume (convex_Icc (0 : ℝ) 2)),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (key volume (convex_closedBall (0 : Fin datum.d → ℝ) 4⁻¹)))] with ξ a b m
  exact prod_mem_nhds (a m.1) (prod_mem_nhds (b m.2.1) (mem_nhds_discrete.2 m.2.2))

theorem exists_fits {t : ℕ → ℝ} (pos : 0 < R) (lt : m < m') (big : ∀ᶠ n in atTop, m' ≤ ∑ p ∈ primesIn 1 (t n), g p) {ε} (e : 0 < ε) :
    ∃ δ > 0, ∀ B : ℕ → Set _, (∀ᶠ n in atTop, legs Θ 1 (t n) (B n) ≤ δ) →
      volume {ξ ∈ box | ¬(ξ.1 ∈ Ioo 0 2 ∧ ∃ᶠ M in atTop, ∃ᶠ n in atTop, Fits Θ g m R (t n) M (B n) ξ)} ≤ ε := by
  have c : ENNReal.ofReal ((m' - m) / R) ≠ 0 := by have := sub_pos.2 lt; positivity
  refine ⟨_, ENNReal.mul_pos c e.ne', fun B small => ?_⟩
  have key := measure_eventually_le ((eventually_gt_atTop 0).mono fun M p => measure_eventually_le ((big.and small).mono fun n h =>
    (ENNReal.mul_le_mul_iff_right c ENNReal.ofReal_ne_top).1 ((mul_volume_le Θ p pos h.1 (B n)).trans h.2)))
  refine le_trans (measure_mono_ae ?_) key
  filter_upwards [ae_interior] with ξ n ⟨i, no⟩
  have l := mem_interior_iff_mem_nhds.2 (n i)
  rw [box, interior_prod_eq, interior_Icc] at l
  simp only [not_and, not_frequently] at no
  change ∀ᶠ _ in _, _
  filter_upwards [no l.1, tendsto_inv_atTop_nhds_zero_nat.eventually (eventually_closedBall_subset (n i))] with M k l using k.mono fun _ => .intro l

end RankTwoForms.Arithmetic.Sampling
