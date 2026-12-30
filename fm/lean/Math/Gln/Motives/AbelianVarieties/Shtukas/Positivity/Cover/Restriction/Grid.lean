import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Restriction.CloseFlags
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Restriction.PeriodsAndPlaces
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Restrict
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Finset
open AbelianMotives (Z kappa logPrime QGroup)
open ShtukaTheory.Scaling (step tail prim Slot Indep gap_le_sum)

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p q : Nat.Primes} {N : OpenNormalSubgroup GalQ} {S : Stage X k p N}
  {ε ρ r ξ Δ H : ℝ} {Ω : Type} [Finite Ω] [Nonempty Ω] (M : StageLattice S Ω)

theorem rk_sp₂ (x : S.Pl q) (Δ Y) : GaussianFoundations.rk (M.sp x Δ Y) = GaussianFoundations.rk Y := (M.grade x Δ).rk_eq Y

theorem exc_sp_le (x : S.Pl q) (Δ Y Y') : GaussianFoundations.exc (M.sp x Δ Y) (M.sp x Δ Y') ≤ GaussianFoundations.exc Y Y' :=
  (M.grade x Δ).exc_map_map_le Y Y'

theorem left_kf (h U w) : M.Left (M.kf h U w) := M.left_inf (M.left_ker ..) (M.left_fil _)

theorem sp_sup_right (x : S.Pl q) (Δ) {T} (h : M.Left T) (Y) :
    M.sp x Δ (T ⊔ M.right Y) = M.sp x Δ T ⊔ M.rightAt x Δ ((𝒲.red (S.pl x) Δ).sub Y) := by
  have le : M.sp x Δ T ⊔ M.sp x Δ (M.right Y) ≤ _ := (M.sp x Δ).monotone.le_map_sup T (M.right Y)
  rw [M.right_stability] at le
  have a := (FiniteCoverTheory.Flags.excess_eq_rank_sup_sub T (M.right Y)).symm.trans (GaussianFoundations.excess_eq_rank_sub_rank_inf₂ ..)
  have b := (FiniteCoverTheory.Flags.excess_eq_rank_sup_sub (M.sp x Δ T) (M.sp x Δ (M.right Y))).symm.trans (GaussianFoundations.excess_eq_rank_sub_rank_inf₂ ..)
  rw [M.indep h] at a
  have c : GaussianFoundations.rk ((𝒲.red (S.pl x) Δ).sub Y) = GaussianFoundations.rk Y := ((𝒲.red _ Δ).grade Ω).rk_eq Y
  rw [rk_sp₂, M.right_stability, M.indepAt x Δ h, rk_sp₂, c] at b
  refine (dist_le_zero.1 ?_).symm
  rw [GaussianFoundations.dist_of_le le, rk_sp₂]
  linarith

def loss (Δ : ℝ) (Y Y' : M.V) (x : S.Pl q) : ℝ := GaussianFoundations.rk (M.sp x Δ Y ⊓ M.sp x Δ Y') - GaussianFoundations.rk (Y ⊓ Y')

theorem measurable_loss (Δ Y Y') : Measurable (loss (q := q) M Δ Y Y') := (M.measurable ..).sub_const _

theorem exc_sp_eq_sub (x : S.Pl q) (Δ Y Y') : GaussianFoundations.exc (M.sp x Δ Y) (M.sp x Δ Y') = GaussianFoundations.exc Y Y' - loss M Δ Y Y' x := by
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, rk_sp₂, loss]; ring

variable (S) in
structure Grid (ε ρ r ξ : ℝ) where
  (m n : ℕ)
  (a h h₂ η : ℝ)
  A : Fin n → Set (Z S.L.G)
  ε0 : 0 < ε
  ε1 : ε ≤ 1 / 2
  h0 : 0 < h
  a0 : 0 < a
  a_le : a ≤ ε
  ma : m * a = 1 - ε
  hP : h * logPrime p = (1 - ε) * a
  h_le : h ≤ h₂
  r_le : r ≤ ρ
  hη : η ∈ Set.Ioc 0 1
  thin : h₂ ≤ (η * ρ) ^ (k + 1) * ρ ^ (k + 1)
  error : m * (n * η * S.L.unit * h₂) ≤ ε / 2
  measurable (i) : MeasurableSet (A i)
  pos (i) : kappa S.L.G (A i) ≠ 0
  sub (i) : A i ⊆ S.L.period p ξ
  small (i) : ∀ z ∈ A i, A i ⊆ S.L.thick r {z}
  disjoint : Pairwise fun i j => Disjoint (A i) (A j)
  most : (kappa S.L.G).real (S.L.period p ξ \ ⋃ i, A i) ≤ ε * logPrime p

namespace Grid
variable (G : Grid S ε ρ r ξ) {t : ℕ} {K : M.V}

def w (t : ℕ) : ℝ := ε + t * G.a

theorem w_succ (t) : G.w (t + 1) = G.w t + G.a := by simp [w]; ring

theorem w_mem (h : t ≤ G.m) : G.w t ∈ Set.Icc ε 1 := by
  have := G.a0
  have : t * G.a ≤ G.m * G.a := by gcongr
  exact ⟨le_add_of_nonneg_right (by positivity), by rw [w]; linarith [G.ma]⟩

theorem w_unit (h : t ≤ G.m) : G.w t ∈ Set.Icc 0 1 := ⟨G.ε0.le.trans (G.w_mem h).1, (G.w_mem h).2⟩

theorem hP_le : G.h * logPrime p ≤ G.a := by nlinarith [G.hP, G.a0, G.ε0]

theorem h_le_a : G.h ≤ 2 * G.a := by nlinarith [G.hP_le, G.h0, half_le p]

theorem mh : G.m * G.h ≤ 2 := by nlinarith [G.h_le_a, G.ma, G.ε0, G.m.cast_nonneg (α := ℝ)]

theorem over_cell (i) : S.L.Over ξ (ξ + logPrime p) (G.A i) := ⟨G.measurable i, fun z h => (over_period S ξ).mem z (G.sub i h)⟩

theorem over_union : S.L.Over ξ (ξ + logPrime p) (⋃ i, G.A i) :=
  ⟨.iUnion G.measurable, fun z h => (over_period S ξ).mem z (Set.iUnion_subset G.sub h)⟩

theorem len_kf (h : t ≤ G.m) {U} (hU : MeasurableSet U) (s : U ⊆ S.L.period p ξ) :
    GaussianFoundations.rk (M.kf G.h U (G.w t)) = G.w t - G.h * (kappa S.L.G).real U := by
  have := (measureReal_mono s (by simp [kappa_period])).trans_eq (real_period S ξ)
  rw [M.len_kf ⟨hU, fun z h => (over_period S ξ).mem z (s h)⟩ G.h0.le (G.w_unit h), min_eq_right]
  nlinarith [G.h0, G.hP_le, G.a_le, (G.w_mem h).1]

theorem sum_gap {R : Type*} [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] {f : GaussianFoundations.Flag.Map M.V R} (hf : GaussianFoundations.Flag.Map.IsSpec f) (Y : R) :
    ∑ t ∈ range G.m, GaussianFoundations.exc (Y ⊓ f (M.fil (G.w (t + 1)))) (f (M.fil (G.w t))) ∈ Set.Icc (GaussianFoundations.rk Y - ε) (GaussianFoundations.rk Y) := by
  have e (t) : GaussianFoundations.exc (Y ⊓ f (M.fil (G.w (t + 1)))) (f (M.fil (G.w t))) =
      GaussianFoundations.rk (Y ⊓ f (M.fil (G.w (t + 1)))) - GaussianFoundations.rk (Y ⊓ f (M.fil (G.w t))) := by
    rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (f.monotone (M.fil_mono (by linarith [G.w_succ t, G.a0])))]
  simp only [e]
  rw [sum_range_sub fun t => GaussianFoundations.rk (Y ⊓ f (M.fil (G.w t)))]
  have a := FiniteCoverTheory.Flags.rk_monotone (inf_le_right : Y ⊓ f (M.fil (G.w 0)) ≤ _)
  have b := FiniteCoverTheory.Flags.excess_mono_left (le_top (a := Y)) (f (M.fil (G.w G.m)))
  rw [hf.rk_eq, M.len_fil (G.w_unit (Nat.zero_le _))] at a
  rw [GaussianFoundations.excess_of_ge₂ le_top, hf.rk_top, M.total_eq, hf.rk_eq, M.len_fil (G.w_unit le_rfl), GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at b
  have : G.w 0 = ε ∧ G.w G.m = 1 := by simp [w, G.ma]
  constructor <;> linarith [FiniteCoverTheory.Flags.rk_monotone (inf_le_left : Y ⊓ f (M.fil (G.w G.m)) ≤ _), GaussianFoundations.rk_nonneg (Y ⊓ f (M.fil (G.w 0)))]

theorem exists_loss (hΔ : 0 < Δ) (K : M.V) : ∃ e : S.Pl p → ℝ, Measurable e ∧ ∫⁻ x, .ofReal (Δ * e x) ∂S.law p ≤ M.ht K ∧
    ∀ x, GaussianFoundations.rk K - ε - e x ≤ ∑ t ∈ range G.m, GaussianFoundations.exc (M.sp x Δ (K ⊓ M.fil (G.w (t + 1)))) (M.sp x Δ (M.fil (G.w t))) := by
  refine ⟨fun x => ∑ t ∈ range G.m, loss M Δ (K ⊓ M.fil (G.w (t + 1))) (M.fil (G.w t)) x,
    Finset.measurable_sum _ fun _ _ => measurable_loss .., ?_, fun x => ?_⟩
  · simp only [mul_sum]
    refine (lintegral_sum_le _ _ fun _ _ => (measurable_loss ..).const_mul Δ).trans ?_
    refine le_trans (b := M.ht (K ⊓ M.fil (G.w G.m))) ?_ (by simpa [M.ht_fil] using M.det ∅ K (M.fil (G.w G.m)) hΔ)
    induction G.m with
    | zero => simp
    | succ t ih =>
      have := M.det {p} (K ⊓ M.fil (G.w (t + 1))) (M.fil (G.w t)) hΔ
      rw [sum_singleton, M.ht_fil, add_zero] at this
      rw [sum_range_succ]
      refine le_trans (add_le_add (ih.trans_eq ?_) le_rfl) this
      rw [inf_assoc, inf_of_le_right (M.fil_mono (by linarith [G.w_succ t, G.a0]))]
  · simp only [exc_sp_eq_sub, sum_sub_distrib]
    exact sub_le_sub_right (G.sum_gap M GaussianFoundations.Flag.Map.IsEmb.id.toIsSpec K).1 _

abbrev whole (t : ℕ) : M.V := M.kf G.h (S.L.period p ξ) (G.w (t + 1))

theorem vanish (x : S.Pl p) (hΔ : 0 < Δ) (le : Δ ≤ ε * G.h / 2 * Real.exp ξ) (h : t < G.m) :
    M.sp x Δ (M.fil (G.w t)) ≤ M.sp x Δ (G.whole M t) :=
  M.vanish x G.h0.le (G.w_unit h.le).1 (G.w_unit h).2 hΔ <| le.trans <| mul_le_mul_of_nonneg_right
    (by rw [G.w_succ, G.hP]; nlinarith [G.h_le_a, G.ε0]) (by positivity)

theorem sum_whole (x : S.Pl p) (hΔ : 0 < Δ) (le : Δ ≤ ε * G.h / 2 * Real.exp ξ) (Y : ℕ → M.R x Δ) :
    ∑ t ∈ range G.m, GaussianFoundations.exc (Y t) (M.sp x Δ (M.fil (G.w t))) ≤ ∑ t ∈ range G.m, GaussianFoundations.exc (Y t) (M.sp x Δ (G.whole M t)) + ε := by
  refine (sum_le_sum (g := fun t => GaussianFoundations.exc (Y t) (M.sp x Δ (G.whole M t)) + ε * G.a) fun t h => ?_).trans ?_
  · refine (GaussianFoundations.excess_triangle₄ _ (M.sp x Δ (G.whole M t)) _).trans_eq ?_
    rw [mem_range] at h
    rw [GaussianFoundations.excess_of_ge₂ (G.vanish M x hΔ le h), rk_sp₂, rk_sp₂, G.len_kf M h (over_period S ξ).measurable subset_rfl,
      M.len_fil (G.w_unit h.le), real_period, G.hP, G.w_succ]
    ring
  · rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    nlinarith [G.ma, G.ε0]

def fill (x : S.Pl q) (Δ : ℝ) (K : M.V) : ℝ :=
  ∑ t ∈ range G.m, GaussianFoundations.exc (M.sp x Δ (K ⊓ M.fil (G.w (t + 1)))) (M.sp x Δ (G.whole M t))

theorem le_fill {δ : ℝ} (ht : M.ht K ≤ .ofReal H) (le : H ≤ ε * G.h / 2 * Real.exp ξ * ε * δ) :
    S.law p {x | ¬∀ Δ ≥ G.h * Real.exp ξ, GaussianFoundations.rk K - 3 * ε ≤ G.fill M x Δ K} ≤ .ofReal δ := by
  have := G.ε0; have := G.h0
  have hΔ : 0 < ε * G.h / 2 * Real.exp ξ := by positivity
  obtain ⟨e, me, int, h⟩ := G.exists_loss M hΔ K
  refine (measure_mono fun x n => ?_).trans (markov (me.const_mul _) (by positivity) (int.trans ht) le)
  refine mul_lt_mul_of_pos_left (not_le.1 fun l => n fun Δ big => ?_) hΔ
  have b : ε * G.h / 2 * Real.exp ξ ≤ Δ := le_trans (by gcongr; nlinarith [G.ε1]) big
  refine le_trans (b := G.fill M x (ε * G.h / 2 * Real.exp ξ) K) ?_ (sum_le_sum fun t _ => ?_)
  · have := (h x).trans (G.sum_whole M x hΔ le_rfl _)
    rw [fill]; linarith
  · simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, rk_sp₂]
    exact sub_le_sub_left (M.antitone x _ _ b) _

def obey (x : S.Pl q) (Δ : ℝ) (y : Fin G.n → 𝒲.Flag Ω) (t : ℕ) : M.R x Δ :=
  univ.inf fun i => M.sp x Δ (M.kf G.h (G.A i) (G.w (t + 1)) ⊔ M.right (step (y i) (G.w (t + 1) + ε)))

def poles (x : S.Pl q) (Δ : ℝ) (t : ℕ) : ℝ :=
  GaussianFoundations.exc (M.sp x Δ (M.fil (G.w (t + 1))) ⊓ univ.inf fun i => M.sp x Δ (M.kf G.h (G.A i) (G.w (t + 1))))
    (M.sp x Δ (M.kf G.h (⋃ i, G.A i) (G.w (t + 1))))

theorem poles_good (x : S.Pl q) (good : q ∈ S.Good) (le : logPrime p ≤ logPrime q) (thin : G.h * logPrime q ≤ ε)
    (hΔ : 0 < Δ) : ∑ t ∈ range G.m, G.poles M x Δ t ≤ ε := by
  refine (sum_eq_zero fun t h => FiniteCoverTheory.Flags.exc_eq_zero_of_le ?_).trans_le G.ε0.le
  have w := G.w_mem (mem_range.1 h)
  simpa only [mem_univ, Set.iUnion_true] using M.split (s := univ) (U := G.A) (ξ := ξ) x good (fun i _ => ⟨G.measurable i, fun z h =>
    Set.Icc_subset_Icc_right (by linarith) ((G.over_cell i).mem z h)⟩) G.h0.le ⟨thin.trans w.1, w.2⟩ hΔ

theorem count (x : S.Pl q) {Y : ℕ → M.R x Δ} (le : ∀ t, Y t ≤ M.sp x Δ (M.fil (G.w (t + 1)))) {y y' : Fin G.n → 𝒲.Flag Ω}
    (cap : ∀ i, (y i ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) (cap' : ∀ i, (y' i ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) :
    ∑ t ∈ range G.m, GaussianFoundations.exc (Y t) (M.sp x Δ (G.whole M t)) ≤ ∑ t ∈ range G.m, GaussianFoundations.exc (Y t) (G.obey M x Δ y t) +
      ∑ t ∈ range G.m, GaussianFoundations.exc (Y t) (G.obey M x Δ y' t) + (∑ i, (kappa S.L.G).real (G.A i) *
        (1 + GaussianFoundations.Flag.mean ((𝒲.red (S.pl x) Δ).flag (y i) ⊓ (𝒲.red (S.pl x) Δ).flag (y' i)) + 2 * ε)) / logPrime p +
      ∑ t ∈ range G.m, G.poles M x Δ t + ε := by
  set u := fun i => (𝒲.red (S.pl x) Δ).flag (y i) ⊓ (𝒲.red (S.pl x) Δ).flag (y' i)
  have g := (𝒲.red (S.pl x) Δ).grade Ω
  have P := half_le p
  have one (t) (h : t ∈ range G.m) : GaussianFoundations.exc (Y t) (M.sp x Δ (G.whole M t)) ≤ GaussianFoundations.exc (Y t) (G.obey M x Δ y t) +
      GaussianFoundations.exc (Y t) (G.obey M x Δ y' t) + ∑ i, G.h * (kappa S.L.G).real (G.A i) * GaussianFoundations.rk (step (u i) (G.w (t + 1) + ε)) +
      G.poles M x Δ t + ε * G.a := by
    rw [mem_range] at h
    have a := gap_le_conds (φ := M.rightAt x Δ) (k := fun i => M.sp x Δ (M.kf G.h (G.A i) (G.w (t + 1))))
      (K := M.sp x Δ (M.kf G.h (⋃ i, G.A i) (G.w (t + 1))))
      (fun i => ⟨(M.sp x Δ).monotone inf_le_right, M.indepAt x Δ (M.left_fil _), M.indepAt x Δ (left_kf ..)⟩) (le t)
      (fun i => (𝒲.red (S.pl x) Δ).sub (step (y i) (G.w (t + 1) + ε)))
      fun i => (𝒲.red (S.pl x) Δ).sub (step (y' i) (G.w (t + 1) + ε))
    have e (i) : GaussianFoundations.exc (M.sp x Δ (M.fil (G.w (t + 1)))) (M.sp x Δ (M.kf G.h (G.A i) (G.w (t + 1)))) =
        G.h * (kappa S.L.G).real (G.A i) := by
      rw [GaussianFoundations.excess_of_ge₂ ((M.sp x Δ).monotone (by exact inf_le_right)), rk_sp₂, rk_sp₂, M.len_fil (G.w_unit h),
        G.len_kf M h (G.measurable i) (G.sub i)]
      ring
    simp only [e, ← sp_sup_right M x Δ (left_kf ..)] at a
    have s := Set.iUnion_subset G.sub
    have b : GaussianFoundations.exc (M.kf G.h (⋃ i, G.A i) (G.w (t + 1))) (G.whole M t) ≤ ε * G.a := by
      have := G.most
      rw [measureReal_sdiff s G.over_union.measurable (by simp [kappa_period])] at this
      rw [GaussianFoundations.excess_of_ge₂ (by exact inf_le_inf_right _ (M.ker_anti (over_period S ξ) G.over_union.measurable s G.h0.le le_rfl)),
        G.len_kf M h G.over_union.measurable s, G.len_kf M h (over_period S ξ).measurable subset_rfl]
      nlinarith [G.h0, G.hP_le, G.ε0]
    simp only [u, Scaling.step_inf, System.Hom.flag_eq_map, Scaling.step_push g, System.Hom.coe_subFlagMap₂]
    exact (GaussianFoundations.excess_triangle₄ ..).trans (add_le_add a ((exc_sp_le ..).trans b))
  refine (sum_le_sum one).trans ?_
  simp only [sum_add_distrib]
  gcongr _ + ?_ + _ + ?_
  · rw [sum_comm, sum_div]
    refine sum_le_sum fun i _ => ?_
    have := sum_step_le ((𝒲.R (S.pl x) Δ).total_eq Ω) (y := u i) (by
      simp only [u, System.Hom.flag_eq_map]
      exact FiniteCoverTheory.Flags.InCap.inf (Scaling.cap_push g (cap i)) (Scaling.cap_push g (cap' i)))
      G.a0.le G.a_le G.ma
    have := (mul_le_mul_of_nonneg_right G.hP_le (sum_nonneg fun _ _ => GaussianFoundations.rk_nonneg _)).trans this
    rw [← mul_sum, le_div_iff₀ (by linarith)]
    exact le_trans (le_of_eq (by simp only [w]; ring)) (mul_le_mul_of_nonneg_left this measureReal_nonneg)
  · rw [sum_const, card_range, nsmul_eq_mul]
    nlinarith [G.ma, G.ε0]

variable (S) in
structure _root_.ShtukaTheory.Positive.Cover.Restrict.Large (ε ξ η : ℝ) (U : Set (Z S.L.G)) : Prop where
  le : η ≤ 1
  measurable : MeasurableSet U
  sub : U ⊆ S.L.period p ξ
  big : 40 * ε * logPrime p ≤ η * (kappa S.L.G).real U

structure Holds (x : S.Pl q) (B : ℕ → M.R x Δ) (c : ℝ) (y : Z S.L.G → 𝒲.Flag Ω) (f : Z S.L.G → ℝ) : Prop where
  cap : ∀ z ∈ S.L.period p ξ, (y z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))
  le : ∀ z ∈ S.L.period p ξ, GaussianFoundations.Flag.mean (y z) ≤ f z
  int : IntegrableOn f (S.L.period p ξ) (kappa S.L.G)
  mean : ∫ z in S.L.period p ξ, f z ∂kappa S.L.G ≤ logPrime p * (ε - c)
  obey (z : Fin G.n → Z S.L.G) : (∀ i, z i ∈ G.A i) → ∑ t ∈ range G.m, GaussianFoundations.exc (B t) (G.obey M x Δ (fun i => y (z i)) t) ≤ 3 * ε

theorem exists_close {c : ℝ} (x : S.Pl q) {B : ℕ → M.R x Δ} (le : ∀ t, B t ≤ M.sp x Δ (M.fil (G.w (t + 1))))
    {y y' : Z S.L.G → 𝒲.Flag Ω} {f f' : Z S.L.G → ℝ} (h : G.Holds M x B c y f) (h' : G.Holds M x B c y' f')
    (fill : 1 - c - 4 * ε ≤ ∑ t ∈ range G.m, GaussianFoundations.exc (B t) (M.sp x Δ (G.whole M t)))
    (poles : ∑ t ∈ range G.m, G.poles M x Δ t ≤ ε) {U : Set (Z S.L.G)} {η : ℝ} (big : Large S ε ξ η U) :
    ∃ z ∈ U, ∀ Y Y', GaussianFoundations.Flag.mean (y z) + dist₁ (y z) Y ≤ f z → GaussianFoundations.Flag.mean (y' z) + dist₁ (y' z) Y' ≤ f' z → SingleIndex.dAt (S.pl x) Δ Y Y' ≤ η := by
  have g := (𝒲.red (S.pl x) Δ).grade Ω
  let ρ' : 𝒲.Flag Ω → _ := (𝒲.red (S.pl x) Δ).flag
  have l (y) : GaussianFoundations.Flag.mean (ρ' y) = GaussianFoundations.Flag.mean y := by
    simp only [ρ', System.Hom.flag_eq_map]; exact Scaling.mean_map₂ g y
  suffices ∃ z ∈ U, f z + f' z - 2 * GaussianFoundations.Flag.mean (ρ' (y z) ⊓ ρ' (y' z)) ≤ η by
    refine this.imp fun z => And.imp_right fun a Y Y' b c => ?_
    have e : dist₁ (ρ' (y z)) (ρ' (y' z)) = GaussianFoundations.Flag.mean (y z) + GaussianFoundations.Flag.mean (y' z) - 2 * GaussianFoundations.Flag.mean (ρ' (y z) ⊓ ρ' (y' z)) := by
      simp only [FiniteCoverTheory.Flags.d1_eq, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, FiniteCoverTheory.Flags.gap_eq, l, inf_comm (ρ' (y' z))]; ring
    have d (a b) : dist₁ (ρ' a) (ρ' b) ≤ dist₁ a b := by
      simp only [ρ', System.Hom.flag_eq_map]; exact Scaling.dist1_map_le g a b
    change dist₁ (ρ' Y) (ρ' Y') ≤ η
    linarith [d1_triangle (ρ' Y) (ρ' (y z)) (ρ' Y'), d1_triangle (ρ' (y z)) (ρ' (y' z)) (ρ' Y'),
      d1_comm (ρ' Y) (ρ' (y z)), d (y z) Y, d (y' z) Y']
  by_contra! far
  have P := half_le p
  have fin : kappa S.L.G (S.L.period p ξ) ≠ ⊤ := by simp [kappa_period]
  have ind : IntegrableOn (U.indicator fun _ => η) (S.L.period p ξ) (kappa S.L.G) :=
    (integrableOn_const fin).indicator big.measurable
  have lb {y : 𝒲.Flag Ω} (c : y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) : -1 ≤ GaussianFoundations.Flag.mean y := by
    linarith [Scaling.prim_le_self c 1, Scaling.prim_of_one_le (𝒲.total_eq Ω) c le_rfl]
  obtain ⟨z, hz, sum⟩ := exists_points (g := fun z => f z + f' z - U.indicator (fun _ => η) z) (b := 3)
    (over_period S ξ).measurable fin G.measurable G.pos G.sub G.disjoint ((h.int.add h'.int).sub ind) fun z m => by
      have : U.indicator (fun _ => η) z ≤ 1 := Set.indicator_apply_le' (fun _ => big.le) fun _ => zero_le_one
      linarith [lb (h.cap z m), lb (h'.cap z m), h.le z m, h'.le z m]
  rw [integral_sub (by exact h.int.add h'.int) ind, integral_add h.int h'.int, setIntegral_indicator big.measurable,
    Set.inter_eq_right.2 big.sub, setIntegral_const, smul_eq_mul] at sum
  have cnt := G.count M x le (fun i => h.cap _ (G.sub i (hz i))) fun i => h'.cap _ (G.sub i (hz i))
  have mass : ∑ i, (kappa S.L.G).real (G.A i) ≤ logPrime p := by
    rw [← measureReal_iUnion_fintype G.disjoint G.measurable fun i => measure_ne_top_of_subset (G.sub i) fin, ← real_period S ξ]
    exact measureReal_mono (Set.iUnion_subset G.sub) fin
  have key : ∑ i, (kappa S.L.G).real (G.A i) * (1 + GaussianFoundations.Flag.mean (ρ' (y (z i)) ⊓ ρ' (y' (z i))) + 2 * ε) ≤
      (∑ i, (kappa S.L.G).real (G.A i)) * (1 + 2 * ε) +
      (∑ i, (kappa S.L.G).real (G.A i) * (f (z i) + f' (z i) - U.indicator (fun _ => η) (z i))) / 2 := by
    rw [sum_mul, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have : 2 * GaussianFoundations.Flag.mean (ρ' (y (z i)) ⊓ ρ' (y' (z i))) ≤ f (z i) + f' (z i) - U.indicator (fun _ => η) (z i) := by
      by_cases m : z i ∈ U
      · rw [Set.indicator_of_mem m]; linarith [far _ m]
      · rw [Set.indicator_of_notMem m]
        linarith [len_mono (inf_le_left : ρ' (y (z i)) ⊓ ρ' (y' (z i)) ≤ _), l (y (z i)), l (y' (z i)),
          len_mono (inf_le_right : ρ' (y (z i)) ⊓ ρ' (y' (z i)) ≤ _), h.le _ (G.sub i (hz i)), h'.le _ (G.sub i (hz i))]
    nlinarith [measureReal_nonneg (μ := kappa S.L.G) (s := G.A i)]
  have ε0 := G.ε0
  have : (∑ i, (kappa S.L.G).real (G.A i) * (1 + GaussianFoundations.Flag.mean (ρ' (y (z i)) ⊓ ρ' (y' (z i))) + 2 * ε)) / logPrime p ≤
      1 - c - 31 / 2 * ε := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ 1 + 2 * ε), h.mean, h'.mean, big.big, G.most]
  linarith [h.obey z hz, h'.obey z hz]

end Grid
end ShtukaTheory.Positive.Cover.Restrict
