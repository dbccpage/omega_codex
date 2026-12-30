import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.Marks
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.PlacesByFrobenius
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Equidistribution.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Galois

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [SheetGroup Γ]
  {law : Cover.FrobeniusLaw Γ} {W : Cover.Places P law} {p n : ℕ} {ε e h u : ℝ} {δ : Λ}
  {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K} {q : Filter ℕ} {C U : Set K}

theorem exists_window : ∃ w : ℝ → ℝ, Continuous w ∧ (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (f : X → ℝ),
    HasCompactSupport fun a : ℝ × X => w a.1 * f a.2) ∧ ∀ {x a : ℕ → ℝ} {L : ℝ}, Tendsto x atTop atTop → (∀ᶠ p in atTop, a p ≤ 0) →
      Tendsto (fun n => ∑' p : ℕ, log p / p * (w (x n - log p) * a p)) atTop (𝓝 ((∫ u, w u) * L)) → L ≤ 0 := by
  let w : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨w, w.continuous, fun X _ _ f => .intro' (w.hasCompactSupport.prod isCompact_univ) ((isClosed_tsupport _).prod isClosed_univ)
    fun a h => by simp [image_eq_zero_of_notMem_tsupport (f := w) fun k => h ⟨k, trivial⟩], fun {x a L} far small lim => ?_⟩
  obtain ⟨N, small⟩ := eventually_atTop.1 small
  refine nonpos_of_mul_nonpos_right (le_of_tendsto lim ((far.eventually_ge_atTop (N + 2)).mono fun n h => tsum_nonpos fun p => ?_))
    w.integral_pos
  rcases le_total N p with le | le
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos w.nonneg (small p le))
  · have : log p ≤ N := (log_le_self p.cast_nonneg).trans (by exact_mod_cast le)
    simp [w.zero_of_le_dist (x := x n - log p) (le_trans (b := x n - log p - 0) (show 2 ≤ _ by linarith) (le_abs_self _))]

variable (law) in
theorem not_tendsto_measure (γ : Γ) : ¬Tendsto (fun p => (law.measure p).real {γ}) atTop (𝓝 0) := fun lim => by
  obtain ⟨w, cont, supp, key⟩ := exists_window
  obtain ⟨x, far, equi⟩ := law.equidistributed
  have pos : 0 < (Fintype.card Γ : ℝ)⁻¹ := by positivity
  let f (g : Γ) : ℝ := ({γ} : Set Γ).indicator 1 g - (Fintype.card Γ : ℝ)⁻¹ / 2
  have eq (μ : Measure Γ) [IsProbabilityMeasure μ] : ∫ g, f g ∂μ = μ.real {γ} - (Fintype.card Γ : ℝ)⁻¹ / 2 := by
    rw [integral_sub .of_finite .of_finite, integral_indicator_one (measurableSet_singleton _)]; simp
  have equi := equi (fun a => w a.u * f a.sheet⁻¹) ((cont.comp Pt.continuous_u).mul
    ((continuous_of_discreteTopology (f := fun g => f g⁻¹)).comp Pt.continuous_sheet))
    ((supp Γ fun g => f g⁻¹).comp_homeomorph Pt.isometryProd.toHomeomorph)
  rw [Cover.deg, Pt.integral_mul w fun g => f g⁻¹, integral_inv_eq_self, eq, SheetGroup.volume_real_singleton] at equi
  simp only [Cover.frobeniusSum, Pt.mul_u, Pt.inv_u, Pt.frob_u, Pt.central_u, Pt.mul_sheet, Pt.inv_sheet, Pt.frob_sheet, Pt.central_sheet,
    mul_one, inv_inv, integral_const_mul, neg_add_eq_sub] at equi
  refine absurd (key far ((lim.eventually_le_const (half_pos pos)).mono fun p h => ?_) equi) (by linarith)
  by_cases good : law.Good p
  · have := law.isProbabilityMeasure good
    rwa [eq, sub_nonpos]
  · simp [law.measure_eq_zero good]

theorem volume_le_of_law_le (base : G.HasBaseCurve P) (cover : V.IsCover G 𝓠) (hU : IsOpen U)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → (V.law p).real U ≤ e) : volume U ≤ .ofReal e := by
  obtain ⟨w, cont, supp, key⟩ := exists_window
  obtain ⟨x, far, equi⟩ := cover.equidistributed base
  rw [hU.measure_eq_iSup_isClosed]
  refine iSup₂_le fun F sub => iSup_le fun closed => ?_
  obtain ⟨f, zero, one, mem⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl closed (disjoint_compl_left_iff.2 sub)
  have int (μ : Measure K) [IsProbabilityMeasure μ] : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have eq (μ : Measure K) [IsProbabilityMeasure μ] : ∫ g, f g - e ∂μ = ∫ g, f g ∂μ - e := by
    rw [integral_sub (int μ) (integrable_const _)]; simp
  have equi := equi (fun a => w a.1 * (f a.2 - e)) (by fun_prop) (supp K fun g => f g - e)
  rw [Measure.volume_eq_prod, integral_prod_mul w fun g => f g - e, eq] at equi
  simp only [integral_const_mul] at equi
  refine ((int volume).measure_le_integral (.of_forall fun g => (mem g).1) fun g hg => (one hg).ge).trans
    (ENNReal.ofReal_le_ofReal (sub_nonpos.1 (key far (h.mono fun p h => ?_) equi)))
  by_cases hp : p.Prime
  · have := V.isProbabilityMeasure hp
    rw [eq, sub_nonpos]
    exact ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (integral_le_measure (fun g _ => (mem g).2) fun g hg => (zero hg).le)).trans (h hp)
  · simp [V.law_eq_zero hp]

theorem size_inf_le_sum {ι : Type*} {s : Finset ι} {d : ι → Λ} {a : Λ} (hδ : 0 ≤ δ) (nonneg : ∀ i, 0 ≤ d i) (le : a ≤ ∑ i ∈ s, d i) :
    size (δ ⊓ a) ≤ ∑ i ∈ s, size (δ ⊓ d i) :=
  (size_mono (inf_le_inf_left _ le)).trans <| Finset.le_sum_of_subadditive_on_pred (fun a => size (δ ⊓ a)) (0 ≤ ·) (by simp [hδ])
    (fun _ _ ha hb => (size_mono (Depth.inf_add_le hδ ha hb)).trans_eq (size_add ..)) (fun _ _ => add_nonneg) d fun i _ => nonneg i

variable (V W) in
def joint (p : ℕ) (C : Set K) (γ : Γ) : ℝ := size (V.above p C ⊓ W.above p {γ})

theorem size_above_le_sum (good : law.Good p) (m : MeasurableSet C) : size (V.above p C) ≤ ∑ γ, joint W V p C γ := by
  have := size_inf_le_sum (V.above_nonneg p m) (place_nonneg W p) (sum_places W good).ge
  rwa [inf_of_le_left (V.above_le p m)] at this

theorem joint_le_sum {ι : Type*} {s : Finset ι} {D : ι → Set K} (m : MeasurableSet C) (m' : ∀ i, MeasurableSet (D i))
    (sub : ∀ k ∈ C, ∃ i ∈ s, k ∈ D i) (γ : Γ) : joint W V p C γ ≤ ∑ i ∈ s, joint W V p (D i) γ := by
  simp only [joint, inf_comm _ (W.above p {γ})]
  refine size_inf_le_sum (place_nonneg W p γ) (fun i => V.above_nonneg p (m' i)) ?_
  have int (i) (_ : i ∈ s) := V.integrable_indicator p (m' i)
  have nonneg (i) (_ : i ∈ s) : 0 ≤ (D i).indicator (1 : K → ℝ) := indicator_nonneg fun _ _ => zero_le_one
  refine ((V.chart p).mono (V.integrable_indicator p m) (integrable_finset_sum' _ int) (indicator_le' (fun k hk => ?_)
    fun k _ => Finset.sum_nonneg nonneg k)).trans_eq ((V.chart p).map_sum int)
  obtain ⟨i, hi, mem⟩ := sub k hk
  exact (indicator_of_mem mem _).ge.trans (Finset.single_le_sum nonneg hi k)

theorem exists_mul_of_joint_le (base : G.HasBaseCurve P) (cover : V.IsCover G 𝓠) (hU : IsOpen U) (small : Fintype.card Γ * e ≤ 1 / 3)
    (h : ∀ γ, ∀ᶠ p : ℕ in atTop, law.Good p → joint W V p U γ ≤ e * log p) (k : K) : ∃ a ∉ U, ∃ b ∉ U, k = a * b := by
  have le : volume.real U ≤ 1 / 3 := ENNReal.toReal_le_of_le_ofReal (by norm_num) <| volume_le_of_law_le base cover hU <| by
    filter_upwards [eventually_all.2 h, eventually_good law] with p h good hp
    have := (size_above_le_sum (good hp) hU.measurableSet).trans (Finset.sum_le_sum fun γ _ => h γ (good hp))
    rw [V.size_above p hU.measurableSet, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact le_trans (le_of_mul_le_mul_left (by linarith) (log_prime_pos hp)) small
  by_contra! none
  have all : U ∪ ((· * k) ⁻¹' U)⁻¹ = univ := eq_univ_of_forall fun a =>
    or_iff_not_imp_left.2 fun ha => by_contra fun hb => none a ha (a⁻¹ * k) hb (by simp)
  have same : volume.real ((· * k) ⁻¹' U)⁻¹ = volume.real U := by
    rw [Measure.real, Measure.measure_inv, measure_preimage_mul_right]; rfl
  have := measureReal_union_le (μ := volume) U ((· * k) ⁻¹' U)⁻¹
  rw [all, same, probReal_univ] at this
  linarith

end Galois

end FontaineMazurTheory.Monodromy
