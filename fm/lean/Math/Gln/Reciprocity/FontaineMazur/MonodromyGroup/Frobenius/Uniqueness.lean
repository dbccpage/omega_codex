import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frobenius.Local

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace LocalStep

open Metric

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {X Y K : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {𝔪 : Measure X} [IsProbabilityMeasure 𝔪] [𝔪.IsOpenPosMeasure] [MetricSpace Y] {rel : X → X → Y} [Group K]
  [CompactGroup K] [MulAction K X] [ContinuousSMul K X] [IsIsometricSMul K X] {𝓜 : Filter (Set X → ℝ → G.Sub)} {J : Type*} {F : Filter J}

theorem exists_small_choice {T : J → Type*} [∀ j, Nonempty (T j)] {f : ∀ j, T j → ℝ} (nonneg : ∀ j t, 0 ≤ f j t) {k : J → ℕ}
    (many : Tendsto k F atTop) (h : ∀ ε > (0 : ℝ), ∀ᶠ j in F, ∃ t, f j t ≤ ε) : ∃ t : ∀ j, T j, ∀ ε > (0 : ℝ), ∀ᶠ j in F, f j (t j) ≤ ε := by
  choose t best using fun j => exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ t, f j t) (Nat.one_div_pos_of_nat (n := k j)))
  refine ⟨t, fun ε pos => ?_⟩
  filter_upwards [h _ (half_pos pos), many.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos pos))] with j ⟨s, a⟩ b
  linarith [best j, ciInf_le ⟨0, forall_mem_range.2 (nonneg j)⟩ s]

variable (G X) in
structure View where
  natParameter₂ : ℕ
  Z : Set X → ℝ → G.Sub
  s : ℝ
  u : ℝ

def View.depth (v : View G X) : ℝ := exp v.s * exp v.u

theorem View.depth_pos (v : View G X) : 0 < v.depth := mul_pos (exp_pos _) (exp_pos _)

variable (P 𝓜) in
def views : Filter (ℕ × View G X) := ⨆ (q) (_ : Separated P 𝓜 q),
  (atTop.curry (𝓜.curry (atBot.curry (q.curry ⊤)))).map fun i => (i.2.2.2.1, ⟨i.1, i.2.1, i.2.2.1, i.2.2.2.2⟩)

theorem eventually_views {R : ℕ × View G X → Prop} : (∀ᶠ v in views P 𝓜, R v) ↔
    ∀ q, Separated P 𝓜 q → ∀ᶠ k in atTop, ∀ᶠ Z in 𝓜, ∀ᶠ s in atBot, ∀ᶠ p in q, ∀ u, R (p, ⟨k, Z, s, u⟩) := by
  simp only [views, eventually_iSup, eventually_map, eventually_curry_iff, eventually_top]

theorem views_shallow {R : (Set X → ℝ → G.Sub) → ℝ → Prop} (h : ∀ᶠ Z in 𝓜, ∀ᶠ s in atBot, R Z s) : ∀ᶠ v in views P 𝓜, R v.2.Z v.2.s :=
  eventually_views.2 fun _ _ => .of_forall fun _ => h.mono fun _ h => h.mono fun _ h => .of_forall fun _ _ => h

theorem tendsto_member : Tendsto (fun v => v.2.Z) (views P 𝓜) 𝓜 := fun s h =>
  views_shallow (R := fun Z _ => Z ∈ s) ((eventually_mem_set.2 h).mono fun _ h => .of_forall fun _ => h)

theorem tendsto_testData_atTop : Tendsto (fun v => v.2.natParameter₂) (views P 𝓜) atTop := tendsto_atTop.2 fun n =>
  eventually_views.2 fun _ _ => (eventually_ge_atTop n).mono fun _ h => by simp [h]

variable (P) in
def spectrum (p : ℕ) : Spectrum (P p) := (nonempty_spectrum (P.nonneg p)).some

variable (P K) in
theorem View.exists_element (v : View G X) (p : ℕ) : ∃ s : (spectrum P p).X → K, Measurable s ∧
    (nonempty_testData X).some.Selects (spectrum P p) v.depth (v.Z · v.u) (v.Z · (v.u + log p)) v.natParameter₂ s :=
  exists_selection _ (fun _ => Spectrum.measurable_dens _ _ _) _

variable (P K) in
def View.element (v : View G X) (p : ℕ) : (spectrum P p).X → K := (v.exists_element P K p).choose

theorem View.measurable_element (v : View G X) (p : ℕ) : Measurable (v.element P K p) := (v.exists_element P K p).choose_spec.1

variable (P K 𝓜 𝔪 rel) in
structure Setup : Prop where
  base : G.HasBaseCurve P
  continuous : Continuous rel.uncurry
  diagonal : ∀ x y z, rel x y = rel z z → x = y
  full : ∀ f : X → X, (∀ x y, rel (f x) (f y) = rel x y) → ∃ g : K, ∀ x, f x = g • x
  moving : IsMoving P 𝓜 𝔪
  relates : Relates P 𝓜 rel

namespace Setup

variable (H : Setup P K 𝔪 rel 𝓜) {p : J → ℕ} {v w : J → View G X} (hv : Tendsto (fun j => (p j, v j)) F (views P 𝓜))
include H

include hv in
theorem clean (u : J → ℝ) : Clean F (fun j => P (p j)) 𝔪 fun j Ω => (v j).Z Ω (u j) := by
  have grading := H.moving.along (tendsto_member.comp hv) u
  refine ⟨grading, fun {t} ht A B m m' => Good.any (fun j => depth_nonneg _ _ (ht j).le) grading (fun ε pos => ?_) m m'⟩
  have : ∀ᶠ v in views P 𝓜, ∀ u, ∀ t > (0 : ℝ), contact (t • P v.1) (v.2.Z A u) (v.2.Z Aᶜ u) ≤ ε * (t * log v.1) :=
    eventually_views.2 fun q h => .of_forall fun _ => (h m ε pos).mono fun _ h => .of_forall fun _ => h.mono fun _ h _ => h
  filter_upwards [hv.eventually this] with j h
  by_cases hp : (p j).Prime
  · rw [size_depth hp, mul_comm]; exact h _ _ (ht j)
  · simp [P.eq_zero hp]

variable [G.SplitPlaces] [FaithfulSMul K X] {𝒰 : Ultrafilter (Σ j, (spectrum P (p j)).X)}

include hv in
theorem exists_limit (h𝒰 : (𝒰 : Filter _) ≤ most F fun j => (spectrum P (p j)).μ) : ∃ g : K,
    Carries 𝒰 (fun j => (v j).depth) (fun j Ω => (v j).Z Ω (v j).u) (fun j Ω => (v j).Z Ω ((v j).u + log (p j))) g ∧
      Tendsto (fun x => (v x.1).element P K (p x.1) x.2) 𝒰.toFilter (𝓝 g) := by
  have ht (j) := (v j).depth_pos
  refine (exists_carries h𝒰 ht (H.clean hv _) (H.clean hv _) H.continuous H.diagonal H.full fun A B A' B' a b c d apart => ?_).imp fun g k =>
    ⟨k, k.tendsto h𝒰 ht (H.clean hv _) (H.clean hv _) (tendsto_testData_atTop.comp hv) fun j => ((v j).exists_element P K (p j)).choose_spec.2⟩
  refine small_of_relAt (fun j => by linarith [ht j]) fun ε pos => ?_
  filter_upwards [hv.eventually (views_shallow ((H.relates.at_every_prime H.base a b c d apart pos).diag_of_prod.mono fun _ k => k 0))] with j k
  simpa [View.depth] using k (v j).u _ _ (p j) 1 (.inl ⟨rfl, rfl⟩)

include hv in
theorem tendsto_dist (hw : Tendsto (fun j => (p j, w j)) F (views P 𝓜)) :
    Tendsto (fun x => dist ((v x.1).element P K (p x.1) x.2) ((w x.1).element P K (p x.1) x.2)) (most F fun j => (spectrum P (p j)).μ) (𝓝 0) := by
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 h𝒰 => ?_
  obtain ⟨g, carries, lim⟩ := H.exists_limit hv h𝒰
  obtain ⟨g', carries', lim'⟩ := H.exists_limit hw h𝒰
  suffices g = g' by simpa [this] using lim.dist lim'
  refine eq_of_smul_eq_smul fun x : X => H.diagonal _ _ x (by_contra fun ne => ?_)
  obtain ⟨r, pos, apart⟩ := exists_disjoint_balls H.continuous (Ne.symm ne)
  have low (j) := lt_min (v j).depth_pos (w j).depth_pos
  have inhabited (j : J) := nonempty_Ioc_subtype (low j)
  obtain ⟨t, small⟩ := exists_small_choice (f := fun j (t : Ioc 0 (min (v j).depth (w j).depth)) => relAt P (p j) (2 * t)
    (G.tensor.left ((v j).Z (closedBall x r) (v j).u) ⊓ G.tensor.right ((w j).Z (closedBall x r) (w j).u))
    (G.tensor.left ((v j).Z (closedBall (g • x) r)ᶜ ((v j).u + log (p j))) ⊔ G.tensor.right ((w j).Z (closedBall (g' • x) r)ᶜ ((w j).u + log (p j)))))
    (fun _ _ => relAt_nonneg) (tendsto_testData_atTop.comp hv) fun ε hε => by
      filter_upwards [((tendsto_member.comp hv).prodMk (tendsto_member.comp hw)).eventually
        (H.relates.at_every_prime H.base isClosed_closedBall isClosed_closedBall isClosed_closedBall isClosed_closedBall apart hε)] with j k
      obtain ⟨s, k⟩ := (k ((w j).u - (v j).u)).exists
      refine ⟨⟨min (min (v j).depth (w j).depth) (exp s * exp (v j).u), lt_min (low j) (by positivity), min_le_left ..⟩,
        (relAt_mono_depth (mul_le_mul_of_nonneg_left (min_le_right ..) zero_le_two)).trans ?_⟩
      have := k (v j).u _ _ (p j) 1 (.inl ⟨rfl, rfl⟩)
      rwa [add_right_comm, add_sub_cancel, Nat.cast_one, one_mul] at this
  have ht (j) : 0 < (t j).1 := (t j).2.1
  exact (null_or_null h𝒰 ht (small_of_relAt (fun j => by linarith [ht j]) small)).elim
    ((carries.lower h𝒰 ht fun j => (t j).2.2.trans (min_le_left ..)).meets h𝒰 ht (H.clean hv _) (H.clean hv _) x r pos)
    ((carries'.lower h𝒰 ht fun j => (t j).2.2.trans (min_le_right ..)).meets h𝒰 ht (H.clean hw _) (H.clean hw _) x r pos)

theorem exists_elements : ∃ g : ∀ p, (spectrum P p).X → K, (∀ p, Measurable (g p)) ∧
    Tendsto (fun x => dist (x.1.2.element P K x.1.1 x.2) (g x.1.1 x.2)) (most (views P 𝓜) fun j => (spectrum P j.1).μ) (𝓝 0) := by
  have cauchy (n : ℕ) : ∃ S ∈ views P 𝓜, ∀ p v w, (p, v) ∈ S → (p, w) ∈ S →
      ∫ x, dist (v.element P K p x) (w.element P K p x) ∂(spectrum P p).μ ≤ (1 / 2) ^ n * (spectrum P p).μ.real univ := by
    have both := tendsto_comap (f := fun j : ℕ × View G X × View G X => ((j.1, j.2.1), (j.1, j.2.2))) (x := views P 𝓜 ×ˢ views P 𝓜)
    obtain ⟨S, mem, sub⟩ := ((views P 𝓜).basis_sets.prod_self.comap _).eventually_iff.1 (integral_le_of_tendsto_most
      (C := diam (univ : Set K) + 1) (ε := (1 / 2) ^ n)
      (fun j : ℕ × View G X × View G X => integrable_dist (μ := (spectrum P j.1).μ) (j.2.1.measurable_element (K := K) j.1) (j.2.2.measurable_element j.1))
      (by positivity) (fun _ => .of_forall fun _ => le_add_of_le_of_nonneg (dist_le_diam _ _) zero_le_one)
      (fun _ pos => (H.tendsto_dist both.fst both.snd).eventually_le_const pos) (by positivity))
    exact ⟨S, mem, fun p v w a b => sub (x := (p, v, w)) ⟨a, b⟩⟩
  choose S mem near using cauchy
  choose g m centre using fun p => exists_centre (fun v : View G X => v.measurable_element (P := P) (K := K) p)
    (T := fun n => {v | ∀ k ≤ n, (p, v) ∈ S k}) (fun _ _ le _ h k hk => h k (hk.trans le)) (summable_geometric_two.mul_right _)
    fun n v a w b => near n p v w (a n le_rfl) (b n le_rfl)
  have key := tendsto_most_of_integral (F := views P 𝓜) (μ := fun j => (spectrum P j.1).μ)
    (f := fun j x => dist (j.2.element P K j.1 x) (g j.1 x)) (fun j => integrable_dist (j.2.measurable_element j.1) (m j.1))
    (fun _ => .of_forall fun _ => dist_nonneg)
  refine ⟨g, m, key fun ε pos => ?_⟩
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one pos (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [(finite_Iic n).eventually_all.2 fun k _ => mem k] with j h
  exact (centre j.1 n j.2 h).trans (by gcongr)

end Setup

theorem exists_frobenius_of_elements {g : ∀ p, (spectrum P p).X → K} (m : ∀ p, Measurable (g p)) :
    ∃ V : Frobenius P K, ∀ p C, V.above p C = (spectrum P p).part (g p ⁻¹' C) := by
  have total (p : ℕ) : (spectrum P p).μ univ = (size (P p)).toNNReal := by rw [← (spectrum P p).real_univ]; simp [Measure.real]
  have zero {p : ℕ} (h : ¬p.Prime) : (spectrum P p).μ = 0 := Measure.measure_univ_eq_zero.1 (by simp [total, P.eq_zero h])
  have ne {p : ℕ} (h : p.Prime) : (log p).toNNReal ≠ 0 := by simpa using log_prime_pos h
  refine ⟨⟨fun p => (log p).toNNReal⁻¹ • (spectrum P p).μ.map (g p), fun p => ?_, fun p => (spectrum P p).chart.comp ⟨m p, ?_⟩,
    fun p => (spectrum P p).one⟩, fun p C => rfl⟩ <;> by_cases h : p.Prime
  · rw [if_pos h, Measure.smul_apply, Measure.map_apply (m p) .univ, preimage_univ, total, P.size_eq h, ← ENNReal.coe_smul,
      smul_eq_mul, inv_mul_cancel₀ (ne h), ENNReal.coe_one]
  · simp [zero h, h]
  · rw [smul_inv_smul₀ (ne h)]
  · simp [zero h]

theorem Setup.exists_moves [G.SplitPlaces] [FaithfulSMul K X] (H : Setup P K 𝔪 rel 𝓜) :
    ∃ V : Frobenius P K, ∀ q, Separated P 𝓜 q → V.Moves q 𝓜 := by
  obtain ⟨g, m, near⟩ := H.exists_elements
  obtain ⟨V, above⟩ := exists_frobenius_of_elements m
  refine ⟨V, fun q separated C Ω Ω' cC cΩ oΩ' into ε pos => ?_⟩
  have mC (p) := m p cC.measurableSet
  have := integral_le_of_tendsto_most (F := views P 𝓜) (μ := fun j => (spectrum P j.1).μ)
    (f := fun j => (g j.1 ⁻¹' C).indicator ((spectrum P j.1).dens j.2.depth (j.2.Z Ω j.2.u) (j.2.Z Ω' (j.2.u + log j.1))))
    (fun j => (Spectrum.integrable_dens _ _ _).indicator (mC _)) one_pos
    (fun j => (Spectrum.dens_le _ _ _ j.2.depth_pos).mono fun x h => indicator_apply_le' (fun _ => h.trans
      ((sub_le_self _ (CompleteMetricLattice.val_nonneg _)).trans ((CompleteMetricLattice.val_le_mass _).trans_eq G.dim_eq))) fun _ => zero_le_one)
    (fun η hη => mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => by
      obtain ⟨k, carries, lim⟩ := H.exists_limit (p := Prod.fst) (v := Prod.snd) tendsto_id h𝒰
      by_cases mem : k ∈ C
      · exact (carries cΩ oΩ'.isClosed_compl (fun x hx => not_not.2 (into k mem x hx)) η hη).mono fun x h =>
          indicator_apply_le' (fun _ => by simpa using h) fun _ => hη.le
      · exact ((lim.congr_dist (near.mono_left h𝒰)).eventually (cC.compl_mem_nhds mem)).mono fun x h =>
          indicator_apply_le' (fun k => (h k).elim) fun _ => hη.le) pos
  obtain ⟨k, h⟩ := (eventually_views.1 this q separated).exists
  filter_upwards [h] with Z h
  obtain ⟨s, h⟩ := h.exists
  refine ⟨exp s, exp_pos s, h.mono fun p h u => ?_⟩
  rw [above, Spectrum.lengthMod_part _ _ _ (by positivity) (mC p), ← integral_indicator (mC p), mul_left_comm ε]
  refine mul_le_mul_of_nonneg_left ((h u).trans (mul_le_mul_of_nonneg_left ?_ pos.le)) (by positivity)
  rw [Spectrum.real_univ]
  by_cases hp : p.Prime
  · exact (P.size_eq hp).le
  · simpa [P.eq_zero hp] using log_natCast_nonneg p

end LocalStep

end FontaineMazurTheory.Monodromy
