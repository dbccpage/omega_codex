import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.MeasurableGoodPlaces
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.OneIndex
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Limit
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set

def squash {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (B : ℝ) (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag L := (((2 * B)⁻¹ : ℝ) • GaussianFoundations.Flag.shift (clip y (-B) B) (-B))

variable {W : HeightedPlaceSystem} {X : Colours W}

section
variable {Ω : Type} {t η E B δ Δ : ℝ} {y z y' z' : W.Flag Ω} {ω : W.Place}

structure Rel (t η E : ℝ) (y' y : W.Flag Ω) : Prop where
  nonneg : 0 ≤ t
  small : t * √η ≤ E
  cap : y' ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)
  near : dist y (GaussianFoundations.Flag.shift ((t : ℝ) • y') (t / 4)) ≤ E

theorem d1_squash {S : System} {y z : S.Flag Ω} (hB : 0 < B) (h : dist y z ≤ 2 * B * δ) : dist₁ (squash B y) (squash B z) ≤ δ := by
  rw [squash, squash, d1_dil (by positivity), d1_shift, inv_mul_le_iff₀ (by positivity)]
  exact (distOne_clip_le ..).trans ((d1_le ..).trans (by simpa using h))

variable [Finite Ω] [Nonempty Ω]

theorem Rel.move (h : Rel t η E y' y) (e : Equiv.Perm Ω) : Rel t η E (W.move e y') (W.move e y) :=
  ⟨h.nonneg, h.small, by rw [System.move_eq]; exact Average.inCap_push (W.embed_map e).toIsSpec h.cap, by
    rw [← W.move_dil, ← W.move_shift, W.dist_move]; exact h.near⟩

theorem Rel.le (h : Rel t η E y' y) (k : Rel t η E z' z) (d : SingleIndex.dAt ω Δ y' z' ≤ η) {Δ' : ℝ} (le : Δ' ≤ Δ) :
    distAt ω Δ' y z ≤ 3 * E := by
  have a := Average.inCap_push ((W.red ω Δ).grade Ω) h.cap
  have b := Average.inCap_push ((W.red ω Δ).grade Ω) k.cap
  rw [← System.Hom.flag_eq_map] at a b
  have d' := Average.dist_sq_le_d1 (FiniteCoverTheory.Flags.InCap.le_shift a b) (FiniteCoverTheory.Flags.InCap.le_shift b a)
  rw [zero_sub, neg_neg, one_mul] at d'
  refine (Average.monotone_dist W ω y z le).trans ((distAt_le (r := E) ?_ h.near k.near).trans (by linarith))
  simp only [distAt, System.Hom.flag_shift, System.Hom.flag_dil, dist_shift, dist_dil h.nonneg]
  exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (d'.trans d)) h.nonneg).trans h.small

omit [Finite Ω] [Nonempty Ω] in
theorem marks_mono {R R' H : ℝ} {C : ℝ → X.Γ → W.Flag Ω} (h : SingleIndex.Marks X R δ H C) (p : 0 < R) (le : R ≤ R') :
    SingleIndex.Marks X R' δ H C :=
  ⟨h.simple.imp fun _ a => ⟨a.1, a.2.trans le⟩, h.cap, h.height,
    fun _ _ _ _ _ a b => h.close _ _ _ _ _ (a.trans (inv_anti₀ p le)) (b.trans (inv_anti₀ p le))⟩

structure Rescaled (x t η E δ r : ℝ) (C' C : ℝ → X.Γ → W.Flag Ω) : Prop where
  nonneg : 0 ≤ x
  rel {x' s : ℝ} (a) : x ≤ x' → 0 < s → Rel t η E (twisted C' x' (t * s) a) (twisted C x' s a)
  fixed {ω Δ u z} {e : Equiv.Perm Ω} : distAt ω Δ (C u z) (W.move e (C u z)) ≤ r → SingleIndex.dAt ω Δ (C' u z) (W.move e (C' u z)) ≤ δ

variable {x r s ν : ℝ} {C' C : ℝ → X.Γ → W.Flag Ω}
omit [Finite Ω] [Nonempty Ω]

theorem Rescaled.graph (h : Rescaled x t η E δ r C' C) (hs : 0 < s) (hν : 1 ≤ ν) (γ) :
    Rel t η E (X.graph x (t * s) C' ν γ) (X.graph x s C ν γ) := by
  rw [graph_eq, graph_eq, mul_left_comm]
  exact h.rel _ (le_mul_of_one_le_left h.nonneg hν) (by positivity)

theorem Rescaled.horizontal (h : Rescaled x t η E δ r C' C) (hs : 0 < s) (hν : 0 < ν) (γ) :
    Rel t η E (X.horizontal x (ν * (t * s)) C' γ) (X.horizontal x (ν * s) C γ) := by
  rw [horizontal_eq, horizontal_eq, mul_left_comm]
  exact h.rel _ le_rfl (by positivity)

end

variable {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {μ ε : ℝ} {x H : I → ℝ}
  {C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)}

theorem rescale (h : X.Regular μ C) (m : X.Means) (hx : Tendsto x I.𝒰 atTop)
    (low : ∀ ε > 0, ∀ᶠ i in I.𝒰, ∀ u z, ∃ y, dist (C i u z) y ≤ ε * √(I.U i) ∧ W.height y ≤ .ofReal (H i)) (hε : 0 < ε) :
    ∃ η > 0, η ≤ ε ∧ ∃ t : I → ℝ, (∀ i, 1 ≤ t i) ∧ I.HasSize t 0 ∧ ∀ δ > 0, ∀ δ' > 0, ∀ᶠ i in I.𝒰, ∃ C',
      SingleIndex.Marks X (Real.exp (2 * μ * I.U i)) δ (H i) C' ∧ Rescaled (x i) (t i) η (ε * √(I.U i)) δ' (δ' * √(I.U i)) C' (C i) := by
  have ε3 : 0 < ε / 3 := by positivity
  obtain ⟨b, b1, cl⟩ := exists_uniform_dist_clip_le h ε3
  obtain ⟨N, sim, poly⟩ := h.simple
  have b0 : 0 < b := by linarith
  have μ0 := h.pos
  refine ⟨min ((ε / (2 * b)) ^ 2) ε, by positivity, min_le_right _ _, fun i => 2 * (b * √(I.U i)),
    fun i => by nlinarith [I.one_le_sqrt i], (I.hasSize_sqrt.const_mul b0).const_mul two_pos, fun δ hδ δ' hδ' => ?_⟩
  obtain ⟨κ, hκ, κ₁, κ₂, κ₃⟩ : ∃ κ > 0, κ ≤ δ / 2 ∧ κ ≤ δ' / 2 ∧ κ ≤ ε / 3 :=
    ⟨min (δ / 2) (min (δ' / 2) (ε / 3)), by positivity, by simp⟩
  filter_upwards [cl, low κ hκ, uniform_close h hδ, hx.eventually_ge_atTop 0,
    hx.eventually_forall_ge_atTop ((usable_window m).and (Metric.tendsto_nhds.1 tendsto_mass (ε / 3 / b) (by positivity))),
    poly.negligible.eventually_lt (b := 2 * μ) (by positivity), (I.tendsto_exp μ0).eventually_ge_atTop 2]
    with i cl low close x0 us idx two
  have U0 := I.sqrt_pos i
  have B0 := mul_pos b0 U0
  obtain ⟨f, hf⟩ : ∃ f : W.Flag (Ω i) → W.Flag (Ω i), ∀ y ∈ range (C i).uncurry,
      dist y (f y) ≤ κ * √(I.U i) ∧ W.height (f y) ≤ .ofReal (H i) := by
    have : ∀ y ∈ range (C i).uncurry, ∃ z, dist y z ≤ κ * √(I.U i) ∧ W.height z ≤ .ofReal (H i) :=
      forall_mem_range.2 fun _ => low _ _
    choose! f hf using this
    exact ⟨f, hf⟩
  replace hf (u z) := hf (C i u z) ⟨(u, z), rfl⟩
  have fδ (u z) : dist (f (C i u z)) (C i u z) ≤ δ / 2 * √(I.U i) := by grw [dist_comm, (hf u z).1, κ₁]
  have fδ' (u z) : dist (f (C i u z)) (C i u z) ≤ δ' / 2 * √(I.U i) := by grw [dist_comm, (hf u z).1, κ₂]
  have fε (u z) : dist (C i u z) (f (C i u z)) ≤ ε / 3 * √(I.U i) := by grw [(hf u z).1, κ₃]
  have room {δ : ℝ} (hδ : 0 < δ) : δ * √(I.U i) + 2 * (δ / 2 * √(I.U i)) ≤ 2 * (b * √(I.U i)) * δ := by nlinarith [mul_pos hδ U0]
  have sim' (u) := (sim i u).comp fun y => squash (b * √(I.U i)) (f y)
  have cap (y : W.Flag (Ω i)) : squash (b * √(I.U i)) y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) :=
    FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.dil (FiniteCoverTheory.Flags.InCap.shift (Average.inCap_clip' y b0 _) _) (by positivity)) (le_of_eq (by field_simp; ring)) (by simp)
  refine ⟨fun u z => squash (b * √(I.U i)) (f (C i u z)), ⟨⟨N i, sim', (le_abs_self _).trans idx.le⟩, fun _ _ => cap _,
    fun u z => ?_, fun u u' γ γ' σ p q => d1_squash B0 (le_trans ?_ (room hδ))⟩, x0, fun {x' s} a le hs => ?_, fun {ω Δ u z e} d => ?_⟩
  · rw [squash, Average.height_dil, Average.height_shift]
    exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (by nlinarith [I.one_le_sqrt i])))).trans
      ((Average.height_clip_le_height ..).trans (hf u z).2)
  · have : 2 * (Real.exp (2 * μ * I.U i))⁻¹ ≤ Real.exp (-μ * I.U i) :=
      (mul_le_mul_of_nonneg_right two (by positivity)).trans_eq (by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring)
    exact ((dist_triangle4 _ _ _ _).trans (add_le_add_three (fδ _ _) (close u u' γ γ' σ (by linarith))
      ((dist_comm _ _).trans_le (fδ _ _)))).trans (by linarith)
  · obtain ⟨u, half⟩ := us x' le
    have v := visible_placed (sim i) x' a
    have v' := visible_placed sim' x' a
    refine ⟨by positivity, ?_, u.inCap (by positivity) v' fun _ => cap _, ?_⟩
    · grw [min_le_left, Real.sqrt_sq (by positivity)]
      exact le_of_eq (by field_simp)
    have d₁ := u.dist_le (B := ε / 3 * √(I.U i) + ε / 3 * √(I.U i)) hs v
      (v'.comp fun y => GaussianFoundations.Flag.shift ((2 * (b * √(I.U i)) : ℝ) • y : GaussianFoundations.Flag _) (b * √(I.U i))) fun ω _ => by
      simp only [placed, squash]
      rw [dil_inv_dil (by positivity), GaussianFoundations.Flag.shift_shift, neg_add_cancel, GaussianFoundations.Flag.shift_zero]
      exact (dist_triangle _ _ _).trans (add_le_add (cl _ _) ((dist_truncation_le ..).trans (fε _ _)))
    rw [u.affine hs v' (by positivity)] at d₁
    refine ((dist_triangle _ _ _).trans (add_le_add d₁ (dist_shift_self ..).le)).trans ?_
    rw [Real.dist_eq, lt_div_iff₀ b0] at half
    rw [W.rate_eq, Real.sqrt_one, show 2 * (b * √(I.U i)) / 4 = 1 / 2 * (b * √(I.U i)) by ring, ← sub_mul, abs_mul, abs_of_pos B0]
    nlinarith
  · have k := (distAt_le d (fδ' u z) ((W.dist_move e ..).trans_le (fδ' u z))).trans (room hδ')
    simpa only [SingleIndex.dAt, squash, W.move_dil, W.move_shift, W.move_truncate, System.Hom.flag_dil, System.Hom.flag_shift,
      System.Hom.flag_truncate] using d1_squash B0 k

end ShtukaTheory.Positive.Cover.Limit
