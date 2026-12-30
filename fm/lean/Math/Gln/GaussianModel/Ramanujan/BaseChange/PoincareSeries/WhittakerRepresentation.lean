import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.CuspVolume
import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise ComplexConjugate
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {a : E} {F f φ : GA n E → ℂ}

instance : Countable (GL (Fin n) E ⧸ unipotents n E) := Quotient.countable

theorem series_left {M : Type} [AddCommMonoid M] [TopologicalSpace M] {F : GA n E → M} (left : ∀ y g, F (global (upper y) * g) = F g) (γ g) :
    series F (global γ * g) = series F g := by
  rw [series, ← (MulAction.toPerm γ).tsum_eq]
  refine tsum_congr fun q => ?_
  obtain ⟨y, e⟩ := mem_unipotents.1 (QuotientGroup.eq.1 ((QuotientGroup.out_eq' (γ • q)).trans (MulAction.Quotient.mk_smul_out _ γ q).symm))
  rw [← left y (_ * g), e]
  simp [mul_assoc]

theorem series_mul_right {M : Type} [AddCommMonoid M] [TopologicalSpace M] (F : GA n E → M) (g x) :
    series F (g * x) = series (fun g => F (g * x)) g := by simp only [series, mul_assoc]

theorem unramified_series (u : IsUnramified v F) : IsUnramified v (series F) := fun k m g => by simp only [series_mul_right, u k m]

theorem unramified_seed (u : IsUnramified v f) : IsUnramified v (seed a f) := fun k m g => by simp only [seed, ← mul_assoc, u k m]

theorem IsSeed.measurable_series (s : IsSeed a F) : Measurable (series F) := .tsum fun _ => s.measurable.comp (measurable_const_mul _)

theorem IsSeed.series_global (s : IsSeed a F) (γ g) : series F (global γ * g) = series F g :=
  series_left (by simp [global_upper, s.left, simple_rat]) γ g

theorem IsSeed.series_bounded (s : IsSeed a F) : ∃ C : ℝ≥0, ∀ g, ‖series F g‖ₑ ≤ C :=
  s.bounded.imp fun _ l g => enorm_tsum_le_tsum_enorm.trans (l g)

theorem IsSeed.support_series_subset_slab (s : IsSeed a F) : ∃ T, (series F).support ⊆ Change.boundedDeterminantSet₂ n E T :=
  s.slab.imp fun T l => Function.support_subset_iff'.2 fun g o => (tsum_congr fun _ => Function.support_subset_iff'.1 l _ <| by
    rwa [mem_boundedDeterminantSet_iff, detPos_mul, detPos_global, zero_add]).trans tsum_zero

theorem IsSeed.series_memLp (s : IsSeed a F) (p) : MemLp (series F) p (vol n E) := by
  obtain ⟨C, b⟩ := s.series_bounded
  obtain ⟨T, l⟩ := s.support_series_subset_slab
  exact (memLp_top_of_bound_enorm s.measurable_series.aestronglyMeasurable C (.of_forall b)).mono_exponent_of_measure_support_ne_top
    (Function.support_subset_iff'.1 l) (vol_slab_lt_top T).ne le_top

namespace Series

theorem addChar_neg_simple_eq_mul (y z : Above n → Adele E) : adeleClassCharacter a (-simple y) = adeleClassCharacter a (simple z) * adeleClassCharacter a (-simple (umul y z)) := by
  rw [← AddChar.map_add_eq_mul, simple_unipotentMul]; simp

theorem addChar_neg_simple_rat_mul (γ) (y : Above n → Adele E) : adeleClassCharacter a (-simple (umul (rat γ) y)) = adeleClassCharacter a (-simple y) := by
  simp only [simple_unipotentMul, AddChar.map_neg_eq_inv, AddChar.map_add_eq_mul, simple_rat, addChar_algebraMap_eq_one, one_mul]

theorem waveRightInvariant (γ) (y : Above n → Adele E) : adeleClassCharacter a (-simple (umul y (rat γ))) = adeleClassCharacter a (-simple y) := by
  rw [addChar_neg_simple_eq_mul y (rat γ), simple_rat, addChar_algebraMap_eq_one, one_mul]

variable (n E) in
theorem exists_tile_subset : ∃ K, IsCompact K ∧ tile n E ⊆ K :=
  have ⟨_, _, l⟩ := exists_domain_subset E
  ⟨_, isCompact_univ_pi fun _ => isCompact_cube, Set.pi_mono fun _ _ => l⟩

def Narrow (F : GA n E → ℂ) : Prop := ∃ C, IsCompact C ∧ ∀ g, F g ≠ 0 → ∃ y, upper y * g ∈ C

theorem Narrow.rational (s : Narrow F) : ∃ C, IsCompact C ∧ ∀ (g) (q : GL (Fin n) E ⧸ unipotents n E),
    F (global q.out⁻¹ * g) ≠ 0 → ∃ γ, global γ * g ∈ C ∧ QuotientGroup.mk γ⁻¹ = q := by
  obtain ⟨C, c, h⟩ := s
  obtain ⟨K, k, l⟩ := exists_tile_subset n E
  refine ⟨_, (k.image continuous_upper).mul c, fun g q ne => ?_⟩
  obtain ⟨y, m⟩ := h _ ne
  obtain ⟨δ, p, -⟩ := existsUnique_cell_left (uinv y)
  refine ⟨upper δ * q.out⁻¹, ⟨_, ⟨_, l p, rfl⟩, _, m, by simp [upper_unipotentMul, upper_unipotentInv, global_upper, mul_assoc]⟩, ?_⟩
  rw [_root_.mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ (inv_mem (mem_unipotents.2 ⟨δ, rfl⟩)), QuotientGroup.out_eq']

theorem Narrow.isSeed (s : Narrow F) (c : Continuous F) (left : ∀ y g, F (upper y * g) = adeleClassCharacter a (simple y) * F g) : IsSeed a F := by
  obtain ⟨K, k, r⟩ := s.rational
  obtain ⟨N, card⟩ := exists_multiplicity k
  obtain ⟨C, k, h⟩ := s
  obtain ⟨B, b⟩ := k.bddAbove_image c.nnnorm.continuousOn
  refine ⟨c.measurable, left, (exists_subset_slab_of_isCompact₂ k).imp fun T l g ne => (h g ne).elim fun y m => by simpa [mem_boundedDeterminantSet_iff] using l m, N * B, fun g => ?_⟩
  let S : Set (GL (Fin n) E ⧸ unipotents n E) := (fun γ => QuotientGroup.mk γ⁻¹) '' {γ | global γ * g ∈ K}
  calc
    _ ≤ ∑' q, S.indicator (fun _ => (B : ℝ≥0∞)) q := ENNReal.tsum_le_tsum fun q => by
      by_cases z : F (global q.out⁻¹ * g) = 0
      · simp only [z, enorm_zero, zero_le]
      obtain ⟨y, m⟩ := h _ z
      rw [Set.indicator_of_mem (show q ∈ S from r g q z), enorm_le_coe, ← NNReal.coe_le_coe]
      simpa [left] using NNReal.coe_le_coe.2 (b ⟨_, m, rfl⟩)
    _ ≤ _ := by
      grw [← tsum_subtype, ENNReal.tsum_set_const, show S.encard ≤ N from (Set.encard_image_le ..).trans (card g)]; simp

theorem Narrow.continuous (s : Narrow F) (c : Continuous F) : Continuous (series F) := by
  obtain ⟨C, k, r⟩ := s.rational
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨K, l, m⟩ := exists_compact_mem_nhds g
  have f := (finite_moves l k).image fun γ => (QuotientGroup.mk γ⁻¹ : _ ⧸ unipotents n E)
  refine (continuous_finsetSum f.toFinset fun q _ => c.comp (continuous_const_mul (global q.out⁻¹))).continuousAt.congr ?_
  filter_upwards [m] with x p
  exact (tsum_eq_sum' fun q ne => f.mem_toFinset.2 ((r x q ne).imp fun _ h => ⟨⟨x, p, h.1⟩, h.2⟩)).symm

theorem continuous_integrand (c : Continuous f) (g) : Continuous fun y => f (upper y * g) * adeleClassCharacter a (-simple y) :=
  (c.comp (continuous_upper.mul_const g)).mul (continuous_additiveCharacter₆.comp continuous_simple.neg)

theorem narrow_seed (k : HasCompactSupport f) : Narrow (seed a f) := ⟨_, k, fun g ne => by
  contrapose! ne
  simp [seed, fun y => image_eq_zero_of_notMem_tsupport (ne y)]⟩

theorem continuous_mean (c : Continuous f) (k : HasCompactSupport f) (μ : Measure (Above n → Adele E)) [IsFiniteMeasureOnCompacts μ] :
    Continuous fun g => ∫ y, f (upper y * g) * adeleClassCharacter a (-simple y) ∂μ := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨K, l, m⟩ := exists_compact_mem_nhds g
  refine (continuousOn_integral_of_compact_support (isClosedEmbedding_upper.isCompact_preimage (k.isCompact.mul l.inv))
    (Continuous.continuousOn (by fun_prop)) fun x y p o => ?_).continuousAt m
  rw [image_eq_zero_of_notMem_tsupport (f := f) fun h => o ⟨_, h, _, Set.inv_mem_inv.2 p, mul_inv_cancel_right _ x⟩, zero_mul]

theorem compact_whittaker (k : HasCompactSupport f) : ∃ C, IsCompact C ∧ ∀ g ∉ C, ∀ᵐ y ∂cell E (Above n), f (upper y * g) = 0 := by
  obtain ⟨K, c, l⟩ := exists_tile_subset n E
  refine ⟨_, (c.image continuous_upper).inv.mul k, fun g o => ?_⟩
  rw [cell_eq]
  exact ae_restrict_of_forall_mem measurable_tile fun y m => image_eq_zero_of_notMem_tsupport fun h =>
    o ⟨_, Set.inv_mem_inv.2 ⟨y, l m, rfl⟩, _, h, inv_mul_cancel_left _ g⟩

end Series

open Series

theorem seed_upper (y g) : seed a f (upper y * g) = adeleClassCharacter a (simple y) * seed a f g := by
  rw [seed, seed, ← integral_const_mul, eq_comm, ← integral_unipotentMul_right y]
  congr 1; ext z
  rw [addChar_neg_simple_eq_mul z y, upper_unipotentMul, mul_assoc, mul_left_comm]

theorem whittaker_upper (left : ∀ γ g, φ (global γ * g) = φ g) (y g) : whittaker a φ (upper y * g) = adeleClassCharacter a (simple y) * whittaker a φ g := by
  rw [whittaker, whittaker, eq_comm, ← integral_cell_unipotentMul_right (fun γ z => by rw [addChar_neg_simple_rat_mul, upper_unipotentMul, ← global_upper, mul_assoc, left]) y,
    ← integral_const_mul]
  congr 1; ext z
  rw [addChar_neg_simple_eq_mul z y, upper_unipotentMul, mul_assoc, mul_left_comm]

theorem continuous_whittaker (c : Continuous φ) : Continuous (whittaker a φ) := by
  obtain ⟨K, k, l⟩ := exists_tile_subset n E
  unfold whittaker
  rw [cell_eq, ← tile, ← Set.inter_eq_right.2 l, ← Measure.restrict_restrict k.measurableSet]
  exact continuous_parametric_integral_of_continuous (by fun_prop) k

theorem isSeed_seed (c : Continuous f) (k : HasCompactSupport f) (a : E) : IsSeed a (seed a f) :=
  (narrow_seed k).isSeed (continuous_mean c k _) seed_upper

theorem IsTest.isCompactSeed (t : IsTest f) (a : E) : IsCompactSeed a (seed a f) :=
  ⟨continuous_mean t.1 t.2 _, seed_upper, narrow_seed t.2, t.3.mono fun _ => unramified_seed⟩

theorem IsCompactSeed.isSeed (s : IsCompactSeed a F) : IsSeed a F := Narrow.isSeed s.compact s.continuous s.left

theorem IsCompactSeed.continuous_series (s : IsCompactSeed a F) : Continuous (series F) := Narrow.continuous s.compact s.continuous

theorem IsCompactSeed.compact_series (s : IsCompactSeed a F) : ∃ C, IsCompact C ∧ ∀ g, series F g ≠ 0 → ∃ γ, global γ * g ∈ C :=
  (Narrow.rational s.compact).imp fun _ => .imp_right fun r g => not_imp_comm.1 fun o =>
    (tsum_congr fun q => not_imp_comm.1 (r g q) fun ⟨γ, m, _⟩ => o ⟨γ, m⟩).trans tsum_zero

theorem hasCompactSupport_whittaker (k : HasCompactSupport f) : HasCompactSupport (whittaker a f) :=
  have ⟨_, c, z⟩ := compact_whittaker k
  .intro c fun g o => integral_eq_zero_of_ae ((z g o).mono fun y e => by simp [e])

theorem poincare_eq_tsum (c : Continuous f) (k : HasCompactSupport f) (g) : poincare a f g = ∑' γ, whittaker a f (global γ * g) := by
  let e : (GL (Fin n) E ⧸ unipotents n E) × (Above n → E) ≃ GL (Fin n) E := .ofBijective (fun p => upper p.2 * p.1.out⁻¹) <| by
    refine ⟨fun ⟨p, y⟩ ⟨q, z⟩ e => ?_, fun γ => ?_⟩
    · obtain rfl : p = q := by
        simpa [fun y => mem_unipotents.2 ⟨y, rfl⟩] using congr((QuotientGroup.mk ($e)⁻¹ : _ ⧸ unipotents n E))
      rw [upper_injective (mul_right_cancel e : upper y = upper z)]
    obtain ⟨y, e⟩ := mem_unipotents.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk γ⁻¹)).symm)
    exact ⟨(QuotientGroup.mk γ⁻¹, y), by simp [e]⟩
  have s : Summable fun γ => whittaker a f (global γ * g) := summable_of_hasFiniteSupport <|
    (finite_moves isCompact_singleton (hasCompactSupport_whittaker k)).subset fun _ ne => ⟨g, rfl, subset_tsupport _ ne⟩
  refine .trans ?_ ((e.summable_iff.2 s).tsum_prod.symm.trans (e.tsum_eq fun γ => whittaker a f (global γ * g)))
  refine tsum_congr fun q => (tsum_integral_cell_right ?_).symm.trans (tsum_congr fun δ => ?_)
  · exact (continuous_integrand c _).integrable_of_hasCompactSupport
      ((k.comp_homeomorph (.mulRight _)).comp_isClosedEmbedding isClosedEmbedding_upper).mul_right
  · simp only [Function.comp_apply, whittaker, e, Equiv.ofBijective_apply, waveRightInvariant, upper_unipotentMul, map_mul, global_upper, mul_assoc]

theorem poincare_eq (c : Continuous f) (k : HasCompactSupport f) (g) :
    poincare a f g = ∫ y, (∑' γ, f (upper y * global γ * g)) * adeleClassCharacter a (-simple y) ∂cell E (Above n) := by
  obtain ⟨C, l, z⟩ := compact_whittaker k
  simp only [poincare_eq_tsum c k, ← tsum_mul_right, mul_assoc, whittaker]
  apply integral_tsum_of_summable_integral_norm
  · exact fun _ => integrable_cell (continuous_integrand c _)
  apply summable_of_hasFiniteSupport
  exact (finite_moves isCompact_singleton l).subset fun γ ne =>
    ⟨g, rfl, by_contra fun o => ne (integral_eq_zero_of_ae ((z _ o).mono fun y e => by simp [e]))⟩

theorem integral_poincare (c : Continuous f) (k : HasCompactSupport f) (c' : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) :
    ∫ g, φ g * conj (poincare a f g) ∂vol n E = ∫ g, whittaker a φ g * conj (f g) ∂.haar := by
  have swap {G : GA n E → (Above n → Adele E) → ℂ} (c : Continuous G.uncurry) {C} (k : IsCompact C) (z : ∀ g ∉ C, ∀ y ∈ tile n E, G g y = 0) :
      ∫ g, ∫ y, G g y ∂cell E (Above n) ∂.haar = ∫ y, ∫ g, G g y ∂.haar ∂cell E (Above n) := by
    obtain ⟨K, t, l⟩ := exists_tile_subset n E
    apply integral_integral_swap
    rw [cell_eq, ← Measure.restrict_univ (μ := .haar), Measure.prod_restrict]
    exact (c.continuousOn.integrableOn_compact (k.prod t)).of_forall_sdiff_eq_zero (.prod .univ measurable_tile) fun p m =>
      z _ (fun h => m.2 ⟨h, l m.1.2⟩) _ m.1.2
  obtain ⟨K, t, l⟩ := exists_tile_subset n E
  have w := continuous_whittaker (a := a) c
  calc
    _ = ∫ g, φ g * conj (whittaker a f g) ∂.haar := by
      rw [← integral_vol_tsum (f := fun g => φ g * conj (whittaker a f g))
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) ((hasCompactSupport_whittaker k).comp_left (map_zero conj)).mul_left)]
      simp only [left, poincare_eq_tsum c k, tsum_mul_left, Complex.conj_tsum]
    _ = ∫ y, ∫ g, φ g * conj (f (upper y * g) * adeleClassCharacter a (-simple y)) ∂.haar ∂cell E (Above n) := by
      simp only [whittaker, ← integral_conj, ← integral_const_mul]
      refine swap (by fun_prop) ((t.image continuous_upper).inv.mul k) fun g o y m => ?_
      simp [image_eq_zero_of_notMem_tsupport (f := f) fun h => o ⟨_, Set.inv_mem_inv.2 ⟨y, l m, rfl⟩, _, h, inv_mul_cancel_left _ g⟩]
    _ = ∫ y, ∫ g, φ (upper (uinv y) * g) * adeleClassCharacter a (-simple (uinv y)) * conj (f g) ∂.haar ∂cell E (Above n) := by
      congr 1; ext y
      rw [← integral_mul_left_eq_self _ (upper y)⁻¹]
      congr! 2 with g
      rw [mul_inv_cancel_left, upper_unipotentInv, simple_unipotentInv, AddChar.map_neg_eq_inv _ (-_), Complex.inv_eq_conj (norm_additiveCharacter₄ _), map_mul]; ring
    _ = _ := by
      rw [← swap (by fun_prop) k fun g o y _ => by simp [image_eq_zero_of_notMem_tsupport o]]
      congr! 2 with g
      rw [integral_mul_const, whittaker, integral_cell_unipotentInv (f := fun y => φ (upper y * g) * adeleClassCharacter a (-simple y)) fun γ z => by
        rw [addChar_neg_simple_rat_mul, upper_unipotentMul, ← global_upper, mul_assoc, left]]

end RamanujanBound.Change
