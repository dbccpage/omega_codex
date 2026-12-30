import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Product
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Matrices

noncomputable section
namespace AutomorphicGLn.Family.Haar
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n n' r s : ℕ} {H H' H'' S : Set (G k n)} {μ μ' ν : Measure (G k n)}
  {E : Type*} [NormedAddCommGroup E] {a : G k n}
  (e : r + s = n)

def blockMap (p : G k r × G k s × (Fin s → Fin r → realAdeles k)) : G k n := block e p.1 (.of fun i j => (p.2.2 i j).1) p.2.1

theorem continuous_blockMap : Continuous (blockMap (k := k) e) :=
  continuous_block e continuous_fst (continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop) continuous_snd.fst

theorem continuous_absDet_rpow (t : ℝ) : Continuous fun g : G k n => absDet g ^ t :=
  continuous_absDet.rpow_const fun g => .inl (absDet_pos g).ne'

@[fun_prop] theorem measurable_blockWeight : Measurable (blockWeight r : G k s → _) :=
  (continuous_absDet_rpow _).measurable.ennreal_ofReal

variable (k) in
def parabolic : Measure (G k n) :=
  (((haarOn (real k r)).prod ((haarOn (real k s)).prod volume)).withDensity fun p => blockWeight r p.2.1).map (blockMap e)

theorem lintegral_parabolic {F : G k n → ℝ≥0∞} (hF : Measurable F) : ∫⁻ g, F g ∂parabolic k e =
    ∫⁻ h, ∫⁻ g, blockWeight r g * matInt (fun x => F (block e h x g)) ∂haarOn (real k s) ∂haarOn (real k r) := by
  have m := (continuous_blockMap (k := k) e).measurable
  rw [parabolic, lintegral_map hF m, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun h => ?_
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ (by fun_prop)]
  exact lintegral_congr fun g => lintegral_const_mul' (blockWeight r g) _ ENNReal.ofReal_ne_top

theorem finite_parabolic : IsFiniteMeasureOnCompacts (parabolic k e) := by
  refine ⟨fun C hC => ?_⟩
  have hD : IsCompact (⋃ i, ⋃ j, (fun g : G k n => g i j) '' (C ∪ C⁻¹)) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => (hC.union hC.inv).image (continuous_entry i j)
  have mem (g) (hg : g ∈ C ∪ C⁻¹) (i j) : g i j ∈ ⋃ i, ⋃ j, (fun g : G k n => g i j) '' (C ∪ C⁻¹) :=
    Set.mem_iUnion₂.2 ⟨i, j, g, hg, rfl⟩
  generalize ⋃ i, ⋃ j, (fun g : G k n => g i j) '' (C ∪ C⁻¹) = D at hD mem
  have cl : Topology.IsClosedEmbedding (Subtype.val : realAdeles k → _) := isClosed_realAdeles.isClosedEmbedding_subtypeVal
  have cpt := (isCompact_of_entries (n := r) hD).prod ((isCompact_of_entries (n := s) hD).prod
    (isCompact_univ_pi fun _ : Fin s => isCompact_univ_pi fun _ : Fin r => cl.isCompact_preimage hD))
  rw [parabolic, Measure.map_apply (continuous_blockMap e).measurable hC.measurableSet]
  have : IsLocallyFiniteMeasure ((haarOn (real k s : Set (G k s))).prod (volume : Measure (Fin s → Fin r → realAdeles k))) :=
    have : IsLocallyFiniteMeasure (volume : Measure (Fin s → Fin r → realAdeles k)) := inferInstance
    inferInstance
  have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := (haarOn (real k r : Set (G k r))).prod ((haarOn (real k s : Set (G k s))).prod
    (volume : Measure (Fin s → Fin r → realAdeles k)))) (f := fun p => absDet p.2.1 ^ (-(r / 2) : ℝ))
    ((continuous_absDet_rpow _).comp continuous_snd.fst)
  unfold blockWeight
  refine lt_of_le_of_lt (measure_mono fun p hp => ?_) cpt.measure_lt_top
  have h1 (i j) := mem _ (.inl hp) (split e i) (split e j)
  have h2 (i j) := mem _ (.inr (Set.inv_mem_inv.2 (show blockMap e p ∈ C from hp))) (split e i) (split e j)
  simp only [blockMap, block_inv, block_apply] at h1 h2
  exact ⟨⟨fun i j => h1 (.inl i) (.inl j), fun i j => h2 (.inl i) (.inl j)⟩,
    ⟨fun i j => h1 (.inr i) (.inr j), fun i j => h2 (.inr i) (.inr j)⟩, fun i _ j _ => h1 (.inr i) (.inl j)⟩

variable [IsImaginaryQuadratic k]

theorem isHaar_real : IsHaar (real k n : Set (G k n)) (haarOn (real k n)) := (IsClosedSub.of _ isClosed_real).isHaar

variable {a : G k r} {b : G k s} {c : Matrix (Fin s) (Fin r) (Adele k)}

theorem parabolic_mul_left (ha : a ∈ real k r) (hb : b ∈ real k s) (hc : ∀ i j, c i j ∈ realAdeles k) :
    (parabolic k e).map (block e a c b * ·) = parabolic k e := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_const_mul _), lintegral_parabolic e hF, lintegral_parabolic e (by fun_prop)]
  refine Eq.trans (lintegral_congr_ae ((isHaar_ae_mem isHaar_real).mono fun h hh => ?_)) (isHaar_lintegral_mul_left isHaar_real ha _)
  refine Eq.trans (lintegral_congr fun g => ?_) (isHaar_lintegral_mul_left isHaar_real hb _)
  simp only [block_mul]
  rw [matInt_mul_left (fun x => F (block e (a * h) (c * h.1 + x) (b * g))) hb, matInt_add (fun x => F (block e (a * h) x (b * g))), blockWeight_mul]
  · ring
  · exact fun i j => sum_mem fun l _ => mul_mem (hc i l) (mem_real_iff.1 hh l j)

theorem parabolic_mul_right (u : ∀ n, Unimodular (real k n : Set (G k n))) (ha : a ∈ real k r) (hb : b ∈ real k s)
    (hc : ∀ i j, c i j ∈ realAdeles k) :
    (parabolic k e).map (· * block e a c b) = (blockWeight s a * blockWeight r b⁻¹) • parabolic k e := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have ne : blockWeight s a * blockWeight r b⁻¹ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_map hF (measurable_mul_const _), lintegral_smul_measure, lintegral_parabolic e hF, lintegral_parabolic e (by fun_prop)]
  simp only [smul_eq_mul, ← lintegral_const_mul' _ _ ne]
  refine Eq.trans (lintegral_congr fun h => ?_) ((u r).lintegral_mul_right isHaar_real ha _)
  refine Eq.trans (lintegral_congr_ae ((isHaar_ae_mem isHaar_real).mono fun g hg => ?_)) ((u s).lintegral_mul_right isHaar_real hb _)
  simp only [block_mul, add_comm _ (g.1 * c)]
  rw [matInt_mul_right (fun x => F (block e (h * a) (g.1 * c + x) (g * b))) ha, matInt_add (fun x => F (block e (h * a) x (g * b))),
    show blockWeight r g = blockWeight r (g * b) * blockWeight r b⁻¹ by rw [← blockWeight_mul, mul_inv_cancel_right]]
  · ring
  · exact fun i j => sum_mem fun l _ => mul_mem (mem_real_iff.1 hg i l) (hc l j)

theorem exists_lintegral_parabolic (u : ∀ n, Unimodular (real k n : Set (G k n))) : ∃ c : ℝ≥0, 0 < c ∧
    ∀ F : G k n → ℝ≥0∞, Measurable F → (∀ κ ∈ real k n ⊓ Kmax k n, ∀ g, F (g * κ) = F g) →
      ∫⁻ g, F g ∂haarOn (real k n) = c * ∫⁻ g, F g ∂parabolic k e := by
  have cpt : IsCompact ((real k n ⊓ Kmax k n : Subgroup _) : Set (G k n)) := isCompact_maximalCompact₃.inter_left isClosed_real
  have hK := IsClosedSub.of _ cpt.isClosed
  have h := (u n).isHaar_mconv (μ := parabolic k e) hK cpt (fun _ h => h.1) hK.isHaar ?_ ?_ (finite_parabolic e) fun g hg => ?_
  · obtain ⟨c, hc, eq⟩ := (u n).unique isHaar_real h
    have fin : haarOn ((real k n ⊓ Kmax k n : Subgroup _) : Set (G k n)) .univ < ∞ :=
      lt_of_le_of_lt (measure_mono_ae ((isHaar_ae_mem hK.isHaar).mono fun g hg _ => hg)) cpt.measure_lt_top
    refine ⟨_, mul_pos hc (ENNReal.toNNReal_pos (Measure.measure_univ_pos.2 hK.isHaar.ne_zero).ne' fin.ne), fun F hF inv => ?_⟩
    rw [eq, lintegral_smul_measure, Measure.lintegral_mconv hF, ENNReal.coe_mul, ENNReal.coe_toNNReal fin.ne, mul_assoc, ← lintegral_const_mul _ hF]
    refine congrArg (c • ·) (lintegral_congr fun g => ?_)
    rw [lintegral_congr_ae ((isHaar_ae_mem hK.isHaar).mono fun κ hκ => inv κ hκ g), lintegral_const, mul_comm]
  · rw [parabolic, Measure.map_ne_zero_iff (continuous_blockMap e).aemeasurable, Ne, withDensity_eq_zero_iff (by fun_prop)]
    intro h
    have := measure_mono_null (s := .univ) (fun p _ => (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (absDet_pos _) _)).ne') h
    simp only [← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero, Measure.measure_univ_eq_zero, isHaar_real.ne_zero, false_or] at this
    exact NeZero.ne _ this
  · refine (ae_map_iff (continuous_blockMap e).aemeasurable isClosed_real.measurableSet).2 ((withDensity_absolutelyContinuous _ _).ae_le ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (isHaar_ae_mem isHaar_real),
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (isHaar_ae_mem isHaar_real))] with p h1 h2
    exact (block_mem_real ..).2 ⟨h1, fun i j => (p.2.2 i j).2, h2⟩
  · obtain ⟨a, ha, c, b, hb, κ, hκ, hc, rfl⟩ := iwasawa_block_real e hg
    exact ⟨_, κ, hκ, rfl, parabolic_mul_left e ha hb hc, _, parabolic_mul_right e u ha hb hc⟩

end AutomorphicGLn.Family.Haar
