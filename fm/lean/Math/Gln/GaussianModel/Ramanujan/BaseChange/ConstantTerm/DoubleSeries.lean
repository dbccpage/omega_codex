import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Unfolding
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.LocalMatrices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n a b d d' : ℕ} {E : Type} [Field E] [NumberField E] {p : Place E} {e : E} {h : Hecke a} {h' : Hecke b} {m m' : ℤ}
  {Φ Y Y' : Levi a b E → ℂ} {s X X' : ℝ}

instance : SFinite (vol n E) := by unfold vol; infer_instance

theorem summable_seed {F : GA n E → ℂ} (s : IsSeed e F) (g) : Summable fun c : Coset n E => F (global c.out⁻¹ * g) :=
  .of_enorm (ne_top_of_le_ne_top ENNReal.coe_ne_top (s.bounded.choose_spec g))

theorem seed_mul {F w : GA n E → ℂ} (s : IsSeed e F) (m : Measurable w) (inv : ∀ y g, w (upper y * g) = w g) {B : ℝ} (l : ∀ g, F g ≠ 0 → ‖w g‖ ≤ B) :
    IsSeed e fun g => w g * F g := by
  obtain ⟨C, le⟩ := s.bounded
  refine ⟨m.mul s.1, fun y g => by rw [inv, s.left, mul_left_comm], s.slab.imp fun _ h _ ne => h (right_ne_zero_of_mul ne), B.toNNReal * C, fun g => ?_⟩
  grw [ENNReal.coe_mul, ← le g, series, series, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases z : F (global c.out⁻¹ * g) = 0
  · rw [z]; simp
  · grw [enorm_mul, ← ofReal_norm (w _), l _ z]; rfl

variable (n e p) in
def generic : Submodule ℂ (GA n E → ℂ) where
  carrier := {φ | ∃ F, IsSeed e F ∧ IsUnramified p F ∧ series F = φ}
  zero_mem' := ⟨0, ⟨measurable_const, by simp, by simp, 0, by simp [series]⟩, fun _ _ _ => rfl, funext fun _ => tsum_zero⟩
  add_mem' := by
    rintro _ _ ⟨F, s, u, rfl⟩ ⟨F', s', u', rfl⟩
    obtain ⟨⟨T, t⟩, ⟨T', t'⟩, ⟨C, l⟩, C', l'⟩ := s.slab, s'.slab, s.bounded, s'.bounded
    refine ⟨F + F', ⟨s.1.add s'.1, by simp [s.left, s'.left, mul_add], ⟨max T T', fun g m => mem_boundedDeterminantSet_iff.2 <| le_max_iff.2 ((Function.support_add _ _ m).imp (@t g) (@t' g))⟩,
      C + C', fun g => ?_⟩, fun k m g => by simp [u k m, u' k m], funext fun g => (summable_seed s g).tsum_add (summable_seed s' g)⟩
    exact (ENNReal.tsum_le_tsum fun _ => enorm_add_le ..).trans (ENNReal.tsum_add.trans_le (add_le_add (l g) (l' g)))
  smul_mem' := by
    rintro z _ ⟨F, s, u, rfl⟩
    exact ⟨_, seed_mul (w := fun _ => z) s measurable_const (by simp) fun _ _ => le_rfl, fun k m g => by simp [u k m], funext fun _ => tsum_mul_left⟩

theorem weight_mem {φ} (m : φ ∈ generic n p e) {w : ℝ → ℂ} {B : ℝ → ℝ} (mw : Measurable w) (c : Continuous B) (l : ∀ t, ‖w t‖ ≤ B t) :
    (fun g => w (detPos g) * φ g) ∈ generic n p e := by
  obtain ⟨F, s, u, rfl⟩ := m
  obtain ⟨T, t⟩ := s.slab
  obtain ⟨C, le⟩ := (isCompact_Icc (a := -T) (b := T)).bddAbove_image c.continuousOn
  exact ⟨_, seed_mul s (mw.comp continuous_detPos.measurable) (by simp) fun g ne => (l _).trans (le ⟨_, abs_le.1 (t ne), rfl⟩),
    fun k m g => by simp [u k m, detPos_at, norm_det m], funext fun g => by simp [series, tsum_mul_left, -map_inv]⟩

structure IsDouble (p : Place E) (e : E) (Φ : Levi a b E → ℂ) : Prop where
  measurable : Measurable Φ
  left (y z g g') : Φ (upper y * g, upper z * g') = adeleClassCharacter e (simple y + simple z) * Φ (g, g')
  right (k k') : k ∈ maximalCompact a p → k' ∈ maximalCompact b p → ∀ g g', Φ (g * matrixAt p k, g' * matrixAt p k') = Φ (g, g')
  slab : ∃ T, ∀ g g', Φ (g, g') ≠ 0 → |detPos g + detPos g'| ≤ T
  bounded : ∃ B : ℝ × ℝ → ℝ≥0, Continuous B ∧ ∀ m, double (‖Φ ·‖ₑ) m ≤ B (detPos m.1, detPos m.2)

theorem double_swap {M : Type} [AddCommMonoid M] [TopologicalSpace M] (Φ : Levi a b E → M) (m) : double (fun m => Φ m.swap) m = double Φ m.swap :=
  (Equiv.prodComm ..).tsum_eq fun c => Φ (rep c * m.swap)

theorem IsDouble.swap (s : IsDouble p e Φ) : IsDouble p e fun m => Φ m.swap :=
  let ⟨B, c, l⟩ := s.bounded
  ⟨s.1.comp measurable_swap, by simp [s.left, add_comm], fun _ _ m m' _ _ => s.right _ _ m' m _ _, s.slab.imp fun _ l g _ ne => add_comm (detPos g) _ ▸ l _ _ ne,
    B ∘ Prod.swap, c.comp continuous_swap, fun m => (double_swap (‖Φ ·‖ₑ) m).trans_le (l _)⟩

theorem IsDouble.fst (s : IsDouble p e Φ) (g') : (fun g => double Φ (g, g')) ∈ generic a p e := by
  obtain ⟨⟨T, t⟩, B, c, l⟩ := s.slab, s.bounded
  have sl (g γ) (ne : Φ (g, global γ * g') ≠ 0) : |detPos g| ≤ T + |detPos g'| := by
    have := t _ _ ne
    simp at this; grind
  obtain ⟨C, le⟩ := ((isCompact_closedBall (0 : ℝ) (T + |detPos g'|)).prod (isCompact_singleton (x := detPos g'))).bddAbove_image c.continuousOn
  refine ⟨fun g => series (fun x => Φ (g, x)) g', ⟨.tsum fun _ => s.1.comp (by fun_prop), fun y g => ?_, ⟨T + |detPos g'|, fun g ne => ?_⟩, C, fun g => ?_⟩,
    fun k m g => tsum_congr fun _ => by simpa using s.right k 1 m (one_mem _) g _,
    funext fun g => (Summable.of_enorm (ne_top_of_le_ne_top ENNReal.coe_ne_top (l (g, g')))).tsum_prod.symm⟩
  · exact .trans (tsum_congr fun _ => by simpa using s.left y 0 g _) tsum_mul_left
  · exact by_contra fun h => ne ((tsum_congr fun _ => not_not.1 (mt (sl g _) h)).trans tsum_zero)
  refine (ENNReal.tsum_le_tsum fun _ => enorm_tsum_le_tsum_enorm).trans ?_
  by_cases h : |detPos g| ≤ T + |detPos g'|
  · exact ENNReal.tsum_prod.ge.trans ((l (g, g')).trans (ENNReal.coe_le_coe.2 (le ⟨(detPos g, _), ⟨by simpa, rfl⟩, rfl⟩)))
  · simp [fun γ δ => not_not.1 (mt (sl (global γ * g) δ) (by simpa using h)), -map_inv]

structure IsGeneric (p : Place E) (e : E) (Y : Levi a b E → ℂ) : Prop where
  measurable : Measurable Y
  fst (g') : (fun g => Y (g, g')) ∈ generic a p e
  snd (g) : (fun g' => Y (g, g')) ∈ generic b p e

theorem IsDouble.isGeneric (s : IsDouble p e Φ) : IsGeneric p e (double Φ) :=
  ⟨.tsum fun _ => s.1.comp (measurable_const_mul _), s.fst, fun g => by simpa only [double_swap] using! s.swap.fst g⟩

theorem isDouble_along {F : GA (a + b) E → ℂ} (s : IsSeed e F) 
    (u : ∀ k ∈ maximalCompact a p, ∀ k' ∈ maximalCompact b p, ∀ g, F (g * matrixAt p (levi (k, k'))) = F g) : IsDouble p e (res (along F)) where
  measurable := .mul (by fun_prop) (StronglyMeasurable.integral_prod_right' (ν := volume)
    (f := fun q : Levi a b E × Rad a b E => F (weyl a b _ * radical q.2 * levi q.1)) (s.1.comp (by fun_prop)).stronglyMeasurable).measurable
  left y z g g' := by
    obtain ⟨x, p, q⟩ := weyl_levi y z
    rw [← Prod.mk_mul_mk, res, res, rho_mul, rho_upper, zero_add, mul_left_comm, along, along, ← integral_const_mul (adeleClassCharacter e _), ← q]
    have := integral_levi (upper y, upper z) fun x => F (weyl a b _ * radical x * levi ((upper y, upper z) * (g, g')))
    rw [rho_upper, mul_zero, Real.exp_zero, one_smul] at this
    rw [← this]
    congr! 3
    rw [map_mul, mul_assoc, ← mul_assoc (radical _), ← levi_radical, ← s.left]
    simp only [← mul_assoc, p]
  right k k' m m' g g' := by
    rw [← Prod.mk_mul_mk, ← leviAt_apply (k, k')]
    simp only [res, along, map_mul, levi_at, ← mul_assoc, u _ m _ m', rho_mul, neg_add, Real.exp_add, rho_at, norm_det m, norm_det m']
    simp
  slab := by
    obtain ⟨T, t⟩ := s.slab
    refine ⟨T + |detPos (weyl a b (Adele E))|, fun g g' ne => ?_⟩
    obtain ⟨x, ne⟩ := exists_ne_zero_of_integral_ne_zero (right_ne_zero_of_mul ne)
    have : |detPos (weyl a b (Adele E)) + (detPos g + detPos g')| ≤ T := by simpa [detPos] using mem_boundedDeterminantSet_iff.1 (t ne)
    grind
  bounded := by
    obtain ⟨C, l⟩ := s.bounded
    refine ⟨fun t => ‖((-((a * t.2 - b * t.1) / 2)).exp : ℂ)‖₊ * C, by fun_prop, fun m => ?_⟩
    simp only [double, res, rho_mul, rho_rep, zero_add, enorm_mul, ENNReal.tsum_mul_left, ENNReal.coe_mul, map_mul]
    exact mul_le_mul' le_rfl ((ENNReal.tsum_le_tsum fun _ => enorm_integral_le_lintegral_enorm _).trans (along_le s l _))

def term (F : GA (a + b) E → ℂ) : Levi a b E → ℂ := res (const (series F))

theorem isGeneric_term {F : GA (a + b) E → ℂ} (ne : e ≠ 0) (s : IsSeed e F) (u : IsUnramified p F) : IsGeneric p e (term F) := by
  rw [term, res_const s ne]; exact (isDouble_along s fun _ m _ m' => u _ (levi_mem m m')).isGeneric

end RamanujanBound.Change.Constant
