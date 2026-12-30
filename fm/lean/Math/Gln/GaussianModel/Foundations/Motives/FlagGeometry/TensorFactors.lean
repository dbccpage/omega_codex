import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Barycentres
import Gln.GaussianModel.Foundations.Sites.Independence

namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology

theorem factors_on {L : Lin} [Tensor L] {S T : Set Site} (d : Disjoint S T) : Factors (fun X : L.Sub Unit => On S X) fun X => On T X :=
  ⟨isLat_class _, isLat_class _, On.closed S _, On.closed T _, fun a b => (On.indep a b d).rk_inf⟩

namespace Factors
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P Q : α → Prop} (h : Factors P Q) {y z y' z' : Flag α}
include h

theorem symm : Factors Q P := ⟨h.right, h.left, h.closed_right, h.closed_left, fun a b => by rw [inf_comm, h.rk_inf b a, mul_comm]⟩
theorem joint_eq (a : y.In P) (a' : y'.In Q) : joint y y' = y.law.prod y'.law := joint_eq_prod fun s t => h.rk_inf (a s) (a' t)
theorem pair_eq (a : y.In P) (a' : y'.In Q) : pair y y' = y.mean * y'.mean := pair_eq_mul fun s t => h.rk_inf (a s) (a' t)

theorem sup_inf {A B Z : α} (a : P A) (b : Q B) (c : P Z) : (A ⊔ B) ⊓ Z = A ⊓ Z ⊔ B ⊓ Z := by
  refine (eq_of_le_of_rk_le (by order) ?_).symm
  have e := rk_sup_add_inf (A ⊓ Z) (B ⊓ Z); have k := rk_sup_add_inf (A ⊔ B) Z
  rw [show A ⊓ Z ⊓ (B ⊓ Z) = A ⊓ Z ⊓ B by order] at e; rw [sup_right_comm] at k
  linarith [rk_sup_add_inf (A ⊔ Z) B, rk_sup_add_inf A B, h.rk_inf a b, h.symm.rk_inf b c, h.rk_inf (h.left.inf a c) b, h.rk_inf (h.left.sup a c) b,
    rk_sup_add_inf A Z, congrArg (· * rk B) (rk_sup_add_inf A Z)]

variable [CompleteSpace α]

theorem pair_add_left (a : y.In P) (a' : y'.In Q) (b : z.In P) : pair (y + y') z = pair y z + y'.mean * z.mean := by
  rw [← h.symm.pair_eq a' b]
  refine le_antisymm (sub_nonpos.1 <| (integrates_pair_add y y' z).le .zero fun t => ?_) (le_pair_add_left ..)
  simpa [mean_induce] using mean_mono (map_add_le (y := y) (z := y') (f := induce ⊥ (z t)) fun u v => by ext; simpa using h.sup_inf (a u) (a' v) (b t))

theorem d2_add_right (a : y.In P) (b : z.In P) (a' : y'.In Q) : d2 (y + y') (z + y') = d2 y z := by
  refine (d2_add_le ..).antisymm (not_lt.1 fun l => ?_)
  have := le_of_abs_le (abs_pair_cross_le (y + y') (z + y') y z)
  simp only [h.pair_add_left, a, b, a', pair_self, pair_comm z y] at this
  linarith [d2_sq y z, mul_lt_mul_of_pos_right l ((d2_nonneg ..).trans_lt l)]

theorem mid_add_right (a : y.In P) (b : z.In P) (a' : y'.In Q) : mid (y + y') (z + y') = mid y z + y' := by
  have m := a.mid b h.left h.closed_left
  have := d2_mid_sq_le (mid y z + y') (y + y') (z + y')
  simp only [h.d2_add_right, a, b, m, a', d2_mid_left, d2_mid_right] at this
  exact (d2_eq_zero.1 (by nlinarith)).symm

theorem pair_add (a : y.In P) (a' : y'.In Q) (b : z.In P) (b' : z'.In Q) :
    pair (y + y') (z + z') = pair y z + pair y' z' + y.mean * z'.mean + y'.mean * z.mean := by
  have q := quadrilateral_add (y + y') (y + z') (z + y') (z + z')
  rw [← two_smul_mid (y + y'), ← two_smul_mid (y + z'), d2_smul _ _ (by simp)] at q
  simp only [h.mid_add_right, h.d2_add_right, a, b, a', b'] at q
  have e {x y' z' : Flag α} (m : x.In P) (a' : y'.In Q) (b' : z'.In Q) : d2 (x + y') (x + z') = d2 y' z' := by
    simpa only [add_comm x] using h.symm.d2_add_right a' b' m
  rw [e a a' b', e b a' b', e (a.mid b h.left h.closed_left) a' b', d2_comm (z + z')] at q
  have l := le_pair_add_add y y' z z'; have k := le_pair_add_add y z' z y'
  simp only [mul_pow, d2_sq, Flag.norm_add_sq, h.pair_eq, h.symm.pair_eq, a, b, a', b', pair_comm z' y'] at q l k
  linarith

theorem d2_add_sq (a : y.In P) (a' : y'.In Q) (b : z.In P) (b' : z'.In Q) :
    d2 (y + y') (z + z') ^ 2 = d2 y z ^ 2 + d2 y' z' ^ 2 + 2 * (y.mean - z.mean) * (y'.mean - z'.mean) := by
  simp only [d2_sq, Flag.norm_add_sq, h.pair_add a a' b b', h.pair_eq, a, b, a', b']; ring

theorem add_add_add_comm (a : y.In P) (a' : y'.In Q) (b : z.In P) (b' : z'.In Q) : y + y' + (z + z') = y + z + (y' + z') := by
  have c := a.add b h.left h.closed_left; have c' := a'.add b' h.right h.closed_right
  have e (y z : Flag α) : pair z (y + z) = ‖z‖ ^ 2 + pair y z := by rw [pair_comm, add_comm, pair_add_self, pair_comm]
  have l := le_pair_add_left (y + y') (z + z') (y + z + (y' + z'))
  rw [h.pair_add a a' c c', h.pair_add b b' c c', e, e, pair_comm y, pair_comm y', pair_add_self, pair_add_self] at l
  apply eq_of_le_pair
  simp only [Flag.norm_add_sq, h.pair_add a a' b b', h.pair_eq, a, b, c, a', b', c', mean_add] at l ⊢; linarith

theorem add_assoc (a : y.In P) (a' : y'.In Q) (b' : z'.In Q) : y + y' + z' = y + (y' + z') := by
  simpa using h.add_add_add_comm a a' h.left.zero b'

theorem add_right_comm (a : y.In P) (a' : y'.In Q) (b : z.In P) : y + y' + z = y + z + y' := by simpa using h.add_add_add_comm a a' b h.right.zero

theorem add_cancel (a : y.In P) (a' : y'.In Q) (b' : z'.In Q) (e : y' + z' = 0) : y + y' + z' = y := by rw [h.add_assoc a a' b', e, add_zero]

theorem mid_add (a : y.In P) (a' : y'.In Q) (b : z.In P) (b' : z'.In Q) : mid (y + y') (z + z') = mid y z + mid y' z' := by
  rw [mid, h.add_add_add_comm a a' b b', Flag.smul_add _ _ (by simp)]; rfl

theorem bary_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {y y' : Ω → Flag α} (r : Random μ y) (r' : Random μ y')
    (a : ∀ ω, (y ω).In P) (a' : ∀ ω, (y' ω).In Q) : bary μ (fun ω => y ω + y' ω) = bary μ y + bary μ y' := by
  have c := r.bary_in h.left h.closed_left (.of_forall a); have c' := r'.bary_in h.right h.closed_right (.of_forall a')
  have e {z z' : Flag α} (b : z.In P) (b' : z'.In Q) : ∫ ω, pair (y ω + y' ω) (z + z') ∂μ =
      ∫ ω, pair (y ω) z ∂μ + ∫ ω, pair (y' ω) z' ∂μ + (bary μ y).mean * z'.mean + (bary μ y').mean * z.mean := by
    have := r.integrable_pair (.const z); have := r'.integrable_pair (.const z')
    have i := r.integrable_pair (.const (const 1)); have j := r'.integrable_pair (.const (const 1))
    simp only [pair_const_right, one_mul, h.pair_add (a _) (a' _) b b'] at i j ⊢
    rw [integral_add, integral_add, integral_add, integral_mul_const, integral_mul_const, r.mean_bary, r'.mean_bary] <;> fun_prop
  have s := r.add r'
  obtain ⟨w, m, t⟩ := s.exists_converges (p := fun w => ∃ z z' : Flag α, z.In P ∧ z'.In Q ∧ w = z + z') (.of_forall fun ω => ⟨_, _, a ω, a' ω, rfl⟩) <| by
    rintro _ _ ⟨y, y', a, a', rfl⟩ ⟨z, z', b, b', rfl⟩
    exact ⟨_, _, a.mid b h.left h.closed_left, a'.mid b' h.right h.closed_right, h.mid_add a a' b b'⟩
  refine s.bary_eq (le_of_tendsto_of_tendsto' (s.tendsto_pair t) ((Converges.const _).pair t) fun n => ?_) ?_
  · obtain ⟨z, z', b, b', q⟩ := m n
    rw [q, e b b', h.pair_add c c' b b']; linarith [r.le_pair_bary z, r'.le_pair_bary z']
  · rw [e c c', ← pair_self, h.pair_add c c' c c', pair_self, pair_self, r.norm_bary_sq, r'.norm_bary_sq]

end Factors
end GaussianFoundations.Flag
