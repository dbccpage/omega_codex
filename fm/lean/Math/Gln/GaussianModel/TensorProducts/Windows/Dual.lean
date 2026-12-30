import Gln.GaussianModel.TensorProducts.Windows.WindowsAndStretches
import Gln.GaussianModel.TensorProducts.Windows.TriangularMatrices
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.CornerPeriod

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory Filter Topology Set
open Chain (box)
open Chain.Blocks (perp)
open FormsAsCovers.Tube (points)
open scoped RealInnerProductSpace Pointwise

variable {n : ℕ} {c : Chain n} {a b r s x : ℝ} {ξ u : Fin n → 𝔸} {v : Euc (Fin n)} {φ : Test (Fin n) ℝ}

theorem mem_trace : v ∈ trace c r ↔ ∃ u ∈ c.fwd.stab r, u ∈ integralVectors₃ n ∧ real u = v := exists_congr fun _ => and_assoc

variable (c) in
theorem trace_monotone : Monotone (trace c) := fun _ _ l => AddSubgroup.map_mono (inf_le_inf_right _ (c.stab_mono l))

theorem points_time (h : c.Atomic r) : points c (c.time 1 r) = trace c r :=
  AddSubgroup.ext fun _ => .trans (exists_congr fun _ => by rw [h.group_time 1]; exact and_congr_right' and_comm) mem_trace.symm

theorem exists_inner (i : ξ ∈ integralVectors₃ n) (k : u ∈ integralVectors₃ n) (h : psi (ξ ⬝ᵥ u) = 1) : ∃ m : ℤ, ⟪real ξ, real u⟫ = m :=
  (FormsAsCovers.Tube.fourierChar_eq_one.1 ((FormsAsCovers.Tube.psi_integral i k).symm.trans h)).imp fun _ => Eq.symm

theorem real_mem_dual (i : ξ ∈ integralVectors₃ n) (h : ξ ∈ perp (c.fwd.stab r)) : real ξ ∈ dual (trace c r) := fun _ m =>
  let ⟨u, a, b, e⟩ := mem_trace.1 m; e ▸ exists_inner i b (h u a)

theorem exists_character (h : v ∈ dual (trace c r)) : ∃ ξ ∈ perp (c.fwd.stab r), ξ ∈ integralVectors₃ n ∧ real ξ = v := by
  let Z := real.toAddMonoidHom.ker ⊓ integralVectors₃ n
  have k : IsCompact (Z : Set (Fin n → 𝔸)) := by
    convert Chain.isCompact_box (ι := Fin n) 0 1; exact Set.ext fun _ => and_congr_left' norm_le_zero_iff.symm
  have cl : IsClosed ((perp (c.fwd.stab r) ⊔ Z : AddSubgroup _) : Set (Fin n → 𝔸)) := by
    rw [AddSubgroup.add_normal]; exact Chain.Blocks.isClosed_perp.add_right_of_isCompact k
  have : vec v 0 ∈ perp (perp (perp (c.fwd.stab r) ⊔ Z)) := fun u m => by
    have a : u ∈ c.fwd.stab r := Chain.Blocks.perp_perp (c.isClosed_stab r) ▸ fun y k => m y (AddSubgroup.mem_sup_left k)
    have b : finite u ∈ lattice _ 1⁻¹ := (mem_lattice_inv one_ne_zero).2 fun y k => by
      simpa [psi_dotProduct] using m (vec 0 y) (AddSubgroup.mem_sup_right ⟨real_vec .., k⟩)
    rw [inv_one] at b
    rw [FormsAsCovers.Tube.psi_integral (by simp) b]
    exact FormsAsCovers.Tube.fourierChar_eq_one.2 ((h _ (mem_trace.2 ⟨u, a, b, rfl⟩)).imp fun _ => Eq.symm)
  rw [Chain.Blocks.perp_perp cl] at this
  obtain ⟨ξ, m, y, ⟨(z : real y = 0), i⟩, e⟩ := AddSubgroup.mem_sup.1 this
  obtain rfl := eq_sub_of_add_eq e
  exact ⟨_, m, sub_mem (zero_mem (lattice _ 1)) i, by simp [z]⟩

variable (c) in
theorem ae_perp (a r) : ∀ᵐ ξ ∂c.mirror.fwd.green a (-r), ξ ∈ perp (c.fwd.stab r) :=
  mem_of_superset Measure.support_mem_ae (c.support_subset_perp le_rfl)

theorem Sharp.mem_stab (h : Sharp c r) (m : ξ ∈ perp (c.fwd.stab r)) : ξ ∈ c.mirror.fwd.stab (-r) := fun a b l =>
  (c.mirror.isTransform a b).map_add_iff.2 (ae_mono (c.fwd.green_mono le_rfl (neg_le.1 l)) ((h _).mono fun u k => dotProduct_comm u ξ ▸ m u k))

theorem Sharp.mirror (h : Sharp c r) : Sharp c.mirror (-r) := fun a => (ae_perp c a r).mono fun _ => h.mem_stab

theorem sharp_of_atomic (z : c.z = 0) (h : c.Atomic r) : Sharp c r := fun a => by
  have := FormsAsCovers.Tube.ae_early z (h.time_mem 1)
  rw [h.radius_time 1, h.group_time 1] at this
  exact ae_mono (c.fwd.green_le_early le_rfl) this

theorem upto_eq_zero (z : φ 0 = 0) (h : ∀ a, ∀ᵐ u ∂c.fwd.green a r, φ u = 0) : c.upto r φ = 0 :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_le_atBot r).mono fun a l =>
    sub_eq_zero.1 ((c.upto_sub l φ).trans (integral_eq_zero_of_ae (h a))))) (c.tendsto_upto_atBot z)

variable (c) in
def beyond (r : ℝ) : Test (Fin n) ℝ →ₗ[ℝ] ℝ := c.mirror.upto (-r)

theorem beyond_nonneg (z : φ 0 = 0) (p : ∀ ξ, 0 ≤ φ ξ) : 0 ≤ beyond c r φ := by rw [beyond, Chain.upto_of_zero _ z]; exact integral_nonneg p

theorem beyond_eq_zero (h : ∀ ξ ∈ perp (c.fwd.stab r), φ ξ = 0) : beyond c r φ = 0 := upto_eq_zero (h 0 (zero_mem _)) fun a => (ae_perp c a r).mono h

theorem beyond_mirror : beyond c r (Test.mirror φ) = c.G φ - c.upto r φ := eq_sub_of_add_eq' (c.upto_add_mirror r φ)

theorem beyond_eq : beyond c r φ = c.G (Test.mirror φ) - c.upto r (Test.mirror φ) := (c.mirror.upto_congr (by simp) _).trans beyond_mirror

theorem after_eq (i : ∫ u, φ u = 0) : after c x φ = (∫ t in Ioi x, c.mass 1 t φ) + c.late φ := by rw [after, c.G_eq 1 x i]; ring

theorem after_nonneg' (i : ∫ u, φ u = 0) (p : ∀ ξ, 0 ≤ Test.mirror φ ξ) : 0 ≤ after c x φ :=
  after_eq i ▸ add_nonneg (integral_nonneg fun t => c.mass_nonneg_of_mirror 1 t p) (c.tailPart_nonneg i fun ξ _ => p ξ)

variable (c) in
structure IsRadius (x s : ℝ) : Prop where
  lt_iff {r : ℝ} : r < s ↔ c.Atomic r ∧ c.time 1 r < x
  time : c.Atomic s → c.time 1 s = x
  after {φ : Test (Fin n) ℝ} : ∫ u, φ u = 0 → after c x φ = c.G φ - c.upto s φ

theorem IsCut.exists_radius (h : IsCut c x) (z : c.z = 0) : ∃ s, IsRadius c x s := by
  by_cases m : x ∈ c.times 1
  · obtain ⟨s, A, rfl⟩ := c.exists_time m
    exact ⟨s, ⟨fun l => ⟨A.mono l.le, (FormsAsCovers.Tube.time_lt z (A.mono l.le) A).2 l⟩, fun k => (FormsAsCovers.Tube.time_lt z k.1 A).1 k.2⟩, fun _ => rfl,
      fun _ => by rw [after, c.before_eq_upto 1 m, A.radius_time 1]⟩
  have no {t} (l : x ≤ t) : t ∉ c.times 1 := fun k => m (c.isLowerSet_times 1 l k)
  have lt {r} (A : c.Atomic r) : c.time 1 r < x := not_le.1 fun l => no l (A.time_mem 1)
  obtain ⟨A, -⟩ | ⟨e, A, -, late⟩ := c.atomic_cases
  · have b := Entry.isBump_round (E := Euc (Fin n)) (w := 3 / 5) (by simp)
    obtain ⟨r, l⟩ := ((c.tendsto_upto_atTop_atTop (φ := .cell (Entry.round _ (3 / 5)) 0 1)
      (by simpa [Test.integral_cell] using b.integral_pos)).eventually_gt_atTop x).exists
    rw [← (A r).radius_time 1, ← c.before_eq_upto 1 ((A r).time_mem 1), FormsAsCovers.Tube.before_narrow z ((A r).time_mem 1) (by simp) fun v k o => by
      simpa [Test.cell_apply] using b.support (not_lt.1 fun l => o (h.clean (lt (A r)) k fun i => (PiLp.norm_apply_le v i).trans l.le))] at l
    exact ((lt (A r)).not_gt (by simpa [Test.cell_apply, b.zero] using l)).elim
  refine ⟨e, fun {r} => by rw [← A, and_iff_left_of_imp lt], fun k => ((A e).1 k).false.elim, fun i => ?_⟩
  rw [after_eq i, late _ i, add_eq_right]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t l => c.mass_of_notMem 1 (no (le_of_lt l)) _

theorem IsRadius.exists_lt (h : IsRadius c x s) (k : IsCut c x) (l : a < x) : ∃ r < s, c.Atomic r ∧ c.time 1 r = a :=
  let ⟨r, A, e⟩ := c.exists_time (k.atomic l); ⟨r, h.lt_iff.2 ⟨A, e ▸ l⟩, A, e⟩

end GaussianTensorProducts.Window
