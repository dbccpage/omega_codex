import Gln.GaussianModel.TensorProducts.Windows.Period.Basic
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.LatticeParameters

noncomputable section
namespace GaussianTensorProducts.Window.Period
open Grand Grand.𝔸 MeasureTheory Set Filter Topology
open FormsAsCovers.Boundary
open FormsAsCovers.Tube (diag fibre ι)

variable {n p j : ℕ} {c : Chain n} {a b r s L : ℝ} {x : Fin n → 𝔸} {β φ : Test (Fin n) ℝ}

theorem cube_zero : cube n 0 1 = fibre 0 := Set.ext fun x => ⟨fun h => ⟨by ext i; exact h.2.1 i (Nat.zero_le _), h.1⟩, fun h =>
  have z (i) : re x i = 0 := congrArg (· i) h.1
  ⟨h.2, fun i _ => z i, fun i => by simp [z]⟩⟩

theorem HasIntegralTailCovectors.time_sub (h : HasIntegralTailCovectors c 0 b) (z : c.z = 0) (B : c.Atomic b) (l : a ≤ b) : timeOfRadius c b - timeOfRadius c a = c.time 1 b - c.time 1 a := by
  rw [h.timeOfRadius_sub_of_sharp ((c.beginsSharp z).ae_mem B) l, (FormsAsCovers.Tube.latticeParameter_box_zero z 1).sub B l, FormsAsCovers.Tube.box_eq, cube_zero]

theorem HasIntegralTailCovectors.tendsto_sub (h : HasIntegralTailCovectors c 0 b) (z : c.z = 0) (B : c.Atomic b) :
    Tendsto (fun a => timeOfRadius c a - c.upto a (Chain.origin n)) atBot (𝓝 (0 + (timeOfRadius c b - c.time 1 b))) :=
  ((FormsAsCovers.Tube.latticeParameter_box_zero z 1).tendsto.add_const _).congr' ((eventually_le_atBot b).mono fun a l => by linarith [h.time_sub z B l])

theorem HasIntegralTailCovectors.tendsto_per [NeZero p] (h : HasIntegralTailCovectors c 0 b) (z : c.z = 0) (B : c.Atomic b) : Tendsto (per c p) atBot (𝓝 (c.anomaly p)) := by
  have t := h.tendsto_sub z B
  have o : (p : ℚ)⁻¹ ≠ 0 := inv_ne_zero (NeZero.ne _)
  convert (((t.comp (next c p).tendsto_atBot).sub t).add
    (c.tendsto_upto_atBot (φ := Chain.shrink (p : ℚ)⁻¹ (Chain.origin n) - Chain.origin n) (by simp [Chain.shrink_apply o]))).add_const (c.anomaly p) using 2
  · simp only [per, next, Function.comp_apply, map_sub, c.upto_shrink o, c.anomaly_inv, Chain.origin_zero]; ring
  · simp

def IsDelta (β : Test (Fin n) ℝ) : Prop := β.level ∣ 1 ∧ β 0 = 1 ∧ ∀ v ≠ 0, β (diag v) = 0

theorem mem_ints_of_level_dvd_one (l : φ.level ∣ 1) (h : φ x ≠ 0) : x ∈ integralVectors₃ n := by simpa [Bars.mem_integers_iff₂] using (Test.hasLevel_iff.2 ⟨one_ne_zero, l⟩).support h

theorem IsDelta.hasSum (h : IsDelta β) (m : x ∈ integralVectors₃ n) : HasSum (fun v => Test.mirror β (diag v + x)) 1 := by
  have z (t) (o : t ≠ 0) : β (rat t) = 0 := by_contra fun ne =>
    let ⟨v, e⟩ := FormsAsCovers.Tube.exists_diag (mem_ints_of_level_dvd_one h.1 ne)
    ne (e ▸ h.2.2 v fun z => o (rat_injective (by simp [← e, z])))
  have := FormsAsCovers.Tube.hasSum_diag (Test.level_translate_dvd (β.level_mirror_dvd.trans h.1) (a := -x) (by simpa using Bars.mem_integers_iff₂.1 m))
  rw [← FormsAsCovers.Tube.tsum_mirror, tsum_eq_single 0 fun t o => ?_] at this
  · simpa [Bars.mirror_translate_even β.mirror_neg, -Test.mirror_apply_zero, Test.mirror_mirror, h.2.1] using this
  rw [Bars.mirror_translate_even β.mirror_neg, Test.mirror_mirror, ← map_neg, z t o, z _ (neg_ne_zero.2 o)]; simp

theorem Born.upto_sub (o : Born c n a) (h : IsDelta β) (l : a ≤ b) : c.upto b (Test.mirror β) - c.upto a (Test.mirror β) = timeOfRadius c b - timeOfRadius c a := by
  choose γ m e using fun v : Fin n → ℤ => o.mem (u := fun i => v i) low_top fun _ => ⟨_, rfl⟩
  have lev := β.level_mirror_dvd.trans h.1
  let K (v) := (-γ v + ·) ⁻¹' cube n n 1
  have mem {v x} : x ∈ K v ↔ x ∈ integralVectors₃ n ∧ (fun i => ⌊re x i⌋) = v :=
    and_congr (add_mem_cancel_left (neg_mem (m v).2)) ((and_iff_right low_top).trans (by simp [e, funext_iff, Int.floor_eq_iff]))
  have sum {f : _ → ℝ} (i : Integrable f (c.fwd.green a b)) :
      HasSum (fun v => ∫ x in cube n n 1, f (γ v + x) ∂c.fwd.green a b) (∫ x in ⋃ v, K v, f x ∂c.fwd.green a b) := by
    convert hasSum_integral_iUnion (s := K) (fun _ => measurable_const_add _ measurableSet_cube)
      (fun v w ne => disjoint_left.2 fun x a b => ne ((mem.1 a).2.symm.trans (mem.1 b).2)) i.integrableOn using 2 with v
    rw [← MeasurePreserving.setIntegral_preimage_emb ⟨measurable_const_add _, (m v).1 a b le_rfl⟩ (measurableEmbedding_addLeft _) f]
    simp [K, preimage_preimage]
  have i := c.fwd.integrable (Test.mirror β) a b
  have := (sum i).unique (hasSum_integral_of_summable_integral_norm
    (fun v => (c.fwd.integrable (Test.translate (-γ v) (Test.mirror β)) a b).restrict.congr (.of_forall (by simp [add_comm]))) (sum i.norm).summable)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x no => by_contra fun z => no (mem_iUnion.2 ⟨_, mem.2 ⟨mem_ints_of_level_dvd_one lev z, rfl⟩⟩),
    setIntegral_congr_fun (g := fun _ => 1) measurableSet_cube fun x o => ?_] at this
  · simpa [c.upto_sub l, timeOfRadius_sub l] using this
  refine (tsum_congr fun v => (Test.hasLevel_iff.2 ⟨one_ne_zero, lev⟩).periodic ?_ ?_).trans (h.hasSum o.1).tsum_eq
  · ext i; exact congrArg (· + re x i) (congrFun (e v) i)
  simpa using sub_mem (Bars.mem_integers_iff₂.1 (m v).2) (FormsAsCovers.Tube.finite_diag_mem v)

theorem Born.tendsto_per [NeZero p] (h : Born c n a) : Tendsto (per c p) atTop (𝓝 (c.mirror.anomaly p)) := by
  obtain ⟨β, d⟩ := FormsAsCovers.Tube.exists_delta n
  have o : (p : ℚ)⁻¹ ≠ 0 := inv_ne_zero (NeZero.ne _)
  have t := (c.tendsto_upto_atTop (φ := Chain.shrink (p : ℚ)⁻¹ (Test.mirror β) - Test.mirror β)
    (by rw [← Test.mirror_apply_zero, map_sub, Test.sub_apply, Test.mirror_apply_zero, Test.mirror_apply_zero, Chain.integral_shrink o, sub_self])).add_const
      (Test.mirror β 0 * c.anomaly p)
  convert t.congr' (f₂ := per c p) ?_ using 2
  · simp [c.G_shrink o, c.anomaly_inv, c.mirror.anomaly_inv, d.2.1]; ring
  filter_upwards [eventually_ge_atTop a, (next c p).tendsto_atTop.eventually_ge_atTop a] with r x y
  have := h.upto_sub d y
  simp only [per, next, map_sub, c.upto_shrink o, c.anomaly_inv] at this ⊢
  linarith [h.upto_sub d x]

theorem Born.tendsto_clock_atTop (h : Born c n a) : Tendsto (timeOfRadius c) atTop atTop :=
  let ⟨β, d⟩ := FormsAsCovers.Tube.exists_delta n
  (tendsto_atTop_add_const_right _ (timeOfRadius c a - c.upto a (Test.mirror β)) (c.tendsto_upto_atTop_atTop (φ := Test.mirror β) (by simp [d.2.1]))).congr'
    ((eventually_ge_atTop a).mono fun _ l => by linarith [h.upto_sub d l])

theorem exists_unborn (c : Chain n) (i : Fin n) : ∃ a, Pi.single i 1 ∉ ball c a :=
  (c.eventually_disjoint_stab ((Bars.isCompact_cube 1).inter_right (isClosed_eq (continuous_re i) (continuous_const (y := 1)))) (by simp)).exists.imp
    fun _ h ⟨x, m, e⟩ => h x m.1 ⟨⟨m.2, fun k => show |re x k| ≤ 1 by rw [e, Pi.single_apply]; split <;> simp⟩, by simp [e]⟩

end GaussianTensorProducts.Window.Period
