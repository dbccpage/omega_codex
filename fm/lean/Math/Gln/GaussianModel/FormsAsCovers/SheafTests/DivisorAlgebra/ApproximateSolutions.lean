import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.NarrowDenominator

noncomputable section
namespace FormsAsCovers.Tests.Tower
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal
open Sec
variable {K P ι β : Type} [OpField K] {d : ℕ} {T : Tower K d P} {V V' W W' Z : T.Sub} {D D' : P → ℝ} {Q Q' R : T.Deg} {s t : T.Ring}

theorem null_le {α : Type} {l : Filter α} {f g : α → ℝ≥0∞} (h : Tendsto g l (𝓝 0)) (le : ∀ n, f n ≤ g n) : Tendsto f l (𝓝 0) := tendsto_nhds_bot_mono' h le

theorem null_add {α : Type} {l : Filter α} {f g k : α → ℝ≥0∞} (h : Tendsto g l (𝓝 0)) (h' : Tendsto k l (𝓝 0)) (le : ∀ n, f n ≤ g n + k n) : Tendsto f l (𝓝 0) :=
  null_le (by simpa using h.add h') le

namespace Almost

theorem of_le (h : ∀ n, V n ≤ W n) : T.Almost V W := null_le tendsto_const_nhds fun n => (Rk.eq_zero (h n)).le
theorem trans (h : T.Almost V W) (k : T.Almost W Z) : T.Almost V Z := null_add h k fun _ => Rk.triangle ..
theorem left (h : T.Almost V W) (l : ∀ n, Z n ≤ V n) : T.Almost Z W := (of_le l).trans h
theorem right (h : T.Almost V W) (l : ∀ n, W n ≤ Z n) : T.Almost V Z := h.trans (of_le l)
theorem sup (h : T.Almost V W) (k : T.Almost V' W') : T.Almost (V ⊔ V') (W ⊔ W') := null_add h k fun _ => Rk.sup_sup ..

theorem map (h : T.Almost V W) (s : T.Ring) : T.Almost (fun n => (V n).map ((T.X n).act (s n))) fun n => (W n).map ((T.X n).act (s n)) :=
  null_le h fun _ => Rk.map_le ..

theorem comap (h : T.Almost (fun n => (V n).map ((T.X n).act (s n))) W) : T.Almost V fun n => (W n).comap ((T.X n).act (s n)) :=
  null_le h fun _ => (Rk.map_left ..).ge

theorem iInf [Fintype ι] {W : ι → T.Sub} (h : ∀ i, T.Almost V (W i)) : T.Almost V fun n => ⨅ i, W i n :=
  null_le (by simpa using tendsto_finsetSum .univ fun i _ => h i) fun _ => Rk.iInf_le_sum ..

end Almost

theorem tendsto_Rk (h : T.Near D Q) (k : T.Near D' Q') (l : Q' ≤ Q) :
    Tendsto (fun n => Rk ((T.X n).Γ (Q n)) ((T.X n).Γ (Q' n))) late (𝓝 (.ofReal (T.vol D - T.vol D'))) :=
  (ENNReal.tendsto_ofReal ((T.tendsto h).sub (T.tendsto k))).congr fun n => by
    rw [ENNReal.ofReal_sub _ (q := (T.X n).vol _) ENNReal.toReal_nonneg, ← Rk_Γ, ← Rk_Γ, ← Rk.add_of_le ((T.X n).Γ_mono (l n)) bot_le,
      ENNReal.add_sub_cancel_right (Rk_ne_top ((T.X n).fg_Γ _) _)]

theorem almost_Γ (h : T.Near D Q) (k : T.Near D' Q') (l : D ≤ D') : T.Almost (fun n => (T.X n).Γ (Q n)) fun n => (T.X n).Γ (Q' n) := by
  have := tendsto_Rk (T.sup h k) k le_sup_right
  rw [sup_of_le_right l, sub_self, ENNReal.ofReal_zero] at this
  exact Almost.left this fun n => (T.X n).Γ_mono le_sup_left

theorem near_nsmul (h : T.Near D Q) (n : ℕ) : T.Near (n • D) (n • Q) := by
  induction n with
  | zero => simpa only [zero_smul] using T.zero
  | succ n ih => simpa only [succ_nsmul] using T.add ih h

namespace Maps

theorem of_mem (h : ∀ n, s n ∈ (T.X n).𝒜 (Q n)) : T.Maps Q s := fun _ _ _ => .of_le fun n => map_le_Γ (h n) _

theorem mono (m : T.Maps Q s) (h : T.Near D Q) (k : T.Near D' Q') (l : D ≤ D') : T.Maps Q' s :=
  fun _ _ r => (m r).trans (almost_Γ (T.add h r) (T.add k r) (by gcongr))

theorem sub (m : T.Maps Q s) (k : T.Maps Q t) : T.Maps Q (s - t) := fun _ _ r => (((m r).sup (k r)).right fun _ => sup_le le_rfl le_rfl).left <| by
  rintro n _ ⟨v, m, rfl⟩
  exact Set.mem_of_eq_of_mem (sub_smul (s n) (t n) v) (Submodule.sub_mem_sup ⟨v, m, rfl⟩ ⟨v, m, rfl⟩)

theorem mul (m : T.Maps Q s) (k : T.Maps Q' t) (h : T.Near D Q') : T.Maps (Q + Q') (s * t) := fun _ _ r =>
  ((((k r).map s).trans (m (T.add h r))).left fun _ => (map_mul_act ..).le).right fun n => (T.X n).Γ_mono (add_assoc (Q n) ..).ge

end Maps

theorem isSection_iff (h : T.Near D Q) : T.IsSection D s ↔ T.Maps Q s :=
  ⟨by rintro (rfl | ⟨_, _, k, l, m⟩); exacts [.of_mem fun _ => zero_mem _, m.mono k h l], fun m => .inr ⟨_, _, h, le_rfl, m⟩⟩

variable (T) in
def sec (D : P → ℝ) : AddSubgroup T.Ring := .ofSub {s | T.IsSection D s} ⟨0, .inl rfl⟩ <| by
  have z {Q} : T.Maps Q 0 := .of_mem fun _ => zero_mem _
  simp only [← sub_eq_add_neg]
  rintro s (rfl | ⟨U, Q, h, l, m⟩) t (rfl | ⟨U', Q', h', l', m'⟩)
  exacts [.inl (sub_self _), .inr ⟨_, _, h', l', z.sub m'⟩, .inr ⟨_, _, h, l, m.sub z⟩,
    .inr ⟨_, _, T.sup h h', sup_le l l', (m.mono h (T.sup h h') le_sup_left).sub (m'.mono h' (T.sup h h') le_sup_right)⟩]

theorem mem_sec (h : T.Near D Q) : s ∈ T.sec D ↔ T.Maps Q s := isSection_iff h

theorem sec_mono : Monotone T.sec := fun _ _ l _ => Or.imp_right fun ⟨U, Q, h, k, m⟩ => ⟨U, Q, h, k.trans l, m⟩

theorem one_mem_sec (h : 0 ≤ D) : 1 ∈ T.sec D := .inr ⟨_, _, T.zero, h, .of_mem fun _ => one_mem_𝒜 le_rfl⟩

theorem mul_mem_sec : s ∈ T.sec D → t ∈ T.sec D' → s * t ∈ T.sec (D + D') := by
  rintro (rfl | ⟨U, Q, h, l, m⟩) (rfl | ⟨U', Q', h', l', m'⟩)
  exacts [.inl (zero_mul _), .inl (zero_mul _), .inl (mul_zero _), .inr ⟨_, _, T.add h h', add_le_add l l', m.mul m' h'⟩]

variable (T) in
def IsNarrow (N : T.Deg) : Prop := ∀ ⦃U R⦄, T.Near U R → T.Almost (fun n => (T.X n).Γ (R n + N n)) fun n => (T.X n).Γ (R n)

theorem IsNarrow.maps {N} (h : T.IsNarrow N) (q : T.Near D Q) (m : ∀ n, s n ∈ (T.X n).𝒜 (Q n + N n)) : T.Maps Q s := fun _ R r =>
  (h (T.add q r)).left fun n => (map_le_Γ (m n) _).trans ((T.X n).Γ_mono (add_right_comm (Q n) (N n) (R n)).le)

theorem IsNarrow.inv {N} (h : T.IsNarrow N) {σ : ∀ n, (T.X n).Limˣ} (m : ∀ n, (σ n).1 ∈ (T.X n).𝒜 (N n)) : T.Maps 0 fun n => ↑(σ n)⁻¹ := fun _ R r => by
  have : T.Almost (fun n => (T.X n).Γ (R n)) fun n => ((T.X n).Γ (R n)).map ((T.X n).act (σ n)) :=
    null_le (h r) fun n => (T.X n).axioms.Rk_map_le (σ n).isUnit (m n) (R n)
  exact (this.map fun n => ↑(σ n)⁻¹).right fun n => by simp only [← map_mul_act, Units.inv_mul, map_one_act, Pi.zero_apply, zero_add, le_rfl]

theorem maps_small {J : ℕ → ℕ} (top : Tendsto J late atTop) (h : ∀ n R, 2 ^ J n * reach (T.X n) R (t n) ≤ Rk ((T.X n).Γ R) ⊥) (s Q) : T.Maps Q (s * t) := fun _ R r => by
  have := ENNReal.Tendsto.mul ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp)).comp top) (by simp) (ENNReal.tendsto_ofReal (T.tendsto r)) (by simp)
  rw [zero_mul] at this
  refine null_le this fun n => ?_
  rw [Function.comp, ← ENNReal.inv_pow, ← ENNReal.mul_le_iff_le_inv (by simp) (by simp), ← Rk_Γ]
  refine le_trans (mul_le_mul_right ?_ _) (h n _)
  dsimp only
  rw [Pi.mul_apply, map_mul_act, Rk.map_left]; exact Rk.anti_right bot_le

theorem exists_slow {F : ℕ → ℕ → Prop} (zero : ∀ n, F n 0) (h : ∀ j, ∀ᶠ n in late, F n j) : ∃ J : ℕ → ℕ, Tendsto J late atTop ∧ ∀ n, F n (J n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (F n) n, tendsto_atTop.2 fun j => ?_, fun n => Nat.findGreatest_spec n.zero_le (zero n)⟩
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j), h j] with n using Nat.le_findGreatest

variable [Fintype ι] [Finite β] {g : β → ι → T.Ring} {a : β → T.Ring} {D : ι → P → ℝ} {Q : ι → T.Deg}
  (h : ∀ ⦃U R⦄, T.Near U R → T.Almost (fun n => (T.X n).Γ (R n)) fun n => solvable (X := T.X n) (g · · n) (a · n) (Q · n + R n))
include h

theorem exists_fraction : ∃ (N : T.Deg) (J : ℕ → ℕ), T.IsNarrow N ∧ Tendsto J late atTop ∧
    ∀ n, HasFraction (X := T.X n) (g · · n) (a · n) (Q · n + N n) (N n) (J n) := by
  obtain ⟨H, N, anti, good, lim⟩ := T.narrow
  obtain ⟨J, top, f⟩ := exists_slow (F := fun n j => HasFraction (X := T.X n) (g · · n) (a · n) (Q · n + N j n) (N j n) j)
    (fun n => hasFraction_zero ((good 0).2.1 n)) fun j => by
    filter_upwards [(ENNReal.Tendsto.const_mul (a := 2 ^ j) (h (good j).1) (by simp)).eventually_lt
      (ENNReal.tendsto_ofReal (T.tendsto (good j).1)) (by simpa using (good j).2.2)] with n k
    exact hasFraction ((good j).2.1 n) (by rwa [Rk_Γ])
  refine ⟨fun n => N (J n) n, J, fun U R r => ENNReal.tendsto_nhds_zero.2 fun ε p => ?_, top, f⟩
  obtain ⟨j, l⟩ := ((ENNReal.tendsto_ofReal ((lim _ _ r).sub_const (T.vol U))).eventually_lt_const (u := ε) (by simpa)).exists
  filter_upwards [top.eventually_ge_atTop j, (tendsto_Rk (T.add (good j).1 r) r (le_add_of_nonneg_left (good j).2.1)).eventually_le_const l] with n k l
  exact (Rk.mono_left ((T.X n).Γ_mono (show R n + N (J n) n ≤ N j n + R n from (add_comm ..).trans_le (add_le_add (anti k n) le_rfl)))).trans l

theorem solve (near : ∀ j, T.Near (D j) (Q j)) (any : ∃ b : ι → T.Ring, ∀ k, ∑ j, g k j * b j = a k) :
    ∃ b : ι → T.Ring, (∀ j, b j ∈ T.sec (D j)) ∧ ∀ k, ∑ j, g k j * b j = a k := by
  obtain ⟨N, J, thin, top, f⟩ := exists_fraction h
  choose σ c b mσ small mb e using f
  obtain ⟨b₀, e₀⟩ := any
  have m j := ((thin.maps (s := (b · j)) (near j) (mb · j)).sub (maps_small top small (-b₀ j) (Q j))).mul (thin.inv mσ) T.zero
  simp only [add_zero] at m
  refine ⟨_, fun j => (mem_sec (near j)).2 (m j), fun k => funext fun n => ?_⟩
  have := congrFun (e₀ k) n
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply] at this e ⊢
  simp only [← mul_assoc, ← Finset.sum_mul, neg_mul, sub_neg_eq_add, mul_add, Finset.sum_add_distrib, this, e]
  rw [← mul_add, sub_add_cancel, Units.mul_inv_cancel_right]

end FormsAsCovers.Tests.Tower
