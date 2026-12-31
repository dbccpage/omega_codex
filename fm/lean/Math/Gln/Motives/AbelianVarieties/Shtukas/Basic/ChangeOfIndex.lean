import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll

noncomputable section
namespace ShtukaTheory.Index
open Filter Topology MeasureTheory Real

@[reducible] def ofFilter {α : Type} (l : Filter α) [l.NeBot] (U : α → ℝ) (h : ∀ i, 1 ≤ U i) (t : Tendsto U l atTop) : Index :=
  ⟨α, .of l, U, h, t.mono_left (Ultrafilter.of_le l)⟩

@[reducible] def withUnit (I : Index) (U : I → ℝ) (h : ∀ i, 1 ≤ U i) (t : Tendsto U I.𝒰 atTop) : Index := ⟨I, I.𝒰, U, h, t⟩

@[reducible] def push (I : Index) {α : Type} (f : I → α) (U : α → ℝ) (h : ∀ a, 1 ≤ U a)
    (t : Tendsto (fun i => U (f i)) I.𝒰 atTop) : Index := ⟨α, I.𝒰.map f, U, h, tendsto_map' t⟩

structure Maps (I J : Index) (f : I → J) (c : ℝ) : Prop where
  tendsto : Tendsto f I.𝒰 J.𝒰
  pos : 0 < c
  unit : Tendsto (fun i => J.U (f i) / I.U i) I.𝒰 (𝓝 c)

variable {I J : Index} {f : I → J} {a c : ℝ}

theorem eventually_comp (t : Tendsto f I.𝒰 J.𝒰) {P : J → Prop} : (∀ᶠ i in I.𝒰, P (f i)) ↔ ∀ᶠ j in J.𝒰, P j :=
  ⟨fun h => Ultrafilter.frequently_iff_eventually.1 (t.frequently h.frequently), t.eventually⟩

theorem tendsto_comp (t : Tendsto f I.𝒰 J.𝒰) {α : Type*} {g : J → α} {l : Filter α} :
    Tendsto (fun i => g (f i)) I.𝒰 l ↔ Tendsto g J.𝒰 l :=
  forall₂_congr fun s _ => eventually_comp t (P := fun j => g j ∈ s)

theorem tendsto_atTop_of_div {U : I → ℝ} (p : 0 < c) (t : Tendsto (fun i => U i / I.U i) I.𝒰 (𝓝 c)) : Tendsto U I.𝒰 atTop := by
  simpa [I.U_ne_zero] using t.pos_mul_atTop p I.tendsto

theorem maps_push {α : Type} {f : I → α} {U : α → ℝ} (h : ∀ a, 1 ≤ U a) (p : 0 < c)
    (t : Tendsto (fun i => U (f i) / I.U i) I.𝒰 (𝓝 c)) : Maps I (I.push f U h (tendsto_atTop_of_div p t)) f c :=
  ⟨tendsto_map, p, t⟩

theorem maps_withUnit {U : I → ℝ} (h : ∀ a, 1 ≤ U a) (p : 0 < c) (t : Tendsto (fun i => U i / I.U i) I.𝒰 (𝓝 c)) :
    Maps I (I.withUnit U h (tendsto_atTop_of_div p t)) (fun i => i) c := ⟨tendsto_id, p, t⟩

namespace Maps
variable (h : Maps I J f c) {m : J → ℝ}
include h

theorem eventually_iff {P : J → Prop} : (∀ᶠ i in I.𝒰, P (f i)) ↔ ∀ᶠ j in J.𝒰, P j := eventually_comp h.tendsto

theorem map_eq : map f I.𝒰 = J.𝒰 := J.𝒰.unique h.tendsto

theorem lim_comp (g : J → ℝ) : I.lim (fun i => g (f i)) = J.lim g := by
  unfold Index.lim limUnder
  rw [← h.map_eq, map_map]; rfl

theorem unit_le {a b : ℝ} (lt : c * a < b) : ∀ᶠ i in I.𝒰, a * J.U (f i) ≤ b * I.U i :=
  ((h.unit.mul_const a).eventually_le_const lt).mono fun i e => by
    rwa [div_mul_eq_mul_div, div_le_iff₀ (I.U_pos i), mul_comm] at e

theorem le_unit {a b : ℝ} (lt : b < c * a) : ∀ᶠ i in I.𝒰, b * I.U i ≤ a * J.U (f i) :=
  ((h.unit.mul_const a).eventually_const_le lt).mono fun i e => by
    rwa [div_mul_eq_mul_div, le_div_iff₀ (I.U_pos i), mul_comm _ a] at e

theorem sizeLE_iff : I.SizeLE (fun i => m (f i)) (c * a) ↔ J.SizeLE m a := by
  have p := h.pos
  refine ⟨fun k b hb => h.eventually_iff.1 ?_, fun k b hb => ?_⟩
  · obtain ⟨d, x, y⟩ := exists_between (mul_lt_mul_of_pos_left hb p)
    filter_upwards [k d x, h.le_unit y] with i u v using u.trans (exp_le_exp.2 v)
  · obtain ⟨d, x, y⟩ := exists_between ((lt_div_iff₀' p).2 hb)
    filter_upwards [h.tendsto.eventually (k d x), h.unit_le ((lt_div_iff₀' p).1 y)] with i u v using u.trans (exp_le_exp.2 v)

theorem negligible_iff : I.Negligible (fun i => m (f i)) ↔ J.Negligible m := by simpa using h.sizeLE_iff (a := 0)

theorem moderate_iff : I.Moderate (fun i => m (f i)) ↔ J.Moderate m :=
  ⟨fun ⟨a, k⟩ => ⟨a / c, h.sizeLE_iff.1 (by rwa [mul_div_cancel₀ _ h.pos.ne'])⟩, fun ⟨_, k⟩ => ⟨_, h.sizeLE_iff.2 k⟩⟩

theorem sample_iff {Ω : J → Type} : I.Sample (fun i => Ω (f i)) ↔ J.Sample Ω := h.moderate_iff (m := fun j => Nat.card (Ω j))

theorem modulus_iff {n : J → ℕ} : I.Modulus (fun i => n (f i)) ↔ J.Modulus n :=
  ⟨fun k => .of_moderate one_lt_two (h.moderate_iff.1 (k.moderate_pow 2)),
    fun k => .of_moderate one_lt_two (h.moderate_iff.2 (k.moderate_pow 2))⟩

theorem tendsto_div_iff : Tendsto (fun i => m (f i) / I.U i) I.𝒰 (𝓝 (c * a)) ↔ Tendsto (fun j => m j / J.U j) J.𝒰 (𝓝 a) := by
  rw [← tendsto_comp h.tendsto]
  refine ⟨fun t => ?_, fun t => (h.unit.mul t).congr fun i => by field_simp [J.U_ne_zero]⟩
  have := t.div h.unit h.pos.ne'
  rw [mul_div_cancel_left₀ _ h.pos.ne'] at this
  exact this.congr fun i => div_div_div_cancel_right₀ (I.U_ne_zero i) _ _

theorem hasSize_iff : I.HasSize (fun i => m (f i)) (c * a) ↔ J.HasSize m a :=
  ⟨fun k => ⟨h.eventually_iff.1 k.pos, h.tendsto_div_iff.1 k.tendsto⟩,
    fun k => ⟨h.tendsto.eventually k.pos, h.tendsto_div_iff.2 k.tendsto⟩⟩

theorem hasSize_zero_iff : I.HasSize (fun i => m (f i)) 0 ↔ J.HasSize m 0 := by simpa using h.hasSize_iff (a := 0)

theorem exists_ratio : ∃ C > 0, ∀ᶠ i in I.𝒰, J.U (f i) ≤ C * I.U i ∧ I.U i ≤ C * J.U (f i) := by
  have p := h.pos
  refine ⟨c + 1 / c, by positivity, ?_⟩
  simpa using (h.unit_le (a := 1) (b := c + 1 / c) (by simpa)).and
    (h.le_unit (a := c + 1 / c) (b := 1) (by rw [mul_add, mul_one_div_cancel p.ne']; nlinarith))

theorem exists_sqrt_ratio : ∃ C > 0, ∀ᶠ i in I.𝒰, √(J.U (f i)) ≤ C * √(I.U i) ∧ √(I.U i) ≤ C * √(J.U (f i)) :=
  let ⟨C, p, e⟩ := h.exists_ratio
  ⟨√C, by positivity, e.mono fun _ e => by simp only [← sqrt_mul p.le]; exact e.imp sqrt_le_sqrt sqrt_le_sqrt⟩

theorem poly_iff : I.Poly (fun i => m (f i)) ↔ J.Poly m := by
  obtain ⟨C, p, e⟩ := h.exists_ratio
  refine ⟨fun ⟨k, x⟩ => (((Poly.const C).mul .unit).pow k).of_le (h.eventually_iff.1 ?_),
    fun ⟨k, x⟩ => (((Poly.const C).mul .unit).pow k).of_le ?_⟩
  · filter_upwards [x, e] with i x e using x.trans (pow_le_pow_left₀ (I.U_nonneg _) e.2 k)
  · filter_upwards [h.tendsto.eventually x, e] with i x e using x.trans (pow_le_pow_left₀ (J.U_nonneg _) e.1 k)

variable {α : Type*} [MeasurableSpace α] {μ : J → Measure α}

theorem nearly_iff {p : J → α → Prop} :
    (∀ᶠ ω in I.nearly fun i => μ (f i), ∀ᶠ i in I.𝒰, p (f i) (ω i)) ↔ ∀ᶠ ω in J.nearly μ, ∀ᶠ j in J.𝒰, p j (ω j) :=
  (nearly_eventually_iff (p := fun i => p (f i))).trans <|
    (tendsto_comp h.tendsto (g := fun j => μ j {x | ¬ p j x})).trans nearly_eventually_iff.symm

theorem nearly_small_iff {d : J → α → ℝ} :
    (∀ᶠ ω in I.nearly fun i => μ (f i), ∀ ε > 0, ∀ᶠ i in I.𝒰, d (f i) (ω i) ≤ ε * √(I.U i)) ↔
      ∀ᶠ ω in J.nearly μ, ∀ ε > 0, ∀ᶠ j in J.𝒰, d j (ω j) ≤ ε * √(J.U j) := by
  obtain ⟨C, p, e⟩ := h.exists_sqrt_ratio
  have key {x ε u v : ℝ} (hε : 0 < ε) (a : x ≤ ε / C * u) (b : u ≤ C * v) : x ≤ ε * v :=
    a.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by field_simp))
  constructor <;> refine fun k => nearly_forall_gt (fun _ _ _ _ le e => e.mono fun _ e => e.trans (by gcongr)) fun ε hε => ?_
  · refine (h.nearly_iff (p := fun j x => d j x ≤ ε * √(J.U j))).1 (k.mono fun ω k => ?_)
    filter_upwards [k (ε / C) (by positivity), e] with i a b using key hε a b.2
  · refine ((h.nearly_iff (p := fun j x => d j x ≤ ε / C * √(J.U j))).2 (k.mono fun ω k => k _ (by positivity))).mono fun ω k => ?_
    filter_upwards [k, e] with i a b using key hε a b.1

end Maps

theorem exists_smaller_unit {m : I → ℝ} (h : I.Negligible m) : ∃ (U : I → ℝ) (one_le : ∀ i, 1 ≤ U i) (t : Tendsto U I.𝒰 atTop),
    Tendsto (fun i => U i / I.U i) I.𝒰 (𝓝 0) ∧ (I.withUnit U one_le t).Negligible m := by
  obtain ⟨ε, p, t, e⟩ := I.diagonal_pos (P := fun ε i => |m i| ≤ exp (ε ^ 2 * I.U i)) fun ε hε => h _ (by positivity)
  refine ⟨fun i => max √(I.U i) (ε i * I.U i), fun i => le_max_of_le_left (I.one_le_sqrt i),
    tendsto_atTop_mono (fun _ => le_max_left _ _) I.tendsto_sqrt, ?_, fun b hb => ?_⟩
  · simpa [← max_div_div_right (I.U_nonneg _), I.U_ne_zero, sqrt_div_self] using I.tendsto_sqrt.inv_tendsto_atTop.max t
  · filter_upwards [e, t.eventually_le_const hb] with i x y
    refine x.trans (exp_le_exp.2 ?_)
    rw [sq, mul_assoc]
    exact mul_le_mul y (le_max_right _ _) (mul_pos (p i) (I.U_pos i)).le hb.le

end ShtukaTheory.Index
