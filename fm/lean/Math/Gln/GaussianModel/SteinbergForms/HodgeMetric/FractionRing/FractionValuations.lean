import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.FormValuations
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.DivisorForms

noncomputable section
namespace SteinbergForms.Cover.Frac
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling
open SteinbergRankThree (Bop)
open Flags (share)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {Γ : Type} [Group Γ]
  (v : ℕ → Y.Vertex) {x y : Frac Y 𝒰} {a : ℕ → Y.ring} {s t u Θ : ℕ → ℝ} {p q r : ℝ}

def count (t : ℕ → ℝ) (x : Frac Y 𝒰) : ℝ := (on v x).count t

theorem count_nonneg (t) (x : Frac Y 𝒰) : 0 ≤ count v t x := Rand.count_nonneg _

theorem count_le_norm (t) (x : Frac Y 𝒰) : count v t x ≤ ‖x‖ := (Rand.count_le_norm _).trans_eq (norm_on ..)

theorem count_mono (x : Frac Y 𝒰) (l : ∀ᶠ i in 𝒰, s i ≤ t i) : count v s x ≤ count v t x := Rand.count_mono _ l

theorem count_add_le (t) (x y : Frac Y 𝒰) : count v t (x + y) ≤ count v t x + count v t y := by simp [count, Rand.count_add_le]

theorem count_mul_le (x y : Frac Y 𝒰) (s t u) (l : ∀ i : ℕ, u i ≤ s i + t i := by intro; (try dsimp only); linarith) : count v u (x * y) ≤ count v s x + count v t y :=
  (count_mono v _ (.of_forall l)).trans (by rw [count, map_mul]; exact Rand.count_mul_le ..)

theorem le_count_mul (x y : Frac Y 𝒰) (s t u) (l : ∀ i : ℕ, s i + t i ≤ u i := by intro; (try dsimp only); linarith) : count v s x + count v t y ≤ 1 + count v u (x * y) := by
  grw [← count_mono v (x * y) (.of_forall l)]; simp only [count, map_mul]; exact Rand.le_count_mul ..

variable (𝒰) in
theorem tendsto_count (t) (a : ℕ → Y.ring) : Tendsto (fun i => share (v i) (t i) (a i).1) 𝒰 (𝓝 (count v t (of 𝒰 a))) := by
  rw [count, on_of, Rand.of_apply, Rand.count_mk]; exact tendsto_joint 𝒰 (v · |>.mean) fun p => ((a p.1).1 p.2).count (t p.1)

variable (𝒰) in
theorem tendsto_count_mul (t) (a b : ℕ → Y.ring) : Tendsto (fun i => share (v i) (t i) ((a i).1 * (b i).1)) 𝒰 (𝓝 (count v t (of 𝒰 a * of 𝒰 b))) := by
  simpa only [map_mul, Pi.mul_apply, Subring.coe_mul] using tendsto_count 𝒰 v t (a * b)

theorem exists_coe {D} {b : ℕ → Y.Pt → Bop K} (m : ∀ i, b i ∈ Y.forms D) : ∃ a : ℕ → Y.ring, ∀ i, (a i).1 = b i := ⟨fun i => ⟨_, _, m i⟩, fun _ => rfl⟩

def Deep (t : ℕ → ℝ) (x : Frac Y 𝒰) : Prop := ∃ a, (∀ i y, Bop.Deep (t i) (a i y)) ∧ on v x = Rand.mk _ _ a

namespace Deep
variable {v}

protected theorem add : Deep v t x → Deep v t y → Deep v t (x + y) := fun ⟨a, h, e⟩ ⟨b, k, f⟩ => ⟨a + b, fun i y => (h i y).add (k i y), by simp [e, f]⟩
protected theorem neg : Deep v t x → Deep v t (-x) := fun ⟨a, h, e⟩ => ⟨-a, fun i y => (h i y).neg, by simp [e]⟩
protected theorem mul : Deep v s x → Deep v t y → Deep v (s + t) (x * y) := fun ⟨a, h, e⟩ ⟨b, k, f⟩ => ⟨a * b, fun i y => (h i y).mul (k i y) le_rfl, by simp [e, f]⟩

theorem of_ae {a} (e : on v x = Rand.mk _ _ a) (h : ∀ᶠ i in 𝒰, ∀ᶠ y in (v i).mean.ae, Bop.Deep (t i) (a i y)) : Deep v t x := by
  classical
  refine ⟨fun i y => if (a i y).Deep (t i) then a i y else 0, fun i y => by dsimp only; split; exacts [‹_›, .zero], e.trans (Rand.mk_eq.2 ?_)⟩
  exact le_of_tendsto (tendsto_joint _ _ _) (h.mono fun i h => ((v i).mean.mono_ae (g := fun _ => 0) (h.mono fun y h => by simp [h])).trans (by simp))

theorem mono (h : Deep v t x) (l : ∀ᶠ i in 𝒰, s i ≤ t i) : Deep v s x := have ⟨_, h, e⟩ := h; of_ae e (l.mono fun i l => .of_forall fun y => (h i y).mono l)

theorem of_lattice (h : ∀ᶠ i in 𝒰, ∀ᶠ y in (v i).mean.ae, ((a i).1 y).lattice ≤ ValuedField.ball (t i)) : Deep v t (of 𝒰 a) :=
  of_ae (a := (a · |>.1)) (on_of v a) (by simpa only [Bop.deep_iff])

theorem count_eq (h : Deep v t x) (l : ∀ᶠ i in 𝒰, s i < t i) : count v s x = 0 :=
  have ⟨_, h, e⟩ := h; by rw [count, e]; exact Rand.count_eq_zero (.of_forall fun i => .of_forall (h i)) l

theorem of_count (h : count v t x ≤ 0) : Deep v t x := (on v x).exists_deep.imp fun _ k => ⟨k.1, sub_eq_zero.1 (norm_le_zero_iff.1 (k.2.trans h))⟩

protected theorem diag {x : ℕ → Frac Y 𝒰} {t : ℕ → ℕ → ℝ} (h : ∀ k, Deep v (t k) (x k)) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), Deep v (fun i => t (κ i) i) (diag κ x) := by
  choose a h e using h
  exact (diag_on v e).mono fun κ e => ⟨_, fun _ _ => h .., e⟩

end Deep

theorem diag_count (x : ℕ → Frac Y 𝒰) (t : ℕ → ℕ → ℝ) :
    ∀ᶠ κ in slow (𝒰 : Filter ℕ), Tendsto (fun i => count v (t (κ i)) (x (κ i))) 𝒰 (𝓝 (count v (fun i => t (κ i) i) (diag κ x))) := by
  filter_upwards [diag_on v (a := fun k => (on v (x k)).out) (x := x) (by simp), slow_joint (v · |>.mean) (fun k p => ((on v (x k)).out p.1 p.2).count (t k p.1))
    fun _ _ => Flags.count_mem ..] with κ e h
  rwa [count, e, Rand.count_mk]

theorem exists_normal [∀ i, (v i).Good] (x : Frac Y 𝒰) (pos : ∀ i, 0 < t i) : ∃ c f, x * of 𝒰 c = of 𝒰 f ∧ Deep v 0 (of 𝒰 c) ∧ 1 ≤ count v t (of 𝒰 c) := by
  obtain ⟨c, f, u, e⟩ := x.exists_denom
  obtain ⟨ε, p, bd, z⟩ := exists_null 𝒰
  choose d i r using fun i => Levels.exists_normal_wide (v i) (c i).2 (p i) (pos i)
  exact ⟨c * d, f * d, by simp [← mul_assoc, e], .of_lattice (.of_forall i),
    by simpa only [z, norm_unit u, sub_zero] using le_of_tendsto_of_tendsto' ((tendsto_rank 𝒰 c).sub (tendsto_ultrafilterLimitMean 𝒰 ε bd)) (tendsto_count 𝒰 v t (c * d)) r⟩

theorem count_map [∀ i, (v i).Good] (w : ℕ → Y.Vertex) (φ h) (len : ∀ i a s t, (w i).length s t ((φ : ℕ → Y.ring →+* Y.ring) i a).1 = (v i).length s t a.1)
    (x : Frac Y 𝒰) (l : ∀ i, s i < t i) : count w s (map φ h x) ≤ count v t x := by
  obtain ⟨θ, p, rfl⟩ : ∃ θ : ℕ → ℝ, (∀ i, 0 < θ i) ∧ t = fun i => s i + 4 * θ i := ⟨fun i => (t i - s i) / 4, by simpa, by ext; ring⟩
  have k (a) (s t : ℕ → ℝ) (l : ∀ i, s i < t i) : count w s (map φ h (of 𝒰 a)) ≤ count v t (of 𝒰 a) ∧ count v s (of 𝒰 a) ≤ count w t (map φ h (of 𝒰 a)) := by
    rw [map_of]
    constructor <;> exact le_of_tendsto_of_tendsto' (tendsto_count ..) (tendsto_count ..) fun i => Levels.share_le_of_length _ _ (l i) (by rw [len])
  obtain ⟨c, f, e, d, u⟩ := exists_normal v x p
  have a := le_count_mul w (map φ h x) (map φ h (of 𝒰 c)) s (2 * θ ·) fun i => s i + 2 * θ i
  have b := count_mul_le v x (of 𝒰 c) (fun i => s i + 4 * θ i) (-θ ·) fun i => s i + 3 * θ i
  rw [← map_mul, e] at a; rw [e, d.count_eq (by simp [p])] at b
  linarith [(k c θ (2 * θ ·) (by simp [p])).2, (k f (fun i => s i + 2 * θ i) (fun i => s i + 3 * θ i) fun i => by linarith [p i]).1]

theorem count_smul [∀ i, (v i).Good] (g : Laurent.Sym) (x : Frac Y 𝒰) (l : ∀ i, s i < t i) : count v s (g • x) ≤ count v t x := count_map v v _ _ (by simp) x l

theorem count_move (T : Y.Toric Γ) (g : ℕ → _) (b : ℕ → _) (r : ℕ → _) (x : Frac Y 𝒰) (l : ∀ i, s i < t i) :
    count (fun i => T.vertex ((g i).2 * b i) (r i)) s (move T g x) ≤ count (fun i => T.vertex (b i) (r i)) t x := by
  unfold move
  exact count_map (fun i => T.vertex (b i) (r i)) (fun i => T.vertex ((g i).2 * b i) (r i)) (fun i => moveRing T (g i)) _
    (fun i a s t => by rw [coe_moveRing]; exact T.length_move (g i) (b i) (r i) s t a.2.choose_spec) x l

variable (𝒰) in
def above (Θ : ℕ → ℝ) (p : ℝ) : AddSubgroup (Frac Y 𝒰) where
  carrier := {x | ∀ r < p, count v (r * Θ ·) x ≤ 0}
  zero_mem' _ _ := (count_le_norm ..).trans (by simp)
  neg_mem' := by simp [count]
  add_mem' h k r l := (count_add_le ..).trans (add_nonpos (h r l) (k r l))

variable {v}

theorem mem_above : x ∈ above 𝒰 v Θ p ↔ ∀ r < p, count v (r * Θ ·) x ≤ 0 := .rfl

theorem mul_above (h : x ∈ above 𝒰 v Θ p) (k : y ∈ above 𝒰 v Θ q) (l : r ≤ p + q := by linarith) : x * y ∈ above 𝒰 v Θ r := fun z m =>
  (count_mul_le v x y _ _ _ fun _ => by linarith).trans (add_nonpos (h ((z + p - q) / 2) (by linarith)) (k ((z - p + q) / 2) (by linarith)))

theorem Deep.above (h : Deep v 0 x) (pos : ∀ i, 0 < Θ i) : x ∈ above 𝒰 v Θ 0 := fun _ l => (h.count_eq (.of_forall fun i => mul_neg_of_neg_of_pos l (pos i))).le

theorem one_above (pos : ∀ i, 0 < Θ i) : (1 : Frac Y 𝒰) ∈ above 𝒰 v Θ 0 := Deep.above ⟨1, fun _ _ => .one, by simp⟩ pos

theorem above_of_mul (h : x * y ∈ above 𝒰 v Θ p) (k : ∀ ε > 0, 1 - ε ≤ count v (ε * Θ ·) y) : x ∈ above 𝒰 v Θ p := fun r l =>
  le_of_forall_pos_le_add fun δ d => by
    obtain ⟨ε, e, a, b⟩ := ((eventually_lt_nhds d).and (eventually_lt_nhds (sub_pos.2 l))).exists_gt
    linarith [k ε e, h (r + ε) (by linarith), le_count_mul v x y (r * Θ ·) (ε * Θ ·) ((r + ε) * Θ ·)]

theorem smul_above [∀ i, (v i).Good] (g : Laurent.Sym) (h : x ∈ above 𝒰 v Θ p) (pos : ∀ i, 0 < Θ i) : g • x ∈ above 𝒰 v Θ p := fun _ l =>
  have ⟨q, a, b⟩ := exists_between l
  (count_smul v g x fun i => mul_lt_mul_of_pos_right a (pos i)).trans (h q b)

theorem move_above (T : Y.Toric Γ) (g : ℕ → _) {b b' : ℕ → _} {r : ℕ → _} (h : x ∈ above 𝒰 (fun i => T.vertex (b i) (r i)) Θ p) (pos : ∀ i, 0 < Θ i)
    (e : ∀ i, (g i).2 * b i = b' i) : move T g x ∈ above 𝒰 (fun i => T.vertex (b' i) (r i)) Θ p := fun _ l => by
  obtain ⟨q, c, d⟩ := exists_between l
  obtain rfl := funext e
  exact (count_move T g b r x fun i => mul_lt_mul_of_pos_right c (pos i)).trans (h q d)

end SteinbergForms.Cover.Frac
