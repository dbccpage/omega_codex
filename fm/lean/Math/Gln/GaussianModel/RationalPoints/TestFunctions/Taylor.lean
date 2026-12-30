import Gln.GaussianModel.RationalPoints.TestFunctions.IteratedDifferences

noncomputable section
namespace GaussianFoundations.Points.Tests
open Filter Topology
variable {Z : Flow} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : Z → E} {h : Z → V} {g : Z → ℝ} {c r : ℝ} {z w : ℕ → Z} {X Y : E}

structure Quasi (h : Z → V) (c : ℝ) : Prop where
  pos : 0 < c
  le {z : Z} : |Z.pos z| ≤ 1 → ‖h z‖ ≤ c * size z
  mul {z w : Z} : size z ≤ 1 → size w ≤ 1 → ‖h (z * w) - h z - h w‖ ≤ c * (size z * size w)

structure Coords (e : Z → E) : Prop extends Quasi e 1 where
  size_le (z w : Z) : size (z⁻¹ * w) ≤ 2 * ‖e w - e z‖

omit [NormedSpace ℝ V] in
theorem Quasi.one (q : Quasi h c) : h 1 = 0 := by simpa using q.le (z := 1)

theorem Quasi.pow (q : Quasi h c) {z : Z} {n : ℕ} (l : n * size z ≤ 1) : ‖h (z ^ n) - (n : ℝ) • h z‖ ≤ c * (n * size z) ^ 2 := by
  have s := size_nonneg z; have := q.pos
  induction n with
  | zero => simp [q.one]
  | succ n ih =>
    push_cast at l ⊢
    rw [pow_succ, show h (z ^ n * z) - (n + 1 : ℝ) • h z = h (z ^ n * z) - h (z ^ n) - h z + (h (z ^ n) - (n : ℝ) • h z) by module]
    have := mul_nonneg n.cast_nonneg s
    grw [norm_add_le, ih (by linarith), q.mul (by linarith [size_pow_le z n]) (by linarith), size_pow_le, ← mul_add]
    gcongr; nlinarith

def Tangent (e : Z → E) (z : ℕ → Z) (X : E) : Prop := Tendsto (fun k : ℕ => (k : ℝ) • e (z k)) atTop (𝓝 X)

namespace Coords
variable (k : Coords e)
include k

theorem mul_size_le (p : 0 ≤ r) (z) : r * size z ≤ 2 * ‖r • e z‖ := by
  rw [norm_smul_of_nonneg p, mul_left_comm]; gcongr; simpa [k.one] using k.size_le 1 z

theorem tendsto_size (t : Tangent e z X) : Tendsto (fun j => size (z j)) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => size_nonneg _) ((eventually_gt_atTop 0).mono fun j p =>
    (le_div_iff₀' (Nat.cast_pos.2 p)).2 (k.mul_size_le j.cast_nonneg _)) ((Tendsto.norm t |>.const_mul 2).div_atTop tendsto_natCast_atTop_atTop)

theorem tendsto_mul (q : Quasi h c) (t : Tangent e z X) (s : Tendsto (fun j => size (w j)) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => (j : ℝ) • (h (z j * w j) - h (z j) - h (w j))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using ((Tendsto.norm t |>.const_mul 2).mul s).const_mul c)
  filter_upwards [(k.tendsto_size t).eventually_le_const one_pos, s.eventually_le_const one_pos] with j a b
  have := q.pos; have := size_nonneg (w j)
  grw [← k.mul_size_le j.cast_nonneg, norm_smul_of_nonneg j.cast_nonneg, q.mul a b]; exact le_of_eq (by ring)

theorem tangent_mul (t : Tangent e z X) (u : Tangent e w Y) : Tangent e (z * w) (X + Y) :=
  (zero_add (X + Y) ▸ (k.tendsto_mul k.1 t (k.tendsto_size u)).add (Tendsto.add t u)).congr fun j => by rw [Pi.mul_apply]; module

theorem tangent_inv (t : Tangent e z X) : Tangent e z⁻¹ (-X) :=
  (zero_add X ▸ (k.tendsto_mul (w := z⁻¹) k.1 t (by simpa using k.tendsto_size t)).add t).neg.congr fun j => by simp [k.one]; module

theorem exists_tangent {a : ℕ → ℝ} (p : ∀ j, 0 ≤ a j) (s : Tendsto (fun j => size (w j)) atTop (𝓝 0))
    (t : Tendsto (fun j => a j • e (w j)) atTop (𝓝 X)) : ∃ z, Tangent e z X := by
  suffices ∀ᶠ n : ℕ in atTop, ∃ z, ‖(n : ℝ) • e z - X‖ ≤ ((2 * ‖X‖) ^ 2 + 1) / n from
    this.choice.imp fun z h => tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' h (tendsto_const_div_atTop_nhds_zero_nat _))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * ‖X‖)] with n l
  have pos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) l
  have u : Tendsto (fun j => (n * ⌊a j / n⌋₊ : ℝ) • e (w j)) atTop (𝓝 X) := by
    refine t.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (by simpa using s.const_mul (n : ℝ)))
    filter_upwards [s.eventually_le_const one_pos] with j b
    rw [dist_eq_norm, ← sub_smul, norm_smul_of_nonneg (sub_nonneg.2 ((le_div_iff₀' pos).1 (Nat.floor_le (div_nonneg (p j) pos.le))))]
    gcongr
    exacts [by linarith [(div_lt_iff₀' pos).1 (Nat.lt_floor_add_one (a j / n))], by simpa using k.le ((abs_pos_le_size _).trans b)]
  obtain ⟨j, b, b'⟩ := (((u.norm.const_mul 2).eventually_le_const l).and (((((u.norm.const_mul 2).pow 2).div_const (n : ℝ)).add
    (u.sub_const X).norm).eventually_le_const (u := ((2 * ‖X‖) ^ 2 + 1) / n) (by rw [sub_self, norm_zero, add_zero]; gcongr; simp))).exists
  generalize ⌊a j / n⌋₊ = m at b b'
  have := size_nonneg (w j)
  refine ⟨w j ^ m, (norm_sub_le_norm_sub_add_norm_sub _ ((n * m : ℝ) • e (w j)) _).trans (le_trans (add_le_add_left ?_ _) b')⟩
  grw [← k.mul_size_le (by positivity)] at b ⊢
  grw [mul_smul, ← smul_sub, norm_smul_of_nonneg pos.le, k.pow (by nlinarith)]
  exact le_of_eq (by field_simp)

def algebra : Submodule ℝ E where
  carrier := {X | ∃ z, Tangent e z X}
  zero_mem' := ⟨1, by simp [Tangent, k.one]⟩
  add_mem' := fun ⟨_, t⟩ ⟨_, u⟩ => ⟨_, k.tangent_mul t u⟩
  smul_mem' a X := fun ⟨z, t⟩ => by
    obtain ⟨w, u⟩ := k.exists_tangent (a := fun j => |a| * j) (fun _ => by positivity) (k.tendsto_size t)
      ((Tendsto.const_smul t |a|).congr fun _ => smul_smul ..)
    rcases abs_choice a with h | h
    exacts [⟨w, h ▸ u⟩, ⟨w⁻¹, by simpa [h] using k.tangent_inv u⟩]

theorem exists_derivative (q : Quasi g c) : ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ 2 * c ∧
    ∀ {z X}, Tangent e z X → Tendsto (fun j : ℕ => j * g (z j)) (hyperfilter ℕ) (𝓝 (ℓ X)) := by
  have U := Nat.hyperfilter_le_atTop
  have le {z X} (t : Tangent e z X) : ∀ᶠ j : ℕ in hyperfilter ℕ, ‖j * g (z j)‖ ≤ 2 * c * ‖(j : ℝ) • e (z j)‖ :=
    U <| ((k.tendsto_size t).eventually_le_const one_pos).mono fun j l => by
      grw [norm_mul, Real.norm_natCast, q.le ((abs_pos_le_size _).trans l)]
      linarith [mul_le_mul_of_nonneg_left (k.mul_size_le j.cast_nonneg (z j)) q.pos.le]
  have lim {z X} (t : Tangent e z X) := (Tendsto.norm t |>.const_mul (2 * c)).mono_left U
  have ex (X : k.algebra) : ∃ a, ∀ {z}, Tangent e z X → Tendsto (fun j : ℕ => j * g (z j)) (hyperfilter ℕ) (𝓝 a) := by
    obtain ⟨w, u⟩ := neg_mem X.2
    obtain ⟨a, -, (h : Tendsto (fun j : ℕ => j * g (w j)) (hyperfilter ℕ) _)⟩ := (isCompact_closedBall (0 : ℝ) (2 * c * ‖-X.1‖ + 1)).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun j => j * g (w j))
      (((le u).and ((lim u).eventually_le_const (lt_add_one _))).mono fun _ h => mem_closedBall_zero_iff.2 (h.1.trans h.2))
    refine ⟨0 - 0 - a, fun {z} t => ?_⟩
    have v := add_neg_cancel X.1 ▸ k.tangent_mul t u
    exact (((squeeze_zero_norm' (le v) (by simpa using lim v)).sub ((k.tendsto_mul q t (k.tendsto_size u)).mono_left U)).sub h).congr fun j => by simp; ring
  choose L h using ex
  have b (X) : ‖L X‖ ≤ 2 * c * ‖X‖ := let ⟨_, t⟩ := X.2; le_of_tendsto_of_tendsto (h X t).norm (lim t) (le t)
  let A : k.algebra →+ ℝ := .mk' L fun X Y => by
    obtain ⟨z, t⟩ := X.2; obtain ⟨w, u⟩ := Y.2
    exact (tendsto_nhds_unique (h (X + Y) (k.tangent_mul t u)) ((((k.tendsto_mul q t (k.tendsto_size u)).mono_left U).add
      ((h X t).add (h Y u))).congr fun j => by simp; ring)).trans (zero_add _)
  obtain ⟨ℓ, ext, n⟩ := exists_extension_norm_eq k.algebra (A.toRealLinearMap (AddMonoidHomClass.continuous_of_bound A _ b))
  exact ⟨ℓ, n ▸ ContinuousLinearMap.opNorm_le_bound _ (by linarith [q.pos]) b, fun {z X} t => ext ⟨X, z, t⟩ ▸ h ⟨X, z, t⟩ t⟩

variable [FiniteDimensional ℝ E]

theorem exists_radius : ∃ r > 0, ∀ w, size w ≤ r → ∃ X ∈ k.algebra, ‖e w - X‖ ≤ size w / 16 := by
  by_contra! h
  choose w l far using fun j : ℕ => h _ (Nat.one_div_pos_of_nat (n := j))
  have b (j) : ‖e (w j)‖ ≤ size (w j) := by simpa using k.le ((abs_pos_le_size _).trans ((l j).trans (div_le_self zero_le_one (by simp))))
  have p (j) : 0 < size (w j) := by have := far j 0 (zero_mem _); rw [sub_zero] at this; linarith [b j]
  obtain ⟨Y, -, φ, m, t⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq (x := fun j => (size (w j))⁻¹ • e (w j)) fun j => by
    simpa [norm_smul, abs_of_pos (p j), inv_mul_le_one₀ (p j)] using b j
  obtain ⟨j, near⟩ := (t.eventually (Metric.closedBall_mem_nhds Y (ε := 1 / 16) (by norm_num))).exists
  refine (far (φ j) _ (k.algebra.smul_mem (size (w (φ j))) (k.exists_tangent (w := w ∘ φ) (fun j => (inv_pos.2 (p (φ j))).le)
    ((squeeze_zero (fun _ => size_nonneg _) l tendsto_one_div_add_atTop_nhds_zero_nat).comp m.tendsto_atTop) t))).not_ge ?_
  rw [← smul_inv_smul₀ (p (φ j)).ne' (e _), ← smul_sub, norm_smul_of_nonneg (p _).le, ← mul_one_div, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left near (p _).le

theorem exists_flat : ∃ C : ℝ, ∀ {g : Z → ℝ} {c}, Quasi g c → (∀ {z X}, Tangent e z X → Tendsto (fun j : ℕ => j * g (z j)) (hyperfilter ℕ) (𝓝 0)) →
    ∀ w, |Z.pos w| ≤ 1 → |g w| ≤ C * c * size w ^ 2 := by
  obtain ⟨r, r0, r1, near⟩ : ∃ r > 0, r ≤ 1 / 72 ∧ ∀ w, size w ≤ r → ∃ X ∈ k.algebra, ‖e w - X‖ ≤ size w / 16 :=
    let ⟨r, p, h⟩ := k.exists_radius; ⟨min r (1 / 72), by positivity, min_le_right .., fun w l => h w (l.trans (min_le_left ..))⟩
  refine ⟨max 16 r⁻¹, fun {g c} q flat w l => ?_⟩
  have c0 := q.pos; have s0 := size_nonneg w
  rcases le_total r (size w) with big | small
  · grw [← le_max_right]
    exact (q.le l).trans ((le_mul_of_one_le_right (by positivity) ((one_le_div r0).2 big)).trans_eq (by ring))
  grw [← le_max_left]
  suffices ∀ n : ℕ, |g w| ≤ 16 * c * size w ^ 2 + c * size w * 2⁻¹ ^ n by
    simpa using ge_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) two_inv_lt_one).const_mul _).const_add _) this
  clear l; intro n
  induction n generalizing w with
  | zero => exact le_add_of_nonneg_of_le (by positivity) (by simpa using q.le (z := w) (by linarith [abs_pos_le_size w]))
  | succ n ih =>
    have l : |Z.pos w| ≤ 1 := by linarith [abs_pos_le_size w]
    obtain s0 | s0 := s0.eq_or_lt
    · simpa [← s0] using q.le l
    obtain ⟨X, ⟨z, t⟩, d⟩ := near w small
    obtain ⟨j, a, b⟩ := ((((Tendsto.const_sub (e w) t).norm.mono_left Nat.hyperfilter_le_atTop).eventually_le_const (u := size w / 8) (by linarith)).and
      ((flat t).norm.eventually_le_const (u := c * size w ^ 2) (by rw [norm_zero]; positivity))).exists
    have s : j * size (z j) ≤ 3 * size w := by
      linarith [k.mul_size_le j.cast_nonneg (z j), k.le l, norm_le_norm_add_norm_sub (e w) ((j : ℝ) • e (z j))]
    have := size_nonneg (z j)
    have pe := k.pow (z := z j) (n := j) (by linarith); have pg := q.pow (z := z j) (n := j) (by linarith)
    grw [s] at pe pg
    replace s := (size_pow_le _ _).trans s
    generalize z j ^ j = y at s pe pg
    have half : size (y⁻¹ * w) ≤ size w / 2 := by
      grw [k.size_le, norm_sub_le_norm_sub_add_norm_sub _ ((j : ℝ) • e (z j)), a, norm_sub_rev, pe]; nlinarith
    have u := size_nonneg (y⁻¹ * w)
    have m := q.mul (z := y) (w := y⁻¹ * w) (by linarith) (by linarith)
    replace ih := ih (y⁻¹ * w) u (by linarith)
    replace ih : ‖g (y⁻¹ * w)‖ ≤ 16 * c * (size w / 2) ^ 2 + c * (size w / 2) * 2⁻¹ ^ n := ih.trans (by gcongr)
    grw [s, half, mul_inv_cancel_left] at m
    rw [← Real.norm_eq_abs, pow_succ _ n]; rw [smul_eq_mul] at pg
    linarith [norm_sub_norm_le (g w - g y) (g (y⁻¹ * w)), norm_sub_norm_le (g w) (g y), norm_sub_norm_le (g y) (j * g (z j)), mul_pos c0 (pow_pos s0 2)]

theorem taylor : ∃ C : ℝ, ∀ {g v : Z → ℝ} {c}, Below 2 g v → 0 < c → v 1 ≤ c → ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ 2 * c ∧
    ∀ z, |Z.pos z| ≤ 1 → |g z - g 1 - ℓ (e z)| ≤ C * c * size z ^ 2 := by
  obtain ⟨C, h⟩ := k.exists_flat
  refine ⟨C * 3, fun {g v c} b p l => ?_⟩
  have q : Quasi (fun z => g z - g 1) c := ⟨p, fun {z} s => by
    have := size_nonneg z
    grw [← l, mul_comm]; simpa [diff] using (b.2 z s).1 1, fun {z w} s t => by
    have := size_nonneg z; have := size_nonneg w
    grw [← l]
    convert (b.2 z ((abs_pos_le_size z).trans s)).2 w ((abs_pos_le_size w).trans t) 1 using 1 <;> simp [diff] <;> ring_nf⟩
  obtain ⟨ℓ, n, t⟩ := k.exists_derivative q
  refine ⟨ℓ, n, mul_assoc C 3 c ▸ h ⟨by positivity, fun s => (norm_sub_le_of_le (q.le s) (ℓ.le_of_opNorm_le_of_le n (k.le s))).trans_eq (by ring),
    fun s u => le_trans (le_of_eq (by simp only [map_sub]; ring_nf))
      ((norm_sub_le_of_le (q.mul s u) (ℓ.le_of_opNorm_le_of_le n (k.mul s u))).trans_eq (by ring))⟩ fun {z X} u => ?_⟩
  simpa [mul_sub] using (t u).sub (((ℓ.continuous.tendsto X).comp u).mono_left Nat.hyperfilter_le_atTop)

end Coords
end GaussianFoundations.Points.Tests
