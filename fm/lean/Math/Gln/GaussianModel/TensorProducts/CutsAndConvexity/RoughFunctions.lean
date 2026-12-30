import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Points

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real Finset Ages

variable {P ι κ : Type} {R Q Q' B C K : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n}
  {N M : ι → ℕ} {φ φ' χ : ι → (Fin n → 𝔸) → ℝ} {ψ : ι → Test (Fin n) ℝ}

namespace Ages

def Huge (R C : ι → ℝ) : Prop := ∃ L : ι → ℝ, Bounded R L ∧ ∀ i, |C i| ≤ exp (L i)

theorem huge (b : Bounded R C) : Huge R C := ⟨_, b.abs, fun i => by linarith [add_one_le_exp |C i|]⟩
theorem huge_exp (b : Bounded R C) : Huge R fun i => exp (C i) := ⟨_, b, by simp⟩

theorem Huge.mul : Huge R B → Huge R C → Huge R fun i => B i * C i
  | ⟨_, a, x⟩, ⟨_, b, y⟩ => ⟨_, a.add b, fun i => by grw [abs_mul, x, y, exp_add]⟩

protected theorem Huge.max : Huge R B → Huge R C → Huge R fun i => max (B i) (C i)
  | ⟨_, a, x⟩, ⟨_, b, y⟩ => ⟨_, a.max b, fun i => by grw [abs_max_le_max_abs_abs, x, y, exp_monotone.map_max]⟩

protected theorem Huge.abs (h : Huge R C) : Huge R fun i => |C i| := by simpa [Huge] using h

theorem negligible_exp (R : ι → ℝ) : Negligible R fun i => exp (-big (R i)) := by
  simpa using negligible_exp_neg (R := R) (T := fun i => big (R i)) (Bounded.self.of_abs_le fun _ => abs_le_big _) (fun _ => (big_pos _).le) one_pos

theorem isLevel_one : 𝒯.IsLevel c fun _ => 1 := ⟨.const _, fun i => ⟨one_ne_zero, fun p _ => (c i p).fibreWeight_eq_zero (c i p).leg_prime.not_dvd_one⟩⟩

theorem fibreAt_mul (c : Chain n) {a b : ℕ} (x : a ≠ 0) (y : b ≠ 0) : c.zp (a * b) = c.zp a + c.zp b := by
  have := c.anomaly_mul (k := a) (l := b) (by simpa) (by simpa)
  rw [← Nat.cast_mul, c.anomaly_nat (mul_ne_zero x y), c.anomaly_nat x, c.anomaly_nat y, Nat.cast_mul, log_mul (by simpa) (by simpa)] at this
  linarith

theorem isLevel_mul (a : 𝒯.IsLevel c N) (b : 𝒯.IsLevel c M) : 𝒯.IsLevel c fun i => N i * M i := ⟨by simpa using a.1.mul b.1, fun i =>
  ⟨mul_ne_zero (a.2 i).1 (b.2 i).1, fun p m => by rw [fibreAt_mul _ (a.2 i).1 (b.2 i).1, (a.2 i).2 p m, (b.2 i).2 p m, add_zero]⟩⟩

theorem isLevel_comp (a : 𝒯.IsLevel c N) (e : κ → ι) : (𝒯.comp e).IsLevel (fun k => c (e k)) fun k => N (e k) := ⟨a.1.comp e, fun _ => a.2 _⟩

theorem _root_.GaussianTensorProducts.Theory.Sharp.off (s : 𝒯.Sharp c) (a : 𝒯.IsLevel c N) {i p} (m : p ∈ 𝒯.good i) : Off (c i p) (N i) :=
  Ages.off (s.pos i p m).choose_spec ⟨(a.2 i).1, (a.2 i).2 p m⟩

variable (𝒯 c) in
def Lip (φ : ι → (Fin n → 𝔸) → ℝ) : Prop := ∃ N C, 𝒯.IsLevel c N ∧ Huge R C ∧ ∀ i ε u v, Close (N i) ε u v → |φ i u - φ i v| ≤ C i * ε

namespace Lip

theorem comp (h : Lip 𝒯 c φ) (e : κ → ι) : Lip (𝒯.comp e) (fun k => c (e k)) fun k => φ (e k) :=
  let ⟨_, _, a, ⟨_, b, l⟩, h⟩ := h; ⟨_, _, isLevel_comp a e, ⟨_, b.comp e, fun k => l (e k)⟩, fun _ => h _⟩

theorem of_real (h : ∀ i u v, |φ i u - φ i v| ≤ ‖real u - real v‖) : Lip 𝒯 c φ :=
  ⟨_, _, isLevel_one, huge (.const 1), fun i _ u v k => by grw [h, k.le, one_mul]⟩

theorem const (C : ι → ℝ) : Lip 𝒯 c fun i _ => C i := of_real (by simp)

protected theorem dist (e : ι → Euc (Fin n)) : Lip 𝒯 c fun i v => ‖real v - e i‖ := of_real fun _ _ _ => (abs_norm_sub_norm_le ..).trans (by simp)

theorem of_le (a : Lip 𝒯 c φ) (b : Huge R C) (l : ∀ i u v, |χ i u - χ i v| ≤ C i * |φ i u - φ i v|) : Lip 𝒯 c χ :=
  let ⟨N, _, x, y, h⟩ := a; ⟨N, _, x, b.abs.mul y, fun i ε u v k => by grw [l, mul_assoc, ← h i ε u v k, ← le_abs_self (C i)]⟩

theorem of_le_add (a : Lip 𝒯 c φ) (b : Lip 𝒯 c φ') (l : ∀ i u v, |χ i u - χ i v| ≤ |φ i u - φ i v| + |φ' i u - φ' i v|) : Lip 𝒯 c χ := by
  obtain ⟨N, C, x, y, h⟩ := a
  obtain ⟨N', C', x', y', h'⟩ := b
  refine ⟨_, _, isLevel_mul x x', (huge (.const 2)).mul (y.max y'), fun i ε u v k => ?_⟩
  have := k.nonneg
  grw [l, h i ε u v (k.of_dvd (by simp)), h' i ε u v (k.of_dvd (by simp)), two_mul, add_mul]
  gcongr <;> simp

theorem const_mul (a : Lip 𝒯 c φ) (b : Huge R C) : Lip 𝒯 c fun i v => C i * φ i v := a.of_le b.abs fun _ _ _ => by rw [← mul_sub, abs_mul]

variable (a : Lip 𝒯 c φ) (b : Lip 𝒯 c φ')
include a b

theorem add : Lip 𝒯 c fun i v => φ i v + φ' i v := a.of_le_add b fun _ _ _ => dist_add_add_le (E := ℝ) ..
theorem sub : Lip 𝒯 c fun i v => φ i v - φ' i v := a.of_le_add b fun _ _ _ => dist_sub_sub_le (E := ℝ) ..

protected theorem max : Lip 𝒯 c fun i v => max (φ i v) (φ' i v) := a.of_le_add b fun _ _ _ => (abs_max_sub_max_le_max ..).trans (by simp)
protected theorem min : Lip 𝒯 c fun i v => min (φ i v) (φ' i v) := a.of_le_add b fun _ _ _ => (abs_min_sub_min_le_max ..).trans (by simp)

theorem mul (hB : Bounded R B) (x : ∀ i v, |φ i v| ≤ B i) (y : ∀ i v, |φ' i v| ≤ 1) : Lip 𝒯 c fun i v => φ i v * φ' i v :=
  a.of_le_add (b.const_mul (huge hB)) fun i u v => by
    grw [abs_sub_le (φ i u * φ' i u) (φ i v * φ' i u), ← sub_mul, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_mul, y, x, mul_one, ← le_abs_self (B i)]

end Lip

theorem Lip.rough (h : Lip 𝒯 c φ) (b : Bounded R B) (l : ∀ i v, |φ i v| ≤ B i) (s : ∀ i v, φ i v ≠ 0 → ‖real v‖ ≤ Q i) : 𝒯.Rough c Q φ :=
  let ⟨N, C, a, ⟨_, b', le⟩, h⟩ := h
  ⟨N, _, a, b.max b', fun i => ⟨fun v => le_max_of_le_left (l i v), s i _, fun k => by
    have := k.nonneg; grw [h i _ _ _ k, ← le_max_right, ← le, ← le_abs_self]⟩⟩

end Ages

namespace Theory.Rough
variable (h : 𝒯.Rough c Q φ)
include h

theorem lip : Lip 𝒯 c φ := let ⟨N, _, a, b, h⟩ := h; ⟨N, _, a, huge_exp b, fun i _ _ _ => (h i).lipschitz⟩
theorem support {i v} : φ i v ≠ 0 → ‖real v‖ ≤ Q i := let ⟨_, _, _, _, h⟩ := h; (h i).support

theorem bound : ∃ B : ι → ℝ, Bounded R B ∧ (∀ i, 1 ≤ B i) ∧ ∀ i v, |φ i v| ≤ B i :=
  let ⟨_, _, _, b, h⟩ := h; ⟨_, b.big, fun _ => one_le_big _, fun i v => ((h i).bound v).trans (le_big _)⟩

theorem comp (e : κ → ι) : (𝒯.comp e).Rough (fun k => c (e k)) (fun k => Q (e k)) fun k => φ (e k) :=
  let ⟨_, _, a, b, h⟩ := h; ⟨_, _, isLevel_comp a e, b.comp e, fun _ => h _⟩

theorem mono (l : ∀ i, Q i ≤ Q' i) : 𝒯.Rough c Q' φ := let ⟨_, b, _, k⟩ := h.bound; h.lip.rough b k fun i _ z => (h.support z).trans (l i)

theorem of_le_add (k : 𝒯.Rough c Q φ') (a : Lip 𝒯 c χ) (l : ∀ i v, |χ i v| ≤ |φ i v| + |φ' i v|) : 𝒯.Rough c Q χ :=
  let ⟨_, b, _, x⟩ := h.bound; let ⟨_, b', _, y⟩ := k.bound
  a.rough (b.add b') (fun i v => by grw [l, x, y]) fun i v z => (em (φ i v = 0)).elim (fun e => k.support fun e' => z (by simpa [e, e'] using l i v)) h.support

theorem add (k : 𝒯.Rough c Q φ') : 𝒯.Rough c Q fun i v => φ i v + φ' i v := h.of_le_add k (h.lip.add k.lip) fun _ _ => abs_add_le ..
theorem sub (k : 𝒯.Rough c Q φ') : 𝒯.Rough c Q fun i v => φ i v - φ' i v := h.of_le_add k (h.lip.sub k.lip) fun _ _ => abs_sub ..

protected theorem max (k : 𝒯.Rough c Q φ') : 𝒯.Rough c Q fun i v => max (φ i v) (φ' i v) :=
  h.of_le_add k (h.lip.max k.lip) fun _ _ => abs_max_le_max_abs_abs.trans (by simp)

theorem const_mul (b : Bounded R C) : 𝒯.Rough c Q fun i v => C i * φ i v :=
  let ⟨_, b', _, l⟩ := h.bound; (h.lip.const_mul (huge b)).rough (b.abs.mul b') (fun i v => by grw [abs_mul, l]) fun _ _ z => h.support (right_ne_zero_of_mul z)

theorem mul (a : Lip 𝒯 c χ) (one : ∀ i v, |χ i v| ≤ 1) : 𝒯.Rough c Q fun i v => φ i v * χ i v :=
  let ⟨_, b, _, l⟩ := h.bound; (h.lip.mul a b l one).rough b (fun i v => by grw [abs_mul, one, mul_one, l]) fun _ _ z => h.support (left_ne_zero_of_mul z)

end Theory.Rough

namespace Ages

theorem adelicTentFunction_nonneg (r) (v : Fin n → 𝔸) : 0 ≤ adelicTentFunction r v := le_max_right ..

theorem rough_tentFunction (b : Bounded R Q) : 𝒯.Rough c (fun i => Q i + 1) fun i => adelicTentFunction (Q i) :=
  Lip.rough (by simpa only [sub_zero] using! ((Lip.const fun i => Q i + 1).sub (.dist fun _ => 0)).max (.const (𝒯 := 𝒯) (c := c) 0))
    ((b.add (.const 1)).max (.const 0)) (fun i v => by rw [abs_of_nonneg (adelicTentFunction_nonneg ..), adelicTentFunction]; gcongr 1; simp)
    fun i v z => le_of_not_gt fun l => z (max_eq_right (by linarith))

theorem lip_cleared (l : 𝒯.IsLevel c fun i => (ψ i).level) (b : Bounded R fun i => (ψ i).seminorm 1) : Lip 𝒯 c fun i => cleared (ψ i) := by
  refine ⟨_, _, isLevel_mul l l, huge b, fun i ε u v h => ?_⟩
  dsimp only; rw [(fits_cleared (ψ i)).periodic (y := vec (real u) (finite v)) (x := u) rfl h.mem]
  let f := (ψ i).slice (((ψ i).level : ℚ)⁻¹ • finite v)
  refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (x := ((ψ i).level : ℚ)⁻¹ • real v) (y := ((ψ i).level : ℚ)⁻¹ • real u)
    (C := (ψ i).seminorm 1) (fun _ _ => f.differentiableAt) (fun x _ => ?_) trivial trivial).trans (mul_le_mul_of_nonneg_left ?_ (Test.seminorm_nonneg ..))
  · grw [← (ψ i).size_le_seminorm, ← Schwartz.le_size f le_rfl x, norm_iteratedFDeriv_one]; exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
  grw [← smul_sub, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul, ← h.le]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using Nat.cast_inv_le_one _)

theorem exists_net (r : ℝ) {ρ : ℝ} (pos : 0 < ρ) :
    ∃ s : Finset (Euc (Fin n)), #s ≤ (2 * |r| / ρ + 1) ^ n ∧ (∀ e ∈ s, ‖e‖ ≤ r) ∧ ∀ u, ‖u‖ ≤ r → ∃ e ∈ s, ‖u - e‖ ≤ ρ := by
  classical
  by_contra! no
  have le {s : Finset (Euc (Fin n))} (a : ∀ e ∈ s, ‖e‖ ≤ r) (b) : #s ≤ (2 * |r| / ρ + 1) ^ n :=
    Entry.card_le_of_apart (p := id) (x := 0) (by simp) pos (abs_nonneg r) b fun e m => by simpa using (a e m).trans (le_abs_self r)
  have (k : ℕ) : ∃ s : Finset (Euc (Fin n)), #s = k ∧ (∀ e ∈ s, ‖e‖ ≤ r) ∧ (s : Set (Euc (Fin n))).Pairwise fun a b => ρ ≤ ‖a - b‖ := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨s, rfl, a, b⟩ := ih
      obtain ⟨u, l, far⟩ := no s (le a b) a
      exact ⟨insert u s, card_insert_of_notMem fun m => (far u m).not_gt (by simpa), by simpa [l],
        coe_insert u s ▸ b.insert fun e m _ => ⟨(far e m).le, norm_sub_rev u e ▸ (far e m).le⟩⟩
  obtain ⟨k, lt⟩ := exists_nat_gt ((2 * |r| / ρ + 1) ^ n)
  obtain ⟨s, rfl, a, b⟩ := this k
  exact lt.not_ge (le a b)

theorem exists_boxes {J : Type} [Finite J] {N : ℕ} {r ε : ℝ} (z : N ≠ 0) (pos : 0 < ε) (T : Set (J → Fin n → 𝔸))
    (h : ∀ v ∈ T, ∀ j, finite (v j) ∈ lattice (Fin n) 1 ∧ ‖real (v j)‖ ≤ r) :
    ∃ s : Finset (J → Fin n → 𝔸), ↑s ⊆ T ∧ ∀ v ∈ T, ∃ b ∈ s, ∀ j, Close N ε (v j) (b j) := by
  have : NeZero N := ⟨z⟩
  obtain ⟨s, -, -, net⟩ := exists_net (n := n) r (half_pos pos)
  have (v : T) (j) : ∃ a : s × (Window.int N).Cell n, ‖real (v.1 j) - a.1‖ ≤ ε / 2 ∧ (Window.int N).InCell (finite (v.1 j)) a.2 :=
    let ⟨e, m, l⟩ := net _ (h v v.2 j).2
    let ⟨a, i⟩ := (Window.exists_inCell (N := .int N) (y := finite (v.1 j))).2 (by simpa using (h v v.2 j).1); ⟨(⟨e, m⟩, a), l, i⟩
  choose f a b using this
  refine ⟨(Set.finite_range fun y => (Set.rangeSplitting f y).1).toFinset, by simp [Set.range_subset_iff], fun v m =>
    ⟨_, (Set.Finite.mem_toFinset _).2 ⟨⟨_, ⟨v, m⟩, rfl⟩, rfl⟩, fun j => ?_⟩⟩
  have x := a (Set.rangeSplitting f ⟨_, ⟨v, m⟩, rfl⟩) j
  have y := b (Set.rangeSplitting f ⟨_, ⟨v, m⟩, rfl⟩) j
  rw [Set.apply_rangeSplitting f] at x y
  exact ⟨(dist_eq_norm ..).ge.trans ((dist_triangle_right _ _ (f ⟨v, m⟩ j).1.1).trans (by rw [dist_eq_norm, dist_eq_norm]; linarith [a ⟨v, m⟩ j])),
    (b ⟨v, m⟩ j).sub_mem y⟩

structure Net (R Q K : ι → ℝ) (s : ι → Finset (Euc (Fin n))) : Prop where
  card : Bounded R fun i => (#(s i) : ℝ)
  le (i) : ∀ e ∈ s i, ‖e‖ ≤ Q i
  covers (i u) : ‖u‖ ≤ Q i → ∃ e ∈ s i, K i * ‖u - e‖ ≤ 1

variable (n) in
theorem exists_cells (a : Bounded R Q) (b : Bounded R K) (pos : ∀ i, 0 < K i) : ∃ s, Net (n := n) R Q K s := by
  choose s x y z using fun i => exists_net (n := n) (Q i) (inv_pos.2 (pos i))
  exact ⟨s, .of_nonneg (by simp only [div_inv_eq_mul]; bounded) (by simp) x, y, fun i u l =>
    (z i u l).imp fun _ => .imp_right fun h => (le_div_iff₀' (pos i)).1 (by simpa)⟩

variable {k : ℝ} {e : Euc (Fin n)} {s : Finset (Euc (Fin n))} {v : Fin n → 𝔸}

def hat (k : ℝ) (e : Euc (Fin n)) (v : Fin n → 𝔸) : ℝ := max 0 (min 1 (2 - k * ‖real v - e‖))

theorem hat_nonneg : 0 ≤ hat k e v := le_max_left ..
theorem hat_le_one : hat k e v ≤ 1 := by simp [hat]
theorem hat_eq_one (h : k * ‖real v - e‖ ≤ 1) : hat k e v = 1 := by rw [hat, min_eq_left (by linarith)]; simp
theorem of_hat (h : hat k e v ≠ 0) : k * ‖real v - e‖ ≤ 2 := le_of_not_gt fun _ => h (max_eq_left (min_le_of_right_le (by linarith)))

theorem lip_hat (b : Bounded R K) (e : ι → Euc (Fin n)) : Lip 𝒯 c fun i => hat (K i) (e i) :=
  (Lip.const 0).max ((Lip.const 1).min ((Lip.const 2).sub ((Lip.dist e).const_mul (huge b))))

theorem rough_hat (b : Bounded R K) {e : ι → Euc (Fin n)} (four : ∀ i, 4 ≤ K i) (l : ∀ i, ‖e i‖ + 1 / 2 ≤ Q i) : 𝒯.Rough c Q fun i => hat (K i) (e i) :=
  (lip_hat b e).rough (.const 1) (fun _ _ => (abs_of_nonneg hat_nonneg).trans_le hat_le_one) fun i v z => by
    nlinarith [of_hat z, four i, l i, norm_le_insert' (real v) (e i), norm_nonneg (real v - e i)]

def share (k : ℝ) (s : Finset (Euc (Fin n))) (e : Euc (Fin n)) (v : Fin n → 𝔸) : ℝ := hat k e v * (max 1 (∑ a ∈ s, hat k a v))⁻¹

theorem abs_inv_max_le (a : ℝ) : |(max 1 a)⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (le_max_left ..)

theorem abs_inv_max_sub (a b : ℝ) : |(max 1 a)⁻¹ - (max 1 b)⁻¹| ≤ |a - b| := by
  grw [inv_sub_inv' (by positivity) (by positivity), abs_mul, abs_mul, abs_inv_max_le, abs_inv_max_le, abs_max_sub_max_le_max, abs_sub_comm a]; simp

theorem share_nonneg : 0 ≤ share k s e v := mul_nonneg hat_nonneg (by positivity)
theorem share_le_one : share k s e v ≤ 1 := (mul_le_of_le_one_right hat_nonneg (le_of_abs_le (abs_inv_max_le _))).trans hat_le_one
theorem abs_share_le : |share k s e v| ≤ 1 := (abs_of_nonneg share_nonneg).trans_le share_le_one

theorem Net.sum_share {s : ι → Finset (Euc (Fin n))} (h : Net R Q K s) {i} (l : ‖real v‖ ≤ Q i) : ∑ e ∈ s i, share (K i) (s i) e v = 1 := by
  obtain ⟨e, m, l⟩ := h.covers i _ l
  have : 1 ≤ ∑ a ∈ s i, hat (K i) a v := (hat_eq_one l).ge.trans (single_le_sum (f := (hat (K i) · v)) (fun _ _ => hat_nonneg) m)
  simp only [share, ← sum_mul, max_eq_right this]; field_simp

theorem Net.lip {s : ι → Finset (Euc (Fin n))} (h : Net R Q K s) (b : Bounded R K) :
    Lip (𝒯.terms s) (fun k => c k.1) fun k => share (K k.1) (s k.1) k.2 := by
  have : Lip 𝒯 c fun i v => (max 1 (∑ a ∈ s i, hat (K i) a v))⁻¹ := ⟨_, _, isLevel_one, huge (h.card.mul b.abs), fun i ε u v k => by
    grw [abs_inv_max_sub, ← sum_sub_distrib, mul_assoc, ← nsmul_eq_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun a _ => ?_)
    grw [hat, hat, abs_max_sub_max_le_max, abs_min_sub_min_le_max, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_norm_sub_norm_le, ← k.symm.le]
    simp; positivity⟩
  exact (lip_hat (b.comp _) _).mul (this.comp _) (.const 1) (fun _ _ => (abs_of_nonneg hat_nonneg).trans_le hat_le_one) fun _ _ => abs_inv_max_le _

end Ages
end GaussianTensorProducts
