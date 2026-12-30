import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.SiuCount
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.NegligibleDemand
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.NullSubsystems

noncomputable section

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓕 : Family V) {W X G K L N S : ℕ → Sys Ω} {θ σ Λ : ℝ} {B r t : ℕ}

structure Blade (N K G : ℕ → Sys Ω) (B : ℕ) (θ : ℝ) : Prop extends Thin 𝓕 N K θ where
  extra : 𝓕.Rational G
  cost : 𝓕.inter N G ≤ θ * B
  long : 1 ≤ θ * B

variable {𝓕}

theorem Pencil.of_isCut (w : Pencil 𝓕 W) (x : 𝓕.Over X) (h : 𝓕.IsCut 1 W X S σ) : Cuts 𝓕 W 1 1 X S σ := by
  refine ⟨w, x, fun δ d => (h.cut δ d).mono fun n h => ?_, by simpa [mul_comm] using h.share⟩
  obtain ⟨_, U, N, A, M, B, C, o, c, l, e, x, w, s, -⟩ := h.exists_cut
  exact ⟨S n, ⟨U, N, A, M, B, C, o, c, l, e.trans_eq (by simp; ring), x, w, s⟩, .refl (by simpa [← s])⟩

variable [Complete Ω]

theorem Thin.right (h : Thin 𝓕 N K θ) : 𝓕.Rational K := h.within.rational h.left one_pos

theorem Thin.le_one (h : Thin 𝓕 N K θ) : 𝓕.inter N K ≤ 1 := by simpa only [inter_self h.left, h.vol] using h.within.inter_le h.left h.left

theorem Thin.slow (h : Thin 𝓕 N K θ) : ∀ᶠ k in 𝓕.slow, Thin (𝓕.scale k) (fun n => N n ^ k n) (fun n => K n ^ k n) θ := by
  filter_upwards [h.left.slow_pure, h.right.slow_pure, h.within.slow h.left.over, slow_inter h.left h.right] with k n v w i
  exact ⟨n.1.rational, n.2.trans h.vol, w.scale k, h.degree.trans i.ge, v.2.trans_le h.small⟩

theorem Blade.slow (h : Blade 𝓕 N K G B θ) :
    ∀ᶠ k in 𝓕.slow, Blade (𝓕.scale k) (fun n => N n ^ k n) (fun n => K n ^ k n) (fun n => G n ^ k n) B θ := by
  filter_upwards [h.toThin.slow, h.extra.up, slow_inter h.left h.extra] with k t g i using ⟨t, g, i.trans_le h.cost, h.long⟩

theorem frequently_thin {w} (n : Wide 𝓕 N w) (v : 𝓕.vol N = 1) (p : 0 < θ) :
    ∃ᶠ k in 𝓕.slow, ∃ K, Thin (𝓕.scale k) (fun n => N n ^ k n) K θ ∧ 0 < (𝓕.scale k).vol K := by
  suffices key : ∀ (𝓕 : Family V) N Z, Thin 𝓕 N Z (θ / 2) → ∃ᶠ k in 𝓕.slow, ∃ K, Thin (𝓕.scale k) (fun n => N n ^ k n) K θ ∧ 0 < (𝓕.scale k).vol K by
    refine frequently_twice (P := fun 𝓕 N => ∃ K, Thin 𝓕 N K θ ∧ 0 < 𝓕.vol K) 
      ((n.frequently_thin v (half_pos p)).mono fun _ ⟨_, h⟩ => key _ _ _ h)
  clear n v
  intro 𝓕 N Z h
  obtain ⟨a, big⟩ := exists_nat_ge (4 / θ)
  rw [div_le_iff₀ p] at big
  have n := h.left
  obtain ⟨K, w, i, v⟩ : ∃ K, Within 𝓕 K (N ^ (a + 1)) 1 ∧ 𝓕.inter N K = 1 + a * 𝓕.inter N Z ∧ 𝓕.vol K = 1 + 2 * (a * 𝓕.inter N Z) + a ^ 2 * 𝓕.vol Z :=
    ⟨N * Z ^ a, by simpa [pow_succ'] using (h.within.pow n.over a).mul_left n.over,
      by simp only [inter_mul n n (h.right.pow a), vol_mul n (h.right.pow a), inter_pow n h.right, vol_pow h.right, inter_self n, h.vol, and_self]⟩
  have r := w.rational (n.pow _) one_pos
  have t : Tendsto (fun k n => k n * (a + 1)) 𝓕.slow 𝓕.slow :=
    tendsto_comp_slow (φ := (· * (a + 1))) (fun _ _ => by positivity) (tendsto_id.atTop_mul_const' a.succ_pos)
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [t.eventually (n.slow_pure.and (r.slow_pure.and (slow_inter n r))), w.slow (n.pow _).over] with k ⟨n', ⟨r', v'⟩, i'⟩ ⟨O, o, w⟩
  have e : (fun n => K n ^ (k n * (a + 1))) = (fun n => K n ^ k n) ^ (a + 1) := funext fun _ => pow_mul ..
  replace w : Within (𝓕.scale fun n => k n * (a + 1)) (fun n => K n ^ k n) (fun n => N n ^ (k n * (a + 1))) 1 :=
    ⟨O, o.scale _, by simpa [pow_mul'] using w⟩
  replace r := w.rational n'.1.rational one_pos
  rw [e, vol_pow r, v] at v'
  rw [e, inter_pow n'.1.rational r, i] at i'
  push_cast at v' i'
  have := inter_nonneg n h.right
  have := vol_nonneg h.right
  refine ⟨_, ⟨n'.1.rational, n'.2.trans h.vol, w, le_of_mul_le_mul_left (a := (a + 1 : ℝ)) ?_ (by positivity),
    le_of_mul_le_mul_left (a := (a + 1 : ℝ) ^ 2) ?_ (by positivity)⟩, pos_of_mul_pos_right (lt_of_lt_of_eq (by positivity) v'.symm) (by positivity)⟩
  · linear_combination (a : ℝ) * h.degree - i' + (a / 2 + 1 : ℝ) * p
  · have : (1 : ℝ) ≤ a := Nat.one_le_cast_iff_ne_zero.2 fun z => by norm_num [z] at big
    linear_combination v' + (a : ℝ) ^ 2 * h.small + 2 * (a : ℝ) * h.le_one + (a / 2 + 2 : ℝ) * big + p

theorem pure_boundedBy (h : 𝓕.Pure X) (l : 𝓕.vol X ≤ Λ) : 𝓕.BoundedBy X Λ := fun u z => by
  simp [h.hull_eq z, h.hull_eq ((vol_nonneg h.rational).trans l), l]

theorem Pencil.has (w : Pencil 𝓕 W) (s : Within 𝓕 W K 1) (k : 𝓕.Rational K) (pure : ∀ j, 𝓕.Pure (L * K ^ j)) (t0 : 0 < t)
    (p : 0 < 𝓕.vol (L * K ^ t)) (m : ℕ) : Has 𝓕 W 1 m L (𝓕.vol L / 𝓕.vol (L * K ^ t) - m / t) := by
  have l : 𝓕.Pure L := by simpa using pure 0
  have sub (j : ℕ) : Within 𝓕 (L * W ^ j) (L * K ^ j) 1 := by simpa using (s.pow k.over j).mul_left l.rational.over
  have le (j) (h : j ≤ t) := ((covers_pow k.over h).mul_left l.rational.over).vol_le (pure t).rational (pure j).rational.over
  have le' : 𝓕.vol L ≤ 𝓕.vol (L * K ^ t) := by simpa using le 0 t0.le
  obtain ⟨S, σ, ⟨⟨O, o, c⟩, -⟩, f, -⟩ := (Stage.zero l w le').next l w (s.rational k one_pos) p t0
    (fun j h => (sub j).boundedBy (pure j).rational.over one_pos p.le (pure_boundedBy (pure j) (le j h))) m
  refine ⟨O, S, σ, o, by simpa using c, ?_⟩
  have a := (sub t).hull_le (pure t).rational.over p.le
  have := c.nonneg
  rw [(pure t).hull_eq p.le, min_self] at a
  rw [l.hull_eq p.le, min_eq_left le'] at f
  field_simp
  linear_combination f + (m : ℝ) * a + t * σ * (isHull_hull c.sourced).le p.le

theorem Pencil.demand (w : Pencil 𝓕 W) (l : 𝓕.Over L) (g : 𝓕.Over G) (h : Has 𝓕 W 1 r G 1) :
    IsCutPredicate fun m n σ => Has 𝓕 W 1 (r * m) (L ^ m * G ^ n) σ where
  mono h le s := by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le; simpa only [pow_add, mul_assoc] using (h.mono s).mul_right (g.pow j)
  zero m n := .zero w ((l.pow m).mul (g.pow n))
  full m := by simpa only [mul_comm] using (h.pow w m).mul_right (l.pow m)
  words {m m' n n' s s' c t} a a' b b' c0 le := by
    rw [pow_add, ← mul_assoc] at a'
    rw [pow_zero, mul_one] at b
    convert a.words a' b b' (g.pow _) c0 le using 1
    exacts [by ring, by simp only [pow_add, mul_assoc, mul_comm, mul_left_comm]]

variable (𝓕) in
def Inverts (N : ℕ → Sys Ω) (θ : ℝ) : Prop :=
  ∃ W G B, Blade 𝓕 N W G B θ ∧ Pencil 𝓕 W ∧ ∀ δ > 0, ∀ᶠ j in atTop, Has 𝓕 W 1 (B * j) ((N ^ B * G) ^ j) (1 - δ)

theorem Thin.inverts {ε} (h : Thin 𝓕 N K ε) (w : 𝓕.IsPencil W K) (pure : ∀ a b : ℕ, 𝓕.Pure (N ^ a * K ^ b)) (g : 𝓕.Rational G)
    (serre : 𝓕.IsCut 1 W G S 1) (le : ε ≤ θ) (big : 2 ≤ θ * r) (count : r * (1 + 2 * (r + t) + (r + t) ^ 2 * ε) < (1 + 2 * r * (1 - ε)) * t) (t0 : 0 < t) :
    Inverts 𝓕 N θ := by
  have n := h.left
  have k := h.right
  have two : Pencil 𝓕 W := ⟨w.over, w.size⟩
  have l := n.mul (k.pow r)
  have vol (j : ℕ) : 𝓕.vol (N * K ^ j) = 1 + 2 * (j * 𝓕.inter N K) + j ^ 2 * 𝓕.vol K := by rw [vol_mul n (k.pow j), inter_pow n k, vol_pow k, h.vol]
  have v0 := vol_nonneg k
  have pos : 0 < 𝓕.vol (N * K ^ r * K ^ t) := by have := inter_nonneg n k; rw [mul_assoc, ← pow_add, vol]; positivity
  obtain ⟨c, c0, c1⟩ := exists_between (lt_min one_pos (show 0 < 𝓕.vol (N * K ^ r) / 𝓕.vol (N * K ^ r * K ^ t) - r / t by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) pos, mul_assoc, ← pow_add, vol, vol]
    push_cast
    linear_combination count + (r * (r + t) : ℝ) * (2 * h.le_one + (r + t : ℝ) * h.small) + (r * t : ℝ) * (2 * h.degree + (r : ℝ) * v0)))
  rw [lt_min_iff] at c1
  have some : ∀ᶠ m in atTop, Has 𝓕 W 1 (r * m) ((N * K ^ r) ^ m * (G ^ r) ^ 0) c := by
    filter_upwards [eventually_gt_atTop 0] with m p
    have e : 𝓕.vol ((N * K ^ r) ^ m * K ^ (t * m)) = m ^ 2 * 𝓕.vol (N * K ^ r * K ^ t) := by rw [pow_mul, ← mul_pow, vol_pow (l.mul (k.pow t))]
    rw [pow_zero, mul_one]
    refine (two.has (Pads.within w.hasShare) k (fun j => by simpa only [mul_pow, pow_add, pow_mul, mul_assoc] using pure m (r * m + j))
      (Nat.mul_pos t0 p) (by rw [e]; positivity) _).mono (c1.2.le.trans_eq ?_)
    rw [e, vol_pow l]
    push_cast
    field
  obtain ⟨q, lt⟩ := exists_nat_gt (𝓕.inter N (G ^ r))
  have q0 := (inter_nonneg n (g.pow r)).trans_lt lt
  have q1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (Nat.cast_pos.1 q0)
  have v : 𝓕.vol W = 𝓕.vol K := by simpa using w.vol_mul .one 1
  have i := w.vol_mul n 1
  rw [pow_one, pow_one, vol_mul n w.rational, vol_mul n k] at i
  refine ⟨W, N ^ q * G ^ r, r * q, ⟨⟨n, h.vol, by simpa using (Pads.within w.hasShare).trans h.within, by linarith [h.degree], by linarith [h.small]⟩,
    (n.pow q).mul (g.pow r), ?_, by push_cast; nlinarith⟩, two, fun δ d => ?_⟩
  · rw [inter_mul n (n.pow q) (g.pow r), inter_pow n n, inter_self n, h.vol]
    push_cast
    nlinarith
  have := (two.demand l.over (g.pow r).over (by simpa using (Has.of_cuts (two.of_isCut g.over serre)).pow two r)).negligible c0 c1.1 some (inv_pos.2 q0) d
  filter_upwards [(tendsto_id.const_mul_atTop' (Nat.cast_pos.1 q0)).eventually this] with j u
  rw [mul_assoc]
  refine (u j (by simp [q0.ne'])).within ?_ (((n.pow _).mul ((n.pow q).mul (g.pow r))).pow j).over
  convert (((h.within.pow n.over r).mul_left n.over).pow (n.mul (n.pow r)).over (q * j)).mul_right ((g.pow r).pow j).over using 1
  · rfl
  · rw [pow_mul _ q j, ← mul_pow, mul_pow N, pow_mul, mul_left_comm, mul_assoc]
  · simp

theorem frequently_inverts {w} (n : Wide 𝓕 N w) (v : 𝓕.vol N = 1) (p : 0 < θ) : ∃ᶠ k in 𝓕.slow, Inverts (𝓕.scale k) (fun n => N n ^ k n) θ := by
  obtain ⟨r, big⟩ := exists_nat_ge (2 / θ)
  obtain ⟨t, lt⟩ := exists_nat_gt (r + 2 * r ^ 2 : ℝ)
  obtain ⟨ε, e, le, count⟩ := ((eventually_le_nhds p).and (ContinuousAt.eventually_lt (f := fun ε : ℝ => r * (1 + 2 * (r + t) + (r + t) ^ 2 * ε))
    (g := fun ε => (1 + 2 * r * (1 - ε)) * t) (by fun_prop) (by fun_prop) (by linarith))).exists_gt
  refine frequently_twice (P := (Inverts · · θ)) ((frequently_thin n v e).mono fun k ⟨K, h, pos⟩ => (frequently_serre h.right pos).mp ?_)
  filter_upwards [h.slow, h.right.slow_pure, eventually_countable_forall.2 fun a : ℕ × ℕ => ((h.left.pow a.1).mul (h.right.pow a.2)).slow_pure]
    with k' h v pure serre
  replace pure (a b : ℕ) : ((𝓕.scale k).scale k').Pure ((fun n => (N n ^ k n) ^ k' n) ^ a * (fun n => K n ^ k' n) ^ b) := by
    convert (pure (a, b)).1 using 2
    simp [mul_pow, pow_right_comm _ (k' _)]
  obtain ⟨W, w⟩ := exists_isPencil (fun j => by simpa using pure 0 j) (pos.trans_eq v.2.symm)
  obtain ⟨G, S, g, s⟩ := serre W w
  exact h.inverts w pure g s le ((div_le_iff₀' p).1 big) count (Nat.cast_pos.1 (lt.trans_le' (by positivity)))

end SteinbergRankThree.Hodge.Pads
