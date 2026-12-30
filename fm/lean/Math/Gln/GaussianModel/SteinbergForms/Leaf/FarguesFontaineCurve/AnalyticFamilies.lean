import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.LegAbsoluteValue

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
open Roots (unity fn)
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {S : Type}

structure Family (A : Subalgebra K (S → K)) (Y : Set S) (x : S → Roots ℂ_[ℓ]) : Prop where
  bdd : ∃ r < 1, ∀ s ∈ Y, ‖x s‖ ≤ r
  near (a) : ∀ ε > 0, ∃ g ∈ A, ∀ s ∈ Y, ‖toC (g s) - x s a‖ ≤ ε
def families (A : Subalgebra K (S → K)) (Y : Set S) : Subalgebra Curve (S → Curve) :=
  Algebra.adjoin _ ((fun x s => Roots.fn (x s)) '' {x | Family A Y x})

namespace Curve
variable {A : Subalgebra K (S → K)} {Y : Set S} {ρ r r' u : ℝ} {κ C : ℝ≥0}

namespace Nice
variable {R : Nice S} {p : 0 < r}
theorem fn_mem {x : S → Roots ℂ_[ℓ]} (k : κ < 1) (b : ∀ s, ‖x s‖₊ ≤ κ) (m : (fun s => tilt (x s)) ∈ R.alg) : (fun s => fn (x s)) ∈ R.near p r' := closed fun ε e => by
  have k := max_lt (powNeg_lt_one_iff.2 p) k
  obtain ⟨j, J⟩ := (eventually_geometric k (max (pw r) κ) (negPower_pos r')).exists
  obtain ⟨n, N⟩ := NNReal.exists_pow_lt_of_lt_one e (powNeg_lt_one_iff.2 p)
  refine ⟨fun s => slope (ex (x s)) (j + (j + n)),
    ((R.near p r').restrictScalars ℚ_[ℓ]).smul_mem (sub_mem (pow_mem (teich_mem (p := p) m) _) (one_mem _) : _ ∈ R.near p r') _, fun s ρ m => ?_⟩
  have q := p.trans_le m.1
  have h := under q
  have X := val_pow_pow_sub _ (h.ex (x s)).le (y := 1) (by simp) (le_max_of_le_left (h.ell.trans_le (negPower_anti m.1))) k.le
    (by grw [ex_sub_one q, b, ← m.1, mul_one]) j
  simp only [one_pow, mul_one] at X; grw [J, ← m.2] at X
  have Z := pow_pow_sub_le (w := gauss ρ) (f := ex (x s) ^ ℓ ^ j) (g := 1) (by simp [h.ex]) (by simp) le_rfl (by simpa [h.ell]) (j + n)
  grw [X, one_pow, mul_one, h.ell, ← pow_mul, ← pow_add, ← ex_nsmul, mul_comm] at Z
  have L := h.lg (pow_le_one' (negPower_le_one.2 q.le) _) Z
  grw [Z, ex_nsmul, log_smul₃, ← fn_eq] at L
  grw [← N.le, show fn (x s) = (ℓ : ℚ_[ℓ]) ^ (-(j + (j + n) : ℕ) : ℤ) • ((ℓ ^ (j + (j + n)) : ℕ) : ℚ_[ℓ]) • fn (x s) by
    rw [zpow_neg, zpow_natCast, Nat.cast_pow, inv_smul_smul₀ (pow_ne_zero _ ell_ne)]]
  dsimp only [slope]; grw [← smul_sub, h.zpow, L]
  simp only [negPower_pow, ← pw_add]; exact negPower_anti (by push_cast; nlinarith [m.1])
theorem mem_of_smul {f : S → Curve} {t g : Curve} (l : gauss r (1 - g * t) < 1) (m : t • f ∈ R.near p r) : f ∈ R.near p r := closed fun ε e => by
  obtain ⟨C, -, b⟩ := Near.bdd p (Subalgebra.smul_mem _ m g)
  obtain ⟨n, k⟩ := (eventually_geometric l C e).exists
  obtain ⟨h, d⟩ := one_sub_dvd_one_sub_pow (1 - g * t) n
  refine ⟨_, Subalgebra.smul_mem _ m (g * h), fun s ρ m => ?_⟩
  obtain rfl := m.1.antisymm m.2
  have o := (gauss r).map_one_sub_of_lt l
  rw [sub_sub_cancel] at o
  grw [← k, ← b s r m, smul_smul g, Pi.smul_apply (g * t), smul_eq_mul, map_mul, o, one_mul, ← map_pow, ← map_mul]
  exact (congrArg _ (by dsimp; linear_combination f s * d)).le

variable (R) in
def away {u : S → Tilted} (m : u ∈ R.alg) (p : 0 < κ) (l : ∀ s, κ ≤ ‖u s‖₊) : Nice S where
  alg :=
    { carrier := {a | ∃ k, u ^ k * a ∈ R.alg}
      add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert add_mem (mul_mem a (pow_mem m j)) (mul_mem b (pow_mem m i)) using 1; ring⟩
      mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert mul_mem a b using 1; ring⟩
      algebraMap_mem' _ := ⟨0, by simp⟩ }
  root := fun ⟨k, h⟩ => ⟨k, R.root (by rw [mul_pow, ← pow_sub_one_mul prime.ne_zero, mul_assoc]; exact mul_mem (pow_mem (pow_mem m _) _) h)⟩
  bdd := fun ⟨k, h⟩ => have ⟨C, b⟩ := R.bdd h; ⟨C / κ ^ k, fun s => by grw [le_div_iff₀' (pow_pos p k), ← b s, l s]; simp⟩
end Nice

theorem digit_sub_le (p : 0 < ρ) {I a b} (h : gauss ρ (digits I a - teich b) ≤ C) (l : pw ρ * ‖b‖₊ ≤ C) : ‖(if 0 ∈ I then a 0 else 0) - b‖₊ ≤ C := by
  have e : digits I a = teich (if 0 ∈ I then a 0 else 0) + digits (I.erase 0) a := by split_ifs with m <;> simp [digits, m]
  generalize (if 0 ∈ I then a 0 else 0) = c at e
  have x := (digits_le p (I := insert 0 (I.erase 0)) (a := Function.update a 0 (c - b))).1 le_rfl 0 (by simp)
  rw [digits, Finset.sum_insert (by simp), Finset.sum_congr rfl fun i m => by rw [Function.update_of_ne (Finset.ne_of_mem_erase m)], ← digits, eq_sub_of_add_eq' e.symm] at x
  simp only [Function.update_self, Int.cast_zero, zero_mul, negPower_zero, one_mul, zpow_zero, one_smul] at x
  grw [show teich _ + _ = digits I a - teich b - (teich (b + (c - b)) - (teich b + teich (c - b))) by rw [add_sub_cancel]; ring,
    Valuation.map_sub, h, teich_add p, mul_max, l] at x
  exact le_of_le_max_negPower_mul p (by order)

variable (A Y) in
def limits : Subalgebra ℂ_[ℓ] (Y → ℂ_[ℓ]) where
  carrier := {f | (∃ C > 0, ∀ s, ‖f s‖₊ ≤ C) ∧ ∀ ε > 0, ∃ g ∈ A, ∀ s : Y, ‖toC (g s) - f s‖₊ ≤ ε}
  add_mem' := fun ⟨⟨C, c, x⟩, a⟩ ⟨⟨D, _, y⟩, b⟩ => ⟨⟨C + D, by positivity, fun s => (nnnorm_add_le ..).trans (add_le_add (x s) (y s))⟩, fun ε e => by
    obtain ⟨g, m, k⟩ := a ε e
    obtain ⟨h, n, l⟩ := b ε e
    exact ⟨_, add_mem m n, fun s => by simpa [add_sub_add_comm] using NormedField.valuation.map_add_le (k s) (l s)⟩⟩
  mul_mem' := fun {f f'} ⟨⟨C, c, x⟩, a⟩ ⟨⟨D, d, y⟩, b⟩ => ⟨⟨C * D, by positivity, fun s => nnnorm_mul_le_of_le (x s) (y s)⟩, fun ε e => by
    obtain ⟨g, m, k⟩ := a _ (div_pos e d)
    obtain ⟨h, n, l⟩ := b _ (lt_min d (div_pos e c))
    refine ⟨_, mul_mem m n, fun s => val_trans NormedField.valuation (f s * toC (h s)) ?_ ?_⟩
    · grw [Pi.mul_apply, map_mul, ← sub_mul, map_mul, val_le NormedField.valuation _ (le_min_iff.1 (l s)).1 (y s), NormedField.valuation_apply, k, div_mul_cancel₀ _ d.ne']
    · grw [Pi.mul_apply, ← mul_sub, NormedField.valuation_apply, nnnorm_mul, x, l, min_le_right, mul_div_cancel₀ _ c.ne']⟩
  algebraMap_mem' a := ⟨⟨‖a‖₊ + 1, by simp⟩, fun ε e =>
    have ⟨b, h⟩ := (InC.dense (K := K)).exists_dist_lt a (NNReal.coe_pos.2 e)
    ⟨_, A.algebraMap_mem b, fun _ => (dist_eq_norm' a _ ▸ h).le⟩⟩
theorem mem_limits {f : Y → ℂ_[ℓ]} (h : ∀ ε > 0, ∃ g ∈ limits A Y, ∀ s, ‖f s - g s‖₊ ≤ ε) : f ∈ limits A Y := by
  obtain ⟨_, ⟨⟨C, -, b⟩, -⟩, l⟩ := h 1 one_pos
  refine ⟨⟨max 1 C, by simp, fun s => val_le NormedField.valuation _ (le_max_of_le_left (l s)) (le_max_of_le_right (b s))⟩, fun ε e => ?_⟩
  obtain ⟨_, m, l⟩ := h ε e
  obtain ⟨g, m, k⟩ := m.2 ε e
  exact ⟨g, m, fun s => by simpa using NormedField.valuation.map_sub_le (k s) (l s)⟩

variable (A Y) in
def nice : Nice Y where
  alg :=
    { carrier := {a | ∀ n, (fun s => (a s).seq n) ∈ limits A Y}
      mul_mem' a b n := (limits A Y).mul_mem (a n) (b n)
      algebraMap_mem' a n := (limits A Y).algebraMap_mem (a.seq n)
      add_mem' {a b} x y n := mem_limits fun ε e => by
        obtain ⟨C, -, c⟩ := (x n).1
        obtain ⟨D, -, d⟩ := (y n).1
        obtain ⟨m, l⟩ := (eventually_geometric (powNeg_lt_one_iff.2 one_pos) (pw 1 * max C D) e).exists
        refine ⟨_, pow_mem (add_mem (x (n + m)) (y (n + m))) (ℓ ^ m), fun s => ?_⟩
        have := val_pow_pow_sub NormedField.valuation ((a s).seq_add_le (b s) (n + m)) (IsUltrametricDist.nnnorm_add_le_max ..) nnnorm_ell'.le (by simp)
          (Tilted.seq_add ..) m
        simp only [max_pow, ← nnnorm_pow, Tilted.seq_add_pow] at this
        grw [c, d, l] at this; exact this }
  root h n := by simpa [Tilted.seq_succ] using h (n + 1)
  bdd h := (h 0).1.imp fun _ => And.right

variable (A Y) in
def good : AddSubmonoid (Y → Roots ℂ_[ℓ]) where
  carrier := {x | (∃ κ < 1, ∀ s, ‖x s‖₊ ≤ κ) ∧ ∀ c, (x · c) ∈ limits A Y}
  zero_mem' := ⟨⟨0, by simp⟩, fun _ => (limits A Y).one_mem⟩
  add_mem' := fun ⟨⟨_, k, x⟩, a⟩ ⟨⟨_, l, y⟩, b⟩ =>
    ⟨⟨_, max_lt k l, fun s => (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le_max (x s) (y s))⟩, fun c => (limits A Y).mul_mem (a c) (b c)⟩
theorem family_iff {x : S → Roots ℂ_[ℓ]} : Family A Y x ↔ (fun s : Y => x s) ∈ good A Y :=
  ⟨fun ⟨⟨r, l, b⟩, h⟩ => ⟨⟨r.toNNReal, by simpa, fun s => (b s s.2).trans r.le_coe_toNNReal⟩, fun c => ⟨⟨1, one_pos, fun _ => (Roots.norm_apply ..).le⟩,
    fun ε e => (h c ε e).imp fun _ h => ⟨h.1, fun s => h.2 s s.2⟩⟩⟩,
  fun ⟨⟨κ, l, b⟩, h⟩ => ⟨⟨κ, l, fun s m => b ⟨s, m⟩⟩, fun c ε e => ((h c).2 ⟨ε, e.le⟩ e).imp fun _ h => ⟨h.1, fun s m => h.2 ⟨s, m⟩⟩⟩⟩
variable {x : Y → Roots ℂ_[ℓ]}
theorem mem_good (k : κ < 1) (b : ∀ s, ‖x s‖₊ ≤ κ) (m : (fun s => tilt (x s)) ∈ (nice A Y).alg) : x ∈ good A Y := ⟨⟨κ, k, b⟩, fun c => mem_limits fun ε e => by
  have k := max_lt (powNeg_lt_one_iff.2 one_pos) k
  obtain ⟨n, l⟩ := (eventually_geometric k (max (pw 1) κ) e).exists
  obtain ⟨j, i⟩ := (eventually_int c).exists
  obtain ⟨z, d, o, q⟩ := exists_nat i (j + n)
  obtain rfl : c = z * (ℓ : ℚ_[ℓ])⁻¹ ^ j + (ℓ ^ n : ℕ) * d := mul_left_cancel₀ (pow_ne_zero j ell_ne) (by
    rw [q, inv_pow, pow_add, Nat.cast_pow]; have := ell_ne; field_simp)
  refine ⟨_, pow_mem (m j) z, fun s => l.trans' (le_trans (b := ‖x s ((ℓ ^ n : ℕ) * 1) - 1‖₊) ?_ ?_)⟩
  · show ‖_ - x s _ ^ z‖ ≤ ‖_‖
    rw [Roots.apply_add, ← Roots.apply_nat_mul, ← mul_sub_one, norm_mul, Roots.norm_apply, one_mul]
    exact Roots.norm_mono _ (by grw [norm_mul, show ‖d‖ ≤ 1 from o, mul_one, mul_one])
  rw [Roots.apply_nat_mul]
  simpa using val_pow_pow_sub NormedField.valuation (M := 1) ((x s).norm_apply 1).le (y := 1) (by simp) (le_max_of_le_left nnnorm_ell'.le) k.le
    (by grw [mul_one, ← b s, ← ex_sub_one one_pos, ← theta_le]; simp [ex]) n⟩
theorem good_near {R : Nice Y} (l : (nice A Y).alg ≤ R.alg) (p : 0 < r) (m : x ∈ good A Y) : (fun s => fn (x s)) ∈ R.near p r' :=
  have ⟨_, k, b⟩ := m.1
  R.fn_mem k b (l fun _ => m.2 _)
theorem families_near {R : Nice Y} (l : (nice A Y).alg ≤ R.alg) (p : 0 < r) {f} (m : f ∈ families A Y) : (fun s : Y => f s) ∈ R.near p r' := by
  induction m using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨x, m, rfl⟩ := m; exact good_near l p (family_iff.1 m)
  | algebraMap f => exact (R.near p r').algebraMap_mem f
  | add _ _ _ _ a b => exact (R.near p r').add_mem a b
  | mul _ _ _ _ a b => exact (R.near p r').mul_mem a b

theorem exists_good {k : ℕ} (m : ∀ ρ (p : 0 < ρ), (fn (unity : Roots ℂ_[ℓ]) ^ k • fun s => fn (x s)) ∈ (nice A Y).near p ρ) (o : 0 < u)
    (b : ∀ s, ‖x s‖₊ ≤ pw (ℓ * u)) : ∃ y ∈ good A Y, ∀ s, ‖x s - y s‖₊ ≤ pw (ℓ * u + u / 3) := by
  have q : 0 < (ℓ - 1) * u + u / 3 := by nlinarith [two_le]
  obtain ⟨c, n, s, t⟩ := exists_scale q (Roots.unity_ne_zero (K := ℂ_[ℓ]))
  obtain ⟨ρ, lo, hi⟩ := exists_between (lt_min t (show _ < ℓ * u - u / 3 by linarith))
  obtain ⟨t, hi⟩ := lt_min_iff.1 hi
  have p := q.trans lo
  obtain ⟨a, -, l⟩ := exists_dominant (smul_ne_zero n Roots.unity_ne_zero) (s.trans_lt lo) t
  have inv : gauss ρ (1 - c • teich a⁻¹ * fn (unity : Roots ℂ_[ℓ])) < 1 := by
    rwa [← map_one teich, ← inv_mul_cancel₀ (nnnorm_pos.1 l.pos), map_mul, smul_mul_assoc, ← mul_smul_comm, ← mul_sub, map_mul, gauss_teich, nnnorm_inv,
      inv_mul_lt_one₀ l.pos, Valuation.map_sub_swap, ← map_smul]
  have m : (fun s => fn (x s)) ∈ (nice A Y).near p ρ := by
    specialize m ρ p
    induction k with
    | zero => simpa using m
    | succ k i => exact i (Nice.mem_of_smul inv (by rwa [smul_smul, ← pow_succ']))
  obtain ⟨I, a, l⟩ := Nice.Near.digits p m (negPower_pos (ℓ * u + u / 3))
  obtain ⟨d, l⟩ : ∃ d : (nice A Y).alg, ∀ s, ‖d.1 s - (tilt (x s) - 1)‖₊ ≤ pw (ℓ * u + u / 3) := ⟨if 0 ∈ I then a 0 else 0, fun s => by
    convert digit_sub_le p (val_trans _ (fn (x s)) (by rw [Valuation.map_sub_swap]; exact l s ρ (by simp))
      (fn_eq (x s) ▸ gauss_log_sub_teichmuller_le (b s) (by linarith) lo.le (by linarith))) (by grw [nnnorm_tilt_sub, b, ← pw_add]; exact negPower_anti (by nlinarith [two_le]))
    split_ifs <;> rfl⟩
  have b (s) : ‖d.1 s‖₊ ≤ pw (ℓ * u) := val_le NormedField.valuation _ ((l s).trans (negPower_anti (by linarith))) (by simpa using b s)
  have one : pw (ℓ * u) < 1 := powNeg_lt_one_iff.2 (by linarith)
  choose y e using fun s => exists_tilt ((b s).trans_lt one)
  refine ⟨y, mem_good one (by simpa only [← e, nnnorm_tilt_sub] using b) (by simp only [fun s => eq_add_of_sub_eq (e s)]; exact (d + 1).2), fun s => ?_⟩
  grw [← l s, ← e, sub_sub_sub_cancel_right, show tilt (x s) = _ from add_sub_cancel (y s) (x s) ▸ tilt_add (y s) (x s - y s), ← mul_one_sub, ← neg_sub _ 1]
  simp [-neg_sub]
end Curve

namespace Family
open SteinbergForms.Leaf.Curve
variable {A : Subalgebra K (S → K)} {Y : Set S} {x y : S → Roots ℂ_[ℓ]} {f : S → Curve}

theorem const (x : Roots ℂ_[ℓ]) : Family A Y fun _ => x := family_iff.2 ⟨⟨‖x‖₊, x.norm_lt_one, fun _ => le_rfl⟩, fun c => (limits A Y).algebraMap_mem (x c)⟩
theorem add (a : Family A Y x) (b : Family A Y y) : Family A Y fun s => x s + y s := family_iff.2 ((good A Y).add_mem (family_iff.1 a) (family_iff.1 b))
theorem smul (a : Family A Y x) (c : ℚ_[ℓ]) : Family A Y fun s => c • x s := by
  rcases eq_or_ne c 0 with rfl | o
  · simpa using const 0
  obtain ⟨κ, l, b⟩ := (family_iff.1 a).1
  exact ⟨⟨κ ^ ‖c‖⁻¹, Real.rpow_lt_one κ.2 l (by positivity), fun s m => by rw [Roots.norm_smul o]; gcongr; exact b ⟨s, m⟩⟩, fun _ => a.near _⟩
theorem of_mul (m : f ∈ families A Y) {k : ℕ} (h : ∀ s ∈ Y, f s = Roots.fn (unity : Roots ℂ_[ℓ]) ^ k * Roots.fn (x s)) : Family A Y x := by
  have m (ρ) (p : 0 < ρ) : (fn (unity : Roots ℂ_[ℓ]) ^ k • fun s : Y => fn (x s)) ∈ (nice A Y).near p ρ := by
    convert families_near le_rfl p m using 1; exact funext fun s => (h s s.2).symm
  obtain ⟨C, -, b⟩ := Nice.Near.bdd one_pos (m 1 one_pos)
  have t : 0 < gauss 1 (fn (unity : Roots ℂ_[ℓ])) := by simp [pos_iff_ne_zero, gauss_eq_zero one_pos, map_eq_zero_iff _ Roots.fn_injective]
  obtain ⟨c, l⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] (C / gauss 1 (fn (unity : Roots ℂ_[ℓ])) ^ k / gauss 1 (fn (unity : Roots ℂ_[ℓ])))
  obtain ⟨u, o, d⟩ := exists_depth_le (κ := ‖c • (unity : Roots ℂ_[ℓ])‖₊) (Roots.norm_lt_one _)
  have b (s : Y) : ‖x s‖₊ ≤ pw (ℓ * u) := le_trans (b := ‖_‖₊) ((Roots.gauss_fn_le_iff one_pos).1 (by
    grw [fn.map_smul, (under one_pos).smul, NNReal.rpow_one, ← div_le_iff₀ t, ← l.le]; gcongr
    simpa [le_div_iff₀' (pow_pos t k)] using b s 1)) d
  have := two_le
  obtain ⟨γ, g⟩ := exists_ell_mul (u / 3)
  have q : 0 < γ := by nlinarith
  have N (n : ℕ) : ∃ y ∈ good A Y, ∀ s : Y, ‖x s - y s‖₊ ≤ pw (ℓ * (u + n * γ)) := by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simpa using b⟩
    | succ n i =>
      obtain ⟨y, a, l⟩ := i
      obtain ⟨z, b, l⟩ := exists_good (A := A) (k := k) (fun ρ p => by
        convert sub_mem (m ρ p) (Subalgebra.smul_mem _ (good_near le_rfl p a) (fn (unity : Roots ℂ_[ℓ]) ^ k)) using 1; ext; simp [mul_sub]) (by positivity) l
      exact ⟨_, add_mem a b, fun s => sub_sub (x s) .. ▸ (l s).trans (negPower_anti (by push_cast; nlinarith))⟩
  refine family_iff.2 ⟨⟨_, powNeg_lt_one_iff.2 (by positivity), b⟩, fun c => mem_limits fun ε e => ?_⟩
  obtain ⟨δ, p, U⟩ := Metric.uniformContinuous_iff_le.1 (Roots.uniformContinuous_apply (K := ℂ_[ℓ]) c) ε e
  lift δ to ℝ≥0 using p.le
  obtain ⟨n, l⟩ := (eventually_geometric (powNeg_lt_one_iff.2 (show 0 < ℓ * γ by positivity)) (pw (ℓ * u)) (ε := δ) p).exists
  obtain ⟨y, a, b⟩ := N n
  simp only [dist_eq_norm] at U
  exact ⟨_, a.2 c, fun s => U ((b s).trans (l.trans' (by rw [negPower_pow, ← pw_add]; exact negPower_anti (by linarith))))⟩
theorem approx (h : Family A Y y) {c : ℝ} (p : 0 < c) (l : ∀ s ∈ Y, c ≤ ‖y s‖) (m : f ∈ families A Y) {ε : ℝ≥0} (e : 0 < ε) :
    ∃ g ∈ A, ∃ d ∈ A, ∃ k : ℕ, ∀ s ∈ Y, ‖d s‖ = ‖y s‖ ^ k ∧ ‖toC (g s / d s) - (y s).sharp (f s)‖₊ ≤ (y s).blur * max ε ((y s).leg (f s)) := by
  lift c to ℝ≥0 using p.le
  have p : 0 < c := p
  have l (s : Y) : c ≤ ‖y s‖₊ := l s s.2
  have := two_le
  obtain ⟨⟨κ, one, bd⟩, h⟩ := family_iff.1 h
  obtain ⟨u, o, lo⟩ := exists_depth_le one
  obtain ⟨v, hi⟩ := exists_eq_negPower p
  have U : (fun s : Y => tilt (y s) - 1) ∈ (nice A Y).alg := sub_mem (fun _ => h _) (one_mem _)
  let R := (nice A Y).away U p (by simpa only [nnnorm_tilt_sub] using l)
  have le : (nice A Y).alg ≤ R.alg := fun a m => ⟨0, by simpa⟩
  have ne (s : Y) : y s ≠ 0 := nnnorm_pos.1 (p.trans_le (l s))
  have B : R.Base u v fun s => y s := by
    refine ⟨fun s => ?_, le U, 1, ?_⟩
    · obtain ⟨w, q, e, z⟩ := exists_size (ne s)
      have a := (bd s).trans lo
      have b := l s
      simp only [e, hi, negPower_le_negPower] at a b
      constructor <;> nlinarith
    · convert (nice A Y).alg.one_mem using 1
      exact funext fun s => by simpa using mul_inv_cancel₀ (nnnorm_ne_zero_iff.1 (by simpa only [nnnorm_tilt_sub, nnnorm_ne_zero_iff] using ne s))
  have δ := mul_pos (negPower_pos 1) e
  obtain ⟨b, mb, L⟩ := B.approx (families_near le o m) δ
  obtain ⟨C, big⟩ := R.bdd mb
  obtain ⟨k, mb⟩ := mb
  have q := pow_pos p k
  obtain ⟨g, mg, G⟩ := (mb 0).2 _ (mul_pos δ q)
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (mul_pos δ q) C
  obtain ⟨η', pη, lt⟩ := exists_between (lt_min pη q)
  obtain ⟨d, md, D⟩ := (pow_mem U k 0).2 _ pη
  refine ⟨g, mg, d, md, k, fun s m => ?_⟩
  lift s to Y using m
  simp only [← untilt_apply, Pi.mul_apply, Pi.pow_apply, map_mul, lt_min_iff] at G D lt
  have N : ‖toC (d s)‖₊ = ‖y s‖₊ ^ k := by
    simpa using NormedField.valuation.map_eq_of_sub_lt ((D s).trans_lt (lt.2.trans_le (by grw [l s]; simp)))
  obtain ⟨L, -⟩ := L s _ (Roots.isLeg (ne s))
  have E : pw 1 * ε ≤ (y s).blur * max ε ((y s).leg (f s)) := mul_le_mul' (negPower_anti (min_le_left ..)) (le_max_left ..)
  refine ⟨by simpa using congr(NNReal.toReal $N), val_trans NormedField.valuation (untilt (b s)) (E.trans' ?_) ?_⟩
  · have z : 0 < ‖toC (d s)‖₊ := N ▸ pow_pos (p.trans_le (l s)) k
    grw [map_div₀, div_sub' (nnnorm_pos.1 z), NormedField.valuation_apply, nnnorm_div, div_le_iff₀ z, N, ← l s]
    refine val_trans NormedField.valuation _ (G s) ?_
    grw [Valuation.map_sub_swap, ← sub_mul, NormedField.valuation_apply, nnnorm_mul, D, nnnorm_untilt, big, lt.1.le, mul_comm, small.le]
  · rw [Valuation.map_sub_swap]
    exact sharp_sub (le_max_right ..) (L.trans (max_le (mul_le_mul' (negPower_anti (min_le_right ..)) (le_max_right ..)) E))

end Family
end SteinbergForms.Leaf
