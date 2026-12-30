import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.GreenFunctionLatticeSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ThetaPolytopes

noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology
open Robustness.Polytopes (IsHull)

variable {P : Type} {n d N M : ℕ}

section
variable [Divisors P] {u v : P → ℝ}

def IsDiff (u : P → ℝ) : Prop := ∃ B, IsHull B ∧ IsHull (u + B)

theorem isDiff_of (h : IsHull u) : IsDiff u := ⟨u, h, h.add h⟩

theorem IsDiff.sub : IsDiff u → IsDiff v → IsDiff (u - v) | ⟨_, a, b⟩, ⟨_, x, y⟩ => ⟨_, a.add y, by convert b.add x using 1; abel⟩

theorem IsDiff.sup : IsDiff u → IsDiff v → IsDiff (u ⊔ v) | ⟨_, a, b⟩, ⟨_, x, y⟩ => ⟨_, a.add x, by rw [sup_add]; convert (b.add x).sup (y.add a) using 2 <;> abel⟩

theorem IsDiff.inf (a : IsDiff u) (b : IsDiff v) : IsDiff (u ⊓ v) := by convert a.sub ((a.sup b).sub b) using 1; rw [sub_sub_eq_add_sub, ← inf_add_sup, add_sub_cancel_right]

end

theorem isHull_first [Divisors P] (X : Summit.Model P d) : IsHull X.first := by
  obtain ⟨s, ne, e⟩ := (X.chart 0).polytope
  convert s.sup'_induction ne (fun φ p => X.val 0 p φ) (p := IsHull) (fun _ a _ b => a.sup b) fun φ _ => .of_unit (X.unit 0 φ)
  ext; simp [Model.first, e]

theorem tendsto_gap [Meets d P] {U V : P → ℝ} {G : ℕ → P → ℝ} (a : IsHull U) (b : IsHull V) (hull : ∀ k, IsHull (G k)) (pos : 0 ≤ G) (mono : Monotone G)
    (top : ∀ p, ∃ k, V p ≤ U p + G k p) (apart : ∀ k l, ∃ y, IsDivisor y ∧ cl y = cl (G l) ∧ ∀ p, G k p = 0 ∨ y p = 0) :
    Tendsto (fun k => Tests.volume (V ⊔ (U + G k)) - Tests.volume (U + G k)) atTop (𝓝 0) := by
  obtain ⟨D, eD⟩ : ∃ D : ℕ → P → ℝ, ∀ k, V ⊔ (U + G k) - (U + G k) = D k := ⟨_, fun _ => rfl⟩
  have val (k p) : D k p = max (V p - (U p + G k p)) 0 := by rw [← eD, sup_sub, sub_self]; rfl
  have sup (k) := (b.sup (a.add (hull k))).convex.isDivisor
  have div (k) : IsDivisor (D k) := eD k ▸ (sup k).sub (a.add (hull k)).convex.isDivisor
  have daniell {x} := tendsto_deg (x := x) div (fun _ _ => by simp [val]) (fun k l o p => by rw [val, val]; gcongr; exact mono o p) (.of_forall fun p =>
    (top p).elim fun k l => tendsto_atTop_of_eventually_const (i₀ := k) fun j o => (val ..).trans (max_eq_right (by linarith only [l, mono o p])))
  have null (l) {x} (m : Made IsPoly x) : deg (cl (D l) * (cl (G l) * x)) = 0 := tendsto_nhds_unique (tendsto_atTop_of_eventually_const (i₀ := l) fun k o => by
    obtain ⟨y, dy, e, off⟩ := apart k l
    have := cl_mul_cl (u := D k - D l) ((div k).sub (div l)) dy fun p => (off p).imp_left fun z => by simp [val, z, le_antisymm ((mono o p).trans z.le) (pos l p)]
    rw [map_sub, e] at this; exact congrArg deg (by linear_combination x * this)) (daniell (.cons (hull l).poly m))
  have made {u x} (h : IsHull u) (m : Made (P := P) IsPoly x) (j : ℕ) : Made IsPoly (cl u ^ j * x) := by
    induction j with
    | zero => simpa
    | succ j ih => rw [pow_succ', mul_assoc]; exact .cons h.poly ih
  have swap (k) (j : ℕ) {x} (m : Made IsPoly x) : deg (cl (D k) * (cl (U + G k) ^ j * x)) = deg (cl (D k) * (cl U ^ j * x)) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih => rw [pow_succ (cl U), mul_assoc, ← ih (.cons a.poly m), ← sub_eq_zero, ← null k (made (a.add (hull k)) m j), ← map_sub, map_add]; congr 1; ring
  have := (tendsto_finsetSum (.range (d + 1)) fun i _ => daniell (made a (made b .one i) (d + 1 - 1 - i))).div_const (d + 1).factorial
  rw [Finset.sum_const_zero, zero_div] at this
  refine this.congr fun k => ?_
  rw [Tests.volume, Tests.volume, ← sub_div, ← map_sub, ← geom_sum₂_mul, ← map_sub, eD, Finset.sum_mul, map_sum]
  have x : cl (D k) * cl (V ⊔ (U + G k) - V) = 0 := cl_mul_cl (div k) ((sup k).sub b.convex.isDivisor) fun p => by
    simpa [val, sub_eq_zero] using le_total (V p) (U p + G k p)
  rw [map_sub] at x
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => (swap k _ (made b .one i)).symm.trans (congrArg deg ?_))
  obtain ⟨q, e⟩ := sub_dvd_pow_sub_pow (cl (V ⊔ (U + G k))) (cl V) i
  linear_combination -cl (U + G k) ^ (d + 1 - 1 - i) * (q * x + cl (D k) * e)

theorem chainWeight_mul (c : Chain n) (a : N ≠ 0) (b : M ≠ 0) : c.zp (N * M) = c.zp N + c.zp M := by
  have := c.anomaly_nat (mul_ne_zero a b)
  rw [Nat.cast_mul, Nat.cast_mul, c.anomaly_mul (mod_cast a) (mod_cast b), Real.log_mul (mod_cast a) (mod_cast b), c.anomaly_nat a, c.anomaly_nat b] at this
  linarith only [this]

def fibres (c : P → Chain n) (k : ℕ) (p : P) : ℝ := (c p).z + (c p).zp k.factorial

variable {c : P → Chain n}

theorem fibres_nonneg (k p) : 0 ≤ fibres c k p := add_nonneg (c p).z_nonneg (le_max_right ..)

theorem chainWeight_le_factorial (c : Chain n) {k} (h : N ∣ Nat.factorial k) : c.zp N ≤ c.zp k.factorial := by
  obtain ⟨M, e⟩ := h
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (e ▸ k.factorial_ne_zero)
  rw [e, chainWeight_mul c a b]; exact le_add_of_nonneg_right (le_max_right ..)

theorem fading_plain [Meets d P] {X : Summit.Model P (d + 1)} (vol : X.vol = Tests.volume) (unit : ∀ f, (fun p => (c p).G f) ∈ units P) {F : P → ℝ} (diff : IsDiff F)
    (zero : ∀ p, IsPlain (c p) → F p ≤ 0) {δ : ℝ} (pos : 0 < δ) : ∃ k : ℕ, X.Effective (δ • majorant - (F - k • fibres c k)⁺) := by
  obtain ⟨⟨B, b, a⟩, m, size⟩ := And.intro diff X.isConvex_first.exists_size
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt pos ((d + 1 + 1) * m)
  have first : IsHull (t • X.first) := .smul t0.le (isHull_first X)
  have hz : IsHull (c · |>.z) := by
    convert ((IsHull.of_unit (neg_mem (unit (Chain.shrink 2 (Chain.origin n))))).sup (.of_unit (zero_mem _))).smul (t := (Real.log 2)⁻¹) (by positivity) using 1
    exact funext fun _ => div_eq_inv_mul ..
  have hp (N) : IsHull (c · |>.zp N) := (IsHull.of_unit (unit _)).sup (.of_unit (zero_mem _))
  have same {N : ℕ} (ne : N ≠ 0) : cl (c · |>.zp N) = Real.log N • cl (c · |>.z) := by
    rw [← map_smul, ← sub_eq_zero, ← map_sub, ← Meets.cl_unit (unit (Chain.shrink N (Chain.origin n)))]
    exact congrArg cl (funext fun p => by rw [← Chain.anomaly, (c p).anomaly_nat ne, mul_comm]; rfl)
  have hull (k : ℕ) : IsHull ((k : ℝ) • fibres c k) := (hz.add (hp _)).smul k.cast_nonneg
  have big : 0 < X.vol (t • X.first) := (mul_pos (by positivity) X.vol_first).trans_eq (X.vol_smul X.isConvex_first t0.le).symm
  refine ((tendsto_gap (b.add first) (a.add first) hull (fun k p => mul_nonneg k.cast_nonneg (fibres_nonneg k p)) (fun k l o p => mul_le_mul (Nat.cast_le.2 o)
    (add_le_add le_rfl (chainWeight_le_factorial _ (Nat.factorial_dvd_factorial o))) (fibres_nonneg k p) l.cast_nonneg) (fun p => ?_) fun k l => ?_).eventually_lt_const big).exists.imp fun k lt => ?_
  · by_cases plain : IsPlain (c p); · exact ⟨0, by simpa using zero p plain⟩
    obtain ⟨N, ne, off⟩ := not_forall₂.1 plain
    have lt : 0 < (c p).z + (c p).zp N := (add_nonneg (c p).z_nonneg (le_max_right ..)).lt_of_ne' fun e => off <| by
      obtain ⟨x, (y : (c p).zp N = 0)⟩ := (add_eq_zero_iff_of_nonneg (c p).z_nonneg (le_max_right ..)).1 e; simp [(c p).anomaly_nat ne, x, y]
    refine ((eventually_ge_atTop N).and ((tendsto_natCast_atTop_atTop.atTop_mul_const lt).eventually_ge_atTop (F p))).exists.imp fun k l => ?_
    dsimp [fibres]; grw [l.2, chainWeight_le_factorial (c p) (Nat.dvd_factorial (Nat.pos_of_ne_zero ne) l.1)]; linarith only
  · obtain ⟨q, lt, prime⟩ := Nat.exists_infinite_primes (k + 1)
    refine ⟨(l * (1 + Real.log l.factorial) / Real.log q) • (c · |>.zp q), (hp q).convex.isDivisor.const_mul _, ?_, fun p => or_iff_not_imp_right.2 fun ne => ?_⟩
    · rw [map_smul, map_smul, same prime.ne_zero, smul_smul, div_mul_cancel₀ _ (Real.log_pos (mod_cast prime.one_lt)).ne',
        show cl (fibres c l) = _ from map_add cl (c · |>.z) (c · |>.zp l.factorial), same l.factorial_ne_zero]; module
    replace ne : (c p).zp q ≠ 0 := right_ne_zero_of_mul ne
    have sharp : (c p).z = 0 := (c p).z_nonneg.eq_or_lt'.resolve_right fun l => ne ((c p).zp_eq_zero_of_z_pos l q)
    have away {N : ℕ} (no : ¬(c p).leg ∣ N) : (c p).zp N = 0 := by simp [Chain.zp, ((c p).beginsSharp sharp).anomaly_eq_zero no]
    rw [Pi.smul_apply, fibres, sharp, away (by rw [(Nat.prime_dvd_prime_iff_eq (c p).leg_prime prime).1 (not_imp_comm.1 away ne), prime.dvd_factorial]; omega), add_zero, smul_zero]
  rw [← vol, add_right_comm B, ← sup_add, sub_lt_iff_lt_add'] at lt
  refine (Model.Effective.of_vol a.convex (b.add (hull k)).convex first.convex lt).mono (sub_le_sub (fun p => ?_) (le_of_eq (by rw [Nat.cast_smul_eq_nsmul]; congr 1; abel)))
  have := (majorant_pos p).le
  simp only [← Nat.cast_smul_eq_nsmul ℝ]; dsimp; grw [le_of_abs_le (size p), ← small]; push_cast; linarith only

end FormsAsCovers.Summit.Prime.Strong.Cancel
