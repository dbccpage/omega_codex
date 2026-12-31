import Gln.GaussianModel.TensorProducts.Cycles.FullRank
import Gln.GaussianModel.TensorProducts.Hodge.Datum
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Unit
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff

noncomputable section
namespace GaussianTensorProducts.Cycle
open Grand Grand.𝔸 Grand.Limit Real Finset MeasureTheory
open GaussianTensorProducts.Window (after)
open GaussianTensorProducts.Hodge (integralCovectors Width bell horo)
open FormsAsCovers.Blur.Hodge (widen widen_apply)
open scoped Matrix RealInnerProductSpace

variable {n : ℕ} {c : Chain n} {x a b r w W : ℝ} {u : Euc (Fin n)} {ξ : Fin n → 𝔸} {φ ψ : Test (Fin n) ℝ}

def pair (r : ℝ) (u : Euc (Fin n)) : Test (Fin n) ℝ :=
  Test.mirror (.translate (vec u 0) (widen r (.cell Test.schwartzBump 0 1)) + .translate (-vec u 0) (widen r (.cell Test.schwartzBump 0 1)))

open Classical in
theorem mirror_pair (pos : 0 < r) : Test.mirror (pair r u) ξ =
    if finite ξ ∈ lattice (Fin n) 1 then Test.schwartzBump (r⁻¹ • (real ξ - u)) + Test.schwartzBump (r⁻¹ • (real ξ + u)) else 0 := by
  have even (v : Euc (Fin n)) : Test.schwartzBump (r⁻¹ • -v) = Test.schwartzBump (r⁻¹ • v) := by rw [smul_neg]; exact (Test.cutoffBump (ι := Fin n)).neg _
  simp only [pair, Test.mirror_mirror, Test.add_apply, Test.translate_apply, widen_apply pos.ne', Test.cell_apply _ _ one_ne_zero, finite_vec, real_vec,
    map_sub, map_neg, neg_zero, sub_zero, neg_mem_iff, ← neg_sub', ← neg_add', even]
  by_cases h : finite ξ ∈ lattice (Fin n) 1 <;> simp [h, sub_eq_add_neg]; ring

theorem pair_nonneg (pos : 0 < r) : 0 ≤ Test.mirror (pair r u) ξ := by rw [mirror_pair pos]; split; exacts [add_nonneg Test.schwartzBump_nonneg Test.schwartzBump_nonneg, le_rfl]

theorem one_le_pair (pos : 0 < r) (int : finite ξ ∈ lattice (Fin n) 1) (l : 2 * r⁻¹ * ‖real ξ - u‖ ≤ 1) : 1 ≤ Test.mirror (pair r u) ξ := by
  rw [mirror_pair pos, Test.bump_eq_one_of_norm_le_half (by rw [norm_smul_of_nonneg (by positivity)]; linarith)]; simp [int, Test.schwartzBump_nonneg]

theorem of_pair (pos : 0 < r) (z : Test.mirror (pair r u) ξ ≠ 0) : finite ξ ∈ lattice (Fin n) 1 ∧ ∃ s : ℤ, |s| = 1 ∧ ‖real ξ - s • u‖ ≤ r := by
  have le {v : Euc (Fin n)} (h : Test.schwartzBump (r⁻¹ • v) ≠ 0) : ‖v‖ ≤ r := by simpa [norm_smul, abs_of_pos pos, inv_mul_le_iff₀ pos] using (Test.norm_lt_one_of_bump_ne_zero h).le
  classical
  refine (ite_ne_right_iff.1 ((mirror_pair pos).symm.trans_ne z)).imp_right fun z => ?_
  by_cases e : Test.schwartzBump (r⁻¹ • (real ξ - u)) = 0
  exacts [⟨-1, rfl, by simpa using le (v := real ξ + u) (by rwa [e, zero_add] at z)⟩, ⟨1, rfl, by simpa using le e⟩]

theorem integral_pair (pos : 0 < r) (l : r < ‖u‖) : ∫ v, pair r u v = 0 := by
  by_contra z
  obtain ⟨s, e, le⟩ := (of_pair (ξ := 0) (u := u) pos (by simpa)).2
  obtain rfl | rfl := eq_or_eq_neg_of_abs_eq e <;> exact l.not_ge (by simpa using le)

theorem level_bump {v : Fin n → 𝔸} (h : finite v = 0) : (Test.translate v (widen r (.cell Test.schwartzBump 0 1))).level ∣ 1 :=
  Test.level_translate_dvd ((FormsAsCovers.Blur.Hodge.level_widen_dvd ..).trans (by simp)) (h ▸ zero_mem _)

@[simp] theorem level_pair : (pair r u).level = 1 := Nat.dvd_one.1 ((Test.level_mirror_dvd _).trans (Test.level_add_dvd (level_bump rfl) (level_bump (by simp))))

theorem probes_pair_of_sharp_of_width {I P ι : Type} {k : I → ℕ} [Fintype I] [Setting I k P] {R Q r : ι → ℝ} {𝒯 : Theory R P} {c} {u : ι → Euc (Fin n)} (s : 𝒯.Sharp c)
    (w : Width R r) (b : Bounded R u) (wide : ∀ i, big (R i) * (r i)⁻¹ + 1 ≤ Q i) : 𝒯.Probes c Q fun i => pair (r i) (u i) := by
  have ⟨pos, br, bi⟩ := w
  refine ⟨by simpa only [level_pair] using ⟨.const _, fun _ => level_of_dvd s (level_two s) (one_dvd _)⟩, fun k => ?_, ?_⟩
  · obtain ⟨l, C, z, le⟩ := Test.gauge_mirror_le (ι := Fin n) k
    refine .of_nonneg (b := fun i => C * (2 * ((1 + ‖u i‖) ^ l * ((max 1 (r i) * max 1 (r i)⁻¹) ^ l * (Test.cell (Test.schwartzBump (ι := Fin n)) 0 1).seminorm l))))
      (by bounded) (fun _ => Test.seminorm_nonneg ..) fun i => ?_
    grw [Test.seminorm_le_gauge, pair, le, Test.gauge_le (Test.level_add_dvd (level_bump rfl) (level_bump (by simp))) one_ne_zero (Test.seminorm_add_le ..),
      Test.seminorm_translate_le, Test.seminorm_translate_le, FormsAsCovers.Blur.Hodge.seminorm_widen_le (pos i)]
    simp [two_mul]
  generalize e : Test.mirror (Test.cell (Test.schwartzBump (ι := Fin n)) 0 1) = φ
  obtain ⟨δ, d, -, le⟩ := exists_negligible (R := R) (Q := fun i δ => ∀ v, big (R i) ≤ ‖real v‖ → |φ v| ≤ δ) (fun _ _ _ l h v k => (h v k).trans l) fun k =>
    ⟨φ.seminorm k, fun i v l => (le_div_iff₀' (pow_pos (big_pos _) _)).2 ((φ.le_seminorm k v).trans' (by rw [norm_eq_abs]; gcongr <;> linarith [big_pos (R i)]))⟩
  refine ⟨fun i => |2| * 1 * (|r i ^ n| * δ i), by bounded, fun i v l => ?_⟩
  have := pos i
  rw [pair, map_add, Test.add_apply, Chain.mirror_translate_add, FormsAsCovers.Blur.Hodge.mirror_widen this, e, Test.smul_apply, widen_apply (by positivity), smul_eq_mul]
  simp only [abs_mul, level_pair, Nat.cast_one] at l ⊢
  gcongr
  · exact (Complex.abs_re_le_norm _).trans (by simp)
  exact le i _ (by rw [real_vec, inv_inv, norm_smul_of_nonneg this.le, ← mul_inv_le_iff₀' this]; linarith [wide i])

variable (c x) in
structure Late (φ : Test (Fin n) ℝ) (a : ℝ) : Prop where
  zero : ∫ v, φ v = 0
  eq : after c x φ = a

namespace Late

theorem add (h : Late c x φ a) (k : Late c x ψ b) : Late c x (φ + ψ) (a + b) :=
  ⟨by simp [integral_add φ.integrable ψ.integrable, h.1, k.1], by rw [after_add h.1 k.1, h.2, k.2]⟩

theorem smul (h : Late c x φ a) (b : ℝ) : Late c x (b • φ) (b * a) :=
  have z : ∫ v, (b • φ) v = 0 := by simp [integral_const_mul, h.1]
  ⟨z, by rw [← h.2, Window.after_eq z, Window.after_eq h.1]; simp [integral_const_mul, mul_add]⟩

theorem add_sum {J : Type} {s : Finset J} {ψ b : J → _} (h : Late c x φ a) (k : ∀ j ∈ s, Late c x (ψ j) (b j)) : Late c x (∑ j ∈ s, ψ j + φ) (∑ j ∈ s, b j + a) := by
  induction s using cons_induction with
  | empty => simpa
  | cons j s _ ih => simpa only [sum_cons, add_assoc] using (k j (by simp)).add (ih fun j m => k j (by simp [m]))

theorem nonneg (h : Late c x φ a) (k : ∀ ξ, (finite ξ ∈ lattice (Fin n) 1 → real ξ ∈ integralCovectors c x) → 0 ≤ Test.mirror φ ξ) : 0 ≤ a :=
  h.2 ▸ sub_nonneg.2 (Hodge.before_le_G h.1 k)

end Late

theorem exists_of_after (pos : 0 < r) (l : r < ‖u‖) (z : 0 < after c x (pair r u)) : ∃ l ∈ integralCovectors c x, ‖l - u‖ ≤ r := by
  by_contra! no
  refine ((Late.smul (c := c) (x := x) ⟨integral_pair pos l, rfl⟩ (-1)).nonneg fun ξ m => ?_).not_gt (by simpa)
  suffices Test.mirror (pair r u) ξ = 0 by simp [this]
  by_contra z
  obtain ⟨int, s, e, le⟩ := of_pair pos z
  obtain rfl | rfl := eq_or_eq_neg_of_abs_eq e
  · exact (no _ (m int)).not_ge (by simpa using le)
  exact (no (-real ξ) fun v k => let ⟨a, e⟩ := m int v k; ⟨-a, by simp [e]⟩).not_ge (by rw [← neg_add', norm_neg]; simpa using le)

theorem after_le_sum {s : Finset (Euc (Fin n))} {ρ K : ℝ} (z : c.z = 0) (tidy : Hodge.Tidy c a x) (a0 : 0 < a) (pos : 0 < r) (w0 : 0 < w) (W0 : 0 < W)
    (far : ∀ u ∈ s, r < ‖u‖) (cover : ∀ l ∈ integralCovectors c x, l ≠ 0 → ‖l‖ ≤ K → ∃ u ∈ s, 2 * r⁻¹ * ‖l - u‖ ≤ 1) (ρ0 : 0 ≤ ρ) (half : ρ ≤ 1 / 2)
    (tail : ∀ ξ, K ≤ ‖real ξ‖ → bell n (w / 2)⁻¹ ξ ≤ ρ) :
    Hodge.after c x w - Hodge.after c x W ≤ ∑ u ∈ s, after c x (pair r u) + ρ * (Hodge.after c x (w / 2) - Hodge.after c x w) := by
  have late {w W} (p : 0 < w) (q : 0 < W) : Late c x (horo n w W) (Hodge.after c x w - Hodge.after c x W) :=
    ⟨by rw [← Test.mirror_apply_zero, Hodge.mirror_horo p q]; simp, tidy.horocycle_sub_before_eq_after_sub_after z a0 p q⟩
  have := ((((late (half_pos w0) w0).smul ρ).add ((late w0 W0).smul (-1))).add_sum fun u m => ⟨integral_pair pos (far u m), rfl⟩).nonneg fun ξ m => by
    have sum : 0 ≤ ∑ u ∈ s, Test.mirror (pair r u) ξ := sum_nonneg fun _ _ => pair_nonneg pos
    have mono := mul_nonneg ρ0 (sub_nonneg.2 (Hodge.bell_mono (inv_pos.2 w0) (inv_anti₀ (half_pos w0) (half_le_self w0.le)) ξ))
    have last := Hodge.bell_nonneg (inv_pos.2 W0) ξ
    simp only [map_add, map_sum, map_smul, Hodge.mirror_horo w0 W0, Hodge.mirror_horo (half_pos w0) w0, Test.add_apply, Test.smul_apply, Test.sub_apply,
      Test.sum_apply, smul_eq_mul]
    by_cases! h : finite ξ ∈ lattice (Fin n) 1 → real ξ = 0
    · have : bell n w⁻¹ ξ = bell n W⁻¹ ξ := by
        rw [Hodge.bell_apply (inv_pos.2 w0), Hodge.bell_apply (inv_pos.2 W0)]; split; exacts [by simp [h ‹_›], rfl]
      linarith
    have e {w} (p : 0 < w) := (Hodge.bell_apply (inv_pos.2 p) ξ).trans (ite_eq_left h.1)
    obtain l | l := le_total ‖real ξ‖ K
    · obtain ⟨u, m, l⟩ := cover _ (m h.1) h.2 l
      have : bell n w⁻¹ ξ ≤ 1 := (e w0).trans_le (exp_le_one_iff.2 (by rw [neg_mul, neg_nonpos]; positivity))
      linarith [one_le_pair pos h.1 l, single_le_sum (fun u _ => pair_nonneg (ξ := ξ) (u := u) pos) m]
    have b0 := Hodge.bell_nonneg (inv_pos.2 (half_pos w0)) ξ
    have le := tail ξ l
    rw [show bell n w⁻¹ ξ = bell n (w / 2)⁻¹ ξ ^ 4 by rw [e w0, e (half_pos w0), ← exp_nat_mul]; simp only [div_inv_eq_mul]; congr 1; push_cast; ring]
    generalize bell n (w / 2)⁻¹ ξ = b at *
    have : b ^ 4 ≤ b * ρ * (1 / 2) ^ 2 := (show b ^ 4 = b * b * b ^ 2 by ring).trans_le (by gcongr; linarith)
    nlinarith [pow_nonneg b0 4]
  linarith

theorem exists_prime_of_level {q m : ℕ} (pos : 0 < c.zp q) (z : m ≠ 0) (no : m ∉ away c) : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 0 < c.zp p := by
  induction m using induction_on_primes with
  | zero => exact (z rfl).elim
  | one => exact (no (Tube.one_away pos)).elim
  | prime_mul p m prime ih =>
    obtain e | l := (c.fibreWeight_nonneg p).eq_or_lt
    · exact (ih (right_ne_zero_of_mul z) (mt (away_mul pos ⟨prime.ne_zero, e.symm⟩) no)).imp fun _ => .imp_right (.imp_left (·.mul_left p))
    exact ⟨p, prime, dvd_mul_right .., l⟩

theorem exists_covector {q B k γ l} {g : GL (Fin n) ℝ} {h} (a : At c h) (pos : 0 < c.zp q) (e : h = Chain.join g k * ratGL γ) (s : IsSmall B g)
    (mem : l ∈ integralCovectors c (finish c (position h))) (near : ‖l - u‖ ≤ r) (small : n * (B * (3 * r)) < 1) :
    ∃ l, rat l ᵥ* h⁻¹.1 ∈ covectors u r ∧ ∀ l', rat l' ᵥ* h⁻¹.1 ∈ covectors u (2 * r) → l' = l := by
  have holds := Tube.holds_of_stay a pos a.stays.start_mem
  have sub := (holds.points_eq pos e).ge.trans (FormsAsCovers.Tube.points_mono c ((timesAt_eq ..).le (holds.mem pos)).2.le)
  choose m int using fun j => mem _ (sub ⟨Pi.single j 1, rfl⟩)
  replace int : (fun j => (m j : ℝ)) = l.ofLp ᵥ* g.1 := funext fun j => by
    simp [int, PiLp.inner_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.single_apply, mul_comm]
  have move (t) : rat t ᵥ* h⁻¹.1 = (dualGL (Chain.join g k)).1 *ᵥ rat (t ᵥ* γ⁻¹.1) := by
    rw [val_dualGL, Matrix.mulVec_transpose, e, mul_inv_rev, Units.val_mul, ← Matrix.vecMul_vecMul, ← map_inv]
    exact congrArg (· ᵥ* _) (funext fun _ => (RingHom.map_vecMul (algebraMap ℚ 𝔸) ..).symm)
  refine ⟨(fun j => (m j : ℚ)) ᵥ* γ.1, ?_, fun t => ?_⟩ <;> simp only [move, covectors, Set.mem_ofPred_eq, dual_join]
  · simp only [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one, Rat.cast_intCast, int]; exact ⟨near, fun j => ⟨_, rfl⟩⟩
  rintro ⟨le, z⟩
  suffices t ᵥ* γ⁻¹.1 = fun j => (m j : ℚ) by rw [← this, Matrix.vecMul_vecMul, γ.inv_mul, Matrix.vecMul_one]
  ext j
  obtain ⟨b, z⟩ := z j
  have := (abs_mulVec_le (A := g.1ᵀ) (s · j |>.1) fun i => (PiLp.norm_apply_le _ i).trans
    ((norm_sub_le_of_le le near).trans_eq (by ring : _ = 3 * r))).trans_lt small
  rw [sub_sub_sub_cancel_right, Matrix.mulVec_transpose, WithLp.ofLp_sub, Matrix.sub_vecMul, Matrix.vecMul_vecMul, g.inv_mul, Matrix.vecMul_one, ← int,
    Pi.sub_apply, ← z, Rat.cast_intCast] at this
  rw [← z, sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this : |b - m j| < 1))]

end GaussianTensorProducts.Cycle
