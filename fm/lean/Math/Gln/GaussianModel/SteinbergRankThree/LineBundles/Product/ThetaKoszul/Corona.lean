import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.LaurentPolynomials
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.ThetaGrowth

namespace SteinbergRankThree.Bundles
open Half Lam Filter Torus
open scoped NNReal

variable [Datum] {𝕜 : Coef} {ι : Type} [Fintype ι] {f : ι → Clˣ → Cl} {d R : ℕ} {α β : Clˣ → ℝ≥0}

namespace Torus

variable (𝕜 f R α β) in
def nearIdeal : AddSubmonoid (Clˣ → Cl) where
  carrier := {g | ∃ A : ι → Clˣ → Cl, (∀ a, A a ∈ Sec 𝕜 (region _ R) α) ∧ ∀ w ∈ region _ R, ‖g w - ∑ a, f a w * A a w‖₊ ≤ β w}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨A, m, a⟩ ⟨B, n, b⟩ => ⟨A + B, fun _ => add_mem (m _) (n _), fun w r => by
    simpa only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_sub_add_comm] using nnnorm_add_le_of_le (a w r) (b w r)⟩

theorem one_mem_nearIdeal (h : ∀ a, IsEntire 𝕜 (f a)) {B} (l : ∀ w ∈ region _ R, 1 ≤ β w ∧ β w ≤ B)
    (step : ∀ g ∈ Sec 𝕜 (region _ R) β, g ∈ nearIdeal 𝕜 f R α fun w => (ℓ : ℝ≥0)⁻¹ * β w) {ε} (p : 0 < ε) : 1 ∈ nearIdeal 𝕜 f R α fun _ => ε := by
  have o := inv_lt_one_of_one_lt₀ one_lt'
  suffices ∀ n : ℕ, 1 ∈ nearIdeal 𝕜 f R α fun w => (ℓ : ℝ≥0)⁻¹ ^ n * β w by
    obtain ⟨n, k⟩ := (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one o).mul_const B).eventually_le_const (by simpa)).exists
    exact (this n).imp fun _ h => ⟨h.1, fun w m => (h.2 w m).trans ((mul_le_mul_right (l w m).2 _).trans k)⟩
  intro n
  induction n with
  | zero => exact ⟨0, by simp, fun w m => by simpa using (l w m).1⟩
  | succ n ih =>
    obtain ⟨A, a, e⟩ := ih
    have : IsEntire 𝕜 fun w => (ℓ : Cl)⁻¹ ^ n * (1 - ∑ a, f a w * A a w) := by
      convert (isFn_const (pow_mem (inv_mem (natCast_mem 𝕜 ℓ)) n)).isEntire.mul (isFn_one.isEntire.add
        (Finset.univ.sum_induction _ _ (fun _ _ => IsEntire.add) isFn_zero.isEntire fun i _ => (h i).mul (a i).1.neg.isEntire)) using 2
      simp [sub_eq_add_neg]
    obtain ⟨g, i, c⟩ := this R _ (inv_pos.2 ell_pos)
    obtain ⟨A', a', e'⟩ := step g ⟨i, fun w m => (nnnorm_le_of_near ((c w m).trans (o.le.trans (l w m).1))).1 (by
      simpa [le_inv_mul_iff₀ (pow_pos ell_pos n)] using e w m)⟩
    refine ⟨fun a w => A a w + ℓ ^ n * A' a w, fun i => add_mem (a i) ((Sec ..).smul_mem (ℓ ^ n) (a' i)), fun w m => ?_⟩
    simp only [pow_succ, mul_assoc]
    refine le_of_eq_of_le ?_ (mul_le_mul_right (nnnorm_add_le_of_le (le_mul_of_le_of_one_le (c w m) (l w m).1) (e' w m)) _)
    rw [← nnnorm_ell, ← nnnorm_pow, ← nnnorm_mul]; congr 1
    simp [mul_sub, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (f _ w), sub_sub, Rees.ell_ne, -Nat.cast_eq_zero]
    ring

theorem exists_nearIdeal (h : ∀ a, IsEntire 𝕜 (f a)) (z : ∀ w, ∃ a, f a w ≠ 0) (R) {ε} (p : 0 < ε) : ∃ α, 1 ∈ nearIdeal 𝕜 f R α fun _ => ε := by
  obtain ⟨c, o, low⟩ := exists_lower h z R
  choose g i e using fun a => h a R _ (mul_pos (inv_pos.2 ell_pos) o)
  let ω (w) := Finset.univ.sup (‖g · w‖₊)
  have l (w) (m : w ∈ region _ R) : c ≤ ω w := (low w m).elim fun a l => Finset.le_sup_of_le (Finset.mem_univ a) <| l.trans <|
    (nnnorm_eq_of_sub_lt (by rw [← nnnorm_neg, neg_sub]; exact (e a w m).trans_lt ((mul_lt_of_lt_one_left o (inv_lt_one_of_one_lt₀ one_lt')).trans_le l))).ge
  obtain ⟨n, s⟩ := ((domain_region (P := Clˣ) 𝕜 R).stable (κ := Unit) (𝓡 := {fun _ : Clˣ => (ℓ : ℝ≥0)}) (ω := ω) (by simpa using Nef.ell (P := Clˣ) (𝕜 := 𝕜) 1 R) i (fun _ _ => rfl)
    (fun ρ => (Sec 𝕜 (region _ R) ρ).comap (.proj ())) 1 (fun _ _ m _ => by simpa using m) fun _ _ _ a _ b => mul_mem_Sec a b).exists
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt (1 / c ^ (n + 1)) one_lt'
  obtain ⟨B, b⟩ := (domain_region 𝕜 R).exists_le (Koszul.nefOn_of_sup (ω := ω) i fun _ _ => rfl)
  refine ⟨fun w => ℓ ^ k * ω w ^ n, one_mem_nearIdeal (β := fun w => ℓ ^ k * ω w ^ (n + 1)) (B := ℓ ^ k * B ^ (n + 1)) h
    (fun w m => ⟨((div_lt_iff₀ (by positivity)).1 big).le.trans (by grw [l w m]), by grw [b w m]⟩) (fun φ m => ?_) p⟩
  obtain ⟨u, v, A, a, q⟩ := s _ (pow_mem (Submonoid.subset_closure (Finset.mem_singleton_self _)) k) (fun _ => φ) m
  refine ⟨(A · ()), a, fun w r => ?_⟩
  have : φ w - ∑ a, f a w * A a () w = u w * φ w - ∑ a, (f a w - g a w) * A a () w := by
    have : (1 - u w) * φ w = ∑ a, g a w * A a () w := by simpa using congrFun₂ q () w
    simp only [sub_mul, Finset.sum_sub_distrib]; linear_combination this
  rw [this]
  refine nnnorm_sub_le_of_le ((mul_mem_Sec v m).2 w r) (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => ?_)
  have : ‖A j () w‖₊ ≤ ℓ ^ k * ω w ^ n := (a j).2 w r
  grw [nnnorm_mul, e j w r, this, l w r]; exact le_of_eq (by ring)

end Torus

namespace IsSystem
variable [TatePeriod] (y : IsSystem d f)
include y

theorem exists_local (h : ∀ a, IsEntire 𝕜 (f a)) : ∃ D : ℕ, ∀ x : ℝ, ∃ A : ι → Clˣ → Cl, (∀ a, IsFn 𝕜 (A a)) ∧
    (∀ a w, LogLe (A a w) (D * (1 + (val w - x) ^ 2))) ∧ ∀ w, LogLe (1 - ∑ a, f a w * A a w) (D * (val w - x) ^ 2 - 2) := by
  choose n p s using fun a => (y.theta a).shift
  obtain ⟨e, p, m⟩ : ∃ e > 0, ∀ a, n a ∣ e := ⟨∏ a, n a, Finset.prod_pos fun a _ => p a, fun a => Finset.dvd_prod_of_mem _ (by simp)⟩
  obtain ⟨_, A, i, near⟩ := exists_nearIdeal h y.ne_zero (e + 1) (NNReal.rpow_pos ell_pos (p := -2))
  simp only [Pi.one_apply] at near
  have : IsGaussian fun w => 1 - ∑ a, f a w * A a w := by
    change _ ∈ gaussians _
    convert (gaussians _).sub_mem (one_mem _) (sum_mem (t := .univ) fun a _ => (y.theta a).isGaussian.mul (i a).1.isGaussian) using 2; simp
  obtain ⟨D, far, l⟩ := (this.logLe.and (eventually_all.2 fun a => (i a).1.isGaussian.logLe)).exists
  refine ⟨2 * ((D + d) * (2 * e ^ 2 + 2)) + 2, fun x => ?_⟩
  obtain ⟨t, dv, c⟩ := exists_dvd_near p x
  rw [abs_le] at c
  have k (v : ℝ) : (D + d) * (1 + (t + v) ^ 2) ≤ (D + d) * (2 * e ^ 2 + 2) * (1 + (v - x) ^ 2) := by
    rw [mul_assoc]; gcongr; nlinarith [sq_le_sq' c.1 c.2, sq_nonneg (t + x - (v - x)), sq_nonneg (e * (v - x))]
  have o : (0 : ℝ) ≤ (D + d) * (2 * e ^ 2 + 2) := by positivity
  push_cast
  generalize ((D + d) * (2 * e ^ 2 + 2) : ℝ) = M at k o
  refine ⟨fun a w => ((tatePeriodUnit ^ t ^ 2 * w ^ (2 * t)) ^ d)⁻¹.1 * A a (tatePeriodUnit ^ t * w), fun a => .mul ?_ ((i a).1.comp (by simpa using isFn_monomial t 1)),
    fun a w => ((LogLe.unit _).mul (l a _)).mono ?_, fun w => ?_⟩
  · simpa only [Units.val_inv_eq_inv_val] using (isFn_units.1 (((IsTorus.isFn_pow d).mono bot_le).comp (isFn_monomial (𝕜 := 𝕜) (t ^ 2) (2 * t)))).2
  · simp only [val_inv, val_pow, val_mul, val_zpow, val_nome_eq_one]; push_cast
    linarith [k (val w), (by positivity : 0 ≤ d * (1 + val w ^ 2) + (M + 2) * (1 + (val w - x) ^ 2))]
  have (a : ι) : f a w * ((tatePeriodUnit ^ t ^ 2 * w ^ (2 * t)) ^ d)⁻¹.1 = f a (tatePeriodUnit ^ t * w) := by
    rw [← s a t (.trans (mod_cast m a) dv) w, mul_comm, Units.inv_mul_cancel_left]
  simp only [← mul_assoc, this]
  obtain r | r := le_total ((val w - x) ^ 2) 1
  · refine LogLe.mono (near _ (Torus.mem_region.2 ?_)) (by linarith [(by positivity : 0 ≤ (2 * M + 2) * (val w - x) ^ 2)])
    rw [sq_le_one_iff_abs_le_one, abs_le] at r
    simp only [val_mul, val_zpow, val_nome_eq_one, abs_le]; push_cast; constructor <;> linarith
  · refine (far _).mono ?_
    simp only [val_mul, val_zpow, val_nome_eq_one]
    linarith [k (val w), mul_le_mul_of_nonneg_left r o, (by positivity : 0 ≤ d * (1 + (t + val w) ^ 2))]

theorem corona : ∃ (𝕜 : Coef) (C : ℕ), ∀ R, ∀ ε > 0, 1 ∈ nearIdeal 𝕜 f R (fun w => ℓ ^ (C * (1 + val w ^ 2))) fun _ => ε := by
  obtain ⟨𝕜, h⟩ := (eventually_all.2 fun a => (y.theta a).entire.elim fun 𝕜 h => (eventually_ge_atTop 𝕜).mono fun _ => h.mono).exists
  obtain ⟨D, loc⟩ := y.exists_local h
  refine ⟨𝕜, 2 * D + 1, fun R ε => one_mem_nearIdeal (β := fun w => ℓ ^ (2 * D * val w ^ 2)) (B := ℓ ^ (2 * D * R ^ 2 : ℝ)) h
    (fun w m => ⟨NNReal.one_le_rpow one_lt'.le (by positivity), rpow_le_iff.2 (by grw [← sq_abs, Torus.mem_region.1 m])⟩) fun g m => ?_⟩
  obtain ⟨s, c, k, e, l⟩ := exists_monomials m.1
  rw [show g = ∑ a ∈ s, fun w => c a * w.1 ^ k a by ext; simp [e]]
  refine sum_mem fun a o => ?_
  obtain ⟨i, l⟩ := l a o
  replace l (w) (r : |val w| ≤ R) : LogLe (c a * w.1 ^ k a) (2 * D * val w ^ 2) := l w _ fun y e => e ▸ m.2 y (Torus.mem_region.2 (e ▸ r))
  generalize c a = c, k a = k at i l
  simp only [← NNReal.rpow_neg_one, ← NNReal.rpow_add ell_ne]
  by_cases! big : ∀ w ∈ region _ R, LogLe (c * w.1 ^ k) (-1 + 2 * D * val w ^ 2)
  · exact ⟨0, by simp, by simpa [LogLe] using big⟩
  obtain ⟨x, r, big⟩ := big
  have o : c ≠ 0 := by rintro rfl; simp [LogLe] at big
  have iff (w : Clˣ) (t) : LogLe (c * w.1 ^ k) t ↔ lg c - k * val w ≤ t := by
    simp [LogLe.logLe_iff_lg_le, logNorm_mul₃, o, zpow_ne_zero]
  replace l (w) (m : w ∈ region _ R) : LogLe (c * w.1 ^ k) (2 * D * val w ^ 2 + 1 - D * (val w - val x) ^ 2) := by
    obtain ⟨z, e⟩ := IsAlgClosed.exists_eq_mul_self (w * x).1
    lift z to Clˣ using isUnit_of_mul_isUnit_left (e ▸ Units.isUnit _)
    have e : val z = (val w + val x) / 2 := by rw [← val_mul, Units.ext (v := z * z) e]; simp
    rw [Torus.mem_region, abs_le] at m r
    have := l z (abs_le.2 (by constructor <;> linarith))
    rw [iff] at this big ⊢
    rw [e] at this; linarith
  obtain ⟨A, j, b, n⟩ := loc (val x)
  refine ⟨fun a w => c * w.1 ^ k * A a w, fun a => ⟨((isFn_const i).mul (isFn_zpow k)).mul (j a), fun w m => ((l w m).mul (b a w)).mono ?_⟩, fun w m => ?_⟩
  · push_cast; linarith [sq_nonneg (val w), D.cast_nonneg (α := ℝ)]
  · simp only [mul_left_comm (f _ w), ← Finset.mul_sum, ← mul_one_sub]
    exact ((l w m).mul (n w)).mono (by linarith)

end IsSystem
end SteinbergRankThree.Bundles
