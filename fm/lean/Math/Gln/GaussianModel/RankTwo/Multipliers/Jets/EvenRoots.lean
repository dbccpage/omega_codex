import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles
import Gln.GaussianModel.MaassForms.Variety.StableHull.Main
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Growth
open scoped Nat

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X F : ∀ n, Sys (Ω n)} {a b : Fin 2 → ℝ} {Λ : ℝ}

theorem Rational.fixed_ray {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X : Sys Ω} {u k : ℕ → ℕ} {t : ℝ} (x : V.family.Rational fun _ => X)
    (top : Tendsto u (hyperfilter ℕ) atTop) (h : Tendsto (fun n => (k n / u n : ℝ)) (hyperfilter ℕ) (𝓝 t)) :
    (V.family.scale u).Even (fun n => X ^ k n) (t • V.family.deg fun _ => X) := by
  refine Over.even_of_tendsto (d := fun n i => k n / u n * V.family.deg (fun _ => X) i) (x.over.pows k) (fun _ => h.mul_const _) fun i ε e => ?_
  filter_upwards [top.eventually (x.eventually_even i (C := |t| + 1) (by positivity) e), top.eventually_ge_atTop 1,
    h.eventually_le_const ((le_abs_self t).trans_lt (lt_add_one _))] with n h p c
  have q : (1 : ℝ) ≤ u n := mod_cast p
  obtain ⟨_, h⟩ := h.exists
  have := h (k n) ((div_le_iff₀ (by positivity)).1 c)
  simp only [scale_unit, Variety.family_unit, max_eq_left q] at this ⊢
  rwa [show k n / u n * V.family.deg (fun _ => X) i * (1 * u n) = k n * (V.family.deg (fun _ => X) i * 1) by field_simp]

theorem Growth.HasRoots.hull_eq_vol (x : HasRoots 𝓕 X a) (l : 0 ≤ Λ) : 𝓕.hull X Λ = min (𝓕.vol (𝓕.cls X)) Λ := by
  have key {ε : ℝ} (e : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), 𝓕.hull X Λ ≤ min (𝓕.vol (𝓕.cls X)) Λ + ε ∧ min (𝓕.vol (𝓕.cls X)) Λ ≤ 𝓕.hullAt X (fun _ => η) Λ + ε := by
    filter_upwards [uniform_volume (∑ i, a i) l e, self_mem_nhdsWithin] with η ⟨δ, d, h⟩ (p : 0 < η)
    obtain ⟨τ, t, big⟩ := exists_pos_lt_mul d ((a 0 + a 1) ^ 2)
    obtain ⟨m, h, m0⟩ := ((h τ t.le).and (eventually_gt_atTop 0)).exists
    obtain ⟨V, E, v, z, rfl⟩ := x m m0
    have u : 0 < (m : ℝ)⁻¹ := by positivity
    have w := v.pow m
    replace h := h I Ω 𝓕 V _ u v.rational (fun i => by
      rw [v.deg_eq, mul_comm]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => x.even.nonneg i) (Finset.mem_univ i)) u.le) (by
      have := v.normLe.mul_tail_le (mul_pos t u).le
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact le_of_mul_le_mul_left (by linear_combination this + (m : ℝ)⁻¹ ^ 2 * big.le) (mul_pos t u))
    have c : 𝓕.vol (𝓕.cls V) / (m : ℝ)⁻¹ ^ 2 = 𝓕.vol (𝓕.cls (V ^ m * E)) := by
      rw [cls_mul w.rational z.rational, cls_eq_zero (congrFun z.deg_eq), add_zero, cls_pow v.rational, vol_smul]; simp [mul_comm]
    simp only [c, mul_inv_cancel₀ (inv_pos.1 u).ne', one_pow, mul_one, div_one, abs_le] at h
    obtain ⟨T, κ, t, k⟩ := exists_isPad (X := ![V ^ m, V ^ m * E]) (Fin.forall_fin_two.2 ⟨w.over, x.even.over⟩) fun _ : Fin 2 => p
    have lo := hullIn_le_mul (t.box.even.over.mul w.over) z.over t.unit_pos l
    rw [mul_assoc] at lo
    have lo : 𝓕.hullAt (V ^ m) _ Λ ≤ 𝓕.hullAt (V ^ m * E) _ Λ := ((k 0).2 Λ l).ge.trans (lo.trans ((k 1).2 Λ l).le)
    have hi := hullOver_mul_eq (s := .univ) w.over z.rational (fun i _ => congrFun z.deg_eq i) l
    rw [hullOver_univ x.even.over l, hullOver_univ w.over l] at hi
    have := hull_le_hullAt w.over (fun _ => p) l
    constructor <;> linarith [h.1, h.2]
  refine le_antisymm (le_of_forall_pos_le_add fun _ e => (key e).exists.elim fun _ h => h.1) (le_of_forall_pos_le_add fun ε e => ?_)
  refine ge_of_tendsto (((tendsto_hullAt x.even.over l).comp ?_).add_const ε) ((key e).mono fun _ h => h.2)
  exact (Continuous.continuousWithinAt (f := fun (η : ℝ) (_ : Fin 2) => η) (by fun_prop)).tendsto_nhdsWithin fun _ h _ => h

theorem Growth.HasRoots.hull_mul_box (x : HasRoots 𝓕 X a) (f : 𝓕.Box F b) (l : 0 ≤ Λ) : 𝓕.hull (X * F) Λ = min (𝓕.vol (𝓕.cls (X * F))) Λ := by
  choose G g using fun (i : Fin 2) (b : ℚ≥0) => exists_hasRoots 𝓕 (a := Pi.single i (b : ℝ)) fun j => by rw [Pi.single_apply]; positivity
  refine (coversLines_of_axes x.even.rational f g fun b _ => ?_).hull_eq l
  have r := x.mul (.prod (fun i => g i (b i)) .univ)
  exact r.isLine fun _ => r.hull_eq_vol

theorem Growth.exists_compatible (h : ∀ l : ℕ, 0 < l → ∃ V E, 𝓕.Even V ((l : ℝ)⁻¹ • b) ∧ 𝓕.Even E 0 ∧ ∀ᶠ n in 𝓕.𝒰, V n ^ l * E n * F n = X n) :
    ∃ P, HasRoots 𝓕 P b ∧ ∀ᶠ n in 𝓕.𝒰, (P * F) n = X n := by
  choose V E v z e using fun m : ℕ => h m ! m.factorial_pos
  have r (l : ℕ+) : ∀ᶠ m in atTop, 𝓕.Even (V m ^ (m ! / l)) ((l : ℝ)⁻¹ • b) ∧ 𝓕.Even (V m ^ (m ! % l) * E m) 0 := by
    filter_upwards [eventually_ge_atTop (l : ℕ)] with m le
    have d := Nat.dvd_factorial l.pos le
    refine ⟨?_, by simpa [Nat.mod_eq_zero_of_dvd d] using z m⟩
    convert (v m).pow (m ! / l) using 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_div_charZero d]
    congr 1; field_simp
  obtain ⟨k, e, r⟩ := ((slow_of_eventually (.of_forall e)).and (eventually_countable_forall.2 fun l =>
    (even_slow_diagonal ((r l).mono fun _ h => h.1)).and (even_slow_diagonal ((r l).mono fun _ h => h.2)))).exists
  refine ⟨fun n => V (k n) n ^ (k n)! * E (k n) n, fun l p => ⟨_, _, (r ⟨l, p⟩).1, (r ⟨l, p⟩).2, funext fun n => ?_⟩, e⟩
  simp [← mul_assoc, ← pow_mul, ← pow_add, Nat.div_add_mod']

end Maass.Varieties
