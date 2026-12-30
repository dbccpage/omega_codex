import Gln.GaussianModel.MaassForms.Variety.Roof.ShortCut

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Real

variable (ι : Type) [Fintype ι] [Nonempty ι] {v ε κ δ η : ℝ}

local notation "d" => Fintype.card ι
local notation "K" => cutConst (Fintype.card ι)

theorem eventually_loss (C : ℝ) (k0 : 0 < κ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ m : ℕ, 1 < m ∧ m * s ≤ κ ∧
    ∀ {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω ι} {ξ η : 𝓕.Cl}, Below C ξ → Below s η →
      (m : ℝ)⁻¹ * power (ξ + (m : ℝ) • η) < power ξ - (power ξ - (d * along ξ η + κ * s)) * exp (-(m : ℝ)⁻¹) := by
  have b0 := bound_pos (ι := ι) C
  obtain ⟨e, e0, e1, ek, small⟩ : ∃ e > (0 : ℝ), e < 1 ∧ e < κ ∧ e * bound ι C * (1 + d + d ^ 2) < κ / 2 :=
    exists_small ((small_lt one_pos).and ((small_lt k0).and (small_lt (by simpa))))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < e ^ 3 / 4 by positivity)] with s ⟨s0, s1⟩
  have lo := (div_lt_iff₀ s0).1 (Nat.lt_floor_add_one (e / s))
  have hi := (le_div_iff₀ s0).1 (Nat.floor_le (div_pos e0 s0).le)
  generalize ⌊e / s⌋₊ = m at lo hi
  have cube := pow_le_of_le_one e0.le e1.le three_ne_zero
  have m2 : (2 : ℝ) ≤ m := le_of_mul_le_mul_right (by linarith) s0
  refine ⟨m, Nat.ofNat_le_cast.1 m2, by linarith, fun {I Ω _ _ 𝓕 ξ η} x y => ?_⟩
  have t0 : 0 < (m : ℝ)⁻¹ := by positivity
  have a : (m : ℝ)⁻¹ * power (ξ + (m : ℝ) • η) ≤ (m : ℝ)⁻¹ * power ξ + d * (along ξ η + d * e * (s * bound ι C)) := by
    grw [sub_le_iff_le_add'.1 (power_add_mem x.nef (y.nef.smul m.cast_nonneg)).2, map_smul, smul_eq_mul,
      x.along_add_le ((y.smul m.cast_nonneg).mono hi) y e0 e1.le s0]
    exact le_of_eq (by field_simp)
  have te : (m : ℝ)⁻¹ * e ≤ 2 * s := (inv_mul_le_iff₀ (by positivity)).2 (by linarith)
  generalize (m : ℝ)⁻¹ = τ at *
  have t2 : τ ≤ e ^ 2 / 2 := le_of_mul_le_mul_right (by linarith) e0
  have t1 : τ ≤ e / 2 := by nlinarith
  have sq : τ ^ 2 ≤ e * s := by linear_combination τ * t2 + e / 2 * te
  have up := le_of_abs_le (abs_exp_sub_one_sub_id_le (x := -τ) (abs_le.2 ⟨by linarith, by linarith⟩))
  have p0 := power_nonneg x.nef
  have a0 := along_nonneg x.nef y.nef
  linear_combination a + power ξ * up + (d * along ξ η + κ * s) * add_one_le_exp (-τ) + mul_le_mul x.power_le sq (sq_nonneg _) b0.le +
    (d : ℝ) * mul_le_mul (x.along_le y s0) (show τ ≤ e by linarith) t0.le (by positivity) + κ * s * (t1 + e1 / 2) + s * small

theorem exists_box_precedes (C : ℝ) (v0 : 0 < v) : ∃ η > 0,
    ∀ {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω ι} {X W},
      𝓕.Rational X → (∀ i, 𝓕.deg X i ≤ C) → v ≤ power (𝓕.cls X) → 𝓕.Box W (fun _ => η) → 𝓕.Precedes W X := by
  have b0 := bound_pos (ι := ι) C
  have c0 := cutConst_nonneg d
  obtain ⟨q, big⟩ := exists_nat_gt (36 * K + 2)
  obtain ⟨κ, k0, small⟩ : ∃ κ > 0, 3 * q * κ * (d * bound ι C + κ) < v := exists_small (small_lt (by simpa))
  obtain ⟨s, s0, m, m1, ms, loss⟩ := exists_small (eventually_loss ι C k0)
  refine ⟨s / 2, half_pos s0, fun {I Ω _ _ 𝓕 X W} x c p w => .cancel (precedes_iff.2 fun ε e => ?_) w.even.rational x w⟩
  filter_upwards [lifts x, w.slow, lift_power (𝓕.cls X)] with k x w eq
  rw [← eq, ← x.cls] at p
  rw [bundle_def] at w
  rw [map_mul, map_mul]
  have y := (w.mul w).even
  have l (i) : (𝓕.scale k).deg (bundle k W * bundle k W) i ≤ s := by simp [y.deg_eq]
  have bx := below_cls x.rational (x.deg ▸ c)
  have bw := below_cls y.rational l
  have r0 : 0 < q * m := Nat.mul_pos (Nat.cast_pos (α := ℝ).1 (by linarith)) (by omega)
  have a0 := along_nonneg bx.nef bw.nef
  replace loss := loss bx bw
  replace l' := bx.along_le bw s0
  generalize along ((𝓕.scale k).cls (bundle k X)) _ = A at a0 loss l'
  have few : 3 * (q * m : ℕ) * (d * A + κ * s) < v := lt_of_le_of_lt (by
    grw [l']; push_cast; linear_combination 3 * q * (d * bound ι C + κ) * ms) small
  have r1 : (1 : ℝ) ≤ (q * m : ℕ) := by exact_mod_cast r0
  exact (surplus_of_powers (v := 0) (γ := 0) (η := 0) x.rational y.rational w m1 r0 (half_pos s0) l
    (by push_cast; linear_combination m * s / 2 * (big + 36 * c0))
    (by push_cast; linear_combination m * s ^ 2 / 4 * (big + two_pos (α := ℝ))) e (by positivity)
    ((le_mul_of_one_le_left (by positivity) (by linarith)).trans_lt (few.trans_le p)) le_rfl loss Box.one x.rational
    (by simpa using .refl x.even.over) (.inl ⟨le_rfl, few.trans_le p⟩)).reaches y.over

variable {ι} in
theorem exists_factor {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω ι} {B X} {q : ℕ}
    (h : 𝓕.Precedes (B ^ (q + 1)) X) (b : 𝓕.Rational B) (x : 𝓕.Rational X) (e : 0 < δ) : ∃ᶠ k in 𝓕.slow, ∃ U, (𝓕.scale k).Rational U ∧
      (𝓕.scale k).cls U = (q / (q + 1) : ℝ) • (𝓕.scale k).cls (bundle k X) ∧ (𝓕.scale k).Roof δ (bundle k B * U) (bundle k X) := by
  refine frequently_scale (fun 𝓖 k => ∃ U, 𝓖.Rational U ∧ 𝓖.cls U = (q / (q + 1) : ℝ) • 𝓖.cls (bundle k X) ∧ 𝓖.Roof δ (bundle k B * U) (bundle k X))
    (((h.mul_right x (x.pow q)).frequently (ε := (q + 1 : ℕ) * δ) (by positivity)).mp ?_)
  filter_upwards [lifts x, lifts b] with k x b ⟨R, r, i, j, c⟩
  rw [bundle_def] at i j c
  rw [← pow_succ', map_pow] at j c
  rw [map_mul, map_pow, map_pow] at i
  replace x := x.rational
  rw [cls_pow x, mul_smul, ← smul_add, ← inv_smul_le_iff_of_pos (by positivity)] at c
  have t := tendsto_smul_slow (𝓕.scale k) q.add_one_pos
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [roots r q.add_one_pos, roots (x.pow q) q.add_one_pos, i.slow ((b.even.over.pow _).mul (x.over.pow q)) r.over, j.slow (x.over.pow _) r.over,
    t.eventually ((lifts x).and ((up_mono c).and (lift_rulings (𝓕.scale k))))] with l r u i j ⟨y, c, o⟩
  simp only [bundle_mul]
  refine ⟨_, u.1.rational, by rw [u.2, y.cls, cls_pow x, map_smul, smul_smul, inv_mul_eq_div, Nat.cast_succ], _, r.1.rational, ?_, ?_,
    by simpa only [r.2, y.cls, map_add, map_smul, o] using c⟩
  · rwa [bundle_smul, ← map_pow (bundle l), ← map_mul]
  · rwa [bundle_smul, ← map_pow]

def Subtracts (C v ε s : ℝ) : Prop := ∀ {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω ι} {X Y},
  𝓕.Rational X → 𝓕.Rational Y → Below C (𝓕.cls X) → v ≤ power (𝓕.cls X) → Below s (𝓕.cls Y) →
    HasResidualClass 𝓕 (ε * s) X Y (power (𝓕.cls X) - d * along (𝓕.cls X) (𝓕.cls Y) - ε * s)

theorem eventually_subtracts (C : ℝ) (v0 : 0 < v) (pos : 0 < ε) : ∀ᶠ s in 𝓝[>] 0, Subtracts ι C v ε s := by
  have b0 := bound_pos (ι := ι) C
  have c0 := cutConst_nonneg d
  obtain ⟨η, n0, factor⟩ := exists_box_precedes ι C v0
  obtain ⟨e, e0, e1, e2, e3⟩ : ∃ e > (0 : ℝ), e < 1 ∧ 3 * e < ε ∧ e * (3 * d * bound ι C + 2) < ε :=
    exists_small ((small_lt one_pos).and ((small_lt (by simpa)).and (small_lt (by simpa))))
  obtain ⟨γ, g0, g1, near⟩ : ∃ γ > (0 : ℝ), γ < 1 ∧ 1 < (1 + e) * (1 - γ) ^ d := exists_small ((small_lt one_pos).and (small_lt (by simpa)))
  obtain ⟨q, hq⟩ := ((tendsto_natCast_div_add_atTop (1 : ℝ)).eventually_const_lt (sub_lt_self 1 g0)).exists
  obtain ⟨β, β0, rfl⟩ : ∃ β > 0, (q + 1 : ℕ) * β = η := ⟨_, by positivity, mul_div_cancel₀ η (by positivity)⟩
  obtain ⟨κ, k0, k1, k2, k3, k4⟩ : ∃ κ > 0, κ < e ∧ κ < β ∧ 9 * K * κ < e ∧ 6 * K * κ < e * β ^ 2 :=
    exists_small ((small_lt e0).and ((small_lt β0).and ((small_lt (by simpa)).and (small_lt (by rw [mul_zero]; positivity)))))
  filter_upwards [eventually_loss ι C k0, Ioo_mem_nhdsGT one_pos, show ∀ᶠ s in 𝓝[>] 0, d * (s * bound ι C) + κ * s < v from small_lt (by simpa)]
    with s ⟨m, m1, ms, loss⟩ ⟨s0, s1⟩ few
  have es := mul_pos e0 s0
  have lo := (div_le_iff₀ es).1 (Nat.le_ceil (1 / (e * s)))
  have hi := (lt_div_iff₀ es).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (one_div_pos.2 es).le))
  have r0 := Nat.ceil_pos.2 (one_div_pos.2 es)
  generalize ⌈1 / (e * s)⌉₊ = r at lo hi r0
  replace hi : r * (e * s) ≤ 2 := by nlinarith only [hi, e1, s1, s0]
  intro I Ω _ _ 𝓕 X Y x y bx p bY
  obtain ⟨B, box⟩ := 𝓕.exists_box fun _ => β0.le
  have p0 := v0.trans_le p
  have a0 := along_nonneg bx.nef bY.nef
  have a1 := bx.along_le bY s0
  have g2 := sub_pos.2 g1
  obtain ⟨δ, d0, d1, loss⟩ := exists_small ((small_lt (f := id) (g := fun _ => _) es).and (small_lt (g := fun _ => _)
    (lt_of_eq_of_lt (by simp) (loss bx bY)) ((continuous_power (𝓕.cls X + (m : ℝ) • 𝓕.cls Y) 𝓕.rulings).const_mul (m : ℝ)⁻¹)))
  refine .of_frequently ((exists_factor (factor x (fun i => degree_cls x i ▸ bx.le i) p (box_pow box _)) box.even.rational x d0).mp ?_)
  filter_upwards [lifts x, lifts y, box.slow, lift_rulings 𝓕, lift_power (𝓕.cls X), lift_power (𝓕.cls X + (m : ℝ) • 𝓕.cls Y + δ • 𝓕.rulings)]
    with k x' y' box o u₁ u₂ ⟨U, u, cu, R, rat, i, j, c⟩
  obtain ⟨W, w⟩ := (𝓕.scale k).exists_box fun _ => es.le
  have rw := rat.mul w.even.rational
  refine (HasResidualClass.trans (ε := e * s) ?_ ((roof_mul_of_cls_le_smul_rulings rat w.even.rational (cls_box w).le).trans ⟨R, rat, .refl rat.over, j, c⟩ rw rat x'.rational)
    y'.rational rw x'.rational).mono (by dsimp at d1; linear_combination s * e2 + d1) le_rfl
  rw [← x'.cls] at u₁
  refine surplus_of_powers (γ := 1 - γ) rat y'.rational w m1 r0 es (fun i => by rw [y'.deg, ← degree_cls y]; exact bY.le i) (by linarith)
    (by linear_combination 9 * K * s * ms + s * k3 + e * s * lo) es (by positivity) (by grw [a1, ← p]; exact few)
    (u₁.ge.trans (power_mono (.cls _) (.cls _) (j.cls_le x'.even.over rat))) (lt_of_le_of_lt ?_ loss) box u i
    (.inr ⟨⟨β0, by linarith, lt_of_mul_lt_mul_left ?_ e0.le, g2, by linarith⟩, by rw [cu, power_smul, u₁]; gcongr, ?_⟩)
  · rw [← u₂, map_add, map_add, map_smul, map_smul, o, ← x'.cls, ← y'.cls]
    have n := (Nef.cls (𝓕 := 𝓕.scale k) (bundle k Y)).smul m.cast_nonneg
    gcongr _ * ?_
    exact power_mono (.add (.cls _) n) (.add (.add (.cls _) n) (.smul d0.le (by simp))) (by grw [c, add_right_comm])
  · linear_combination 3 * K * mul_le_mul hi ms (by positivity) zero_le_two + k4
  · have a : 2 * d * power (𝓕.cls X) / r ≤ 2 * d * bound ι C * (e * s) := by
      grw [bx.power_le, div_le_iff₀ (by positivity)]; linear_combination 2 * d * bound ι C * lo
    have b : (d * along (𝓕.cls X) (𝓕.cls Y) + κ * s) / (1 - γ) ^ d ≤ (d * along (𝓕.cls X) (𝓕.cls Y) + κ * s) * (1 + e) := by
      rw [div_le_iff₀ (by positivity), mul_assoc]; exact le_mul_of_one_le_right (by positivity) near.le
    linear_combination a + b + d * e * a1 + κ * s * e1 + 2 * s * k1 + s * e3

end Maass.Roofs
