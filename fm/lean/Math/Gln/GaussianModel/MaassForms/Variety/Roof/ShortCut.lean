import Gln.GaussianModel.MaassForms.Variety.Roof.RoofOfCut
import Gln.GaussianModel.MaassForms.Variety.Roof.ResidualClass
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Real
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {Y R B U V W G H : ∀ n, Sys (Ω n)} {j : I → ℕ} {a b : ι → ℝ} {τ σ s δ ω η u v c c' D θ γ Λ : ℝ} {m r : ℕ}

local notation "d" => Fintype.card ι
local notation "K" => cutConst (Fintype.card ι)

theorem hull_mul_zero (x : 𝓕.Over R) (z : 𝓕.Even B 0) (l : 0 ≤ Λ) : 𝓕.hull (R * B) Λ = 𝓕.hull R Λ := by
  classical rw [← hullOver_univ x l, ← hullOver_univ (x.mul z.over) l, hullOver_mul_eq x z.rational (by simp [z.deg_eq]) l]

theorem share_nonneg (g : 𝓕.IsCut V j σ G R) : 0 ≤ σ := ge_of_tendsto' g.share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)

theorem hull_le_of_cuts (g : 𝓕.IsCut V j σ G R) (h : 𝓕.IsCut V j s H R) (p : 0 < σ) (l : σ ≤ s)
    (sub : ∀ᶠ n in 𝓕.𝒰, (G n).IsSub (𝓕.const n) (H n)) (z : 0 ≤ Λ) : σ * 𝓕.hull G Λ ≤ s * 𝓕.hull H Λ := by
  classical
  have q := p.trans_le l
  have := hullOver_tail (s := .univ) (h.over_left q) sub ((g.share.div h.share q.ne').congr'
    (Eventually.mono g.over fun n x => div_div_div_cancel_right₀ x.pos.ne' ..)) le_rfl z
  rwa [hullOver_zero (g.over_left p), hullOver_zero (h.over_left q), hullOver_univ (g.over_left p) z, hullOver_univ (h.over_left q) z, sub_zero, sub_zero,
    div_mul_eq_mul_div, div_le_iff₀' q] at this

theorem exists_pad_cut (x : 𝓕.Even R b) (y : 𝓕.Even V a) (t : 𝓕.Timed V j τ) (t0 : 0 < τ) (u0 : 0 ≤ u) (h : ∀ Λ, 0 ≤ Λ → 𝓕.hull (R * V) Λ ≤ c)
    (l : τ * c < c') (e : 0 < δ) : ∃ T w σ G, 𝓕.Even T w ∧ 𝓕.cls T ≤ δ • 𝓕.rulings ∧ 𝓕.IsCut V j σ G (R * T) ∧ 𝓕.hull R u ≤ σ * 𝓕.hull G u + c' := by
  classical
  obtain ⟨Λ, z, flat⟩ := ((eventually_ge_atTop 0).and ((x.mul y).bounded.late .univ)).exists
  obtain ⟨T, flat, thin, few⟩ := (flat.and ((eventually_width_le_of_mem .univ e).and (((tendsto_hullOver .univ (x.mul y).over z).const_mul τ).eventually_lt_const
    (lt_of_le_of_lt (by grw [hullOver_univ (x.mul y).over z, h Λ z]) l)))).exists
  rw [Pad.unit_univ, ← mul_assoc T.sys] at flat few
  obtain ⟨σ, G, g, co⟩ := t.exists_cut (T.over.mul x.over) T.κ_pos z (lt_add_one Λ) (flat _ (by simp)).le
  refine ⟨T.sys, _, σ, G, T.even, ?_, mul_comm R _ ▸ g, T.isPad.hull_le_sub x.over u0 (g.isSub.and (co c' few)) g.share⟩
  rw [T.box.cls_eq, rulings, Finset.smul_sum]
  exact Finset.sum_le_sum fun i m => smul_le_smul_of_nonneg_right (thin i m) (nef_ruling _ i).nonneg

theorem le_of_cut (g : 𝓕.IsCut V j σ G R) (t : 𝓕.Timed V j τ) (z : 0 ≤ Λ) (p : 0 < c) (h : c * exp (-τ) ≤ σ * 𝓕.hull G Λ) :
    0 < σ ∧ c * exp (-τ) ≤ σ * Λ ∧ c ≤ 𝓕.hull G Λ := by
  have s : 0 < σ := (share_nonneg g).lt_of_ne' (left_ne_zero_of_mul ((mul_pos p (exp_pos _)).trans_le h).ne')
  refine ⟨s, h.trans (by grw [price_hull_le_parameter₂ (g.over_left s) z]), le_of_mul_le_mul_right (h.trans ?_) (exp_pos (-τ))⟩
  exact (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (g.share_le t) (hull_nonneg (g.over_left s) z))

theorem exists_chord {n : ℕ} (n0 : n ≠ 0) (g0 : 0 < γ) (g1 : γ < 1) : ∃ p q, 0 ≤ p ∧ 0 ≤ q ∧ p * γ ^ n + q = 1 ∧ n * q * γ ^ n ≤ 1 ∧
    ∀ x, 0 ≤ x → p * min (x ^ n) (γ ^ n) + q * min (x ^ n) 1 ≤ x := by
  have le := pow_le_of_le_one g0.le g1.le n0
  have pos := pow_pos g0 n
  obtain ⟨q, q0, hq⟩ : ∃ q, 0 ≤ q ∧ q * (1 - γ ^ n) = 1 - γ := ⟨_, div_nonneg (by linarith) (by linarith), div_mul_cancel₀ (1 - γ) (by linarith)⟩
  obtain ⟨p, p0, hp⟩ : ∃ p, 0 ≤ p ∧ p * γ ^ n = 1 - q := ⟨_, div_nonneg (by nlinarith) pos.le, div_mul_cancel₀ (1 - q) pos.ne'⟩
  refine ⟨p, q, p0, q0, by linarith, ?_, fun x z => ?_⟩
  · have a := Finset.card_nsmul_le_sum (.range n) (γ ^ ·) (γ ^ n) fun i h => pow_le_pow_of_le_one g0.le g1.le (Finset.mem_range_le h)
    rw [← geom_sum_mul_neg, ← mul_assoc, mul_eq_right₀ (by linarith)] at hq
    simp only [Finset.card_range, nsmul_eq_mul] at a
    nlinarith
  obtain l | l := le_or_gt x γ
  · have a := pow_le_pow_left₀ z l n
    rw [min_eq_left a, min_eq_left (by linarith)]
    have b := pow_le_of_le_one (div_nonneg z g0.le) ((div_le_one g0).2 l) n0
    rw [div_pow, div_le_div_iff₀ pos g0] at b
    exact le_of_mul_le_mul_right (by linear_combination b + x ^ n * (hp - hq)) pos
  rw [min_eq_right (pow_le_pow_left₀ g0.le l.le n)]
  obtain o | o := lt_or_ge x 1
  · have := mul_le_mul_of_nonneg_left ((convexOn_pow n).secant_mono_aux1 (Set.mem_Ici.2 g0.le) (Set.mem_Ici.2 zero_le_one) l o) q0
    rw [min_eq_left (pow_le_one₀ z o.le), hp]
    rw [one_pow] at this
    exact le_of_mul_le_mul_right (by linear_combination this + (x - 1) * hq) (sub_pos.2 g1)
  · rw [min_eq_right (one_le_pow₀ o)]; linarith

variable [Nonempty ι]

theorem le_vol_of_hulls (g : 𝓕.Rational G) (u0 : 0 < u) (g0 : 0 < γ) (g1 : γ < 1) (t0 : 0 ≤ θ) (d0 : 0 ≤ D) (hi : u - D ≤ 𝓕.hull G u)
    (lo : (1 - θ) * (γ ^ d * u) ≤ 𝓕.hull G (γ ^ d * u)) : u - d * θ * u - D / γ ^ d ≤ 𝓕.vol (𝓕.cls G) := by
  obtain ⟨p, q, p0, q0, sum, slope, line⟩ := exists_chord (Fintype.card_ne_zero (α := ι)) g0 g1
  obtain ⟨ρ, r0, e⟩ : ∃ ρ > 0, ρ ^ d = u := ⟨_, by positivity, rpow_inv_natCast_pow u0.le Fintype.card_ne_zero⟩
  have h := bogomolov (s := .univ) (c := ![ρ * p / u, ρ * q / u]) (Λ := ![γ ^ d * u, u]) g
    (fun i _ => by fin_cases i <;> constructor <;> dsimp <;> positivity) fun x z => by
      have := line (x / ρ) (by positivity)
      rw [div_pow, e, le_div_iff₀ r0] at this
      refine le_of_eq_of_le ?_ this
      rw [← div_self u0.ne', min_div_div_right u0.le]
      conv_rhs => rw [← mul_div_cancel_right₀ (γ ^ d) u0.ne', min_div_div_right u0.le]
      simp; ring
  have a := hull_nonneg g.over u0.le
  have b := hull_nonneg g.over (show 0 ≤ γ ^ d * u by positivity)
  rw [volume_eq_vol (.cls G), show ∑ i, ![ρ * p / u, ρ * q / u] i * 𝓕.hull G (![γ ^ d * u, u] i) =
    ρ * ((p * 𝓕.hull G (γ ^ d * u) + q * 𝓕.hull G u) / u) by simp; ring, mul_pow, e] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (by positivity)) d) u0.le).trans h)
  have : d * q * D ≤ D / γ ^ d := by rw [le_div_iff₀ (by positivity)]; nlinarith
  grw [← this, ← lo, ← hi]
  calc _ ≤ u - d * θ * u - d * q * D + d * θ * u * q := le_add_of_nonneg_right (by positivity)
    _ = _ := by rw [eq_sub_of_add_eq' sum]; field_simp; ring

theorem surplus_of_hulls (x : 𝓕.Even R b) (y : 𝓕.Even Y a) (w : 𝓕.Box W fun _ => ω) (m1 : 1 < m) (r0 : 0 < r) (w0 : 0 < ω) (l : ∀ i, a i ≤ s)
    (wide : m * s ≤ r * ω) (small : 9 * K * m * s ^ 2 < r * ω ^ 2) (e : 0 < δ) (d0 : 0 ≤ D) (du : D < u) (full : u ≤ 𝓕.hull R u)
    (few : ∀ Λ, 0 ≤ Λ → 𝓕.hull (R * Y ^ m) Λ ≤ c) (loss : (m : ℝ)⁻¹ * c < u - (u - D) * exp (-(m : ℝ)⁻¹))
    (h : v ≤ 0 ∧ 3 * r * D < u ∨ (0 < η ∧ m * s ≤ η ∧ 3 * r * K * m * s ^ 2 < η ^ 2 ∧ 0 < γ ∧ γ < 1) ∧ (𝓕.Box B fun _ => η) ∧ 𝓕.Over U ∧
      𝓕.Incl (B * U) R ∧ γ ^ d * u ≤ 𝓕.hull U (γ ^ d * u) ∧ v ≤ (d)! * (u - 2 * d * u / r - D / γ ^ d)) : HasResidualClass 𝓕 δ (R * W) Y v := by
  obtain ⟨Z, z, thin⟩ := 𝓕.exists_thin
  have y' : 𝓕.Even (Y * Z) a := by simpa using y.mul z
  have u0 := d0.trans_lt du
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast r0
  have t0 : 0 < (m : ℝ)⁻¹ := by positivity
  obtain ⟨j, t⟩ := exists_timed (y'.over.pow m) (by rw [← pow_sub_one_mul (by omega), ← mul_assoc]; exact thin _) t0.le
  have start {O} (o : 𝓕.Box O 0) : ∃ T w σ G, 𝓕.Even T w ∧ 𝓕.cls T ≤ (δ / 2) • 𝓕.rulings ∧ 𝓕.IsCut ((Y * Z) ^ m) j σ G (R * O * T) ∧
      (u - D) * exp (-(m : ℝ)⁻¹) ≤ σ * 𝓕.hull G u := by
    obtain ⟨T, w, σ, G, a, b, c, h⟩ := exists_pad_cut (x.mul o.even) (even_pow y' m) t t0 u0.le (fun Λ l => by
      rw [mul_pow, mul_mul_mul_comm, hull_mul_zero (x.over.mul (y.over.pow m)) (by convert o.even.mul (even_pow z m); ext; simp) l]; exact few Λ l) loss (half_pos e)
    rw [hull_mul_zero x.over o.even u0.le] at h
    exact ⟨T, w, σ, G, a, b, c, by linarith⟩
  suffices ∃ O T w σ G, 𝓕.Box O 0 ∧ 𝓕.Even T w ∧ 𝓕.cls T ≤ (δ / 2) • 𝓕.rulings ∧ 𝓕.IsCut ((Y * Z) ^ m) j σ G (R * O * T) ∧
      (1 - (3 * r : ℝ)⁻¹) * exp (-(m : ℝ)⁻¹) < σ ∧ v ≤ (1 - (r : ℝ)⁻¹) ^ d * power (𝓕.cls G) by
    obtain ⟨O, T, _, σ, G, o, p, c, g, first, big⟩ := this
    have nef := (Nef.cls (𝓕 := 𝓕) G).smul (sub_nonneg.2 (inv_le_one_of_one_le₀ r1))
    have x' := (x.mul w.even).rational
    have o' := (o.even.mul p).rational
    refine (HasResidualClass.trans (ε := δ / 2) (v := v) ?_ (roof_mul_of_cls_le_smul_rulings x' o' (δ := δ / 2) (by rwa [cls_mul o.even.rational p.rational, cls_base o, zero_add]))
      y.rational (x'.mul o') x').mono (add_halves δ).le le_rfl
    refine Eventually.frequently ?_
    filter_upwards [roof_of_cut g t ((x.mul o.even).mul p) y' w m1 r0 w0 l first wide small (half_pos e), nef.up,
      lift_power ((1 - (r : ℝ)⁻¹) • 𝓕.cls G)] with k ⟨S, s, roof, le⟩ nef eq
    rw [map_mul _ Y, mul_right_comm (bundle k Y), mul_assoc R, mul_right_comm R] at roof
    exact ⟨S, s, roof.of_mul_left ((y.over.pows k).mul s.over) (z.over.pows k), by grw [← power_mono nef (.cls S) le, eq, power_smul, big]⟩
  have k0 := sub_nonneg.2 (inv_le_one_of_one_le₀ r1)
  obtain ⟨v0, h⟩ | ⟨⟨n0, fit, h, g0, g1⟩, box, ou, incl, big, hv⟩ := h
  · obtain ⟨T, w, σ, G, p, c, g, hi⟩ := start .one
    refine ⟨1, T, w, σ, G, .one, p, c, g, lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ (le_of_cut g t u0.le (sub_pos.2 du) hi).2.1) u0.le,
      v0.trans (mul_nonneg (by positivity) (power_nonneg (.cls G)))⟩
    rw [← lt_inv_mul_iff₀ (by positivity)] at h
    rw [mul_right_comm]; gcongr ?_ * _; linarith
  obtain ⟨O, o, cuts⟩ := exists_base_cuts (α := m * s) box n0 (even_pow y' m) fun i => by grw [l i]
  obtain ⟨T, w, σ, G, p, c, g, hi⟩ := start o
  obtain ⟨σ', G', le, g'⟩ := cuts t one_pos (by simpa)
  have t1 : 0 < 1 - (3 * r : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))
  replace le : (1 - (3 * r : ℝ)⁻¹) * exp (-(m : ℝ)⁻¹) < σ' := lt_of_lt_of_le (by gcongr (1 - ?_) * _; rw [Nat.cast_one]; field_simp; linarith) le
  have s0 : 0 < σ' := lt_trans (by positivity) le
  rw [Nat.floor_eq_zero.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast m1)), pow_zero, pow_one, mul_one] at g'
  obtain ⟨H, h', i⟩ := (g'.mul_right (ou.mul p.over)).incl t (Y := R * O * T)
    (by convert incl.mul_right (o.even.over.mul p.over) using 1 <;> ac_rfl) g.over
  obtain ⟨s, S, cut, l₁, l₂, sub⟩ := g.sup h'
  have v0 : 0 < γ ^ d * u := by positivity
  have rest := (g'.over_left s0).mul p.over
  replace big := big.trans ((((mul_left_comm G' U T ▸ i s0).covers (ou.mul rest) (h'.over_left s0)).trans (covers_mul ou rest)).hull_le (h'.over_left s0) ou v0.le)
  have vol := le_vol_of_hulls (θ := (3 * r : ℝ)⁻¹) (cut.rational (s0.trans_le l₂) ((x.mul o.even).mul p).rational) u0 g0 g1 (by positivity) d0
    (le_of_cut cut t u0.le (sub_pos.2 du) (hi.trans (hull_le_of_cuts g cut (le_of_cut g t u0.le (sub_pos.2 du) hi).1 l₁ (sub.mono fun _ => And.left) u0.le))).2.2
    (le_of_cut cut t v0.le (by positivity) (le_trans (by rw [mul_right_comm]; gcongr) (hull_le_of_cuts h' cut s0 l₂ (sub.mono fun _ => And.right) v0.le))).2.2
  refine ⟨O, T, w, s, S, o, p, c, cut, le.trans_le l₂, hv.trans ?_⟩
  rw [power_eq, mul_left_comm _ ((d)! : ℝ)]
  gcongr _ * ?_
  have a := one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans k0) d
  have b : (1 - (r : ℝ)⁻¹) ^ d ≤ 1 := pow_le_one₀ k0 (by simp)
  have f : d * (3 * r : ℝ)⁻¹ * u ≤ d * (r : ℝ)⁻¹ * u := by gcongr; linarith
  have q : 0 ≤ d * (3 * r : ℝ)⁻¹ * u + D / γ ^ d := by positivity
  linear_combination u * a + mul_le_mul_of_nonneg_right b q + f + mul_le_mul_of_nonneg_left vol (pow_nonneg k0 d)

theorem lift_hull (x : 𝓕.Rational R) : ∀ᶠ k in 𝓕.slow, ∀ Λ, 0 ≤ Λ → (𝓕.scale k).hull (bundle k R) Λ = min (power (𝓕.cls R) / (d)!) Λ := by
  rw [power_eq, mul_div_cancel_left₀ _ (by positivity), ← volume_eq_vol (.cls R)]; exact hull_slow x

theorem surplus_of_powers (x : 𝓕.Rational R) (y : 𝓕.Rational Y) (w : 𝓕.Box W fun _ => ω) (m1 : 1 < m) (r0 : 0 < r) (w0 : 0 < ω) (l : ∀ i, 𝓕.deg Y i ≤ s)
    (wide : m * s ≤ r * ω) (small : 9 * K * m * s ^ 2 < r * ω ^ 2) (e : 0 < δ) (d0 : 0 ≤ D) (du : D < u) (full : u ≤ power (𝓕.cls R))
    (loss : (m : ℝ)⁻¹ * power (𝓕.cls R + (m : ℝ) • 𝓕.cls Y) < u - (u - D) * exp (-(m : ℝ)⁻¹))
    (box : 𝓕.Box B fun _ => η) (o : 𝓕.Rational U) (incl : 𝓕.Incl (B * U) R)
    (h : v ≤ 0 ∧ 3 * r * D < u ∨ (0 < η ∧ m * s ≤ η ∧ 3 * r * K * m * s ^ 2 < η ^ 2 ∧ 0 < γ ∧ γ < 1) ∧ γ ^ d * u ≤ power (𝓕.cls U) ∧
      v ≤ u - 2 * d * u / r - D / γ ^ d) : HasResidualClass 𝓕 δ (R * W) Y v := by
  refine .of_frequently (Eventually.frequently ?_)
  have u0 := d0.trans_lt du
  have f0 : (0 : ℝ) < (d)! := by positivity
  rw [← cls_pow y, ← cls_mul x (y.pow m)] at loss
  filter_upwards [lifts x, lifts y, w.slow, box.slow, incl.slow (box.even.over.mul o.over) x.over, lift_hull x, lift_hull o, lift_hull (x.mul (y.pow m))]
    with k x y w box incl hx hu hy
  rw [bundle_def, map_mul] at incl
  rw [map_mul]
  refine surplus_of_hulls (u := u / (d)!) (D := D / (d)!) (γ := γ) x.even y.even w m1 r0 w0 l wide small e (by positivity) (by gcongr)
    (by rw [hx _ (by positivity)]; exact le_min (by gcongr) le_rfl) (fun Λ z => by rw [← map_pow, ← map_mul, hy Λ z]; exact min_le_left ..)
    (by convert div_lt_div_of_pos_right loss f0 using 1 <;> ring)
    (h.imp (And.imp_right fun h => by rw [← mul_div_assoc]; gcongr) fun ⟨h, a, b⟩ => ⟨h, box, o.over.pows k, incl, ?_, b.trans_eq (by field_simp)⟩)
  have := h.2.2.2.1
  rw [bundle_def, hu _ (by positivity)]
  exact le_min (by rw [← mul_div_assoc]; gcongr) le_rfl

end
end Maass.Roofs
