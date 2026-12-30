import Gln.GaussianModel.RankTwo.TameSystems.Basic

noncomputable section
namespace RankTwoForms.Heights.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set Varieties

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X V V' : ∀ n, Sys (Ω n)}
  {a a' b c : Fin 2 → ℝ} {κ : I → ℝ} {θ μ σ ζ Λ : ℝ}

theorem yomdin_hullIn (x : 𝓕.Even X b) (v : 𝓕.Even V a) (i) (p : ∀ n, 0 < κ n) (a0 : 0 < a i) (b0 : 0 < b i) (m : 0 < μ) (t0 : 0 < θ) (t1 : θ < 1 / 2)
    (full : (1 - θ ^ 2) * μ ≤ 𝓕.hullIn X κ μ) : ∃ Λ > 0, (1 - 4 * θ) * (μ * a i / b i) ≤ 𝓕.hullIn (X * V) κ Λ := by
  have c0 : 0 < (1 - θ) * μ := mul_pos (by linarith) m
  have s0 : 0 < 1 - 2 * θ := by linarith
  obtain ⟨K, k⟩ := Filter.skolem.1 (x.over.mono fun n o => Sys.exists_minimiser o.source (mul_pos c0 (p n)).le)
  have sub : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ (1 - 2 * θ) * (X n).rank ≤ (K n).rank := by
    filter_upwards [k, x.over, (tendsto_hullIn x.over p m.le).eventually_const_le (u := (1 - 2 * θ ^ 2) * μ) (by nlinarith [mul_pos (pow_pos t0 2) m])] with n k o h
    have u := k.2.2.2 _ (mul_pos m (p n)).le
    rw [le_div_iff₀ (p n)] at h
    rw [o.raw_eq_rank_mul_hull] at u
    refine ⟨k.1, le_of_mul_le_mul_left ?_ (mul_pos (mul_pos t0 m) (p n))⟩
    linarith [Sys.raw_le_mul_rank o.source (mul_pos c0 (p n)).le, mul_le_mul_of_nonneg_left h o.pos.le]
  have ⟨r, d⟩ := x.sub s0 sub
  obtain ⟨Λ, l, h⟩ := yomdin_one (ε := θ * (μ * a i / b i)) r v p c0 (tendsto_nhds_unique (tendsto_hullIn r.over p c0.le) (tendsto_const_nhds.congr' (by
    filter_upwards [k, r.over] with n k o
    rw [Sys.hull_eq_div, k.2.2.1 _ (mul_pos c0 (p n)).le le_rfl, mul_div_cancel_right₀ _ o.pos.ne', mul_div_cancel_right₀ _ (p n).ne']))) b0 (d i) (by positivity)
  have u := hullIn_sub_le (K := K * V) (x.mul v).over s0 (by
    filter_upwards [sub, v.over] with n h o
    exact ⟨h.1.mul_right o.source, by simpa only [Pi.mul_apply, Sys.rank_mul, ← mul_assoc] using mul_le_mul_of_nonneg_right h.2 o.pos.le⟩) p le_rfl l.le
  simp only [hullIn_zero, sub_zero] at u
  refine ⟨Λ, l, ?_⟩
  have : 0 ≤ θ ^ 2 * (μ * a i / b i) := by positivity
  linear_combination u + (1 - 2 * θ) * h + 4 * this

theorem hull_le_of_even (x : 𝓕.Even X b) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.hull X (b 0 * b 1) := by
  have e {Λ} (h : b 0 * b 1 ≤ Λ) := (Incl.refl x.over).hull_eq (Λ := Λ) x.over x (by simpa)
  obtain h | h := le_total Λ (b 0 * b 1)
  exacts [hull_mono x.over l h, by rw [e h, e le_rfl]]

theorem yomdin_step (x : 𝓕.Even X b) (v : 𝓕.Even V a) (i : Fin 2) (p : ∀ i, 0 < b i) (t0 : 0 < θ) (t1 : θ ≤ 1 / 6) (long : b i ≤ θ * a i)
    (thin : a i.rev ≤ θ * b i.rev) (full : (1 - θ ^ 2) * (b 0 * b 1) ≤ 𝓕.hull X (b 0 * b 1)) :
    (1 - 6 * θ) * ((b 0 + a 0) * (b 1 + a 1)) ≤ 𝓕.hull (X * V) ((b 0 + a 0) * (b 1 + a 1)) := by
  have y := x.mul v
  have a0 : 0 < a i := pos_of_mul_pos_right ((p i).trans_le long) t0.le
  have m := mul_pos (p 0) (p 1)
  obtain ⟨Λ, h, l⟩ := ((y.bounded.late .univ).and (eventually_ge_atTop 0)).exists
  have k : (1 - 4 * θ) * (b 0 * b 1 * a i / (0 + b i)) ≤ 𝓕.hullOver .univ (X * V) Λ := by
    refine le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := b 0 * b 1 * a i)).div ((tendsto_width_free (𝓕 := 𝓕) (Finset.mem_univ i)).add_const (b i))
      (by linarith [p i])).const_mul _) (tendsto_hullOver _ y.over l) (h.mono fun T h => ?_)
    obtain ⟨L, z, k⟩ := yomdin_hullIn (T.even.mul x) v i T.κ_pos a0 (add_pos (T.width_pos i) (p i)) m t0 (by linarith) (full.trans (T.isPad.hull_le x.over m.le))
    simp only [Pi.div_apply, Pi.add_apply] at k ⊢
    rw [← h _ (le_max_right L Λ), Pad.unit_univ, ← mul_assoc T.sys]
    exact k.trans (hullIn_mono ((T.even.mul x).mul v).over T.κ_pos z.le (le_max_left ..))
  rw [hullOver_univ y.over l, zero_add] at k
  refine le_trans ?_ (k.trans (by simpa only [Pi.add_apply] using hull_le_of_even y l))
  have e (b : Fin 2 → ℝ) : b 0 * b 1 = b i * b i.rev := by fin_cases i <;> simp [mul_comm]
  rw [e b, show (b 0 + a 0) * (b 1 + a 1) = (b i + a i) * (b i.rev + a i.rev) from e (b + a), mul_assoc (b i), mul_div_cancel_left₀ _ (p i).ne']
  have := p i.rev; have := v.nonneg i.rev
  calc _ ≤ (1 - 6 * θ) * ((θ * a i + a i) * (b i.rev + θ * b i.rev)) := by gcongr; linarith
    _ ≤ _ := by linarith [show 0 ≤ (11 * θ ^ 2 + 6 * θ ^ 3) * a i * b i.rev by positivity]

theorem hull_le_add_abs {Λ'} (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : 0 ≤ Λ') : 𝓕.hull X Λ' ≤ 𝓕.hull X Λ + |Λ' - Λ| := by
  obtain h | h := le_total Λ' Λ
  · linarith [hull_mono x l' h, abs_nonneg (Λ' - Λ)]
  rw [← hullOver_univ x l, ← hullOver_univ x l']
  linarith [hullOver_le_add (s := .univ) x l h, le_abs_self (Λ' - Λ)]

theorem full_of_seed (x : 𝓕.Even X b) (v : 𝓕.Even V a) (v' : 𝓕.Even V' a') (s0 : 0 < σ) (t0 : 0 < θ) (t1 : θ ≤ 1 / 100) (seed : ∀ i, b i ∈ Icc (θ ^ 2 * σ) (2 * θ ^ 2 * σ))
    (z : ζ ≤ θ ^ 4 * σ) (thin : a 1 ≤ ζ) (thin' : a' 0 ≤ ζ) (near : ∀ i, |b i + a i + a' i - c i| ≤ ζ) (big : ∀ i, σ ≤ c i)
    (full : (1 - 36 * θ ^ 4) * (b 0 * b 1) ≤ 𝓕.hull X (b 0 * b 1)) : (1 - 42 * θ) * (c 0 * c 1) ≤ 𝓕.hull (X * V * V') (c 0 * c 1) := by
  have p (i) : 0 < b i := lt_of_lt_of_le (by positivity) (seed i).1
  have c0 := s0.trans_le (big 0); have c1 := s0.trans_le (big 1)
  have u (n : ℕ) : θ ^ n * σ * θ ≤ θ ^ n * σ * (1 / 100) := by gcongr
  have u0 := u 0; have u1 := u 1; have u2 := u 2; have u3 := u 3
  have n0 := abs_le.1 (near 0); have n1 := abs_le.1 (near 1)
  have l : σ / 2 ≤ a 0 := by linarith [(seed 0).2, big 0, n0.1]
  have l' : σ / 2 ≤ a' 1 := by linarith [(seed 1).2, big 1, n1.1]
  have h := yomdin_step (θ := 6 * θ ^ 2) x v 0 p (by positivity) (by nlinarith only [t0, t1]) (by grw [← l]; linarith [(seed 0).2, p 0])
    (by grw [← (seed _).1]; exact thin.trans (by linarith [show 0 ≤ θ ^ 4 * σ by positivity])) (by linarith)
  have := mul_pos t0 s0
  have h := yomdin_step (θ := 6 * θ) (x.mul v) v' 1 (fun i => add_pos_of_pos_of_nonneg (p i) (v.nonneg i)) (by positivity) (by linarith)
    (by grw [← l', Pi.add_apply]; linarith [(seed 1).2]) (by change a' 0 ≤ _ * (b 0 + a 0); grw [← l, ← p 0]; linarith) (by simp only [Pi.add_apply]; linarith)
  have y := (x.mul v).mul v'
  have k := hull_le_add_abs y.over (mul_pos c0 c1).le (mul_nonneg (y.nonneg 0) (y.nonneg 1))
  have n (i) : |b i + a i + a' i - c i| ≤ θ * c i := by grw [near i, ← big i]; linarith
  simp only [Pi.add_apply] at h k
  have n0 := abs_le.1 (n 0); have n1 := abs_le.1 (n 1)
  generalize b 0 + a 0 + a' 0 = d, b 1 + a 1 + a' 1 = e at h k n0 n1
  have q : 0 ≤ 1 - θ := by linarith
  have lo : (1 - θ) * c 0 * ((1 - θ) * c 1) ≤ d * e := mul_le_mul (by linarith only [n0.1]) (by linarith only [n1.1]) (by positivity) (by nlinarith only [n0.1, q, c0])
  have hi : d * e ≤ (1 + θ) * c 0 * ((1 + θ) * c 1) := mul_le_mul (by linarith only [n0.2]) (by linarith only [n1.2]) (by nlinarith only [n1.1, q, c1]) (by positivity)
  have w : 0 ≤ θ * (c 0 * c 1) := by positivity
  have : |d * e - c 0 * c 1| ≤ 3 * θ * (c 0 * c 1) := abs_le.2 ⟨by nlinarith only [lo, w, t0], by nlinarith only [hi, w, q]⟩
  nlinarith only [this, (abs_le.1 this).1, h, k, w, t0, t1]

theorem le_vol_add {ξ η : 𝓕.Cl} (x : Nef ξ) (y : Nef η) (x0 : 𝓕.degree 0 ξ = 1) (x1 : 𝓕.degree 1 ξ = ζ) (y0 : 𝓕.degree 0 η = ζ) (y1 : 𝓕.degree 1 η = 1) :
    1 - 2 * ζ ≤ 𝓕.vol (ξ + η) := by
  have := dot_self_le_degrees (ξ - η)
  simp only [vol_eq_dot, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, x0, x1, y0, y1] at this ⊢
  linarith [x.dot_nonneg x, y.dot_nonneg y, sq_nonneg ζ]

end RankTwoForms.Heights.Cuts
