import Gln.GaussianModel.RankTwo.TameSystems.Basic

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z : ∀ n, Sys (Ω n)} {l t t' u w w' θ E Λ ζ : ℝ}

variable (𝓕) in
def LiesIn (Y Z : ∀ n, Sys (Ω n)) (w t : ℝ) : Prop := ∃ T, 𝓕.Rational T ∧ 𝓕.dot 𝓕.rulings (𝓕.cls T) ≤ t ∧
  (∀ᶠ n in 𝓕.𝒰, (Y n).IsSub (𝓕.const n) (T n * Z n)) ∧ Tendsto (fun n => (Y n).rank / (T n * Z n).rank) 𝓕.𝒰 (𝓝 w)

theorem LiesIn.refl (z : 𝓕.Over Z) : 𝓕.LiesIn Z Z 1 0 :=
  ⟨1, by simp, by simp, z.mono fun _ h => by simpa using .refl h.source, tendsto_const_nhds.congr' (z.mono fun _ h => by simp [h.pos.ne'])⟩

theorem LiesIn.trans (h : 𝓕.LiesIn X Y w' t') (k : 𝓕.LiesIn Y Z w t) (y : 𝓕.Over Y) : 𝓕.LiesIn X Z (w * w') (t + t') := by
  obtain ⟨T', r', d', s', l'⟩ := h
  obtain ⟨T, r, d, s, l⟩ := k
  refine ⟨T' * T, r'.mul r, by rw [cls_mul r' r, map_add]; linarith, ?_, (l.mul l').congr' (y.mono fun n y => ?_)⟩
  · filter_upwards [s, s', r'.over] with n s s' o
    simpa only [Pi.mul_apply, mul_assoc] using s'.trans (s.mul_left o.source)
  · have := y.pos; simp only [Pi.mul_apply, Sys.rank_mul]; field_simp

theorem Rational.exists_quot (x : 𝓕.Rational X) (h : ∀ᶠ n in 𝓕.𝒰, (Y n).IsSub (𝓕.const n) (X n))
    (share : Tendsto (fun n => (Y n).rank / (X n).rank) 𝓕.𝒰 (𝓝 w)) : ∃ Q, w ∈ Set.Icc 0 1 ∧ (0 < w → 𝓕.Rational Y) ∧ (w < 1 → 𝓕.Rational Q) ∧
    (∀ᶠ n in 𝓕.𝒰, Cut.IsQuot (Q n) (X n)) ∧ Tendsto (fun n => (Q n).rank / (X n).rank) 𝓕.𝒰 (𝓝 (1 - w)) ∧
    w • 𝓕.cls Y + (1 - w) • 𝓕.cls Q ≤ 𝓕.cls X ∧ ∀ s, ∀ u ≥ 0, (1 - w) * (u - 𝓕.hullOver s Q u) ≤ u - 𝓕.hullOver s X u ∧
      w * 𝓕.hullOver s Y u + (1 - w) * 𝓕.hullOver s Q u ≤ 𝓕.hullOver s X u := by
  obtain ⟨C, h⟩ := Filter.skolem.1 h
  obtain ⟨N, h⟩ := Filter.skolem.1 h
  obtain ⟨A, h⟩ := Filter.skolem.1 h
  have e : ∀ᶠ n in 𝓕.𝒰, X n = sys (N n) (A n) := h.mono fun _ h => h.2.2.2.symm
  have f : ∀ᶠ n in 𝓕.𝒰, sys (C n) (A n) = Y n := h.mono fun _ h => h.2.2.1
  have c : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C n) ∧ C n ≤ N n := h.mono fun _ h => ⟨h.1, h.2.1⟩
  have r := x.congr e
  replace share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 w) := share.congr' (h.mono fun _ h => by simp only [← h.2.2, Sys.rank_sys])
  have rest : Tendsto (fun n => exc (N n) (A n ⊔ C n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 (1 - w)) := (share.const_sub 1).congr' <| by
    filter_upwards [c, r.over] with n c o
    rw [one_sub_div (Sys.over_sys.1 o).2.2.ne', Hulls.exc_sup_eq_sub_of_le c.2]
  refine ⟨fun n => sys (N n) (A n ⊔ C n), ⟨ge_of_tendsto' share fun n => div_nonneg (exc_nonneg ..) (exc_nonneg ..),
    sub_nonneg.1 (ge_of_tendsto' rest fun n => div_nonneg (exc_nonneg ..) (exc_nonneg ..))⟩, fun p => ((r.pieces c share).1 p).congr f,
    (r.pieces c share).2.1, e.mono fun n e => ⟨_, _, _, inf_le_right.trans le_sup_left, rfl, e.symm⟩, rest.congr' (e.mono fun n e => by simp [e]), ?_, fun s u p => ?_⟩
  · rw [← cls_congr f, cls_congr e]; exact cls_pieces r c share
  · rw [hullOver_congr e, ← hullOver_congr f]
    exact ⟨hullOver_quotient r.over (c.mono fun n c => (𝓕.term n).le c.1) rest p, hullOver_pieces r.over c share p⟩

theorem eventually_cls_le_smul_rulings (p : 0 < ζ) : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, 𝓕.cls T.sys ≤ ζ • 𝓕.rulings := (eventually_width_le_of_mem .univ p).mono fun T free => by
  rw [T.box.cls_eq, rulings, Finset.smul_sum]
  exact Finset.sum_le_sum fun i m => smul_le_smul_of_nonneg_right (free i m) (𝓕.nef_ruling i).nonneg

theorem layer_le {ξ : 𝓕.Cl} (u0 : 0 ≤ u) (e : 𝓕.vol ξ + l * 𝓕.dot 𝓕.rulings ξ + θ * |l| = u) (nef : ∀ Y, 0 ≤ 𝓕.dot (ξ + l • 𝓕.rulings) (𝓕.cls Y)) :
    ∃ C ≥ 0, ∀ Y, 𝓕.Rational Y → u + (θ * |l| - θ ^ 2) ≤ 𝓕.vol ξ + 𝓕.dot (ξ + l • 𝓕.rulings) (𝓕.cls Y - ξ) + C * (u - 𝓕.hullOver .univ Y u) := by
  set α := ξ + l • 𝓕.rulings
  have e₁ : 𝓕.dot α ξ = 2 * 𝓕.vol ξ + l * 𝓕.dot 𝓕.rulings ξ := by simp [α, vol_eq_dot]; ring
  have sq : 2 * u - θ ^ 2 ≤ 𝓕.dot α α := by
    rw [vol_eq_dot] at e
    simp [α, dot_comm ξ 𝓕.rulings]; linarith [sq_nonneg (2 * |l| - θ), sq_nonneg θ, sq_abs l]
  simp only [map_sub, e₁]
  obtain z | z := le_or_gt (2 * u - θ ^ 2) 0
  · exact ⟨0, le_rfl, fun Y _ => by linarith [nef Y]⟩
  have u1 : 0 < u := by linarith [sq_nonneg θ]
  refine ⟨(2 * u - θ ^ 2) / u, by positivity, fun Y y => ?_⟩
  have bog := hull_pow_le y u0
  rw [← hullOver_univ y.over u0, volume_eq_vol (.cls Y), vol_eq_dot] at bog
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one] at bog
  have : (2 * u - θ ^ 2) / u * 𝓕.hullOver .univ Y u ≤ 𝓕.dot α (𝓕.cls Y) := by
    refine (abs_le_of_sq_le_sq' (le_trans ?_ (dot_hodge (z.le.trans sq) _)) (nef Y)).2
    have := (Nef.cls (𝓕 := 𝓕) Y).dot_nonneg (.cls Y)
    grw [mul_pow, div_pow, bog, ← sq, show (2 * u - θ ^ 2) ^ 2 ≤ 2 * u * (2 * u - θ ^ 2) by nlinarith [sq_nonneg θ]]; apply le_of_eq; field_simp
  linarith [div_mul_cancel₀ (2 * u - θ ^ 2) u1.ne']

theorem Rational.hull_le_vol (z : 𝓕.Rational Z) (θ0 : 0 ≤ θ) (d : θ + 1 ≤ 𝓕.dot 𝓕.rulings (𝓕.cls Z))
    (nef : ∀ ξ, 0 ≤ ξ → 𝓕.vol (𝓕.cls Z) / (𝓕.dot 𝓕.rulings (𝓕.cls Z) - θ) * 𝓕.dot 𝓕.rulings ξ ≤ 𝓕.dot (𝓕.cls Z) ξ)
    (slope : ∀ Y w t, 0 < w → 𝓕.LiesIn Y Z w t → w * 𝓕.dot 𝓕.rulings (𝓕.cls Y - 𝓕.cls Z) ≤ E + t + θ * min w (1 - w)) (Λ0 : 0 ≤ Λ) :
    𝓕.hull Z Λ ≤ 𝓕.vol (𝓕.cls Z) + θ ^ 2 + Λ * E := by
  have E0 : 0 ≤ E := by simpa using slope Z 1 0 one_pos (.refl z.over)
  have v0 : 0 ≤ 𝓕.vol (𝓕.cls Z) := by rw [vol_eq_dot]; linarith [(Nef.cls (𝓕 := 𝓕) Z).dot_nonneg (.cls Z)]
  obtain ⟨l, mono, eq, l0, top⟩ : ∃ l : ℝ → ℝ, Monotone l ∧ (∀ u, 𝓕.vol (𝓕.cls Z) + l u * 𝓕.dot 𝓕.rulings (𝓕.cls Z) + θ * |l u| = u) ∧
      l 0 = -(𝓕.vol (𝓕.cls Z) / (𝓕.dot 𝓕.rulings (𝓕.cls Z) - θ)) ∧ l Λ - l 0 ≤ Λ := by
    generalize 𝓕.vol _ = v at v0; generalize 𝓕.dot _ _ = D at d
    have p : 0 < D - θ := by linarith
    have q : 0 < D + θ := by linarith
    have this (u : ℝ) : ∃ l, v + l * D + θ * |l| = u := by
      obtain h | h := le_total 0 (u - v)
      · exact ⟨(u - v) / (D + θ), by rw [abs_of_nonneg (by positivity)]; field_simp; ring⟩
      · exact ⟨(u - v) / (D - θ), by rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg h p.le)]; field_simp; ring⟩
    choose l e using this
    have key {a b} (h : l a ≤ l b) : l b - l a ≤ b - a := by
      linear_combination e b - e a + θ * (abs_sub_abs_le_abs_sub (l a) (l b)).trans_eq (abs_of_nonpos (sub_nonpos.2 h)) + mul_le_mul_of_nonneg_left d (sub_nonneg.2 h)
    refine ⟨l, fun a b h => not_lt.1 fun lt => by linarith [key lt.le], e, ?_, not_lt.1 fun lt => by linarith [key (a := 0) (b := Λ) (by linarith)]⟩
    have h := e 0
    rw [abs_of_nonpos (by nlinarith [mul_nonneg θ0 (abs_nonneg (l 0))])] at h
    field_simp; linarith
  let α (u : ℝ) := 𝓕.cls Z + l u • 𝓕.rulings
  have pos {u ξ} (u0 : 0 ≤ u) (h : 0 ≤ ξ) : 0 ≤ 𝓕.dot (α u) ξ := by
    have := mul_le_mul_of_nonneg_right (l0 ▸ mono u0) (show 0 ≤ 𝓕.dot 𝓕.rulings ξ by simpa using (𝓕.nef_rulings).dot_mono h)
    simp [α]; linarith [nef ξ h]
  suffices h : ∀ μ ≥ 0, ∀ (j : ℕ) u, 0 ≤ u → u + j * μ = Λ → ∃ C ≥ 0, ∀ Y w t, 0 < w → 0 ≤ t → 𝓕.Rational Y → 𝓕.LiesIn Y Z w t →
      w * (𝓕.hullOver .univ Y Λ + (θ * |l u| - θ ^ 2) - 𝓕.vol (𝓕.cls Z) - μ - 𝓕.dot (α u) (𝓕.cls Y - 𝓕.cls Z) - C * (u - 𝓕.hullOver .univ Y u)) ≤
        (l Λ - l u) * (E + t) + θ * (|l u| - l u) / 2 by
    rw [← hullOver_univ z.over Λ0]
    refine ge_of_tendsto (x := atTop) (by simpa using (tendsto_const_div_atTop_nhds_zero_nat Λ).const_add (𝓕.vol (𝓕.cls Z) + θ ^ 2 + Λ * E)) ?_
    filter_upwards [eventually_gt_atTop 0] with j j0
    obtain ⟨C, -, h⟩ := h (Λ / j) (by positivity) j 0 le_rfl (by field_simp; simp)
    have := h Z 1 0 one_pos le_rfl z (.refl z.over)
    rw [abs_of_nonpos (l0 ▸ neg_nonpos.2 (div_nonneg v0 (by linarith)))] at this
    simp only [hullOver_zero z.over, sub_self, map_zero] at this
    linear_combination this + E * top
  intro μ μ0 j
  induction j with (intro u u0 e; obtain ⟨C, c0, h⟩ := layer_le u0 (eq u) fun Y => pos u0 (Nef.cls Y).nonneg; refine ⟨C, c0, fun Y w t w0 t0 y i => ?_⟩)
  | zero =>
    obtain rfl : u = Λ := by simpa using e
    have := sub_nonneg.2 (le_abs_self (l u))
    refine (mul_nonpos_of_nonneg_of_nonpos w0.le ?_).trans (by rw [sub_self, zero_mul]; positivity)
    linarith [h Y y, price_hullOver_le_of_nonneg (s := .univ) y.over u0]
  | succ j next =>
    have u1 : 0 ≤ u + μ := by positivity
    obtain ⟨D, d0, next⟩ := next (u + μ) u1 (by push_cast at e; linarith)
    refine le_of_forall_pos_le_add fun ε e' => ?_
    obtain ⟨ζ, z0, tiny⟩ := exists_pos_mul_lt e' (2 * (l Λ - l u) + w * (D + 𝓕.dot (α u) 𝓕.rulings))
    obtain ⟨T, small, near⟩ := ((eventually_cls_le_smul_rulings z0).and ((tendsto_hullOver .univ y.over u1).eventually_lt_const (lt_add_of_pos_right _ z0))).exists
    obtain ⟨K, σ, k⟩ := T.exists_minimises .univ y.over u1
    obtain ⟨Q, ⟨σ0, σ1⟩, rk, rq, -, -, cl, hulls⟩ := (T.rational.mul y).exists_quot k.isSub k.share
    have inside := LiesIn.trans (t' := 2 * ζ) ⟨T.sys, T.rational, ((𝓕.nef_rulings).dot_mono small).trans (by simp [mul_comm]), k.isSub, k.share⟩ i y.over
    have top : w * σ * (𝓕.hullOver .univ K Λ + (θ * |l u| - θ ^ 2) - 𝓕.vol (𝓕.cls Z) - μ - 𝓕.dot (α u) (𝓕.cls K - 𝓕.cls Z) -
        D * (u + μ - 𝓕.hullOver .univ K (u + μ))) ≤ (l Λ - l u) * (E + (t + 2 * ζ)) + θ * (|l u| - l u) / 2 := by
      obtain rfl | o := σ0.eq_or_lt
      · have := sub_nonneg.2 (le_abs_self (l u)); have := sub_nonneg.2 (mono (show u ≤ Λ from e ▸ le_add_of_nonneg_right (by positivity)))
        rw [mul_zero, zero_mul]; positivity
      have a := next K _ _ (mul_pos w0 o) (by positivity) (rk o) inside
      have b := slope K _ _ (mul_pos w0 o) inside
      have c := b
      grw [min_le_left] at b; grw [min_le_right] at c
      obtain ⟨x, y⟩ := abs_le.1 ((abs_abs_sub_abs_le (l (u + μ)) (l u)).trans_eq (abs_of_nonneg (sub_nonneg.2 (mono (by linarith)))))
      simp only [α, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at a ⊢
      linear_combination a + 1 / 2 * (mul_le_mul_of_nonneg_left b (sub_nonneg.2 x) + mul_le_mul_of_nonneg_left c (sub_nonneg.2 y))
    have bottom : (1 - σ) * (u + (θ * |l u| - θ ^ 2)) ≤ (1 - σ) * (𝓕.vol (𝓕.cls Z) + 𝓕.dot (α u) (𝓕.cls Q - 𝓕.cls Z) + C * (u - 𝓕.hullOver .univ Q u)) := by
      obtain rfl | o := σ1.eq_or_lt
      exacts [by simp, mul_le_mul_of_nonneg_left (h Q (rq o)) (sub_nonneg.2 σ1)]
    rw [cls_mul T.rational y] at cl
    have sum := pos u0 (sub_nonneg.2 (cl.trans (add_le_add_left small _)))
    have b := (k.deficit_le y.over u1).trans (sub_le_iff_le_add'.2 near.le)
    have c := (hulls .univ u u0).1.trans (sub_le_sub_left (mul_comm Y _ ▸ hullOver_le_mul y.over T.over u0) _)
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at sum top bottom ⊢
    linear_combination top + w * (bottom + sum + k.deficit_add_le y.over u1 Λ0 + D * b + C * c) + tiny.le

end Maass.Varieties
