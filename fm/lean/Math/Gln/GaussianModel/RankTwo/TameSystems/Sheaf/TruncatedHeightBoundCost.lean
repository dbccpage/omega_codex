import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Span

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {Y : ∀ n, (Ω n).Sub Unit} {G V Z P K : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {ξ : 𝓕.Cl} {θ v x τ β γ c e u w Λ : ℝ}

open Growth (CoversLines IsLine Fills)

theorem Box.coversLines (v : 𝓕.Box V a) : CoversLines 𝓕 V := by
  simpa using Growth.HasRoots.one.coversLines v fun W c Λ w l => by rw [one_mul, Sheaf.hull_box w l]

theorem Rational.chord (z : 𝓕.Rational Z) (n : Nef ξ) (vol : 𝓕.vol ξ = v) (v0 : 0 < v) (b0 : 0 < β) (l : β ≤ γ) :
    γ * 𝓕.hull Z (β ^ 2 * v) + β * 𝓕.hull Z (γ ^ 2 * v) ≤ β * (β + γ) / 2 * 𝓕.dot ξ (𝓕.cls Z) := by
  obtain ⟨r, r0, rfl⟩ : ∃ r > 0, v = r ^ 2 := ⟨√v, by positivity, (Real.sq_sqrt v0.le).symm⟩
  have g0 := b0.trans_le l
  have := bogomolov (s := .univ) (c := ![γ / (β * (β + γ) * r), β / (β * (β + γ) * r)]) (Λ := ![β ^ 2 * r ^ 2, γ ^ 2 * r ^ 2]) z
    (fun j _ => by fin_cases j <;> constructor <;> dsimp <;> positivity) fun y y0 => by
      simp only [Fin.sum_univ_two, Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one, div_mul_eq_mul_div, ← add_div]
      rw [div_le_iff₀ (by positivity)]
      obtain h | h := le_total y (β * r)
      · grw [min_le_left, min_le_left]; linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (β + γ) * y by positivity)]
      obtain k | k := le_total y (γ * r)
      · grw [min_le_right _ (β ^ 2 * _), min_le_left]; linarith [mul_nonneg b0.le (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 k))]
      · grw [min_le_right, min_le_right]; linarith [mul_le_mul_of_nonneg_left k (show 0 ≤ β * (β + γ) * r by positivity)]
  simp only [Fin.sum_univ_two, Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one, div_mul_eq_mul_div, ← add_div, volume_eq_vol (.cls Z), vol_eq_dot] at this vol
  have h := dot_hodge (n.dot_nonneg n) (𝓕.cls Z)
  rw [show 𝓕.dot ξ ξ = 2 * r ^ 2 by linarith] at h
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (n.dot_nonneg (.cls Z)))).2
  rw [div_pow, div_le_iff₀ (by positivity)] at this
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (β * (β + γ)))]

theorem Rational.cost_hull_mul_sub_le_dot (z : 𝓕.Rational Z) (g : 𝓕.Rational G) (full : 𝓕.hull G v = v) (vol : 𝓕.vol (𝓕.cls G) = v) (t : 0 ≤ θ) :
    𝓕.hull (G * Z) ((1 + θ) ^ 2 * v) - v ≤ (1 + θ / 2) * 𝓕.dot (𝓕.cls G) (𝓕.cls Z) := by
  obtain rfl | v0 := (vol ▸ (Nef.cls G).vol_nonneg).eq_or_lt
  · simpa using (price_hull_le_parameter₂ (g.mul z).over le_rfl).trans (mul_nonneg (by positivity) ((Nef.cls G).dot_nonneg (.cls Z)))
  have := (g.mul z).chord (.cls G) vol v0 one_pos (le_add_of_nonneg_right t)
  have h := (covers_mul g.over z.over).hull_le (g.mul z).over g.over v0.le
  rw [vol_eq_dot] at vol
  rw [cls_mul g z, map_add, show 𝓕.dot (𝓕.cls G) (𝓕.cls G) = 2 * v by linarith, one_pow, one_mul] at this
  nlinarith

namespace Sheaf

theorem valued {Ω : Lin} [Tensor Ω] {k : SubField Ω} {P K : Sys Ω} {Y : Ω.Sub Unit} (h : Growth.Sections k e P (sys ⊤ Y) K) : Sys.Valued k e P K ⊤ ⊥ Y := by
  obtain ⟨N, A, W, B, C, ⟨S, n, a, -, b⟩, c, l, h, rfl, eq, rfl⟩ := h
  obtain ⟨g, w, rfl⟩ := sys_eq_iff.1 eq
  have r : rk W = 1 := by simpa using congrArg rk w
  have i : g '' S = (g '' Sᶜ)ᶜ := by rw [Equiv.image_compl, compl_compl]
  exact ⟨perm g N, perm g A, perm g C, _, ⟨Class.top _, Class.bot _, On.image b g⟩, i ▸ On.image n g, i ▸ On.image a g, k.perm_mem g c,
    le_inf (Lax.mono _ (l.trans inf_le_left)) le_top, by rw [← Hom.map_sup, Emb.excess_hom_eq]; simpa [r] using h, by simp, by simp⟩

theorem eventually_fills (s) (p : 𝓕.Rational P) (z : 𝓕.Over Z) (t : Tendsto (fun n => (Z n).rank / (Z n).size) 𝓕.𝒰 (𝓝 w)) (w0 : 0 < w) (l : 0 < Λ)
    (u0 : 0 ≤ u) (h : 𝓕.hullOver s (P * Z) Λ < c) :
    ∀ᶠ T : 𝓕.Pad in 𝓕.late s, ∃ K σ e, Fills 𝓕 (T.sys * P) Z K σ e ∧ 0 ≤ e ∧ 𝓕.hullOver s P u + Λ * e ≤ σ * 𝓕.hullOver s K u + w * c := by
  filter_upwards [(tendsto_hullOver s (p.over.mul z) l.le).eventually_lt_const h] with T lt
  have o := T.over.mul p.over
  obtain ⟨K, k⟩ := skolem.1 ((o.and z).mono fun n h => Growth.exists_sections h.1 h.2 (mul_pos l (T.unit_pos s n)).le)
  obtain ⟨e, k⟩ := skolem.1 k
  have e0 := (𝓕.lim_mem (k.mono fun _ h => h.1)).1
  have te := 𝓕.tendsto_lim (k.mono fun _ h => h.1)
  have ts := 𝓕.tendsto_lim (f := fun n => (K n).rank / (((T.sys * P) n).rank * (Z n).size)) (a := 0) (b := 2) <| by
    filter_upwards [k, o, z] with n k o z
    have := mul_pos o.pos (Growth.size_pos z)
    exact ⟨div_nonneg (Sys.rank_nonneg _) this.le, (div_le_iff₀ this).2 (by linarith [(k.2.1.mono k.1.2).rank_le, mul_pos o.pos z.pos])⟩
  obtain ⟨g, g0, gap⟩ := exists_pos_mul_lt (mul_pos w0 (sub_pos.2 lt)) Λ
  refine ⟨K, _, 𝓕.lim e + g, ⟨T.rational.mul p, z, ?_, ts⟩, by positivity, ?_⟩
  · filter_upwards [k, te.eventually_le_const (lt_add_of_pos_right _ g0)] with n k using k.2.1.mono
  have v : 𝓕.Over fun n => Growth.triv (Z n) := z.mono fun _ => Growth.over_triv
  have := T.hullOver_le_sub (s := s) (K := K) (c := w * c - Λ * (𝓕.lim e + g)) (p.over.mul v) u0 ?_ (ts.congr (by simp [mul_assoc]))
  · linarith [hullOver_le_mul (s := s) p.over v u0]
  filter_upwards [k, o, z, (((tendsto_hullIn (T.over.mul (p.over.mul z)) (T.unit_pos s) l.le).mul t).sub (te.const_mul Λ)).eventually_le_const
    (u := w * c - Λ * (𝓕.lim e + g)) (by linarith)] with n k o z b
  simp only [Pi.mul_apply, ← mul_assoc (T.sys n)] at k o b ⊢
  refine ⟨k.2.1.isSub, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (T.unit_pos s n).le) (Sys.rank_nonneg _))⟩
  have := Growth.size_pos z
  have := T.unit_pos s n
  rw [Sys.size_mul, Sys.rank_mul, Growth.size_triv, Growth.rank_triv, eq_sub_of_add_eq k.2.2]
  field_simp

theorem tendsto_share (Y : ∀ n, (Ω n).Sub Unit) : Tendsto (fun n => (quot Y n).rank / (quot Y n).size) 𝓕.𝒰 (𝓝 (𝓕.corank Y)) :=
  (tendsto_corank Y).congr fun n => by rw [rank_quot]; simp

theorem exists_span {T σ} (f : Fills 𝓕 (T * G) (quot Y) K σ e) (g : Growth.HasRoots 𝓕 G a) (t : 𝓕.Rational T) : ∃ X, 𝓕.Subsheaf X ∧
    𝓕.gap X Y ≤ 1 - 𝓕.corank Y - σ + 2 * e ∧ 𝓕.chern X + σ • 𝓕.cls K ≤ σ • 𝓕.cls G + 𝓕.cls T := by
  obtain ⟨X, x, -, c, l, h⟩ := Subsheaf.bot.exists_span (Y := Y) (σ := σ) bot_le g t (f.sections.mono fun _ => valued) (f.share.congr (by simp))
  exact ⟨X, x, by linarith [gap_eq (𝓕 := 𝓕) X Y, corank_modular (𝓕 := 𝓕) X Y, corank_bot (𝓕 := 𝓕)], by simpa using h⟩

theorem trunc_le_line (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (w0 : 0 < 𝓕.corank Y) (g : IsLine 𝓕 G) (vol : 𝓕.vol (𝓕.cls G) = v) (v0 : 0 < v)
    (b0 : 0 < β) (b1 : β ≤ 1) (l : (2 - β ^ 2) * v ≤ Λ) : (1 + β) / 2 * 𝓕.trunc (𝓕.cls G) (2 * (1 - β) * v) Y ≤ 𝓕.corank Y * (𝓕.hull (G * quot Y) Λ - v) := by
  have z := over_quot y w0
  have n := Nef.cls (𝓕 := 𝓕) G
  have Λ0 : 0 < Λ := (mul_pos (by nlinarith) v0).trans_le l
  refine Degree.le_of_small (fun ε => 𝓕.corank Y * (𝓕.hull (G * quot Y) Λ + ε - v) + ε + (1 + β) ^ 2 / 2 * ε * 𝓕.dot (𝓕.cls G) 𝓕.rulings) fun ε ε0 => ?_
  obtain ⟨T, K, σ, e, t, f, e0, count⟩ := Growth.exists_fills g.rational z (tendsto_share Y) w0 Λ0 v0.le (lt_add_of_pos_right _ ε0) ε0
  obtain ⟨T', X, s, t', f', le, low, high⟩ := f.trim (Λ := β ^ 2 * v) (by positivity) v0.le (mul_pos b0 ε0)
  rw [← mul_assoc] at f'
  obtain ⟨S, x, near, h⟩ := exists_span f' g.roots (t'.mul t).rational
  replace h := n.dot_mono (h.trans (add_le_add le_rfl (t'.mul t).le))
  have chord : s * (𝓕.hull X (β ^ 2 * v) + β * 𝓕.hull X v) ≤ s * (β * (β + 1) / 2 * 𝓕.dot (𝓕.cls G) (𝓕.cls X)) := by
    obtain rfl | s0 := f'.nonneg.eq_or_lt
    exacts [by simp, mul_le_mul_of_nonneg_left (by simpa using (f'.pieces.choose_spec.1 s0).chord n vol v0 b0 b1) s0.le]
  replace chord : s * β * v - ε + s * 𝓕.hull X v ≤ (1 + β) / 2 * (s * 𝓕.dot (𝓕.cls G) (𝓕.cls X)) := le_of_mul_le_mul_left (by linarith) b0
  rw [g.hull v0.le, vol, min_self] at count
  rw [vol_eq_dot] at vol
  simp only [map_add, map_smul, smul_eq_mul, show 𝓕.dot (𝓕.cls G) (𝓕.cls G) = 2 * v by linarith] at h
  have := sub_nonneg.2 b1
  grw [x.trunc_le n (by positivity), near]
  linarith [mul_le_mul_of_nonneg_left h b0.le, mul_le_mul_of_nonneg_left (f.le (tendsto_share Y)) (show 0 ≤ β ^ 2 * v by positivity), mul_le_mul_of_nonneg_right l e0]

end Sheaf

theorem cost_trunc_cls_le_corank_mul_hull (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (g : CoversLines 𝓕 G) (vol : 𝓕.vol (𝓕.cls G) = v) (t : 0 ≤ θ) (t1 : θ ≤ 1) :
    (1 - θ / 2) * 𝓕.trunc (𝓕.cls G) (2 * θ * v) Y ≤ 𝓕.corank Y * (𝓕.hull (G * quot Y) ((1 + θ) ^ 2 * v) - v) := by
  have n := Nef.cls (𝓕 := 𝓕) G
  have v0 := vol ▸ n.vol_nonneg
  have h0 : 0 ≤ 1 - θ / 2 := by linarith
  obtain w0 | w0 := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
  · grw [trunc_le_corank n (by positivity)]; simp [← w0]
  have z := over_quot y w0
  obtain rfl | v0 := v0.eq_or_lt
  · simpa [trunc_zero n] using mul_nonneg w0.le (hull_nonneg (g.rational.over.mul z) le_rfl)
  refine le_of_tendsto_of_tendsto (b := 𝓝[<] (1 : ℝ)) (f := fun s => (1 - θ / 2) * (s ^ 3 * 𝓕.trunc (𝓕.cls G) (2 * θ * v) Y))
    (g := fun s => 𝓕.corank Y * (𝓕.hull (G * quot Y) ((1 + θ) ^ 2 * v) - s ^ 2 * v))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with s ⟨s0, s1⟩
  obtain ⟨P, p, lo, hi, cover⟩ := g.line s1
  have a := Growth.vol_le_vol n (.cls P) s0.le lo
  have b := (Nef.cls P).vol_mono n hi
  rw [vol] at a b
  rw [Fintype.card_fin] at a
  have p0 : 0 < 𝓕.vol (𝓕.cls P) := lt_of_lt_of_le (by positivity) a
  have := Sheaf.trunc_le_line (β := 1 - s * θ) (Λ := (1 + θ) ^ 2 * v) y w0 p rfl p0 (by nlinarith) (sub_le_self _ (by positivity))
    (mul_le_mul (by linarith [mul_le_mul_of_nonneg_right s1.le t, sq_nonneg θ, sq_nonneg (s * θ)]) b p0.le (by positivity))
  refine le_trans (mul_le_mul (by nlinarith) (mul_trunc_le n (by positivity) (by positivity) (.of_le ((smul_le_smul_of_nonneg_right
    (pow_le_of_le_one s0.le s1.le (by simp)) n.nonneg).trans lo)) ?_ Y) (mul_nonneg (by positivity) (trunc_nonneg n (by positivity) Y)) (by nlinarith))
    (this.trans (mul_le_mul_of_nonneg_left (sub_le_sub (cover _ _ z (by positivity)) a) w0.le))
  linarith [mul_le_mul_of_nonneg_left a (mul_nonneg s0.le t)]

theorem Box.cls_cube (v : 𝓕.Box V fun _ => x) : 𝓕.cls V = x • 𝓕.rulings ∧ 𝓕.vol (𝓕.cls V) = x ^ 2 :=
  have e : 𝓕.cls V = x • 𝓕.rulings := by rw [v.cls_eq, rulings, Finset.smul_sum]
  ⟨e, by simp [e, vol_eq_dot]; ring⟩

theorem Box.cost_trunc_rulings_le_corank_mul_hull (v : 𝓕.Box V fun _ => x) (p : 0 < x) (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (t : 0 ≤ θ) (t1 : θ ≤ 1) :
    (1 - θ / 2) * (x * 𝓕.trunc 𝓕.rulings (2 * θ * x) Y) ≤ 𝓕.corank Y * (𝓕.hull (V * quot Y) ((1 + θ) ^ 2 * x ^ 2) - x ^ 2) := by
  rw [← trunc_smul 𝓕.nef_rulings (by positivity) p, ← v.cls_cube.1, show x * (2 * θ * x) = 2 * θ * x ^ 2 by ring]
  exact Varieties.cost_trunc_cls_le_corank_mul_hull y v.coversLines v.cls_cube.2 t t1

theorem Box.cost_hull_mul_sub_le_deg (v : 𝓕.Box V fun _ => x) (z : 𝓕.Rational Z) (t : 0 ≤ θ) :
    𝓕.hull (V * Z) ((1 + θ) ^ 2 * x ^ 2) - x ^ 2 ≤ (1 + θ / 2) * (x * (𝓕.deg Z 0 + 𝓕.deg Z 1)) := by
  simpa [v.cls_cube.1, dot_rulings_cls z] using z.cost_hull_mul_sub_le_dot v.even.rational (by simp [v.hull_eq (sq_nonneg x)]) v.cls_cube.2 t

end
end Maass.Varieties
