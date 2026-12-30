import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.VolumeDerivative
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.Main

namespace RankTwoForms.Hybrid.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
open Maass.Varieties.Growth (Near HasRoots exists_fills incl_mono)

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {P Z : ∀ n, Sys (Ω n)} {ξ : NS 𝓕} {v w β g c δ q C Λ : ℝ}

local notation "d" => Fintype.card ι

theorem exists_near (p : 𝓕.Rational P) (z : 𝓕.Over Z) (t : Tendsto (fun n => (Z n).rank / (Z n).size) 𝓕.𝒰 (𝓝 w)) (w0 : 0 < w) (v0 : 0 < v)
    (vol : (NS.cls 𝓕 P).vol = v) (full : v ≤ 𝓕.hull P v) (b0 : 0 < β) (b1 : β ≤ 1) (g0 : 0 < g) (hi : v + g ≤ Λ) (lo : β * v + g ≤ v)
    (h : 𝓕.hull (P * Z) Λ < v + c) (c0 : 0 ≤ c) (δ1 : δ < 1) (small : c ≤ g * δ) :
    ∃ (T : ∀ n, Sys (Ω n)) (R : _), 𝓕.Over T ∧ 𝓕.Rational R ∧ (∀ᶠ n in 𝓕.𝒰, Near δ (T n * P n) (Z n) (R n)) ∧
      β * (1 - δ) * (slope (NS.cls 𝓕 P) (NS.cls 𝓕 R) - d * v) ≤ c := by
  have nef := NS.nef_cls (𝓕 := 𝓕) P
  obtain ⟨c', h, lt⟩ := exists_between (sub_lt_iff_lt_add'.2 h)
  obtain ⟨ε, ε0, gap⟩ := exists_pos_mul_lt (mul_pos w0 (sub_pos.2 lt)) (d / β + 2 * β * slope (NS.cls 𝓕 P) (NS.H 𝓕))
  obtain ⟨T, K, σ, e, t₁, f, e0, a⟩ := exists_fills p z t w0 (by linarith) v0.le (sub_lt_iff_lt_add'.1 h) ε0
  obtain ⟨T', X, s, t₂, f', le, b, b'⟩ := f.trim (mul_pos b0 v0).le v0.le ε0
  have main : s * (v - 𝓕.hull X v) + g * (1 + 2 * e - w - s) ≤ w * c' := by
    linarith [mul_nonneg (sub_nonneg.2 hi) e0, mul_nonneg (sub_nonneg.2 lo) (sub_nonneg.2 le),
      mul_nonneg (show 0 ≤ v - g by linarith [mul_pos b0 v0]) (sub_nonneg.2 (f.le t))]
  have close : 1 + 2 * e < s + (1 + δ) * w := lt_of_mul_lt_mul_left (a := g)
    (by linarith [f'.deficit_nonneg v0.le, mul_lt_mul_of_pos_left (lt.trans_le small) w0]) g0.le
  have big : (1 - δ) * w ≤ 1 - s := by linarith [f'.le t]
  have pos := mul_pos (sub_pos.2 δ1) w0
  obtain ⟨R, x, y, cls, near⟩ := f'.pieces
  refine ⟨T' * T, R, (t₂.mul t₁).1.over, y (by linarith), by simpa [mul_assoc] using near w δ t close, ?_⟩
  grw [cls_mul t₂.1 (t₁.1.mul p), cls_mul t₁.1 p, t₁.le, t₂.le] at cls
  have cls := mul_le_mul_of_nonneg_left (slope_mono nef (NS.mk_mono cls)) b0.le
  simp only [map_add, map_smul, smul_eq_mul, slope_self, vol] at cls
  have bog : s * (β * (d * v - slope (NS.cls 𝓕 P) (NS.cls 𝓕 X))) ≤ s * (d / β * (β * v - 𝓕.hull X (β * v)) + (v - 𝓕.hull X v)) := by
    obtain rfl | s0 := f'.nonneg.eq_or_lt
    exacts [by simp, mul_le_mul_of_nonneg_left (slope_deficit (x s0) nef vol v0 b0 b1) s0.le]
  have : (1 - s) * (β * (slope (NS.cls 𝓕 P) (NS.cls 𝓕 R) - d * v)) ≤ w * c := by
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ d / β by positivity), mul_nonneg g0.le (show 0 ≤ 1 + 2 * e - w - s by linarith [f'.le t])]
  rw [mul_right_comm]
  generalize β * (slope (NS.cls 𝓕 P) (NS.cls 𝓕 R) - d * v) = y at this
  obtain n | n := le_total y 0
  · exact (mul_nonpos_of_nonpos_of_nonneg n (sub_pos.2 δ1).le).trans c0
  · exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right big n]) w0

theorem eventually_add_pow_lt (m : ℕ) (C : ℝ) (l : q < c) : ∀ᶠ t : ℝ in atTop, (t + C) ^ m * q < t ^ m * c := by
  filter_upwards [eventually_gt_atTop 0, (((((tendsto_id (α := ℝ)).const_div_atTop C).const_add 1).pow m).mul_const q).eventually_lt_const (u := c) (by simpa)] with t p h
  rwa [id, one_add_div p.ne', div_pow, div_mul_eq_mul_div, div_lt_iff₀' (by positivity)] at h

theorem slope_le_of_near (v0 : 0 < (NS.cls 𝓕 P).vol) (z : 𝓕.Over Z)
    (h : ∀ ε > 0, ∃ M R, 𝓕.Over M ∧ 𝓕.Rational R ∧ (∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) ε (M n * Z n) (R n)) ∧ slope (NS.cls 𝓕 P) (NS.cls 𝓕 R) ≤ q) :
    slope (NS.cls 𝓕 P) (NS.cls 𝓕 Z) ≤ q := by
  have nef := NS.nef_cls (𝓕 := 𝓕)
  choose M R m r i l using fun j : ℕ => h (1 / (j + 1)) (by positivity)
  obtain ⟨C, C0, lt⟩ := exists_pos_lt_mul v0 q
  have le (j) := le_smul (nef P) (nef _) C0 ((l j).trans_lt lt)
  by_contra! no
  obtain ⟨t, t0, lt⟩ := ((eventually_ge_atTop 0).and (eventually_add_pow_lt (d - 1) C no)).exists
  obtain ⟨L, x, e⟩ := ((Nef.cls (𝓕 := 𝓕) P).smul t0).exists_cls
  have vol {R} (r : 𝓕.Rational R) : 𝓕.vol (𝓕.cls (R * L)) = (t • NS.cls 𝓕 P + NS.cls 𝓕 R).vol := by rw [← NS.vol_mk, cls_mul r x, e, add_comm, map_add, map_smul]
  have one : (𝓕.scale fun _ => 1) = 𝓕 := 𝓕.scale_one
  have := vol_diagonal (𝓕 := 𝓕) (X := fun j => R j * L) (u := fun _ _ => 1) (a := fun i => NS.degree i (C • NS.cls 𝓕 P) + 𝓕.deg L i)
    (v := (t • NS.cls 𝓕 P).vol + (t + C) ^ (d - 1) * q) <| .of_forall fun j => by
      rw [one, vol (r j)]
      refine ⟨(r j).mul x, fun i => ?_, ?_⟩
      · grw [deg_mul (r j) x, ← NS.degree_mono i (le j), NS.degree_mk, degree_cls (r j)]
      · grw [← l j]; linarith [vol_add_le (nef P) (nef _) t0 C0.le (le j)]
  rw [one] at this
  obtain ⟨k, ⟨y, -, v⟩, s, top⟩ := (this.and <| (slow_of_eventually (.of_forall fun j => (m j).and ((r j).over.and (i j)))).and slow_tendsto).exists
  have o : 𝓕.Over fun n => M (k n) n := s.mono fun _ h => h.1
  have y : 𝓕.Rational fun n => R (k n) n := Rational.of_mul (Y := L) y (s.mono fun _ h => h.2.1) x.over
  have i : 𝓕.Incl (Z * fun n => M (k n) n) fun n => R (k n) n := fun ε e => by
    filter_upwards [s, ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top).eventually_le_const e] with n s e
    rw [mul_comm]; exact incl_mono s.2.2 e
  have := (slope_mono ((nef P).smul t0) (NS.mk_mono (((incl_mul z o).comp i).cls_le z y))).trans (le_vol_add ((nef P).smul t0) (nef _))
  rw [slope_smul] at this
  linarith [(vol y).ge.trans v]

variable (𝓕) in
structure Line (P : ∀ n, Sys (Ω n)) (v : ℝ) : Prop where
  pos : 0 < v
  roots : ∃ a, HasRoots 𝓕 P a
  vol : (NS.cls 𝓕 P).vol = v
  full : 𝓕.hull P v = v

theorem Line.rational (l : Line 𝓕 P v) : 𝓕.Rational P := l.roots.choose_spec.even.rational

theorem slope_le_growth (line : ∀ t > (0 : ℕ), Line 𝓕 (P ^ t) (t ^ d * v)) (z : 𝓕.Over Z) (C1 : 1 ≤ C) (size : ∀ᶠ n in 𝓕.𝒰, (Z n).size ≤ C * (Z n).rank)
    (price : v < Λ) (q0 : 0 ≤ q) (h : ∀ᶠ t : ℕ in atTop, 𝓕.hull (P ^ t * Z) (t ^ d * Λ) < t ^ d * v + t ^ (d - 1) * q) : slope (NS.cls 𝓕 P) (NS.cls 𝓕 Z) ≤ q := by
  have l : Line 𝓕 P v := by simpa using line 1 one_pos
  have w : ∀ᶠ n in 𝓕.𝒰, (Z n).rank / (Z n).size ∈ Set.Icc (1 / C) 1 := by
    filter_upwards [z, size] with n z s
    have p := z.pos.trans_le (Z n).rank_le_size
    exact ⟨(div_le_div_iff₀ (by positivity) p).2 (by linarith), (div_le_one p).2 (Z n).rank_le_size⟩
  refine le_of_forall_gt_imp_ge_of_dense fun p qp => slope_le_of_near (l.vol ▸ l.pos) z fun ε ε0 => ?_
  obtain ⟨β, β1, β0, qβ⟩ := (show ∀ᶠ β in 𝓝 1, 0 < β ∧ q < β ^ 2 * p by
    apply Eventually.and <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [qp])).exists_lt
  obtain ⟨δ, δ0, δ1, δε, δβ⟩ := ((eventually_le_nhds one_half_pos).and <| (eventually_le_nhds (show 0 < ε / 6 by positivity)).and
    (eventually_le_nhds (sub_pos.2 β1))).exists_gt
  obtain ⟨g, g0, hi, lo⟩ := ((eventually_le_nhds (sub_pos.2 price)).and (eventually_le_nhds (mul_pos (sub_pos.2 β1) l.pos))).exists_gt
  obtain ⟨t, h, t0, big⟩ := (h.and ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (q / (g * δ))))).exists
  rw [div_le_iff₀ (by positivity)] at big
  obtain ⟨pos, ⟨_, roots⟩, vol, full⟩ := line t t0
  obtain ⟨T, R, o, x, near, le⟩ := exists_near (g := t ^ d * g) (δ := δ) roots.even.rational z (𝓕.tendsto_lim w) (lt_of_lt_of_le (by positivity) (𝓕.lim_mem w).1)
    pos vol full.ge β0 β1.le (by positivity) (by linear_combination t ^ d * hi) (by linear_combination t ^ d * lo) h (by positivity) (by linarith only [δ1])
    (by rw [← pow_sub_one_mul (Fintype.card_ne_zero (α := ι))]; linear_combination t ^ (d - 1) * big)
  obtain ⟨M, Y, m, y, i, sub⟩ := roots.subtract o z C1 size x near δ0 δ1
  refine ⟨M, Y, m, y, i.mono fun _ h => incl_mono h (by linarith only [δε]), ?_⟩
  have : β ≤ 1 - δ := by linarith only [δβ]
  have _ := β0.trans_le this
  have _ := slope_nonneg (NS.nef_cls (𝓕 := 𝓕) P) (NS.nef_cls Y)
  grw [← slope_mono (NS.nef_cls (P ^ t)) (NS.mk_mono sub), map_add, map_add, slope_self, vol, add_sub_cancel_right, NS.cls_pow l.rational, slope_smul, ← this, qβ] at le
  exact le_of_mul_le_mul_left (by linarith only [le]) (show 0 < β ^ 2 * t ^ (d - 1) by positivity)

theorem growth_le_slope (line : ∀ t > (0 : ℕ), Line 𝓕 (P ^ t) (t ^ d * v)) (z : 𝓕.Rational Z) (h : slope (NS.cls 𝓕 P) (NS.cls 𝓕 Z) < q) :
    ∃ Λ > v, ∀ᶠ t : ℕ in atTop, 𝓕.hull (P ^ t * Z) (t ^ d * Λ) < t ^ d * v + t ^ (d - 1) * q := by
  have l : Line 𝓕 P v := by simpa using line 1 one_pos
  have nef := NS.nef_cls (𝓕 := 𝓕)
  obtain ⟨C, C0, lt⟩ := exists_pos_lt_mul l.pos (slope (NS.cls 𝓕 P) (NS.cls 𝓕 Z))
  obtain ⟨β, β1, h⟩ := (ContinuousAt.eventually_lt (f := (· * slope (NS.cls 𝓕 P) (NS.cls 𝓕 Z))) (g := fun _ => q) (x₀ := 1) (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  refine ⟨v * β, lt_mul_of_one_lt_right l.pos β1, ?_⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually (eventually_add_pow_lt (d - 1) C h)] with t t0 h
  have k := line t t0
  have r := k.rational.mul z
  have a := hull_sub_le r k.pos (le_mul_of_one_le_right k.pos.le β1.le)
    ((price_hull_le_parameter₂ r.over k.pos.le).antisymm (k.full.ge.trans ((covers_mul k.rational.over z.over).hull_le r.over k.rational.over k.pos.le)))
  have b := vol_add_le (nef P) (nef Z) t.cast_nonneg C0.le (le_smul (nef P) (nef Z) C0 (l.vol ▸ lt))
  rw [mul_div_cancel_left₀ _ k.pos.ne', volume_eq_vol (.cls _), ← NS.vol_mk, cls_mul k.rational z, cls_pow l.rational, map_add, map_smul, mul_assoc] at a
  rw [NS.vol_smul, l.vol] at b
  linarith [mul_le_mul_of_nonneg_left b (zero_le_one.trans β1.le)]

end RankTwoForms.Hybrid.Growth
