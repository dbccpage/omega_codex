import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.Sections
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.SurfaceIntersections
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

namespace Maass.Varieties.Growth
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Z P K : ∀ n, Sys (Ω n)} {r β c g ε δ σ e w u Λ : ℝ}

variable (𝓕) in
structure Fills (P Z K : ∀ n, Sys (Ω n)) (σ e : ℝ) : Prop where
  left : 𝓕.Rational P
  right : 𝓕.Over Z
  sections : ∀ᶠ n in 𝓕.𝒰, Sections (𝓕.const n) e (P n) (Z n) (K n)
  share : Tendsto (fun n => (K n).rank / ((P n).rank * (Z n).size)) 𝓕.𝒰 (𝓝 σ)

theorem null_triv (z : 𝓕.Over Z) : 𝓕.Rational (fun n => triv (Z n)) ∧ 𝓕.cls (fun n => triv (Z n)) = 0 := by
  have := (rational_iff_moves (𝓕 := 𝓕) (N := fun n => (Z n).source) (A := fun _ => ⊥) (a := 0) (z.mono fun _ => over_triv)).2 fun i ε e =>
    .of_forall fun n => ⟨⊥, Class.bot _, by simpa using mul_nonneg e.le (rk_nonneg (Z n).source), by
      simpa using mul_nonneg (mul_pos e (𝓕.unit_pos n)).le (rk_nonneg (Z n).source)⟩
  exact ⟨this.1, cls_eq_zero fun i => (this.2 i).antisymm (deg_nonneg _ i)⟩

theorem exists_small_pad_hullIn_lt (x : 𝓕.Over X) (l : 0 ≤ Λ) (h : 𝓕.hull X Λ < c) (e : 0 < ε) :
    ∃ T : 𝓕.Pad, Small 𝓕 ε T.sys ∧ 𝓕.hullIn (T.sys * X) T.κ Λ < c := by
  classical
  obtain ⟨T, a, b⟩ := ((eventually_width_le_of_mem .univ e).and ((tendsto_hullOver .univ x l).eventually_lt_const ((hullOver_univ x l).trans_lt h))).exists
  exact ⟨T, small_box T.box (by simpa using a), by simpa using b⟩

theorem exists_fills (p : 𝓕.Rational P) (z : 𝓕.Over Z) (t : Tendsto (fun n => (Z n).rank / (Z n).size) 𝓕.𝒰 (𝓝 w)) (w0 : 0 < w) (l : 0 < Λ)
    (u0 : 0 ≤ u) (h : 𝓕.hull (P * Z) Λ < c) (ε0 : 0 < ε) :
    ∃ T K σ e, Small 𝓕 ε T ∧ Fills 𝓕 (T * P) Z K σ e ∧ 0 ≤ e ∧ 𝓕.hull P u + Λ * e ≤ σ * 𝓕.hull K u + w * c := by
  obtain ⟨T, small, lt⟩ := exists_small_pad_hullIn_lt (p.over.mul z) l.le h ε0
  have o := T.over.mul p.over
  obtain ⟨K, k⟩ := skolem.1 ((o.and z).mono fun n h => exists_sections h.1 h.2 (mul_pos l (T.κ_pos n)).le)
  obtain ⟨e, k⟩ := skolem.1 k
  have e0 := (𝓕.lim_mem (k.mono fun _ h => h.1)).1
  have te := 𝓕.tendsto_lim (k.mono fun _ h => h.1)
  have ts := 𝓕.tendsto_lim (f := fun n => (K n).rank / (((T.sys * P) n).rank * (Z n).size)) (a := 0) (b := 2) <| by
    filter_upwards [k, o, z] with n k o z
    have := mul_pos o.pos (size_pos z)
    exact ⟨div_nonneg (Sys.rank_nonneg _) this.le, (div_le_iff₀ this).2 (by linarith [(k.2.1.mono k.1.2).rank_le, mul_pos o.pos z.pos])⟩
  obtain ⟨g, g0, gap⟩ := exists_pos_mul_lt (mul_pos w0 (sub_pos.2 lt)) Λ
  refine ⟨T.sys, K, _, 𝓕.lim e + g, small, ⟨T.rational.mul p, z, ?_, ts⟩, by positivity, ?_⟩
  · filter_upwards [k, te.eventually_le_const (lt_add_of_pos_right _ g0)] with n k using k.2.1.mono
  have v : 𝓕.Over fun n => triv (Z n) := z.mono fun _ => over_triv
  have := T.isPad.hull_le_sub (K := K) (c := w * c - Λ * (𝓕.lim e + g)) (p.over.mul v) u0 ?_ (ts.congr (by simp [mul_assoc]))
  · linarith [(covers_mul p.over v).hull_le (p.over.mul v) p.over u0]
  filter_upwards [k, o, z, (((tendsto_hullIn (T.over.mul (p.over.mul z)) T.κ_pos l.le).mul t).sub (te.const_mul Λ)).eventually_le_const
    (u := w * c - Λ * (𝓕.lim e + g)) (by linarith)] with n k o z b
  simp only [Pi.mul_apply, ← mul_assoc (T.sys n)] at k o b ⊢
  refine ⟨k.2.1.isSub, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (T.κ_pos n).le) (Sys.rank_nonneg _))⟩
  have := size_pos z
  have := T.κ_pos n
  rw [Sys.size_mul, Sys.rank_mul, size_triv, rank_triv, eq_sub_of_add_eq k.2.2]
  field_simp

namespace Fills

omit [∀ n, Complete (Ω n)] in
theorem pos (f : Fills 𝓕 P Z K σ e) : ∀ᶠ n in 𝓕.𝒰, 0 < (P n).rank ∧ 0 < (Z n).size :=
  (f.left.over.and f.right).mono fun _ h => ⟨h.1.pos, size_pos h.2⟩

omit [∀ n, Complete (Ω n)] in
theorem nonneg (f : Fills 𝓕 P Z K σ e) : 0 ≤ σ := ge_of_tendsto f.share (f.pos.mono fun _ h => div_nonneg (Sys.rank_nonneg _) (mul_pos h.1 h.2).le)

omit [∀ n, Complete (Ω n)] in
theorem le (f : Fills 𝓕 P Z K σ e) (t : Tendsto (fun n => (Z n).rank / (Z n).size) 𝓕.𝒰 (𝓝 w)) : σ + w ≤ 1 + e := by
  refine le_of_tendsto (f.share.add t) ?_
  filter_upwards [f.pos, f.sections] with n ⟨a, b⟩ s
  field_simp; linarith [s.rank_le]

theorem pieces (f : Fills 𝓕 P Z K σ e) : ∃ R, (0 < σ → 𝓕.Rational K) ∧ (σ < 1 → 𝓕.Rational R) ∧ σ • 𝓕.cls K + (1 - σ) • 𝓕.cls R ≤ 𝓕.cls P ∧
    ∀ w δ, Tendsto (fun n => (Z n).rank / (Z n).size) 𝓕.𝒰 (𝓝 w) → 1 + 2 * e < σ + (1 + δ) * w → ∀ᶠ n in 𝓕.𝒰, Near δ (P n) (Z n) (R n) := by
  obtain ⟨N, h⟩ := skolem.1 (f.sections.mono fun _ => Sections.near)
  obtain ⟨A, h⟩ := skolem.1 h
  obtain ⟨C, h⟩ := skolem.1 h
  have ⟨v, v0⟩ := null_triv f.right
  have congr {X Y} (x : 𝓕.Rational X) (h : ∀ᶠ n in 𝓕.𝒰, Y n = X n) : 𝓕.Rational Y :=
    Incl.rational (fun ε e => ((Incl.refl x.over ε e).and h).mono fun _ h => h.2.symm ▸ h.1) ((x.over.and h).mono fun _ h => h.2.symm ▸ h.1) x
  have e₁ : ∀ᶠ n in 𝓕.𝒰, sys (N n) (A n) = (P * fun n => triv (Z n)) n := h.mono fun _ h => h.2.2.2.1
  have e₂ : ∀ᶠ n in 𝓕.𝒰, K n = sys (C n) (A n) := h.mono fun _ h => h.2.2.1.symm
  have x := congr (f.left.mul v) e₁
  have c : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C n) ∧ C n ≤ N n := h.mono fun _ h => ⟨h.1, h.2.1⟩
  have s : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ) := f.share.congr' <| by
    filter_upwards [e₁, e₂] with n a b
    rw [← Sys.rank_sys (N n), a, b]; simp
  refine ⟨_, fun p => congr ((x.pieces c s).1 p) e₂, (x.pieces c s).2.1, ?_, fun w δ t l => ?_⟩
  · simpa only [cls_congr e₁, cls_congr e₂, cls_mul f.left v, v0, add_zero] using cls_pieces x c s
  filter_upwards [h, f.pos, (f.share.add (t.const_mul (1 + δ))).eventually_const_le l] with n h ⟨a, b⟩ l
  refine h.2.2.2.2 δ ?_
  field_simp at l; linarith

theorem deficit_nonneg (f : Fills 𝓕 P Z K σ e) (l : 0 ≤ u) : 0 ≤ σ * (u - 𝓕.hull K u) := by
  obtain rfl | s := f.nonneg.eq_or_lt
  · simp
  obtain ⟨_, k, -⟩ := f.pieces
  exact mul_nonneg s.le (sub_nonneg.2 (price_hull_le_parameter₂ (k s).over l))

theorem trim (f : Fills 𝓕 P Z K σ e) (l : 0 ≤ Λ) (u0 : 0 ≤ u) (ε0 : 0 < ε) : ∃ T X s, Small 𝓕 ε T ∧ Fills 𝓕 (T * P) Z X s e ∧ s ≤ σ ∧
    s * (Λ - 𝓕.hull X Λ) ≤ ε ∧ s * (u - 𝓕.hull X u) + (u - Λ) * (σ - s) ≤ σ * (u - 𝓕.hull K u) := by
  classical
  obtain rfl | s0 := f.nonneg.eq_or_lt
  · exact ⟨1, K, 0, small_box .one fun _ => ε0.le, by simpa, by simp [ε0.le]⟩
  obtain ⟨_, k, -⟩ := f.pieces
  have k := (k s0).over
  obtain ⟨T, small, lt⟩ := exists_small_pad_hullIn_lt k l (lt_add_of_pos_right _ (div_pos ε0 s0)) ε0
  obtain ⟨X, s, m⟩ := T.exists_minimises .univ k l
  have g : Fills 𝓕 (T.sys * P) Z X (σ * s) e := by
    refine ⟨T.rational.mul f.left, f.right, ?_, (f.share.mul m.share).congr' ?_⟩
    · filter_upwards [f.sections, m.isSub, T.over] with n a b c using (a.mul c).sub b
    · filter_upwards [k] with n k
      have := k.pos
      simp only [Pi.mul_apply, Sys.rank_mul]; field_simp
  have s1 : s ≤ 1 := le_of_tendsto m.share <| m.isSub.mono fun n ⟨C, N, A, _, l, a, b⟩ => by
    rw [← a, ← b, Sys.rank_sys, Sys.rank_sys]; exact div_le_one_of_le₀ (excess_mono₃ l le_rfl) (by simp)
  have univ {u} (l : 0 ≤ u) : s * (u - 𝓕.hullOver .univ X u) = s * (u - 𝓕.hull X u) := by
    obtain z | p := g.nonneg.eq_or_lt
    · simp [(mul_eq_zero.1 z.symm).resolve_left s0.ne']
    obtain ⟨_, x, -⟩ := g.pieces
    rw [hullOver_univ (x p).over l]
  have a := m.deficit_le k l
  have b := m.deficit_add_le k l u0
  rw [univ l, hullOver_univ k l, Pad.unit_univ] at a
  rw [univ u0, hullOver_univ k u0] at b
  exact ⟨_, _, _, small, g, mul_le_of_le_one_right s0.le s1, by rw [mul_assoc, ← le_div_iff₀' s0]; linarith,
    by linarith [mul_le_mul_of_nonneg_left b s0.le]⟩

end Fills

theorem exists_near [Nonempty ι] (d : Fintype.card ι = 2) (p : 𝓕.Rational P) (z : 𝓕.Over Z)
    (t : Tendsto (fun n => (Z n).rank / (Z n).size) 𝓕.𝒰 (𝓝 w)) (w0 : 0 < w) (r0 : 0 < r) (vol : 𝓕.vol (𝓕.cls P) = r ^ 2)
    (full : r ^ 2 ≤ 𝓕.hull P (r ^ 2)) (b0 : 0 < β) (b1 : β ≤ 1) (g0 : 0 < g) (hi : r ^ 2 + g ≤ Λ) (lo : (β * r) ^ 2 + g ≤ r ^ 2)
    (h : 𝓕.hull (P * Z) Λ < r ^ 2 + c) (c0 : 0 ≤ c) (δ1 : δ < 1) (small : c ≤ g * δ) :
    ∃ (T : ∀ n, Sys (Ω n)) (R : _), 𝓕.Over T ∧ 𝓕.Rational R ∧ (∀ᶠ n in 𝓕.𝒰, Near δ (T n * P n) (Z n) (R n)) ∧
      β * (1 - δ) * (dot (𝓕.cls P) (𝓕.cls R) - 2 * r ^ 2) ≤ c := by
  obtain ⟨c', h, lt⟩ := exists_between (sub_lt_iff_lt_add'.2 h)
  obtain ⟨ε, ε0, gap⟩ := exists_pos_mul_lt (mul_pos w0 (sub_pos.2 lt)) (2 + 2 * β * dot (𝓕.cls P) 𝓕.rulings)
  obtain ⟨T, K, σ, e, t₁, f, e0, a⟩ := exists_fills p z t w0 (by nlinarith) (sq_nonneg r) (sub_lt_iff_lt_add'.1 h) ε0
  obtain ⟨T', X, s, t₂, f', le, b, b'⟩ := f.trim (sq_nonneg (β * r)) (sq_nonneg r) ε0
  have main : s * (r ^ 2 - 𝓕.hull X (r ^ 2)) + g * (1 + 2 * e - w - s) ≤ w * c' := by
    linarith [mul_nonneg (sub_nonneg.2 hi) e0, mul_nonneg (sub_nonneg.2 lo) (sub_nonneg.2 le),
      mul_nonneg (show 0 ≤ r ^ 2 - g by linarith [sq_nonneg (β * r)]) (sub_nonneg.2 (f.le t))]
  have close : 1 + 2 * e < s + (1 + δ) * w := lt_of_mul_lt_mul_left (a := g)
    (by linarith [f'.deficit_nonneg (sq_nonneg r), mul_lt_mul_of_pos_left (lt.trans_le small) w0]) g0.le
  have big : (1 - δ) * w ≤ 1 - s := by linarith [f'.le t]
  have pos := mul_pos (sub_pos.2 δ1) w0
  obtain ⟨R, x, y, cls, near⟩ := f'.pieces
  refine ⟨T' * T, R, (t₂.mul t₁).1.over, y (by linarith), by simpa [mul_assoc] using near w δ t close, ?_⟩
  have cls := dot_mono (.cls P) cls
  simp only [cls_mul t₂.1 (t₁.1.mul p), cls_mul t₁.1 p, dot_add, dot_smul] at cls
  have bog : s * (β * (2 * r ^ 2 - dot (𝓕.cls P) (𝓕.cls X))) ≤ s * (2 * ((β * r) ^ 2 - 𝓕.hull X ((β * r) ^ 2)) + (r ^ 2 - 𝓕.hull X (r ^ 2))) := by
    obtain rfl | s0 := f'.nonneg.eq_or_lt
    exacts [by simp, mul_le_mul_of_nonneg_left (dot_deficit d (x s0) (.cls P) vol r0 b0 b1) s0.le]
  have : (1 - s) * (β * (dot (𝓕.cls P) (𝓕.cls R) - 2 * r ^ 2)) ≤ w * c := by
    linarith [mul_le_mul_of_nonneg_left (cls.trans (add_le_add (t₂.dot_le (.cls P)) (add_le_add (t₁.dot_le (.cls P)) le_rfl))) b0.le,
      congrArg (β * ·) ((vol_eq d _).symm.trans vol), mul_nonneg g0.le (show 0 ≤ 1 + 2 * e - w - s by linarith [f'.le t])]
  rw [mul_right_comm]
  generalize β * (dot (𝓕.cls P) (𝓕.cls R) - 2 * r ^ 2) = y at this
  obtain n | n := le_total y 0
  · exact (mul_nonpos_of_nonpos_of_nonneg n (sub_pos.2 δ1).le).trans c0
  · exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right big n]) w0

end
end Maass.Varieties.Growth
