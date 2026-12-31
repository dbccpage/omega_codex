import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.VanishingSubsystemsCost.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.Nagata.Numerical

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety Hodge.Fixed Hodge.Family
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {X Y Y' Z D : Sys Ω} {r w w' c δ ε θ : ℝ}

theorem Hodge.Variety.cls_le_of_isSub {V : Hodge.Variety Ω} (x : V.Finite X) (s : Y.IsSub V.const X) (e : Y.rank = X.rank) : V.cls Y ≤ V.cls X := by
  refine cls_le_of_incl ?_ (x.of_isSub s (e ▸ x.over.pos)) x
  obtain ⟨C, N, A, -, l, rfl, rfl⟩ := s
  exact Sys.incl_sys l (by simp) (by simpa using e.ge)

theorem Hodge.Family.chord_le_vol {V : Hodge.Variety Ω} {𝓕 : Family V} {W : ℕ → Sys Ω} (x : 𝓕.Rational W) (w0 : 0 ≤ w) (r0 : 0 < r)
    (lo : w ^ 2 ≤ 𝓕.hull W (w ^ 2)) : (r * w + 𝓕.hull W (r ^ 2)) / (r + w) ≤ √(𝓕.vol W) := by
  have e : r / w * w ^ 2 = r * w := by obtain rfl | p := w0.eq_or_lt <;> [simp; field_simp]
  have := sum_hull_le (s := .univ) (c := ![r / w / (r + w), 1 / (r + w)]) (Λ := ![w ^ 2, r ^ 2]) x
    (fun a _ => by fin_cases a <;> dsimp <;> positivity) (fun a _ => by fin_cases a <;> dsimp <;> positivity) fun u u0 => by
      obtain ⟨t, t0, rfl⟩ : ∃ t, 0 ≤ t ∧ t ^ 2 = u := ⟨_, Real.sqrt_nonneg u, Real.sq_sqrt u0⟩
      suffices r / w * min (t ^ 2) (w ^ 2) + min (t ^ 2) (r ^ 2) ≤ t * (r + w) by
        rw [← div_le_iff₀ (by positivity)] at this; rw [Real.sqrt_sq t0, Fin.sum_univ_two]; convert this using 1; simp; ring
      obtain a | a := le_total w t
      · grw [min_le_right _ (w ^ 2), e]
        obtain b | b := le_total t r
        · grw [min_le_left]; nlinarith
        obtain c | c := le_total w r
        · grw [min_le_right]; nlinarith
        · grw [min_le_right]; nlinarith
      obtain rfl | p := w0.eq_or_lt
      · obtain rfl := t0.antisymm a; simp
      grw [min_le_left _ (w ^ 2)]
      have h₁ : r / w * t ^ 2 ≤ t * r := by field_simp; nlinarith
      grw [h₁, min_le_left]; nlinarith
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  grw [← this, ← lo, ← e]
  exact le_of_eq (by ring)

namespace Surface.Var.Fresh
variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] {z : P} (o : v.Fresh z) {E : Profile G}

abbrev Fixed (X : Sys Ω) : Prop := o.var.variety.Finite X

variable {o}

theorem Fixed.new (x : o.Fixed X) : v.variety.Finite X := X.sys_source ▸ o.incl.towerHom.finite x
theorem Fixed.cl (x : o.Fixed X) : o.incl.towerHom.cl (o.var.variety.cls X) = v.variety.cls X := (Hom.cl_cls _ x).trans (congrArg _ X.sys_source)
omit [v.Pointed] in
theorem Fixed.old (x : o.Fixed X) : o.IsOverBaseField X := x.over

omit [IsRich Ω] [v.Pointed] in
theorem isSub_new (s : Y.IsSub o.old.const X) : Y.IsSub v.const X := let ⟨C, N, A, c, h⟩ := s; ⟨C, N, A, o.le.const c, h⟩

theorem Van.finite (h : o.Van E δ Z X) (x : o.Fixed X) (e : Z.rank = X.rank) : v.variety.Finite Z := x.new.of_isSub h.isSub (e ▸ x.over.pos)

variable (o) in
theorem exists_eq_const_base {α : Type} [Countable α] {X : α → ℕ → Sys Ω} (x : ∀ a, v.variety.powers.Over (X a)) :
    ∃ p, v.variety.powers.IsBase p ∧ (∀ a, v.variety.powers.Late p (X a)) ∧ (∀ᶠ n in v.variety.powers.𝒰, o.Fixed (p n).1) ∧
      Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹ • v.variety.cls (p n).1) v.variety.powers.𝒰 (𝓝 0) := by
  let 𝓕 := v.variety.powers
  obtain ⟨k, h, pos, top⟩ := ((slow_pads x).and (𝓕.slow_width_pos.and slow_tendsto)).exists
  have := 𝓕.neBot_pads pos
  obtain ⟨p, ⟨b, l⟩, e⟩ := (h.and (pads_of_eventually (P := fun n p => o.Fixed p.1 ∧ ‖v.variety.cls p.1‖ ≤ 𝓕.unit n / k n * (‖v.H‖ + 1))
    (.of_forall fun n => .and (v.tower.eventually_pads.2 fun T m _ => (o.var.tower.thin_fits (o.frames_eq.ge m)).mono fun α f => f.finite)
      ((v.tower.tendsto_pads (pos n)).norm.eventually_le_const (by rw [norm_smul, Real.norm_of_nonneg (pos n).le]; linarith [pos n]))))).exists
  refine ⟨p, b, l, e.mono fun _ h => h.1, squeeze_zero_norm' (e.mono fun n h => ?_) ((tendsto_const_div_atTop_nhds_zero_nat (‖v.H‖ + 1)).comp top)⟩
  grw [norm_smul, Real.norm_of_nonneg (by positivity), h.2]
  exact le_of_eq (by simp only [𝓕, powers_unit, Function.comp]; field_simp)

theorem exists_step (x : o.Fixed X) (s : Y.IsSub o.old.const X) (ry : Y.rank = X.rank) (rd : D.rank = X.rank) (rz : Z.rank = Y.rank)
    (d : v.variety.Finite D) (f : v.variety.Finite Z) {E : ℕ → Profile G}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, o.Van (E n) ε (up D n) (up X n) ∧ o.Van (E n) ε (up Z n) (up Y n))
    (w0 : 0 ≤ w) (w1 : 0 ≤ w') (r0 : 0 < r) (lo : w ^ 2 ≤ v.variety.cls Z ⬝ v.variety.cls Z) (hi : v.variety.cls Y ⬝ v.variety.cls Y ≤ r ^ 2)
    (cost : v.variety.cls X ⬝ v.variety.cls X - v.variety.cls D ⬝ v.variety.cls D < c)
    (lt : w' < (r * w + (v.variety.cls Y ⬝ v.variety.cls Y - c)) / (r + w)) (e : 0 < ε) :
    ∃ᶠ q : ℕ × v.variety.Cl in atTop ×ˢ 𝓝 0, ∃ p W, o.Fixed p ∧ v.variety.cls p = (q.1 + 1 : ℝ) • q.2 ∧ o.Van (E q.1) ε W (p * up Y q.1) ∧
      W.rank = (p * up Y q.1).rank ∧ w' ^ 2 * (q.1 + 1) ^ 2 ≤ v.variety.cls W ⬝ v.variety.cls W := by
  have y : o.Fixed Y := x.of_isSub s (ry ▸ x.over.pos)
  have fin (a) : v.variety.Finite (![X, D, Y] a) := by fin_cases a; exacts [x.new, d, y.new]
  obtain ⟨p, b, late, old, small⟩ := o.exists_eq_const_base fun a => (rational_up (fin a)).over
  set 𝓕 := v.variety.powers
  obtain ⟨Λ, Λ0, big⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun a => eventually_ge_atTop (𝓕.vol (up (![X, D, Y] a))))).exists
  have lim (a) {L} (l : Λ ≤ L) := Saturation.tendsto_hull_div_vol (late a) b (pure_up (fin a)) (Λ0.le.trans l) ((big a).trans l)
  have two : Λ ≤ 2 * Λ := by linarith
  obtain ⟨W, hW⟩ := Eventually.choice (l := (𝓕.𝒰 : Filter ℕ)) (r := fun n W => o.Van (E n) ε W ((p n).1 * up Y n) ∧ ((p n).1 * up Z n).IsSub v.const W ∧
      W.rank = ((p n).1 * up Y n).rank ∧ ((p n).1 * up Y n).size - W.size ≤ c * ((p n).2 * 𝓕.unit n ^ 2) * ((p n).1 * up Y n).rank) <| by
    filter_upwards [old, b.pos, 𝓕.le_atTop (h (ε / 3) (by positivity)),
      (((lim 0 two).sub (lim 0 le_rfl)).div_const Λ).eventually_le_const (u := ε / 3) (by simpa),
      ((lim 0 two).sub (lim 1 two)).eventually_le_const (u := c) (by rwa [vol_up (fin 0), vol_up (fin 1)])] with n q κ ⟨vd, vz⟩ h₁ h₂
    have u := 𝓕.unit_pos n
    replace vd := vd.mul_right (x.old.pow _) q.old; replace vz := vz.mul_right (y.old.pow _) q.old
    simp only [mul_comm _ (p n).1] at vd vz
    obtain ⟨K, vk, le⟩ := vd.inf (Y := (p n).1 * up Y n) (Λ := (p n).2 * 𝓕.unit n ^ 2 * Λ) (q.old.mul (x.old.pow _))
      ((s.pow x.old.source _).mul_left q.old.source) (by simp [ry]) (by simp [rd]) (by positivity)
    obtain ⟨W, vw, sz, sk⟩ := vz.sup vk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_div, div_div, mul_left_comm _ (2 : ℝ), show v.variety.const = v.const from rfl] at h₁ h₂
    refine ⟨W, vw.mono le_rfl (by linarith), sz, vw.isSub.rank_le.antisymm (le_trans (by simp [rz]) sz.rank_le), ?_⟩
    grw [← sk.size_le, le, (div_le_iff₀ (by positivity)).1 h₂]
    exact Sys.rank_nonneg _
  have py := b.rational.mul (rational_up y.new)
  have share : 𝓕.HasShare W (fun n => (p n).1 * up Y n) 1 := ⟨hW.mono fun _ h => h.1.isSub, tendsto_const_nhds.congr' <| by
    filter_upwards [hW, py.over] with n h q; rw [h.2.2.1]; exact (div_self q.pos.ne').symm⟩
  have rat : 𝓕.Rational W := share.rational py one_pos
  have inner : 𝓕.HasShare (fun n => (p n).1 * up Z n) W 1 := ⟨hW.mono fun _ h => h.2.1, tendsto_const_nhds.congr' <| by
    filter_upwards [hW, rat.over] with n h q; rw [eq_div_iff q.pos.ne', h.2.2.1]; simp [rz]⟩
  have h₁ := (b.null.mul_hull (rational_up f).over (sq_nonneg w)).ge.trans ((one_mul _).ge.trans (inner.hull_le rat.over (sq_nonneg w)))
  have h₂ := (late 2).hull_le_sub (sq_nonneg r) share (hW.mono fun _ h => h.2.2.2)
  rw [hull_up f (sq_nonneg _), min_eq_right lo] at h₁
  rw [hull_up (fin 2) (sq_nonneg _), min_eq_left (by exact hi), one_mul, ← sub_le_iff_le_add] at h₂
  have vol : w' ^ 2 < 𝓕.vol W := (Real.lt_sqrt w1).1 (lt.trans_le (le_trans (by gcongr; exact h₂) (chord_le_vol rat w0 r0 h₁)))
  obtain ⟨C, C0, norm⟩ := exists_norm_le_dot v.tower.timelike_H
  have key := vol_le_cls (B := C * (1 + v.H ⬝ v.variety.cls Y)) rat (by
    filter_upwards [hW, old, (((continuous_const (y := v.H)).hodgeDot continuous_id).tendsto _ |>.comp small).eventually_le_const (u := 1) (by simp)]
      with n h q l
    have q' : o.Fixed ((p n).1 * up Y n) := q.mul (y.pow _)
    refine ⟨h.1.finite q' h.2.2.1, ?_⟩
    simp only [Function.comp, id, dot_smul, inv_mul_le_iff₀ (n.cast_add_one_pos (α := ℝ))] at l
    grw [norm _ (nef_cls _), v.tower.nef_H.dot_le (cls_le_of_isSub q'.new h.1.isSub h.2.2.1), up_apply, cls_mul q.new (y.new.pow _), cls_pow y.new,
      dot_add, dot_smul, l]
    exact le_of_eq (by simp [𝓕]; ring)) (sub_pos.2 vol)
  refine ((tendsto_id'.2 𝓕.le_atTop).prodMk small).frequently (Eventually.frequently ?_)
  filter_upwards [hW, old, key] with n h q l
  exact ⟨_, _, q, (smul_inv_smul₀ (by positivity) _).symm, h.1, h.2.2.1, by simpa [𝓕] using l⟩

end Surface.Var.Fresh
end SteinbergRankThree
