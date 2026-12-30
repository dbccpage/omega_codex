import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles

namespace Maass.Varieties.Printed.Sheaves
open GaussianFoundations GaussianFoundations.Galois Filter Topology Real
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y Z X' Y' Q : ∀ n, Sys (Ω n)} {G : ℚ → ∀ n, Sys (Ω n)} {s t : ℚ} {θ : ℝ}

variable (𝓕) in
def Divides (X Y : ∀ n, Sys (Ω n)) : Prop := ∃ E, 𝓕.Even E 0 ∧ 𝓕.Incl X (Y * E)

namespace Divides

omit [∀ n, Complete (Ω n)] in
theorem of_incl (h : 𝓕.Incl X Y) : Divides 𝓕 X Y := ⟨1, .one, by rwa [mul_one]⟩

theorem trans : Divides 𝓕 X Y → Divides 𝓕 Y Z → Divides 𝓕 X Z := fun ⟨E, e, h⟩ ⟨E', e', h'⟩ =>
  ⟨E' * E, by simpa using e'.mul e, mul_assoc Z E' E ▸ h.comp (h'.mul_right e.over)⟩

theorem mul : Divides 𝓕 X Y → Divides 𝓕 X' Y' → Divides 𝓕 (X * X') (Y * Y') := fun ⟨E, e, h⟩ ⟨E', e', h'⟩ =>
  ⟨E * E', by simpa using e.mul e', mul_mul_mul_comm Y E Y' E' ▸ h.mul h'⟩

theorem cls_le (h : Divides 𝓕 X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) : 𝓕.cls X ≤ 𝓕.cls Y := by
  obtain ⟨E, e, h⟩ := h
  simpa [cls_mul y e.rational, cls_eq_zero (congrFun e.deg_eq)] using h.cls_le x (y.mul e.rational)

theorem deg_le (h : Divides 𝓕 X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) (i) : 𝓕.deg X i ≤ 𝓕.deg Y i := by
  obtain ⟨E, e, h⟩ := h
  simpa [deg_mul y e.rational, e.deg_eq] using h.deg_le x (y.mul e.rational) i

end Divides

variable (𝓕) in
def Agree (X Y : ∀ n, Sys (Ω n)) : Prop := Divides 𝓕 X Y ∧ Divides 𝓕 Y X

theorem agree_of_eq (x : 𝓕.Over X) (y : 𝓕.Over Y) (e : 𝓕.Even X' 0) (e' : 𝓕.Even Y' 0) (h : X * X' = Y * Y') : Agree 𝓕 X Y :=
  ⟨⟨Y', e', h ▸ incl_mul x e.over⟩, X', e, h ▸ incl_mul y e'.over⟩

variable (𝓕) in
structure Ray (G : ℚ → ∀ n, Sys (Ω n)) : Prop where
  even {t : ℚ} : 0 < t → 𝓕.Even (G t) (𝓕.deg (G t))
  add {s t : ℚ} : 0 < s → 0 < t → Agree 𝓕 (G s * G t) (G (s + t))

variable (𝓕) in
structure FullRay (G : ℚ → ∀ n, Sys (Ω n)) : Prop extends Ray 𝓕 G where
  hull {t : ℚ} {Λ} : 0 < t → 0 ≤ Λ → 𝓕.hull (G t) Λ = min (t ^ Fintype.card ι * 𝓕.vol (𝓕.cls (G 1))) Λ

namespace Ray
variable (g : Ray 𝓕 G)
include g

omit [∀ n, Complete (Ω n)] in
theorem rational (p : 0 < t) : 𝓕.Rational (G t) := (g.even p).rational

omit [∀ n, Complete (Ω n)] in
theorem scale (p : 0 < t) : Ray 𝓕 fun s => G (s * t) :=
  ⟨fun q => g.even (mul_pos q p), fun a b => by simpa only [add_mul] using g.add (mul_pos a p) (mul_pos b p)⟩

theorem pow (p : 0 < t) {m : ℕ} (m0 : 0 < m) : Agree 𝓕 (G t ^ m) (G (m * t)) := by
  have r := Divides.of_incl (Incl.refl (g.even p).over)
  induction m, m0 using Nat.le_induction with
  | base => simpa using ⟨r, r⟩
  | succ m m0 h =>
    have a := g.add (s := m * t) (mul_pos (Nat.cast_pos.2 m0) p) p
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ⟨(h.1.mul r).trans a.1, a.2.trans (h.2.mul r)⟩

theorem divides (p : 0 < s) (l : s < t) : Divides 𝓕 (G s) (G t) := by
  simpa using (Divides.of_incl (incl_mul (g.even p).over (g.even (sub_pos.2 l)).over)).trans (g.add p (sub_pos.2 l)).1

theorem cls_eq (p : 0 < t) : 𝓕.cls (G t) = (t : ℝ) • 𝓕.cls (G 1) := by
  have key {t} (p : 0 < t) {m : ℕ} (m0 : 0 < m) : 𝓕.cls (G (m * t)) = (m : ℝ) • 𝓕.cls (G t) := by
    have x := (g.rational p).pow m
    have y := g.rational (t := m * t) (by positivity)
    rw [← cls_pow (g.rational p)]
    exact ((g.pow p m0).2.cls_le y.over x).antisymm ((g.pow p m0).1.cls_le x.over y)
  obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 p).le
  have e : t.den * t = m * 1 := by simp [e]
  have := key p t.den_pos
  rw [e, key one_pos (Nat.cast_pos (α := ℚ).1 (by rw [← mul_one (m : ℚ), ← e]; positivity))] at this
  refine smul_right_injective _ (show (t.den : ℝ) ≠ 0 by simp) ?_
  simp only [← this, smul_smul]
  congr 1
  exact_mod_cast (e.trans (mul_one _)).symm

theorem exists_cut (q : 𝓕.Over Q) (h : 𝓕.Incl (G 1) Q) (θ0 : 0 < θ) : ∀ᶠ l : ℕ in atTop, ∃ P V j, (𝓕.Even P fun _ => θ) ∧ 𝓕.Rational V ∧
    𝓕.Incl (G l⁻¹) V ∧ 𝓕.Timed V j l ∧ 𝓕.HasCut V j ((1 - θ) * exp (-l)) (Q * P) := by
  obtain ⟨α, α0, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (𝓕.deg (G 1) i))).exists
  have small (c : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const θ0
  filter_upwards [eventually_gt_atTop 0, small α, small (cutConst (Fintype.card ι) * (α / θ) ^ 2)] with l l0 h₁ h₂
  have p : (0 : ℚ) < (l : ℚ)⁻¹ := by positivity
  have a := g.pow p l0
  rw [mul_inv_cancel₀ (by positivity)] at a
  obtain ⟨d, E, e, i⟩ := a
  obtain ⟨Z, z, thin⟩ := exists_thin 𝓕
  have v := (g.even p).mul z
  have inc := incl_mul (g.even p).over z.over
  obtain ⟨j, time⟩ := exists_timed v.over (thin _) l.cast_nonneg
  obtain ⟨T, κ, t, o⟩ := exists_isPad (a := fun _ => θ) v.over.pow fun _ => θ0
  have c := t.hasCut (α := α / l) time v (fun r => (o r).1) (fun i => by
    have := d.deg_le ((g.even p).over.pow l) (g.rational one_pos) i
    rw [deg_pow (g.rational p)] at this
    rw [add_zero, le_div_iff₀' (by positivity)]; exact this.trans (le i)) h₁
  obtain ⟨E, e, d⟩ := d
  have w := t.box.even.mul (e.mul (z.pow l))
  refine ⟨_, _, j, by simpa using w, v.rational, inc, time, (c.incl time ?_ (q.mul w.over)).mono ?_⟩
  · rw [Nat.floor_natCast, mul_pow, mul_left_comm Q, ← mul_assoc Q]
    exact ((d.comp (h.mul_right e.over)).mul_right (z.over.pow l)).mul_left t.box.even.over
  · gcongr
    exact le_trans (le_of_eq (by field_simp)) h₂

end Ray
end
end Maass.Varieties.Printed.Sheaves
