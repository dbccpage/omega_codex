import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Defs

noncomputable section
namespace RankTwoForms.Diagonals.Colength
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Stable Filter Topology Jets

theorem absorbed {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {T : 𝓕.Frame} {B X a} (b : 𝓕.Box B 1)
    (x : 𝓕.Box X a) (h : ∀ m : ℕ, T.Counts (X * B ^ m)) : 𝓕.Absorbed (T.sys * X) T.κ := fun ε e => by
  have t (i) : Tendsto (fun m : ℕ => 1 + (1 + a i) / m) atTop (𝓝 (1 + 0)) := (tendsto_const_div_atTop_nhds_zero_nat _).const_add _
  obtain ⟨m, l, m0⟩ := ((((t 0).mul (t 1)).eventually_lt_const (u := 1 + ε / 2) (by linarith)).and (eventually_gt_atTop 0)).exists
  have v := T.isPad.box.mul (x.mul (box_pow b m))
  have k {Λ} (l : 0 ≤ Λ) := ((h m).computes Λ l).trans (v.hull_eq l)
  simp only [Fin.prod_univ_two, Pi.add_apply, Pi.one_apply, mul_one] at k
  have a0 (i) : 0 ≤ a i := x.even.nonneg i
  have hi := eventually_hull_le (c := (1 + ε / 2) * m ^ 2) (Λ := 2 * m ^ 2) v.even.over T.isPad.unit_pos (by positivity) (by
    grw [k (by positivity), min_le_left]; field_simp at l; linarith)
  have lo := eventually_le_hull (c := (1 - ε / 2) * m ^ 2) (Λ := m ^ 2) v.even.over T.isPad.unit_pos (by positivity) (by
    rw [k (by positivity), min_eq_right (by rw [sq]; apply mul_le_mul <;> linarith [a0 0, a0 1, m.cast_nonneg (α := ℝ)])]
    exact mul_lt_of_lt_one_left (by positivity) (by linarith))
  filter_upwards [hi, lo, box_pow b m ε e] with n hi lo ⟨V, box, eq⟩
  refine ⟨V, _, by simpa, box, ?_⟩
  simp only [eq, Fin.prod_univ_two, Pi.one_apply, mul_one, Pi.mul_apply, mul_assoc, ← sq, mul_comm (T.κ n)] at hi lo ⊢
  linarith

variable {K L : Ground} (O : Origin K) (B : Ball) (u : ℕ → ℕ)

structure Thin where
  fat : MovingFatPoint₂ O B u
  (pad rest : ℕ → Sys (Fun K.k))
  width : ℝ
  isPad : (K.scaled u).IsPad pad fat.frame.κ fun _ => width
  box : (K.scaled u).Box rest fun _ => 1 - width
  eq : ∀ᶠ n in hyperfilter ℕ, pad n * rest n = fat.frame.sys n

def thins : Filter (Thin O B u) := comap Thin.fat (fatPointFilter O B u) ⊓ comap Thin.width (𝓝 0)

variable {O B u} {X : ℕ → Sys (Fun K.k)} {Z : ℕ → Sys (Fun L.k)} {Λ : ℝ}

theorem tendsto_fat_fatPointFilter : Tendsto Thin.fat (thins O B u) (fatPointFilter O B u) := tendsto_inf_left tendsto_comap
theorem tendsto_width : Tendsto Thin.width (thins O B u) (𝓝 0) := tendsto_inf_right tendsto_comap

theorem of_thins {P : MovingFatPoint₂ O B u → Prop} (h : ∀ᶠ p in thins O B u, P p.fat) : ∀ᶠ T in fatPointFilter O B u, P T := by
  obtain ⟨⟨s, δ⟩, ⟨m, d⟩, h⟩ := (((basis_sets _).comap _).inf (Metric.nhds_basis_closedBall.comap _)).eventually_iff.1 h
  filter_upwards [m] with T m
  obtain ⟨P, F, t, l, p, f, e⟩ := T.frame.split δ d
  exact @h ⟨T, P, F, t, p, f, e⟩ ⟨m, by simpa [abs_of_pos (p.pos 0)]⟩

namespace Thin
variable (p : Thin O B u) (f : K.Hom L)

abbrev κ := p.fat.frame.κ

theorem κ_pos (n) : 0 < p.κ n := p.isPad.unit_pos n

theorem line : (K.scaled u).Line p.pad := p.isPad.box.line

theorem isPad_seq : (L.scaled u).IsPad (seq f p.pad) p.κ fun _ => p.width := by
  obtain ⟨k, F, z, b, h⟩ := p.fat.frame.swallows
  exact (changes f u).isPad p.isPad (.of_mul ⟨k, F, z, b, fun Λ l =>
    (hullIn_congr (p.eq.mono fun n => congrArg (· * F n)) (.of_forall fun _ => rfl)).trans_le (h Λ l)⟩ p.line.over p.box.even.over p.κ_pos)

end Thin

theorem tendsto_seq (f : K.Hom L) (z : (L.scaled u).Over Z) (l : 0 ≤ Λ) :
    Tendsto (fun p : Thin O B u => (L.scaled u).hullIn (seq f p.pad * Z) p.κ Λ) (thins O B u) (𝓝 ((L.scaled u).hull Z Λ)) := by
  refine tendsto_order.2 ⟨fun c h => .of_forall fun p => h.trans_le ((p.isPad_seq f).hull_le z l), fun c h => ?_⟩
  obtain ⟨S, h, s⟩ := (((tendsto_hullIn_map (changes f u) z l).eventually_lt_const h).and ((changes f u).eventually_isPad₂ _)).exists
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 h) Λ
  obtain ⟨δ, d, k⟩ := exists_corankDominated (L.scaled u) e
  obtain ⟨F, b⟩ := (K.scaled u).exists_box (a := 1) (by simp)
  filter_upwards [tendsto_fat_fatPointFilter.eventually (eventually_countable_forall.2 fun m : ℕ => fatPointFilter_line (S.box.line.mul (b.line.pow m))),
    eventually_all.2 fun i => tendsto_width.eventually_le_const (mul_pos d (S.width_pos i))] with p a w
  have ab := absorbed (T := p.fat.frame.map (changes f u)) ((changes f u).box b) s.box fun m => by
    have := (Frame.counts_map (changes f u) (a m).line).2 (by simpa using (a m).counts 0)
    rwa [changes_sys, seq_mul, seq_pow] at this
  have o := (p.isPad_seq f).box.even.over.mul s.box.even.over
  replace ab := ab.incl p.κ_pos ((Frame.line _).over.mul s.box.even.over) o fun ε e => by
    filter_upwards [incl_mul o ((changes f u).box p.box).even.over ε e, p.eq] with n i q
    simpa only [Frame.map_sys, changes_sys, Pi.mul_apply, Jets.seq, ← q, map_mul, mul_right_comm] using i
  have := (k .univ s (p.isPad_seq f) .one (by rwa [mul_one]) (fun i m => ⟨w i, by simpa using (mul_pos d (S.width_pos i)).le⟩) (by simp)).hullIn_le z l
  simp only [Finset.compl_univ, Finset.prod_empty, mul_one] at this
  linarith

theorem tendsto_pad (x : (K.scaled u).Over X) (l : 0 ≤ Λ) :
    Tendsto (fun p : Thin O B u => (K.scaled u).hullIn (p.pad * X) p.κ Λ) (thins O B u) (𝓝 ((K.scaled u).hull X Λ)) :=
  (changes K.id u).hull x l ▸ (tendsto_seq K.id ((changes K.id u).over x) l).congr fun p => by
    rw [← (changes K.id u).hullIn (p.line.over.mul x) p.κ_pos l, changes_sys, changes_sys, seq_mul]

theorem tendsto_vol (x : (K.scaled u).Rational X) :
    Tendsto (fun p : Thin O B u => (K.scaled u).vol ((K.scaled u).cls (p.pad * X))) (thins O B u) (𝓝 ((K.scaled u).vol ((K.scaled u).cls X))) := by
  have t := ((tendsto_width (O := O) (B := B) (u := u)).smul_const (K.scaled u).rulings).add_const ((K.scaled u).cls X)
  rw [zero_smul, zero_add] at t
  simpa only [vol_eq_dot, cls_mul (Thin.line _).rational x, (Thin.isPad _).box.cls_cube.1] using (t.dot_cl t).div_const 2

end RankTwoForms.Diagonals.Colength
