import Gln.GaussianModel.MaassForms.Variety.Degree.ProductDistribution

namespace Maass.Height
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Degree
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Height k F} {X Y K : Sys Ω} {Λ D D' m m' t t' η η' : ℝ}

def Block (h : Height k F) (X : Sys Ω) (D m t η : ℝ) : Prop := ∃ μ, h.HasLaw X t η μ ∧ ∫ s, |s - D| ∂μ ≤ m * X.rank

theorem even_iff_block (x : X.Over k F) : h.Even X D t η ↔ h.Block X D t t η := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  simp only [h.even_sys n a, Block, hasLaw_sys, IsEven, h.emb.exc_apply_apply (h.le n) a, Sys.rank_sys]
  refine ⟨fun ⟨B, b, l, d, g, e⟩ => ?_, fun ⟨_, ⟨B, m, s⟩, e⟩ => ⟨B, m.subq.1, m.subq.3, m.near, m.margin, by rwa [h0_add_h1 m.subq, s]⟩⟩
  have s : IsSubbundlePair B (h.emb N) := ⟨b, (h.neutral n).1, l⟩
  exact ⟨_, ⟨B, ⟨n, a, p, s, d, g⟩, rfl⟩, by rwa [← h0_add_h1 s]⟩

theorem Even.block (e : h.Even X D t η) (x : X.Over k F) : h.Block X D t t η := (even_iff_block x).1 e

theorem block_one (h : Height k F) (t : ℝ) : h.Block 1 0 0 t 0 := ⟨_, h.hasLaw_one t, by simp⟩

theorem exists_block (h : Height k F) (x : X.Over k F) (l : 0 ≤ Λ) : ∃ η, h.Block X 0 (h.tilt X Λ - Λ * η) Λ η := by
  obtain ⟨η, μ, m, -, e, -⟩ := h.exists_hasLaw x l
  exact ⟨η, μ, m, ((integral_congr_ae (m.nonneg.mono fun _ p => by simpa)).trans e).le⟩

namespace Block
variable (b : h.Block X D m t η)
include b

theorem «over» : X.Over k F := b.choose_spec.1.over
theorem error_nonneg : 0 ≤ η := b.choose_spec.1.error_nonneg
theorem nonneg : 0 ≤ m := nonneg_of_mul_nonneg_left ((integral_nonneg fun _ => abs_nonneg _).trans b.choose_spec.2) b.over.pos

theorem mono (a : m ≤ m') (l : t ≤ t') (e : η ≤ η') : h.Block X D m' t' η' :=
  Exists.imp (fun _ x => ⟨x.1.mono l e, x.2.trans (mul_le_mul_of_nonneg_right a X.rank_nonneg)⟩) b

theorem even (a : m ≤ t') (l : t ≤ t') (e : η ≤ η') : h.Even X D t' η' := (even_iff_block b.over).2 (b.mono a l e)

theorem shift (D' : ℝ) : h.Block X D' (m + |D - D'| * (1 + η)) t η := by
  obtain ⟨μ, x, e⟩ := b
  have := x.finite
  have i := integral_abs_conv (ν := .dirac 0) x.integrable (integrable_dirac (by simp)) D (D' - D)
  simp at i
  exact ⟨μ, x, by linarith [mul_le_mul_of_nonneg_right x.mass_le (abs_nonneg (D - D'))]⟩

theorem mul (b' : h.Block Y D' m' t η') : h.Block (X * Y) (D + D') (m * (1 + η') + m' * (1 + η)) t (η + η' + η * η') := by
  have ⟨μ, x, e⟩ := b
  have ⟨ν, y, e'⟩ := b'
  have := x.finite; have := y.finite
  refine ⟨_, x.mul y, (integral_abs_conv x.integrable y.integrable ..).trans ?_⟩
  rw [Sys.rank_mul]
  linarith [mul_le_mul y.mass_le e (integral_nonneg fun _ => abs_nonneg _) (measureReal_nonneg.trans y.mass_le),
    mul_le_mul x.mass_le e' (integral_nonneg fun _ => abs_nonneg _) (measureReal_nonneg.trans x.mass_le)]

theorem tilt_sub (s : K.IsSub k X) (l : 0 ≤ Λ) : K.rank * h.tilt K Λ ≤ D * K.rank + (m + (|D| + Λ) * η) * X.rank := by
  obtain ⟨C, N, A, c, le, rfl, rfl⟩ := s
  obtain ⟨μ, x, e⟩ := b
  obtain ⟨B, ⟨n, a, -, s, d, -⟩, rfl⟩ := hasLaw_sys.1 x
  have q := h.neutral c
  have le := h.emb.mono (h.le c) (h.le n) le
  have d := (dist_inf_le _ _ (h.emb C)).trans d
  rw [inf_right_comm, inf_eq_right.2 le] at d
  have r := (le_abs_self _).trans ((abs_mul D _).trans_le (mul_le_mul_of_nonneg_left ((abs_rk_sub_le ..).trans (dist_comm (α := h.L.Sub Unit) .. ▸ d)) (abs_nonneg D)))
  rw [← h0_add_h1 s, Sys.rank_sys] at e
  rw [Sys.rank_sys, Sys.rank_sys, h.excess_mul_tilt_eq_tiltHt c a l, ← h.emb.exc_apply_apply (h.le c) a, excess_eq_rank_sub_rank_inf₂ (h.emb C)]
  linarith [tiltHt_le l (Bdl.inf s.1 q.1) (h.emb C ⊓ h.emb A), mul_le_mul_of_nonneg_left d l, ht_sup_add_inf s.1 q.1, q.2, h1_nonneg s (-D),
    le_h0 s (Bdl.sup s.1 q.1) le_sup_left (sup_le s.3 le) (-D), congr(D * $(rk_sup_add_inf B (h.emb C)))]

theorem tilt_le (l : 0 ≤ Λ) : h.tilt X Λ ≤ D + m + (|D| + Λ) * η :=
  le_of_mul_le_mul_left ((b.tilt_sub ⟨_, _, _, b.over.1, le_rfl, X.sys_source, X.sys_source⟩ l).trans_eq (by ring)) b.over.pos

theorem le_tilt (p : 0 ≤ D) (l : D ≤ Λ) (l' : t ≤ Λ) : D - m - (D + Λ) * η ≤ h.tilt X Λ := by
  obtain ⟨_, ⟨N, A, B, x, rfl, rfl⟩, e⟩ := b
  have n := h.neutral x.1
  obtain ⟨B', b, le, -, w⟩ := exists_tiltHt (p.trans l) n (inf_le_left (b := h.emb A))
  rw [← h0_add_h1 x.subq, Sys.rank_sys] at e
  rw [h.tilt_sys (h.le x.1) x.2, le_div_iff₀ x.pos, ← w]
  have d := dist_triangle_right B B' (h.emb N ⊓ h.emb A)
  rw [dist_eq_excess_add_excess B B'] at d
  linarith [le_ht n x.subq ⟨b, n.1, le⟩ x.margin D, h0_nonneg x.subq (-D), mul_le_mul_of_nonneg_left (abs_le.1 x.rank).1 p,
    mul_le_mul_of_nonneg_right l (exc_nonneg B' B), mul_le_mul_of_nonneg_right l' (exc_nonneg B B'), mul_le_mul_of_nonneg_left d (p.trans l),
    mul_le_mul_of_nonneg_left x.near (p.trans l)]

end Block

theorem block_of_tilt (x : X.Over k F) (l : 0 < Λ) (e : h.tilt X Λ ≤ m) (e' : m ≤ Λ * η) : h.Block X 0 m Λ η := by
  obtain ⟨η', b⟩ := h.exists_block x l.le
  exact b.mono (by linarith [mul_nonneg l.le b.error_nonneg]) le_rfl (le_of_mul_le_mul_left (by linarith [b.nonneg]) l)

theorem tilt_mul_le (h : Height k F) (x : X.Over k F) (y : Y.Over k F) (l : 0 ≤ Λ) :
    h.tilt (X * Y) Λ ≤ h.tilt X Λ + h.tilt Y Λ + h.tilt X Λ * h.tilt Y Λ / Λ := by
  obtain rfl | p := l.eq_or_lt
  · simp
  obtain ⟨η, b⟩ := h.exists_block x l
  obtain ⟨η', b'⟩ := h.exists_block y l
  refine ((b.mul b').tilt_le l).trans ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ p]
  simp only [add_zero, abs_zero]
  linarith [mul_nonneg b.nonneg b'.nonneg]

theorem tilt_mul_le_two (h : Height k F) (x : X.Over k F) (y : Y.Over k F) (l : 0 ≤ Λ) : h.tilt (X * Y) Λ ≤ h.tilt X Λ + 2 * h.tilt Y Λ := by
  linarith [h.tilt_mul_le x y l, div_le_of_le_mul₀ l (h.tilt_nonneg Y l)
    ((mul_le_mul_of_nonneg_right (h.tilt_le_self x l) (h.tilt_nonneg Y l)).trans_eq (mul_comm ..))]

theorem Even.mono (e : h.Even X D t η) (l : t ≤ t') (l' : η ≤ η') : h.Even X D t' η' := by
  obtain ⟨B, b, le, d, g, e⟩ := e
  exact ⟨B, b, le, d.trans (by gcongr; simp), g.mono (neg_le_neg l), e.trans (by gcongr; simp)⟩

theorem even_one (h : Height k F) (l : 0 ≤ t) (e : 0 ≤ η) : h.Even 1 0 t η := (h.block_one t).even l le_rfl e

theorem Even.tilt_le (e : h.Even X D t η) (x : X.Over k F) (l : 0 ≤ Λ) : h.tilt X Λ ≤ D + t + (|D| + Λ) * η := (e.block x).tilt_le l

theorem Even.mul (e : h.Even X D t η) (e' : h.Even Y D' t η) (x : X.Over k F) (y : Y.Over k F) (l : η ≤ 1) : h.Even (X * Y) (D + D') (4 * t) (3 * η) := by
  have b := e.block x
  have := b.nonneg; have := b.error_nonneg
  apply (b.mul (e'.block y)).even <;> nlinarith

end
end Maass.Height
