import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Classes

namespace SteinbergRankThree.Descent.Compare.Link
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open RankTwoForms (Fun Surf)
variable {G : HaarGroup} {B : Base G} {T : Surf B.k} (σ : Link B T) {u : ℕ → ℕ} (top : Tendsto u (hyperfilter ℕ) atTop) {X : ℕ → Sys B.Ω} {Λ w : ℝ}

variable (B) in
theorem exists_narrow_big (p : 0 < w) : ∃ Z, B.V.Finite Z ∧ 0 < B.V.cls Z ⬝ B.V.cls Z ∧
    ∀ᶠ n in hyperfilter ℕ, B.V.Width (Z ^ u n) (w * (scaled B top).unit n) := by
  obtain ⟨C, c⟩ := B.V.pad_width
  obtain ⟨η, n, l⟩ := exists_pos_mul_lt p C
  have := B.V.pads_neBot n
  obtain ⟨Z, ⟨z, -⟩, v⟩ := ((c η n).and (B.v.tower.isSharp.pad_volume n one_half_pos)).exists
  refine ⟨_, .of_width z, v.trans_lt' (by positivity), (scaled_unit (B := B) top).mono fun n e => ?_⟩
  rw [e, mul_comm]; exact width_pow (B.V.width_mono z l.le) _

theorem hull_eq (x : (scaled B top).Over X) (l : 0 ≤ Λ) : (T.V.family.scale u).hull (σ.sys <| X ·) Λ = (scaled B top).hull X (2 * Λ) / 2 := by
  have l' : 0 ≤ 2 * Λ := by positivity
  have k {Z} (z : B.V.Finite Z) (v) := σ.hull_le_of_sq top z v one_half_pos (by simp [σ.dot_cls z z]) x l'
  rw [show 1 / 2 * (2 * Λ) = Λ by ring] at k
  apply le_antisymm <;> refine le_of_forall_pos_le_add fun ε e => ?_
  · obtain ⟨δ, d, h⟩ := Family.hull_mul_le x l' e
    obtain ⟨Z, z, v, w⟩ := exists_narrow_big B top d
    replace h := h _ (w.mono fun _ w => .of_width w d.le)
    rw [mul_comm X] at h
    linarith [(k z v).1.trans h]
  obtain ⟨δ, d, h⟩ := Varieties.hull_mul_le (𝓕 := T.V.family.scale u) (Eventually.mono x fun _ => σ.over) l e
  obtain ⟨C, c, r⟩ := σ.rational_of_width
  obtain ⟨Z, z, v, w⟩ := exists_narrow_big B top (div_pos d c)
  replace h := h _ (r w).1 (r w).2
  rw [mul_comm, ← hull_congr (𝓕 := T.V.family.scale u) (X := fun n => σ.sys (Z ^ u n * X n))
    (Y := (fun n => σ.sys (Z ^ u n)) * fun n => σ.sys (X n)) (Eventually.mono x fun _ => σ.sys_mul (z.over.pow _))] at h
  linarith [(k z v).2]

theorem rational (x : (scaled B top).Over X) (r : (T.V.family.scale u).Rational (σ.sys <| X ·)) : (scaled B top).Rational X := by
  refine ⟨x, fun ε e => ?_⟩
  obtain ⟨C, h⟩ := σ.narrow e
  refine ⟨C * max ‖(T.V.family.scale u).deg (σ.sys <| X ·)‖ 1, (eventually_gt_atTop 0).mono fun j p => ?_⟩
  have eq : ∀ᶠ n in (T.V.family.scale u).𝒰, ((σ.sys <| X ·) ^ j) n = σ.sys (X n ^ j) := Eventually.mono x fun _ x => (σ.sys_pow x j).symm
  rw [mul_assoc C]
  refine h (u := u) (X := (X · ^ j)) (x.pow j) ((r.pow j).congr eq) (by positivity) fun i => ?_
  rw [← Varieties.deg_congr eq, Varieties.deg_pow r, mul_comm]
  gcongr; exact le_max_of_le_left ((le_abs_self _).trans (norm_le_pi_norm ((T.V.family.scale u).deg _) i))

end SteinbergRankThree.Descent.Compare.Link
