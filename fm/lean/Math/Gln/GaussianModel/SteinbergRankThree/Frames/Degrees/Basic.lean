import Gln.GaussianModel.SteinbergRankThree.Frames.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Relations
import Gln.GaussianModel.SteinbergRankThree.Surface.Sections

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {X Y : Sys Ω} {d d' : ℝ}

namespace DegLe

theorem mono (x : v.DegLe X d) (l : d ≤ d') : v.DegLe X d' := ⟨x.over, fun m r e => (x.rad_le m r e).mono fun _ h => by linarith⟩

theorem of_forall_covers (x : X.Over v.const v.field) (h : ∀ ε > 0, ∃ Y, v.DegLe Y (d + ε) ∧ Sys.Covers v.const ε Y X) : v.DegLe X d := by
  refine ⟨x, fun {T r ε} m p e => ?_⟩
  obtain ⟨δ, z, s⟩ := exists_pos_mul_lt e (2 + r)
  obtain ⟨Y, y, c⟩ := h δ z
  filter_upwards [y.rad_le m p z, eventually_tower_fits m] with α h f
  linarith [(c.mul_left f.over).rad_le (one_div_pos.2 (Divisor.area_pos.2 f.ne_zero)) p.le]

theorem of_covers (x : v.DegLe X d) (y : Y.Over v.const v.field) (c : Sys.Covers v.const 0 X Y) : v.DegLe Y d :=
  of_forall_covers y fun _ e => ⟨X, x.mono (by linarith), c.mono e.le⟩

end DegLe

variable [v.Pointed]

theorem DegLe.prod {α : Type*} {s : Finset α} {X : α → Sys Ω} {d : α → ℝ} (x : ∀ a ∈ s, v.DegLe (X a) (d a)) :
    v.DegLe (∏ a ∈ s, X a) (∑ a ∈ s, d a) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons a s _ i => simpa using (x a (by simp)).mul (i fun b m => x b (by simp [m]))

variable (v)

theorem exists_degLe_of_deficit : ∃ K > 0, ∀ {B : Ω.Sub Unit} {C : ℝ}, v.field B → B ≠ ⊤ →
    (∀ T ∈ v.frames, On T.sitesᶜ B → v.deficit T B ≤ C / T.width) → v.DegLe (sys ⊤ B) (K * C / exc ⊤ B) := by
  refine ⟨1 / 2, one_half_pos, fun {B C} b z h => ?_⟩
  have q : 0 < exc ⊤ B := (exc_nonneg ..).lt_of_ne' (by simpa)
  refine degLe_of_wide (Sys.over_sys.2 ⟨v.const.top, b, q⟩) fun δ p D _ W => ?_
  obtain ⟨T, m, w, o⟩ : ∃ T ∈ v.frames, W ≤ T.width ∧ On T.sitesᶜ B := by
    obtain ⟨T, m, w⟩ := v.exists_frame (w := max W 1) (by positivity)
    obtain ⟨R, c, o⟩ := exists_on B
    obtain ⟨g, j⟩ := Site.exists_disjoint T.countable c
    exact ⟨T.move g, v.move_mem m g, by simp [w], On.compl o j.symm⟩
  have wp := T.width_pos
  have u := T.unit_pos
  have s := v.isSection_Γ m ⟨b, o⟩
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (a := 2 * T.width * δ * (T.unit * exc ⊤ B)) (by positivity) ((T.width + D) ^ 2)
  refine ⟨T, m, w, Eventually.frequently ?_⟩
  filter_upwards [s.thin e, eventually_tower_fits m] with α thin f
  have ar := Divisor.area_pos.2 f.ne_zero
  have one (K : Ω.Sub Unit) : K.pow Unit = K := by ext; simp
  have n : 0 ≤ (T.width + D) ^ 2 / α.area := by positivity
  rw [T.excess_mark_right _ _ s.le, one, sup_comm] at thin
  have le := (rawHull_le (N := T.space) n s.const).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left thin n))
  rw [excess_of_ge₂ (s.le.trans (one _).le), T.rk_space, show (T.width + D) ^ 2 / α.area * (ε * α.area) = (T.width + D) ^ 2 * ε by field_simp] at le
  have h := h T m o
  rw [deficit, T.rk_space, show rk B = 1 - exc ⊤ B by simp [excess_of_ge₂ le_top]] at h
  field_simp at h
  rw [pad_mul_sys_off (Class.top _) o, Sys.hull_sys, excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) (Class.top _) o, S.exc_K f.fits, inf_top_eq]
  generalize rawHull v.const _ T.space _ = H at *
  field_simp
  linarith

end SteinbergRankThree.Surface.Var
