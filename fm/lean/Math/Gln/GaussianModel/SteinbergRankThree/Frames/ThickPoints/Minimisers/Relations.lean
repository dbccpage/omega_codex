import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.ShadowComparison
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls SteinbergRankThree.Core Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T : Frame Ω G P} {ψ α : Profile G} {R U : Set Site} {A B J M N Y : Ω.Sub Unit} {ε κ τ c r : ℝ}

structure Sees (ψ : Profile G) (κ : ℝ) (R : Set Site) (M J : Ω.Sub Unit) : Prop where
  cell : S.IsCell ψ
  mem : v.field M
  on : On R M
  pos : 0 < κ
  le_one : κ ≤ 1
  excessEqMulActs₂ {Y : Ω.Sub Unit} : On R Y → exc Y J = κ * v.acts ψ Y M

namespace Sees
variable {v} (h : v.Sees ψ κ R M J)
include h

theorem layer_le_shade (τ) : lay ⊤ R J (τ * κ) ≤ v.shade ψ τ M := by
  have o := v.on_shade h.cell h.mem h.on τ
  have m := shadowLayer_maximises (k := ⊤) trivial o J (τ * κ)
  rw [h.excessEqMulActs₂ o, h.excessEqMulActs₂ on_shadowLayer] at m
  exact v.le_shade h.cell h.mem (le_of_mul_le_mul_left (by linarith) h.pos)

theorem excess_const_eq_mul (c : v.const Y) (o : On R Y) : exc Y J = κ * exc Y M := by rw [h.excessEqMulActs₂ o, v.acts_const_left h.cell h.mem c]

theorem layer_le_floor (τ) : lay v.const R J (τ * κ) ≤ v.floor τ M := by
  have o := v.on_floor h.on τ
  have m := shadowLayer_maximises (v.const_floor τ M) o J (τ * κ)
  rw [h.excess_const_eq_mul (v.const_floor ..) o, h.excess_const_eq_mul shadowLayer_mem on_shadowLayer] at m
  rw [floor_eq] at *
  exact (Flags.isWeight_excess ..).le_flag shadowLayer_mem le_top (le_of_mul_le_mul_left (by linarith) h.pos)

end Sees

theorem thin_sees (m : T ∈ v.frames) (f : S.Fits T ψ) (z : ψ ≠ 0) (w : ψ.area ≤ T.width ^ 2) (a : v.field M) (c : R.Countable) (o : On R M)
    (d : Disjoint T.sites R) (e : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ {Y U}, v.const Y → Y ≤ T.space → U ⊆ R → On (T.sites ∪ U) Y →
      ∃ κ J D, v.Sees ψ κ R M J ∧ v.const D ∧ (∀ τ, On U (lay ⊤ R D τ)) ∧ exc D J ≤ κ * (exc Y (T.K v.pt α ⊔ M) / (T.unit * α.area) + ε) ∧
        ∀ N, On R N → exc N D = κ * (exc (T.space ⊓ N) Y / T.unit / ψ.area) := by
  have p := (f.isCell z).pos; have u := T.unit_pos; have q := T.width_pos
  have t : v.dom T M := ⟨a, On.compl o d⟩
  obtain ⟨C, i, n⟩ := v.rich.exists_cancel (E' := ⊥) (Class.bot _) (v.const_space m)
    (bot_lt_iff_ne_bot.2 fun h => by have := T.rk_space; simp [h, u.ne', q.ne'] at this) T.countable (Class.bot _) T.on_space c
  have h := v.excess_jets_le_excess_mark (U := ⊥) m f v.tower.small (by simp [Level.Fixes]) (v.fieldAt_bot.ge a) t.2 (by positivity : 0 < ε * (T.unit * ψ.area))
  rw [Level.thin_bot] at h
  filter_upwards [h, S.thin_isCell] with α h k Y U y l s oY
  replace k := k.pos
  have x : On C.newᶜ Y := On.mono oY (by sites [C.disjoint, n, s])
  have j : On C.newᶜ (v.jets T ψ M) := On.mono (v.on_jets m f t o) (by sites [C.disjoint, n])
  have b {N : Ω.Sub Unit} (o : On R N) : On (T.sites ∪ C.new)ᶜ N := On.compl o (Set.disjoint_union_left.2 ⟨d, n⟩)
  refine ⟨ψ.area / T.width ^ 2, C.down (v.jets T ψ M), C.down Y, ⟨f.isCell z, a, o, by positivity, div_le_one_of_le₀ w (by positivity), fun {Z} o => ?_⟩,
    i.down (Class.bot _) y, fun τ => On.mono (on_shadowLayer_top (C.on_down oY)) (by sites [d, n]), ?_, fun N o => ?_⟩
  · rw [C.excess_down_right_eq_div (b o) j, v.acts_eq m f t (On.compl o d)]; simp [T.rk_space]; field_simp
  · have h := h v (.refl _) rfl Y y (by simpa)
    rw [Frame.mark, pow_unit, pow_unit, ← sup_inf_assoc_of_le _ (T.K_le ..), inf_comm, excess_inf_right_of_le₂ l] at h
    rw [C.excess_down x j]; simp only [pow_unit, inf_eq_left.2 l, sup_bot_eq, rk_bot, sub_zero, T.rk_space]
    grw [h]; apply le_of_eq; field_simp
  · rw [C.excess_down_right_eq_div (b o) x]; simp [T.rk_space, inf_comm]; field_simp

theorem exists_pad_relations (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (n : v.const N) (p : 0 < exc N B) (d : Disjoint T.sites U)
    (oN : On U N) (oB : On U B) (l : α.area < r) : ∃ Y, v.const Y ∧ Y ≤ T.space ⊓ N ∧ On (T.sites ∪ U) Y ∧ ∃ a ≥ 0, ∃ b ≥ 0,
      exc Y (T.K v.pt α ⊔ B) / (T.unit * α.area) = a * exc N B ∧ exc (T.space ⊓ N) Y / T.unit = b * exc N B ∧
        b + r * a ≤ α.area * (v.pad T α * sys N B).hull v.const (r / α.area) ∧
          ∀ s ≥ 0, α.area * (v.pad T α * sys N B).hull v.const (s / α.area) ≤ b + s * a := by
  have q := (f.isCell z).pos; have u := T.unit_pos; have t := q.trans l
  have c := v.const.inf (v.const_space m) n
  have e (s) : α.area * (v.pad T α * sys N B).hull v.const s = rawHull v.const s (T.space ⊓ N) (T.K v.pt α ⊔ B) / (T.unit * exc N B) := by
    have k := sys_mul_of_disjoint d T.on_space (T.on_K v.pt α) oN oB
    rw [pad, k, Sys.hull_sys, ← Sys.rank_sys, ← k, Sys.rank_mul, ← pad, v.rank_pad f, Sys.rank_sys]; field_simp
  have k := v.floor_le_const c (inf_le_left (b := T.K v.pt α ⊔ B)) ((div_lt_one t).2 l)
  have x {K} (y : v.const K) := v.floor_max y (α.area / r) (T.space ⊓ N ⊓ (T.K v.pt α ⊔ B))
  have o := v.on_floor (A := T.space ⊓ N ⊓ (T.K v.pt α ⊔ B)) (U := T.sites ∪ U) (Class.inf _ (Class.inf _ (On.mono T.on_space Set.subset_union_left)
    (On.mono oN Set.subset_union_right)) (Class.sup _ (On.mono (T.on_K ..) Set.subset_union_left) (On.mono oB Set.subset_union_right))) (α.area / r)
  have y := v.const_floor (α.area / r) (T.space ⊓ N ⊓ (T.K v.pt α ⊔ B))
  generalize v.floor _ _ = Y at *
  refine ⟨Y, y, k, o, _, div_nonneg (div_nonneg (exc_nonneg ..) (by positivity)) p.le, _,
    div_nonneg (div_nonneg (exc_nonneg ..) u.le) p.le, (div_mul_cancel₀ _ p.ne').symm, (div_mul_cancel₀ _ p.ne').symm, ?_, fun s h => ?_⟩
  · grw [e, ← le_unnormalisedHull_of_le (c := exc (T.space ⊓ N) Y + r / α.area * exc Y (T.K v.pt α ⊔ B)) c (by positivity)]
    · apply le_of_eq; field_simp
    intro K y h
    have x := mul_le_mul_of_nonneg_left (x y) (div_pos t q).le
    simp only [excess_inf_right_of_le₂ h, excess_inf_right_of_le₂ k, mul_sub, ← mul_assoc, div_mul_div_cancel₀ q.ne', div_self t.ne'] at x
    rw [excess_of_ge₂ h, excess_of_ge₂ k]; linarith
  · grw [e, rawHull_le (by positivity) y]; apply le_of_eq; field_simp

theorem exists_spectator_width (e : S.IsCell ψ) : ∃ w > 0, ∀ {R : Set Site}, R.Countable →
    ∃ T ∈ v.frames, T.width = w ∧ S.Fits T ψ ∧ ψ.area ≤ T.width ^ 2 ∧ Disjoint T.sites R := by
  obtain ⟨w, p, a, b⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (S.bound * ψ.peak)).and
    ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop ψ.area))).exists
  refine ⟨w, p, fun c => ?_⟩
  obtain ⟨T, m, rfl, d⟩ := v.exists_frame_off c p
  exact ⟨T, m, rfl, ⟨v.subset m, e.small, a⟩, b, d⟩

end SteinbergRankThree.Surface.Var
