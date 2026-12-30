import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Growth.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Values
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes

namespace SteinbergRankThree.Descent.Base.Over.Hom

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology Surface.Var

variable {G : HaarGroup} {A : Base G} {B N E : A.Over} {l : N.Hom E} {r : B.Hom E} {X M : Sys B.Ω} {X' : Sys E.Ω} {T : Frame A.Ω G A.P}

variable (r) in
theorem sys_pad (m : T ∈ A.v.frames) (α) : r.sys (B.v.pad (B.ground.frame T) α) = E.v.pad (E.ground.frame T) α := by
  rw [pad, pad, ← Frame.K_zero _ B.v.pt, ← Frame.K_zero _ E.v.pt, ← r.fn_K m, ← r.fn_K m]
  exact Sys.map_sys _ (B.v.field_K (B.ground.mem m) _) (B.v.field_K (B.ground.mem m) _)

theorem eventually_basePads {w : ℝ} {Q : Sys B.Ω × ℝ → Prop} : (∀ᶠ p in B.V.pads w, Q p) ↔
    ∀ T ∈ A.v.frames, T.width = w → ∀ᶠ α in (⊥ : Level G).thin, Q (B.v.pad (B.ground.frame T) α, 1 / α.area) := by
  refine eventually_pads.trans ?_
  rw [B.frames_eq, Set.forall_mem_image]
  exact forall₂_congr fun T m => by rw [(B.ground.width_eq m).trans (one_mul _)]

variable (r X X') in
def Degenerates : Prop := ∀ (m : ℕ) (M : Sys B.Ω), M.Over B.v.const B.v.field → ∀ Λ ≥ 0, (X' ^ m * r.sys M).hull E.v.const Λ ≤ (X ^ m * M).hull B.v.const Λ

namespace Degenerates

theorem finite {X' : Sys N.Ω} (h : r.Degenerates X (l.sys X')) (x : B.V.Finite X) (o : X'.Over N.v.const N.v.field) : N.V.Finite X' := by
  refine ((N.v.tower.growthLe_iff o (d := B.H ⬝ B.V.cls X)).1 fun ε e => ?_).1
  obtain ⟨K, k, g⟩ := (B.v.tower.growthLe_iff x.over).2 ⟨x, le_rfl⟩ ε e
  refine ⟨K, k, g.mono fun w g => eventually_basePads.2 fun T m e => ?_⟩
  filter_upwards [eventually_basePads.1 g T m e, B.v.tower.thin_fits (B.ground.mem m), N.v.tower.thin_fits (N.ground.mem m)] with α g b n
  have := Divisor.area_pos.2 b.ne_zero
  have p : 0 ≤ 1 / α.area * (K * w ^ 2) := by have := one_pos.trans k; positivity
  have le := h 1 _ b.over _ p
  rw [pow_one, pow_one, r.sys_pad m, ← l.sys_pad m, ← Sys.map_mul _ N.v.const_le o n.over, mul_comm X, mul_comm X'] at le
  exact (l.hull_sys (n.over.mul o) p).ge.trans (le.trans g)

variable (h : r.Degenerates X X') (x : B.V.Finite X) (x' : E.V.Finite X')
include h x x'

theorem volume_le (m : B.V.Finite M) : E.V.cls (X' * r.sys M) ⬝ E.V.cls (X' * r.sys M) ≤ B.V.cls (X * M) ⬝ B.V.cls (X * M) := by
  have v := E.V.cls_dot_nonneg (X' * r.sys M) (X' * r.sys M)
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨η, ⟨p, q⟩, (z : 0 < η)⟩ := (((hasVolume (x.mul m) _ v _ (half_pos e)).and (hasVolume (x'.mul (r.finite m)) _ v _ (half_pos e))).and
    self_mem_nhdsWithin).exists
  obtain ⟨n, ⟨p, q⟩, n₀⟩ := ((p.and q).and (eventually_gt_atTop 0)).exists
  obtain ⟨T, t, w⟩ := A.v.exists_frame (w := η * n) (by positivity)
  obtain ⟨α, ⟨p, q⟩, f⟩ := (((eventually_basePads.1 p T t w).and (eventually_basePads.1 q T t w)).and (B.v.tower.thin_fits (B.ground.mem t))).exists
  have := Divisor.area_pos.2 f.ne_zero
  have κ : 0 ≤ 1 / α.area * (n : ℝ) ^ 2 := by positivity
  have le := div_le_div_of_nonneg_right (h n _ (f.over.mul (m.over.pow n)) _ (mul_nonneg κ v)) κ
  rw [sys, Sys.map_mul _ B.v.const_le f.over (m.over.pow n), Sys.map_pow _ B.v.const_le m.over, ← sys, r.sys_pad t, mul_left_comm (X ^ n),
    mul_left_comm (X' ^ n), ← mul_pow, ← mul_pow] at le
  have := (sub_le_iff_le_add.1 (abs_sub_le_iff.1 q).2).trans (add_le_add le_rfl (le.trans (sub_le_iff_le_add.1 (abs_le.1 p).2)))
  grw [min_self, min_le_left] at this
  linarith

theorem dot_le {ξ : B.SurfaceClass} (n : Nef ξ) : E.V.cls X' ⬝ r.cl ξ ≤ B.V.cls X ⬝ ξ := by
  refine n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun M m t p => ?_
  rw [map_smul, dot_smul, dot_smul]
  refine mul_le_mul_of_nonneg_left (le_of_not_gt fun lt => ?_) p
  obtain ⟨j, large⟩ := exists_lt_nsmul (sub_pos.2 lt) (B.V.cls X ⬝ B.V.cls X / 2)
  have le := h.volume_le x x' (m.pow j)
  rw [cls_mul x' (r.finite (m.pow j)), cls_mul x (m.pow j), ← r.cl_cls (m.pow j), cls_pow m] at le
  simp only [map_smul, add_dot, dot_add, smul_dot, dot_smul, dot_cl, dot_comm (r.cl _) (E.V.cls X'), dot_comm (B.V.cls M) (B.V.cls X)] at le
  rw [nsmul_eq_mul] at large
  linarith [E.V.cls_dot_nonneg X' X']

end Degenerates

end SteinbergRankThree.Descent.Base.Over.Hom
