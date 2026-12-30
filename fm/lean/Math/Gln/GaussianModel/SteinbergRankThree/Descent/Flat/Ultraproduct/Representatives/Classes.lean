import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Representatives.Degrees
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Representatives.Positivity

noncomputable section

namespace SteinbergRankThree.Descent.Base.Terms
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Variety Filter Topology

variable {G : HaarGroup} {B F : Base G} {𝓕 : Family F.V} {σ : Terms B F 𝓕} {X Y : ℕ → Sys F.Ω} {X' Y' : Sys B.Ω} {D : F.SurfaceClass}

theorem eq_zero_of_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [LorentzAxis E] {h a : E} (p : 0 < h ⬝ h) (o : h ⬝ a = 0)
    (l : 0 ≤ a ⬝ a) : a = 0 := by
  obtain ⟨h, t, o⟩ : ∃ h, Timelike h ∧ h ⬝ a = 0 := by
    obtain l | l := lt_or_gt_of_ne fun e : axis ⬝ h = 0 => p.not_ge (by rw [dot_self, e]; simp)
    exacts [⟨-h, ⟨by simpa, by simpa⟩, by simpa⟩, ⟨h, ⟨p, l⟩, o⟩]
  obtain ⟨C, c, k⟩ := t.exists_norm_le
  simpa using show ‖a‖ ^ 2 ≤ 0 by grw [k, o]; linarith [mul_nonneg c.le (mul_nonneg t.pos.le l)]

theorem Rep.dot_cls (h : σ.Rep X X') (k : σ.Rep Y Y') (x : B.V.Finite X') (y : B.V.Finite Y') : 𝓕.cls X ⬝ 𝓕.cls Y = B.V.cls X' ⬝ B.V.cls Y' := by
  have a := h.rational x
  have b := k.rational y
  have e := Family.vol_mul a b
  simp only [(h.mul k).vol_eq (a.mul b) (x.mul y), h.vol_eq a x, k.vol_eq b y, cls_mul x y, add_dot, dot_add, dot_comm (B.V.cls Y') (B.V.cls X')] at e
  linarith [Family.dot_cls a b]

variable (σ)

theorem exists_cl : ∃ j : B.SurfaceClass →L[ℝ] 𝓕.SequenceClass, (∀ a b, j a ⬝ j b = a ⬝ b) ∧ ∀ X X', σ.Rep X X' → B.V.Finite X' → j (B.V.cls X') = 𝓕.cls X := by
  choose! r h using fun X (x : B.V.Finite X) => σ.exists_rep x.over
  obtain ⟨j, a, b⟩ := B.V.exists_isometry (fun X => 𝓕.cls (r X)) fun X Y x y => (h X x).dot_cls (h Y y) x y
  obtain ⟨Z, _, z, p, -⟩ := B.V.exists_timelike
  replace z : B.V.Finite Z := .of_width z
  refine ⟨j, a, fun X X' k x => (b _ x).trans (sub_eq_zero.1 (eq_zero_of_orthogonal (p.trans_eq ((h Z z).dot_cls (h Z z) z z).symm) ?_ ?_))⟩
  · simp [(h Z z).dot_cls k z x, (h Z z).dot_cls (h _ x) z x]
  · simp [k.dot_cls k x x, k.dot_cls (h _ x) x x, (h _ x).dot_cls k x x, (h _ x).dot_cls (h _ x) x x]

@[irreducible] def cl : B.SurfaceClass →L[ℝ] 𝓕.SequenceClass := σ.exists_cl.choose

@[simp] theorem dot_cl (a b : B.SurfaceClass) : σ.cl a ⬝ σ.cl b = a ⬝ b := by unfold cl; exact σ.exists_cl.choose_spec.1 a b

variable {σ} in
theorem Rep.cl_cls (h : σ.Rep X X') (x : B.V.Finite X') : σ.cl (B.V.cls X') = 𝓕.cls X := by unfold cl; exact σ.exists_cl.choose_spec.2 _ _ h x

theorem dot_H {δ : ℝ} (d : 0 < δ) : 0 ≤ 𝓕.fixed F.H ⬝ σ.cl B.H ∧ F.H ⬝ F.H + 2 * (𝓕.fixed F.H ⬝ σ.cl B.H) + B.H ⬝ B.H ≤ (2 + 3 * δ) ^ 2 := by
  obtain ⟨T, t, w⟩ := F.v.exists_frame one_pos
  have := B.V.pads_neBot (mul_pos one_pos one_pos)
  have lim := (F.v.tower.tendsto_pad t).prodMap (B.v.tower.tendsto_pads (mul_pos one_pos one_pos))
  rw [w, mul_smul, one_smul, one_smul, one_smul, ← nhds_prod_eq] at lim
  have closed : IsClosed {a : F.SurfaceClass × B.SurfaceClass | 0 ≤ 𝓕.fixed a.1 ⬝ σ.cl a.2 ∧ a.1 ⬝ a.1 + 2 * (𝓕.fixed a.1 ⬝ σ.cl a.2) + a.2 ⬝ a.2 ≤ (2 + 3 * δ) ^ 2} :=
    .and (isClosed_le (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) (by fun_prop))
  refine closed.mem_of_tendsto lim ((((F.v.tower.thin_fits t).and ((F.v.tower.tendsto_width 1).eventually_le_const (lt_add_of_pos_right 1 d))).prod_mk
    (σ.pads one_pos one_pos (lt_add_of_pos_right 1 d) d)).mono ?_)
  rintro ⟨α, p⟩ ⟨⟨f, l⟩, P, r, width, -⟩
  have x : 𝓕.Rational P := .of_width (.of_forall fun n => by simpa only [mul_one] using width n)
  have y := 𝓕.rational_line f.finite
  simp only [Set.mem_ofPred, Prod.map]
  rw [r.cl_cls (r.finite x), 𝓕.fixed_cls f.finite, Family.dot_cls y x, ← r.vol_eq x (r.finite x), ← (𝓕.pure_line f.finite).2, ← Family.vol_mul y x]
  refine ⟨Family.inter_nonneg y x, vol_le_of_width ?_⟩
  filter_upwards [(𝓕.large.const_mul_atTop d).eventually_ge_atTop (1 + δ)] with n big
  exact (((f.width.mono (w.symm ▸ l : _ ≤ 1 + δ)).pow _).mul (width n)).mono (by grw [Nat.ceil_lt_add_one (𝓕.unit_pos n).le]; linarith)

theorem cl_H : σ.cl B.H = 𝓕.fixed F.H := by
  have le : 𝓕.fixed F.H ⬝ σ.cl B.H ≤ 1 := by
    by_contra! lt
    obtain ⟨δ, d, h⟩ := (near_zero (f := fun δ => (2 + 3 * δ) ^ 2) (g := fun _ => 1 + 2 * (𝓕.fixed F.H ⬝ σ.cl B.H) + 1) (by linarith)).exists_gt
    exact h.not_ge (by simpa using (σ.dot_H d).2)
  have p := (σ.dot_H one_pos).1
  generalize e : 𝓕.fixed F.H ⬝ σ.cl B.H = c at le p
  have k := sub_eq_zero.1 (eq_zero_of_orthogonal (h := 𝓕.fixed F.H) (a := σ.cl B.H - c • 𝓕.fixed F.H) (by simp) (by simp [e])
    (by simpa [dot_comm (σ.cl B.H) (𝓕.fixed _), e] using (mul_le_of_le_one_left p le).trans le))
  have : c * c = 1 := by simpa [k] using σ.dot_cl B.H B.H
  rw [k, show c = 1 by nlinarith, one_smul]

theorem exists_proj : ∃ p : F.SurfaceClass →L[ℝ] B.SurfaceClass, ∀ a b, p a ⬝ b = 𝓕.fixed a ⬝ σ.cl b :=
  have ⟨d, e⟩ := B.V.exists_dual
  ⟨(d.comp (form.flip.comp σ.cl).flip).comp 𝓕.fixed, fun _ _ => e ..⟩

@[irreducible] def proj : F.SurfaceClass →L[ℝ] B.SurfaceClass := σ.exists_proj.choose

theorem proj_dot (a b) : σ.proj a ⬝ b = 𝓕.fixed a ⬝ σ.cl b := by unfold proj; exact σ.exists_proj.choose_spec a b

variable {σ} in
theorem Rep.proj_dot (h : σ.Rep X X') (x : B.V.Finite X') (a) : σ.proj a ⬝ B.V.cls X' = a ⬝ 𝓕.proj X := by
  rw [σ.proj_dot, h.cl_cls x, Family.dot_proj (h.rational x)]

theorem proj_H : σ.proj F.H = B.H := ext_dot fun _ => by rw [proj_dot, ← σ.cl_H, dot_cl]

theorem le_proj_sq (a : F.SurfaceClass) : a ⬝ a ≤ σ.proj a ⬝ σ.proj a := by
  have e : (𝓕.fixed a - σ.cl (σ.proj a)) ⬝ (𝓕.fixed a - σ.cl (σ.proj a)) = a ⬝ a - σ.proj a ⬝ σ.proj a := by
    simp [dot_comm (σ.cl _) (𝓕.fixed a), ← proj_dot]
  by_contra! lt
  rw [← sub_pos, ← e] at lt
  simp [eq_zero_of_orthogonal (h := σ.cl B.H) (by simp) (by rw [dot_comm]; simp [← proj_dot]) lt.le] at lt

theorem proj_act (g : G) (a : F.SurfaceClass) : σ.proj (F.act g a) = B.act g (σ.proj a) := by
  have : (form (σ.proj (F.act g a))).comp (B.act g) = form (σ.proj a) := ext_cls fun X' x => by
    obtain ⟨X, r⟩ := σ.exists_rep x.over
    change _ ⬝ (Surface.Var.Map.act B.v g).towerHom.cl _ = _ ⬝ _
    rw [Variety.Hom.cl_cls _ x, r.proj_dot x, ← dot_act g a]
    exact ((r.act g).proj_dot ((Surface.Var.Map.act B.v g).towerHom.finite x) _).trans (congrArg _ (Surface.Var.proj_shift (r.rational x) g))
  refine ext_dot fun X => ?_
  rw [← act_one (B.V.cls X), ← inv_mul_cancel g, act_mul, dot_act]
  exact DFunLike.congr_fun this _

theorem nef_proj (n : Nef D) : Nef (σ.proj D) := nef_of_forall_nonneg fun _ => nonneg_of_mono (form (σ.proj D)) fun N' M' A' x y l e => by
  obtain ⟨c, a, p⟩ := Sys.over_sys.1 x.over
  obtain ⟨d, -, q⟩ := Sys.over_sys.1 y.over
  obtain ⟨N, u, h⟩ := σ.lift_const c
  obtain ⟨M, v, k⟩ := σ.lift_const d
  obtain ⟨A, a⟩ := σ.exists_lifts a
  replace h := inf_eq_left.2 l ▸ h.inf k
  replace u (i) := F.v.const.inf (u i) (v i)
  have r := h.rep a (.of_forall u) c p
  have s := k.rep a (.of_forall v) d q
  have share := Family.hasShare_sys (𝓕 := 𝓕) (.of_forall fun i => ⟨u i, inf_le_right⟩) ((h.tendsto a).div (k.tendsto a) q.ne')
  rw [e, div_self q.ne'] at share
  exact (r.proj_dot x D).trans_le ((n.dot_le ((share.incl.covers r.terms s.terms).proj_le (s.rational y) r.terms)).trans (s.proj_dot y D).ge)

theorem isTrue_proj (d : F.IsTrue D) : B.IsTrue (σ.proj D) :=
  d.map _ σ.proj_H (by rw [dot_comm, proj_dot, cl_H, Family.dot_fixed, dot_comm]) σ.nef_proj

theorem shorter (D : F.SurfaceClass) : Shorter B F (σ.proj D) D := fun s c => by simpa only [map_sum, map_smul, proj_act] using σ.le_proj_sq (∑ g ∈ s, c g • F.act g D)

end SteinbergRankThree.Descent.Base.Terms
