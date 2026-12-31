import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.SolutionBound

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit
open Grand.Limit Filter Topology Strong RamanujanBound RamanujanBound.Axes
open Transport hiding along
open Products.Rough (shift)
open FormsAsCovers.Tests.Mods (res ext_res)

theorem Strong.Full.leg {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Y : X.Over} {H} {𝒯 U a} {h u : Deg H} {E : Y.Cx H} {τ : Test H} (full : Full X 𝒯 U ∅ a) (a0 : 0 ≤ a)
    (am : IsAmple (Y.all.rich H) h) (has : IsConvex (h.1 - U)) (thick : IsThick E) (p : IsPencil (Y.all.axes H) u) (nef : u ∈ (Y.all.rich H).nef)
    (admits : ∀ m : ℕ, (m : ℝ) • τ ∈ 𝒯 (h + m • u)) : τ (shift u E.obj.chi) = τ E.obj.chi := by
  obtain ⟨x, y, rfl, deg, no⟩ := p
  have e : (res x E).obj.chi = shift x.g E.obj.chi - E.obj.chi := funext fun c => eq_sub_of_add_eq' ((chi_additive _ _ c (ext_res x E)).symm.trans (Frame.chi_shift E x.g c))
  by_contra ne
  obtain ⟨m, big⟩ := exists_lt_nsmul (abs_pos.2 (sub_ne_zero.2 ne)) (a * (size h E + size h ((Shear.tw _ _ x.g).obj E)))
  have wide := am.add (nsmul_mem nef m)
  have le := full (E := res x E) wide (Eq.subst (motive := IsConvex) (add_sub_right_comm ..).symm (Divisors.add_mem has (v := (m • x.g).1) (nsmul_mem nef m)))
    (thick_iff.2 (squeeze_zero (fun _ => thin_nonneg ..) (fun _ => (isSize_thin ..).le₃ (ext_res x E)) 
      (by simpa only [add_zero] using! (thick.tendsto wide.nef).add ((thick.twist x.g).tendsto wide.nef))))
    (by simp [IsAnnihilatedByEquations]) _ (admits m)
  grw [size_res, loss_pencil no deg, e, LinearMap.smul_apply, map_sub, smul_eq_mul, abs_mul, Nat.abs_cast, ← nsmul_eq_mul] at le
  exact big.not_ge le

open Fibres (polars polars_mem) in
set_option maxHeartbeats 1000000 in
theorem Main.Choices.eventually_leg {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs) (k j) : ∀ᶠ H in polars C.Top, ∀ {Y : C.top.Over} {E : Y.Cx H} {u : Deg H} {x : ℝ}, IsThick E →
    IsPencil (Y.all.axes H) u → 0 < x → u.1 = x • C.fast ∘ C.place 0 ∨ u.1 = x • C.slow ∘ C.place 0 → C.density a k j H (shift u E.obj.chi) = C.density a k j H E.obj.chi := by
  have far (i) : IsConvex (C.farPoints i) := (C.convex_points i).1.add (C.convex_points i).2.1
  filter_upwards [eventually_countable_forall.2 fun y : ℕ => C.eventually_full a k j y, polars_mem (Tests.Space.mem_div (Y := convex C.Top) (Divisors.add_mem C.convex_legs.1 C.convex_legs.2)),
    eventually_all.2 fun i => polars_mem (Tests.Space.mem_div (Y := convex C.Top) (far i))] with H full legs lines Y E u x thick pencil x0 leg
  funext σ
  have am := IsAmple.polar (A := Y.all.rich H)
  obtain ⟨r, ⟨r0, c, c0, full⟩, legs, lines⟩ := (((eventually_gt_atTop 0).and (full ⌈|GaussianFoundations.Flow.pos _ σ|⌉₊)).and
    ((am.eventually ⟨_, legs⟩).and (eventually_all.2 fun i => am.eventually ⟨_, lines i⟩))).exists
  have deg : (0 : ℝ) < Grand.fdeg G.n := mod_cast Module.finrank_pos
  have nef : IsConvex u.1 := leg.elim (· ▸ Divisors.smul_mem x0.le C.convex_legs.1) (· ▸ Divisors.smul_mem x0.le C.convex_legs.2)
  refine mul_left_cancel₀ (a := x * Grand.fdeg G.n / 4) (by positivity) (full.leg (τ := (x * Grand.fdeg G.n / 4) • (LinearMap.proj σ ∘ₗ C.density a k j H)) c0 (am.smul r0)
    (Eq.subst (motive := IsConvex) (sub_self _).symm IsConvex.zero) thick pencil nef fun m => ?_)
  have line (i) (_ : k.getD i = i) : IsConvex ((r • (Y.all.axes H).h + m • u).1 - (1 : ℝ) • C.farPoints i) :=
    Eq.subst (motive := IsConvex) (by push_cast; module) (Divisors.add_mem (u := r • (Y.all.axes H).h.1 - C.farPoints i) (lines i).2 (Divisors.smul_mem m.cast_nonneg nef))
  rw [smul_smul]
  obtain e | e := leg
  on_goal 1 => refine C.mem_densities a (x := 1 + m * x) (by positivity) one_pos one_pos ?_ line ?_ (Nat.le_ceil _)
  on_goal 3 => refine C.mem_densities a (y := 1 + m * x) one_pos (by positivity) one_pos ?_ line ?_ (Nat.le_ceil _)
  any_goals rw [abs_of_nonneg (by positivity), one_pow]; linarith only [deg]
  all_goals exact Eq.subst (motive := IsConvex) (a := r • (Y.all.axes H).h.1 - (C.fast ∘ C.place 0 + C.slow ∘ C.place 0)) (by push_cast; rw [e]; module) legs.2

end FormsAsCovers.Summit
