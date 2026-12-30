import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.LimitStability

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Finset Filter Topology
open Transport (Ultra IsAmple Same)
open Summit.Model.Over (Flat Kernels spread unspread mul)
open First (mat mat_apply copied limAll)

variable {P κ : Type} [Divisors P] [Fintype κ] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a a₀ t : Deg H} [∀ a, IsLat Y.C (M.obj a)]
  {L : Flat fun _ => M} (U : Limits L) [∀ a, IsLat Y.flat.C ((spread L.mod).obj a)] {V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a₀)}

set_option maxHeartbeats 1600000 in
theorem Limits.exists_next (p : IsConvex a₀.1) (am : IsAmple (Y.all.rich H) t) (first : IsConvex (a - a₀ - ((d + 1) * (d + 1)) • t).1) : letI G := GradedSubmodules.gen (M := power M κ) V
    ∃ z : Fin (d + 1) → Y.flat.all.Alg H, U.space (G.1 (a + t)) ≤ ⨆ j, (U.space (G.1 a)).map ((power (spread L.mod) κ).act a (a + t) (z j)).hom := by
  obtain ⟨W, eq⟩ := exists_inside (M := power (wide L) κ) {a | IsConvex a.1} fun a => U.space ((GradedSubmodules.gen (M := power M κ) V).1 a)
  replace eq (a) (am : IsAmple (Y.all.rich H) (a - a₀)) := eq a (convex_add am.cv p) fun b q x k => by
    obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of k; exact U.stable p am q m
  obtain ⟨c, hc⟩ : ∃ c, c = a - d • t := ⟨_, rfl⟩
  have low : IsAmple (Y.all.rich H) (c - a₀) := by
    convert (am.add (show _ - _ ∈ _ from first)).add (nsmul_mem am.nef (d * d + d)) using 1; rw [hc]; module
  have high : IsAmple (Y.all.rich H) (a - a₀) := by convert low.add (nsmul_mem am.nef d) using 1; rw [hc]; module
  have q : IsConvex (a + t).1 := convex_add (convex_add high.cv p rfl) am.cv
  obtain ⟨𝔸', 𝔹, _, -, e, -, comm⟩ := exists_wide_axes L (t := t) am
  obtain ⟨𝔸, x, _, deg, hx⟩ := exists_axes (show IsAmple (Y.all.rich H) (a + t - c) by convert am.add (nsmul_mem am.nef d) using 1; rw [hc]; module)
  refine ⟨𝔹.x, (First.subspaceCopy_mono (copyOfUltra U.U) (gen_le_iSup (M := power M κ) (V := V) (b := a + t) (c := c) (z := 𝔸.cen) 𝔸.mem (by rw [deg, add_sub_cancel]) fun y =>
    Transport.mem_span (A := Y.all.rich H) (show IsConvex 𝔸.h.1 from convex_of (convex_nsmul am.cv (d + 1)) (by rw [deg, hc]; module))
      (show IsConvex (_ - _ : Deg H).1 from convex_add first am.cv (by rw [deg, hc]; module)))).trans ?_⟩
  rw [First.subspaceCopy_iSup _ q]
  refine iSup_le fun i => ?_
  rw [First.subspaceCopy_map _ (convex_add low.cv p) q]
  rintro _ ⟨y, m, rfl⟩
  refine mem_of_eq (y := (power (wide L) κ).act c (a + t) (Y.wide.of (a + t - c) (Y.steady (x i))) y) ?_ (funext fun j => ?_); swap
  · obtain ⟨v, e⟩ := limVec_surjective L (y j)
    refine (congrFun (limAll_diag _ (M.act _ _ (𝔸.x i)).hom y) j).trans (?_ : _ = limitNearSectionAct L c (a + t) (Y.steady (x i)) (y j))
    rw [(hx i).2, ← e]; exact (U.sends _ _ _ v).trans (wideAction_limVec L (fun _ => (hx i).1) (Summit.Model.Over.steady_mem (hx i).1) v).symm
  obtain ⟨u, sum⟩ := (Ideal.mem_span_range_iff_exists_fun (v := 𝔸'.x)).1 (Transport.mem_span (A := Y.wide.rich H) (show IsConvex 𝔸'.h.1 from e.symm ▸ am.cv)
    (show IsConvex (_ - _ : Deg H).1 from convex_of (convex_nsmul am.cv 0) (by rw [e, hc]; module)) (show Y.wide.of (a + t - c) (Y.steady (x i)) ∈ Y.wide.deg H (a + t - c) from Tests.Filtration.of_mem ..))
  change ((power (wide L) κ).act c (a + t) _).hom y ∈ _
  rw [← sum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem_iSup fun j => ⟨_, (eq a high).le (GradedSubmodules.act_mem W ((eq c low).ge m) a (u j)), .symm ?_⟩
  exact (act_act (M := power (wide L) κ) (s := t) (e ▸ 𝔸'.mem j) rfl (u j) y).symm.trans
    (((Shifted.central (power (wide L) κ) t (𝔸'.cen j)).comm rfl rfl (u j) y).symm.trans (funext fun _ => comm j a _))

set_option maxHeartbeats 800000 in
theorem Limits.ex_next (p : IsConvex a₀.1) {W : GradedSubmodules (power (spread L.mod) κ)} (eq : ∀ a, IsAmple (Y.all.rich H) (a - a₀) → W.1 a = U.space ((GradedSubmodules.gen (M := power M κ) V).1 a))
    {N : Y.flat.Mod H} (i : power (spread L.mod) κ ⟶ N) (am : IsAmple (Y.all.rich H) t) (first : IsConvex (a - a₀ - ((d + 1) * (d + 1)) • t).1) (T : GradedSubmodules N) :
    ex ((GradedSubmodules.map i W).1 (a + t)) (T.1 _) ≤ (d + 1) * ex ((GradedSubmodules.map i W).1 a) (T.1 a) := by
  have high : IsAmple (Y.all.rich H) (a - a₀) := by convert (am.add (show _ - _ ∈ _ from first)).add (nsmul_mem am.nef (d * d + 2 * d)) using 1; module
  obtain ⟨z, le⟩ := U.exists_next (V := V) p am first
  rw [← eq a high, ← eq _ (sub_add_eq_add_sub a a₀ t ▸ high.add am.nef)] at le
  rw [map_apply, map_apply, ex_map, ex_map]
  exact (ex_mono le le_rfl).trans ((ex_iSup_le ..).trans ((sum_le_card_nsmul _ _ _ fun j _ => (ex_map ..).trans_le (ex_mono le_rfl ((pre i T).2 a (a + t) (z j)))).trans
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]; rfl)))

end FormsAsCovers.Summit.Products.Rough
