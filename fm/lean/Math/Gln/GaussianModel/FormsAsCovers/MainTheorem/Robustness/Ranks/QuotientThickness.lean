import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SpannedComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.ExtensionsAndSums

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp coneMap)
open Real

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸} {h g c : G} {n b N : ℕ} {C η δ m : ℝ} {σ : Stability (𝔸.Mod R)} {K F Q X : 𝔸.Mod R}

variable (A) in
def between (h : G) (N : ℕ) : Set G := {c | c - h ∈ A.nef ∧ N • h - c ∈ A.nef}

theorem between_mono (nef : h ∈ A.nef) (l : n ≤ N) : between A h n ⊆ between A h N := fun _ m => ⟨m.1, nef_trans (nef_sub nef l) m.2⟩

theorem mem_between (d : Dom A h g) (u : 2 ≤ n := by omega) (v : n + 1 ≤ N := by omega) : n • h + g ∈ between A h N :=
  ⟨by convert add_mem (nef_sub d.nef u) d.1 using 1; module, by convert add_mem (nef_sub d.nef v) d.2 using 1; module⟩

theorem nsmul_between (nef : h ∈ A.nef) (m : n ∈ Icc 1 N) : n • h ∈ between A h N := ⟨by simpa using nef_sub nef (mem_Icc.1 m).1, nef_sub nef (mem_Icc.1 m).2⟩

theorem dom_nsmul (nef : h ∈ A.nef) (d : Dom A (δ • h) g) (l : n * δ ≤ 1) : Dom A h (n • g) :=
  (Dom.of_le nef ((d.smul n.cast_nonneg).congr (smul_smul ..) rfl) l).congr

theorem rank_generate (reg : ∀ c ∈ between A h (n + 2), irreg F c = 0) (ample : IsAmple A h) (big : 3 * r + 2 ≤ n) (d : Dom A h g) (f : F ⟶ X) :
    rank ((cohMap f).app ((n + 2) • h)) ≤ (r + 1) * rank ((cohMap f).app (n • h + g)) := by
  have := rank_app_le_mul_add_koszulHomologyLength (𝔸 := (ample.add d.2).axes) (c := n • h + g - r • (h + (h - g))) (cohMap f)
  rw [IsAmple.axes_h, sub_add_cancel, show n • h + g - r • (h + (h - g)) + (r + 1) • (h + (h - g)) = (n + 2) • h by module] at this
  grw [this, defect_coh_le_of_irreg_le (η := 0) fun k l => (reg _ ⟨?_, ?_⟩).le]
  · simp
  · convert add_mem (add_mem (nef_sub d.nef big) (nsmul_mem d.1 (r + 1))) (nsmul_mem (add_mem d.nef d.2) k) using 1; rw [IsAmple.axes_h]; module
  · convert nef_sub (m := k) (n := r + 1) (add_mem d.nef d.2) using 1; rw [IsAmple.axes_h]; module

namespace IsWindow
variable (w : IsWindow A h (n + 2) b N C σ) (big : 3 * r + 2 ≤ n) (reg : ∀ c ∈ between A h N, irreg F c = 0) {i : K ⟶ F} {q : F ⟶ Q} (t : IsTri i q) (low : σ.below (1 / 5) K)
  (band : σ.Between (-(1 / 2)) (1 / 5) Q) {M : GrMod 𝒜 (Spaces R)} {p : coh 0 F ⟶ M}
  (fac : ∀ c, (n + 2) • h - c ∈ A.nef → ∃ d, (factorThruImage p).app c ≫ d = (cohMap q).app c)
include w big reg t low band fac

theorem kill_quot {y : Axes.Form 𝒜} (d : Dom A ((2 * C)⁻¹ • h) y.g) (z : p.app (n • h) ≫ M.act _ (n • h + y.g) y.x = 0) : sec y.cen y.g Q = 0 := by
  have := pi_gt_three; have := w.one_le; have := w.order; have nef := w.ample.nef
  have above := (((w.turns (by positivity) d).mono (ε' := 1 / 2) (by field_simp; rfl)).above band.1).mono (θ := -2)
  obtain ⟨k, e⟩ := fac _ (mem_between (n := n) (one_smul ℝ h ▸ d.of_le nef (inv_le_one_of_one_le₀ (by linarith)))).2
  obtain ⟨ι, act⟩ := exists_twist Q (rfl : n • h + y.g = _)
  have z : (coh 0 F).act (n • h) (n • h + y.g) y.x ≫ (factorThruImage p).app _ = 0 :=
    zero_of_comp_mono ((image.ι p).app _) (by rw [Category.assoc, ← GrMod.comp_app, image.fac, p.comm, z])
  have z : (cohMap (q ≫ sec y.cen y.g Q)).app (n • h) = 0 := zero_of_comp_mono ι.hom <| by
    rw [cohMap_comp, GrMod.comp_app, Category.assoc, act, ← (cohMap q).comm, ← e]; exact ((reassoc_of% z) k).trans zero_comp
  have ray k m := reg _ (nsmul_between (n := k) nef m)
  obtain ⟨O, j, z, -, small⟩ := w.factor (η := 0) (q ≫ sec y.cen y.g Q) (w.above_of fun k m _ l => homologyLength_eq_zero_of_irreg_eq_zero (ray k m) l.ne).mono above (fun k m => (ray k m).le) <| by
    grw [rank_generate (fun c m => reg c (between_mono nef (by omega) m)) w.ample big (.zero nef), add_zero, z]; simp
  have := (tri_cone j).isIso_left.2 (σ.isZero_of_mass (small.trans_eq (mul_zero _)))
  exact t.cancel_right ((low.shift 1 (θ := -2)).perp above) ((zero_of_epi_comp j z).trans comp_zero.symm)

theorem loss_quot {moves} (st : Steady moves σ) {s} (pos : 0 < δ) (le : C * δ ≤ 1 / 10) (d : Dom A (δ • h) g) (bound : ∀ c ∈ between A h N, len (M.obj c) ≤ m)
    (thick : ∀ c ∈ between A h N, c + g ∈ between A h N → len (M.obj (c + g)) ≤ rank (M.act c (c + g) s) + η) :
    loss h g s Q ≤ 100 * C ^ 2 * Frame.slope r * (δ * size h Q) + 5100 * C ^ 4 * cost r 1 * (r + 1) * (η + 2 * δ * m) := by
  have := pi_gt_three; have := pi_lt_d2; have one := w.one_le; have := w.order; have nef := w.ample.nef; have := cost_twist_constant_pos r 1
  have δ1 : δ ≤ 1 := by nlinarith only [one, le, pos]
  obtain ⟨k, l, step⟩ := exists_step (d := fun k => len (M.obj (n • h + k • g)) - rank (p.app (n • h + k • g))) (m := m) pos δ1 fun k l =>
    ⟨sub_nonneg.2 (rank_le_tgt _), (sub_le_self _ (rank_nonneg _)).trans (bound _ (mem_between (dom_nsmul nef d l)))⟩
  have next := dom_nsmul nef d l
  have first : n • h + k • g ∈ between A h N := mem_between (dom_nsmul nef d (by push_cast at l; linarith only [l, pos]))
  have e : n • h + (k + 1) • g = n • h + k • g + g := by module
  rw [e] at step; generalize n • h + k • g = c at e step first
  obtain ⟨s', same⟩ := exists_fresh (R := R) moves g s
  obtain ⟨v, fac⟩ := fac (c + g) (e ▸ (mem_between next).2)
  let f := (moves.on g).map q ≫ toCone (moves.mul g s' Q)
  have small : rank ((cohMap f).app c) ≤ η + 2 * δ * m := by
    have h₁ := rank_frobenius ((cohMap (moves.mul g s' F)).app c) ((cohMap ((moves.on g).map q)).app c) ((cohMap (toCone (moves.mul g s' Q))).app c)
    simp only [← GrMod.comp_app, ← cohMap_comp] at h₁
    rw [← Category.assoc, ← moves.mul_comm, Category.assoc, (tri_cone _).zero, comp_zero, rank_on_mul, same, rank_on, cohMap_zero, GrMod.zero_app, RamanujanBound.rank_zero] at h₁
    have h₂ := rank_frobenius ((coh 0 F).act c (c + g) s) ((factorThruImage p).app _) v
    rw [fac, (cohMap q).comm, rank_of_epi ((factorThruImage p).app _), len_image_obj, ← rank_comp_mono _ ((image.ι p).app _), Category.assoc, ← GrMod.comp_app, image.fac, p.comm] at h₂
    linarith only [h₁, h₂, step, rank_sylvester (p.app c) (M.act c (c + g) s), thick c first (e ▸ mem_between next)]
  have back := (w.turns pos.le d.neg).mono le; have on := w.turns_on st pos.le le d; have on₀ := turns_of_rk st.rk
  have x := ext_cone (moves.mul g s' Q)
  have wide : σ.Between (-4) (2 / 5) (cone (moves.mul g s' Q)) := ⟨x.above₃ (on₀.above band.1) (on.above band.1).mono, x.below₃ (on₀.below band.2) (on.below band.2).mono⟩
  replace reg c (m : c ∈ between A h N) : irreg ((tw 𝔸 R (-g)).obj ((moves.on g).obj F)) c = 0 := by
    rw [Frame.irreg_tw, ← reg c m]; simp only [irreg_eq, side, moves.homologyLength_on_obj, neg_add_cancel_right]
  have ray k m := reg _ (nsmul_between (n := k) nef m)
  have := (rank_nonneg _).trans small
  have rk := w.rk_le (η := (r + 1) * (η + 2 * δ * m)) ((tw 𝔸 R (-g)).map f) (w.above_of fun k m _ l => homologyLength_eq_zero_of_irreg_eq_zero (ray k m) l.ne).mono
    ((back.below ((ext_comp (h := f) rfl).below₂ (θ := -2) (((on.below low).shift 1).of_iso (t.map (moves.on g)).coneIso'.symm)
      (((on₀.below band.2).shift 1).of_iso (tri_cone _).coneIso'.symm))).mono.of_iso (coneMap ..).symm) (fun k m => (ray k m).trans_le (by positivity)) <| by
      grw [rank_generate (fun c m => reg c (between_mono nef (by omega) m)) w.ample big next, rank_tw, e, add_neg_cancel_right, small]
  grw [loss_congr same, w.loss_le_off st pos.le le d s' (-(11 / 4)), σ.mass_lo_eq_zero.2 (wide.1.mono (θ := -(11 / 4) - 7 / 5))]
  generalize hΘ : cone (moves.mul g s' Q) = Θ at wide rk
  have y := back.between (wide.2.between_hi (-(11 / 4) + 7 / 5))
  grw [w.mass_le, ← (isSize_size h).iso (Shear.twAdd (neg_add_cancel g) (σ.hi _ Θ) ≪≫ Shear.twZero rfl _), size_tw nef (d.of_le nef δ1), w.le_mass ((tw ..).obj _),
    (mass_le_mid σ (-(1 / 10)) _).1, σ.mass_lo_eq_zero.2 (y.1.mono (θ := -(1 / 10) - 7 / 5)), σ.mass_hi_eq_zero.2 (y.2.mono (θ := -(1 / 10) + 7 / 5)),
    σ.rk_le₃ ((σ.isExt _ Θ).map (tw 𝔸 R (-g))), σ.rk_of_below (θ := -(1 / 10) + π) (back.below (σ.below_lo (-(11 / 4) + 7 / 5) Θ)), rk]
  linarith only

end IsWindow

end FormsAsCovers.Summit.Robustness.Ranks
