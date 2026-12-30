import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.LongAdditivity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ChangeOfOrigin
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.RegularityPropagation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}

theorem abs_submoduleKoszulLength_sub_le_of_ray {N : Y.Mod H} [HasLengths N] {U Z : GradedSubmodules N} (𝔸 : Axes (Y.all.deg H) d) (l : U ≤ Z) (k : ∀ b ∈ ray 𝔸.h a (d + 1), ex (Z.1 b) (U.1 b) ≤ δ) :
    |submoduleKoszulLength 𝔸.cen 𝔸.h Z a - submoduleKoszulLength 𝔸.cen 𝔸.h U a| ≤ 2 ^ (d + 1) * δ :=
  (abs_submoduleKoszulLength_sub_le_sum l a).trans ((sum_le_card_nsmul _ _ δ fun T _ => k _ ⟨#T, by simpa using Int.ofNat_le.2 (card_finset_fin_le T), by simp⟩).trans (by simp))

theorem dom_ray {n : ℕ} (nef : IsConvex h.1) (m : a ∈ ray h c n) : Dom (Y.all.rich H) ((n : ℝ) • h) (a - c) := by
  obtain ⟨j, l, rfl⟩ := m; exact (Dom.of_abs (x := j) nef (mod_cast l)).congr rfl (by module)

theorem dom_trans {x y z : ℝ} (nef : IsConvex h.1) (p : Dom (Y.all.rich H) (x • h) a) (q : Dom (Y.all.rich H) (y • h) c) (l : x + y ≤ z) (e : g = a + c := by module) :
    Dom (Y.all.rich H) (z • h) g := e ▸ ((p.add q).congr (add_smul ..).symm rfl).of_le nef l

theorem convex_dom {N : ℕ} {x : ℝ} (p : IsConvex (c - N • h).1) (nef : IsConvex h.1) (m : Dom (Y.all.rich H) (x • h) (a - c)) (l : x ≤ N) : IsConvex a.1 :=
  convex_add p (m.of_le nef l).plus

variable [NeZero d]

theorem clean_twist_sheafComplex (E : Y.Sheaf H) (am : IsAmple (Y.all.rich H) h) (p : IsConvex g.1) (q : ℕ) : Robustness.Ranks.Clean (Y.all.rich H) (q • h) 0 ((tw _ _ g).obj E.cx).obj := by
  obtain ⟨_, -, _, -, range⟩ := Robustness.Ranks.exists_range d q
  obtain ⟨τ, k⟩ := range ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ am
  exact k.clean (X := (tw _ _ g).obj E.cx) (τ.mass_lo_eq_zero.1 (le_antisymm ((k.lo_le (η := 0) fun n _ => Robustness.Ranks.neg_le_irreg.trans
    ((irreg_twist ..).trans (irregularity_sheafComplex_eq_zero E (convex_add (convex_nsmul am.cv n) p rfl))).le).trans (mul_zero _).le) (τ.mass_nonneg _))).mono

variable (d) in
theorem exists_window (K : ℕ) : ∃ N ≥ K, ∃ C ≥ (1 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} (𝔸) [Same (Y.all.axes H) 𝔸] {c : Deg H}
    {Z : GradedSubmodules M} {δ}, IsSheaf M → IsAmple (Y.all.rich H) 𝔸.h → IsConvex (c - N • 𝔸.h).1 → (∀ a ∈ ray 𝔸.h c N, submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ δ) →
    ∀ ⦃a⦄, Dom (Y.all.rich H) ((K : ℝ) • 𝔸.h) (a - c) → (∀ ⦃e : Deg H⦄, IsConvex e.1 → IsConvex (K • 𝔸.h - e).1 → IsNear (GradedSubmodules.mod Z) e {a} (C * δ)) ∧
      ∀ W : GradedSubmodules M, (∀ b ∈ ray 𝔸.h c N, ex (Z.1 b) (W.1 b) ≤ δ) → ex (Z.1 a) (W.1 a) ≤ C * δ := by
  obtain ⟨B, one, pass⟩ := ((eventually_ge_atTop 1).and (eventually_isNear d (d + 2 * K + 1))).exists
  obtain ⟨L, hL⟩ : ∃ L, L = K + (d + 1) * (2 * K + 1) := ⟨_, rfl⟩
  obtain ⟨o, q, D, spread⟩ := First.exists_defect_le_near_ray d (L + B * (2 * K + 1) + B)
  refine ⟨o + q + (L + B * (2 * K + 1) + B) + (K + 1), by omega, B * |D| + (d + 1), by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity), ?_⟩
  intro P _ X Y H M 𝔸 _ c Z δ s am first near
  have := s.lengths; have δ0 := (submoduleKoszulLength_nonneg (z := 𝔸.cen) 𝔸.mem Z c).trans (near c mem_ray)
  have off {a} (m : Dom (Y.all.rich H) (((L + B * (2 * K + 1) + B : ℕ) : ℝ) • 𝔸.h) (a - c)) : submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ |D| * δ := by
    let E := s.toSheaf
    obtain ⟨i⟩ := Rate.Fast.rows_tw 0 (c - o • 𝔸.h) E.cx
    let j : (rowsOf E.cx).twist (c - o • 𝔸.h) ≅ rowsOf ((tw _ _ (c - o • 𝔸.h)).obj E.cx) := (Transport.Frame.rowModuleFunctor _ _).mapIso i.symm
    obtain ⟨z⟩ := nonempty_shadow (GradedSubmodules.map j.hom (twist (GradedSubmodules.map (unit E) Z) _))
    have eq {a b : Deg H} (p : IsConvex b.1) (e : a + (c - o • 𝔸.h) = b) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 z.N a = submoduleKoszulLength 𝔸.cen 𝔸.h Z b := by
      rw [z.submoduleKoszulLength_shadow_eq, koszulDefect_map_of_injective (z := 𝔸.cen) 𝔸.mem j.hom fun a => ((GrMod.eval _ _ a).mapIso j).toLinearEquiv.injective, submoduleKoszulLength_twist, e]
      have k := (abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (bot_le : ⊥ ≤ Z ⊓ pre (unit E) ⊥) b).trans
        (sum_nonpos fun T _ => (dim_submodule_mono inf_le_right).trans (lens_unit E (convex_add p (convex_nsmul am.cv #T) rfl)).1.le)
      rw [submoduleKoszulLength_bot, abs_le] at k; linarith [submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem (unit E) Z b]
    grw [← eq (a := o • 𝔸.h + (a - c)) (convex_dom first am.cv m (by norm_cast; omega)) (by module), ← le_abs_self D]
    refine spread ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ 𝔸 am z.φ (fun a => (length_range_pt_eq_rank _).symm.trans ((z.same a ⊥).trans (z.len a).symm)) 
      (clean_twist_sheafComplex E am (convex_ray (n := 0) first am.cv mem_ray o) _) (fun n k => ?_) δ0 m
    have mem : c + (n - o : ℤ) • 𝔸.h ∈ ray 𝔸.h c (o + q) := ⟨_, abs_le.2 (by rw [mem_Icc] at k; omega), rfl⟩
    exact (eq (convex_of (convex_ray first am.cv mem 0)) (by module)).trans_le (near _ (ray_mono (by omega) mem))
  have all {a e : Deg H} (m : Dom (Y.all.rich H) ((L : ℝ) • 𝔸.h) (a - c)) (p : IsConvex e.1) (l : IsConvex ((2 * K + 1) • 𝔸.h - e).1) : IsNear (GradedSubmodules.mod Z) e {a} (B * (|D| * δ)) :=
    pass (ι := Unit) (e := fun _ => 𝔸.h) (fun _ => 𝔸.cen) (fun a => Rk.ne_top (M := Z.1 a) ⊤ ⊥) (by simp) (by omega) (fun _ => 𝔸.mem) p
      (convex_add l (convex_nsmul am.cv d) (by rw [Fintype.sum_unique]; module)) (by positivity) fun b r n k _ => (congrFun (fault_mod 𝔸.mem) _).trans_le
        (off (dom_trans am.cv (dom_trans am.cv m (y := B * (2 * K + 1)) ((dom_ray p r).mono (show IsConvex (_ - _ : Deg H).1 from convex_of (convex_nsmul l B))) le_rfl rfl)
          (dom_ray (c := b) am.cv ⟨_, k default, rfl⟩) (by simp) (by rw [Fintype.sum_unique]; module)))
  refine fun a m => ⟨fun e p l => (all (m.of_le am.nef (by norm_cast; omega)) p (convex_add l (convex_nsmul am.cv (K + 1)))).mono le_rfl
    (by rw [← sub_nonneg]; ring_nf; positivity), fun W close => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, e = a - c + (K + 1) • 𝔸.h := ⟨_, rfl⟩
  have ample : IsAmple (Y.all.rich H) e := by convert am.add m.1 using 1; rw [he]; module
  have dom : Dom (Y.all.rich H) ((2 * K + 1 : ℝ) • 𝔸.h) e := dom_trans am.cv m (.refl (am.smul K.cast_add_one_pos).nef) (by linarith only) (by rw [he]; module)
  have top := top_le (z := ample.axes.cen) (e := e) ample.axes.mem Z (a - (d + 1) • e)
  rw [sub_add_cancel, Nat.add_sub_cancel] at top
  refine (top _).trans ((add_le_add (isNear_iff.1 (all (dom_trans am.cv m (((dom.smul d.cast_add_one_pos.le).congr (smul_smul ..) rfl).neg) (by simp [hL])) ample.cv
    (convex_of dom.minus)) ample.axes rfl _ rfl) (sum_le_card_nsmul _ _ δ fun j _ => (ex_mono le_rfl (W.2 ..)).trans
      (close _ ⟨-(K + 1), abs_le.2 (by omega), by rw [he]; module⟩))).trans (by simp [add_mul, mul_assoc]))

theorem hilbert_sum {N : Y.Mod H} (s : IsSheaf M) (t : IsSheaf N) (am : IsAmple (Y.all.rich H) h) (p : IsConvex (c - h).1) {k} (i : Fin k → (M ⟶ N)) (π : Fin k → (N ⟶ M))
    (e : ∀ j l, i j ≫ π l = if j = l then 𝟙 M else 0) (sum : ∑ j, π j ≫ i j = 𝟙 N) {Z V} (into : ∀ j, Z ≤ pre (i j) V) (out : ∀ j, V ≤ pre (π j) Z) :
    hilbert h c V = (k : ℝ) • hilbert h c Z := by
  let F := GrMod.twistF (Y.all.deg H) (ModuleCat.{0} Y.Cᵐᵒᵖ) (c - h)
  rw [hilbert_eq am s p, hilbert_eq am t p, ← map_smul]
  exact congrArg _ <| chi_span_sum (span am (s.toSheaf.twist _ p) (twist Z _)) (span am (t.toSheaf.twist _ p) (twist V _))
    (F.map <| i ·) (F.map <| π ·) (fun j l => (F.congr_map (e j l)).trans (by split <;> rfl)) ((F.map_sum (fun j => π j ≫ i j) _).symm.trans (F.congr_map sum))
    (fun j _ => into j _) fun j _ => out j _

abbrev copies (k : ℕ) {ι : Type} (Z : GradedSubmodules (power M ι)) : GradedSubmodules (power M (Fin k × ι)) := GradedSubmodules.map (uncurry M (Fin k) ι) (GradedSubmodules.pow _ Z)

theorem mem_copies {k ι} {Z : GradedSubmodules (power M ι)} {v} : v ∈ (copies k Z).1 a ↔ ∀ j, (fun i => v (j, i)) ∈ Z.1 a :=
  ⟨fun ⟨_, m, e⟩ j => e ▸ m j trivial, fun m => ⟨fun j i => v (j, i), fun j _ => m j, rfl⟩⟩

theorem hilbert_copies {ι : Type} [Fintype ι] (s : IsSheaf M) (am : IsAmple (Y.all.rich H) h) (p : IsConvex (c - h).1) (k) (Z : GradedSubmodules (power M ι)) :
    hilbert h c (copies k Z) = (k : ℝ) • hilbert h c Z := by
  let i (j : Fin k) : power M ι ⟶ power M (Fin k × ι) := tuple fun x => if j = x.1 then entry x.2 else 0
  have app (j a v l x) : (i j).app a v (l, x) = if j = l then v x else 0 := by change (if j = l then entry x else 0 : power M ι ⟶ M).app a v = _; split <;> rfl
  have e (j l) : i j ≫ tuple (fun x => entry (l, x)) = if j = l then 𝟙 _ else 0 := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun x =>
    (app ..).trans (by split <;> rfl)
  refine hilbert_sum (s.pow _) (s.pow _) am p i _ e (GrMod.hom_ext fun a => ((GrMod.eval _ _ a).map_sum ..).trans (ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun x => ?_))
    (fun j a v m => mem_copies.2 fun l => ?_) fun j _ _ m => mem_copies.1 m j
  · rw [ModuleCat.hom_sum, LinearMap.sum_apply]; exact (Finset.sum_apply ..).trans ((sum_congr rfl fun j _ => app ..).trans (Fintype.sum_ite_eq' ..))
  · change (fun x => (i j).app a v (l, x)) ∈ _
    simp only [app]; split; exacts [m, zero_mem _]

end FormsAsCovers.Summit.Products.Rough
