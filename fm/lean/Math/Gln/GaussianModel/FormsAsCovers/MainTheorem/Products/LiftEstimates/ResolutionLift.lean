import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.LiftTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.ResolvedImage

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)
open First (mat mat_apply entries mat_entries entries_mat mat_comp range_mat limAll limAll_mat limAll_comp copied subspaceCopy_mono subspaceCopy_le_of_excess_eq_zero subspaceCopy_range exists_le_range_excess_eq_zero subspaceCopy_map
  subspaceCopy_bot subspaceCopy_sup length_subspaceCopy excess_subspaceCopy subspaceCopy_subspaceCopy)
open Spans (Slide)

variable {P κ ι α β : Type} [Divisors P] {d m n R : ℕ} {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {w δ ε : ℝ}
  {a b c h s t : Deg H} [Fintype κ] [Fintype ι] [Fintype α] [Fintype β]

variable [NeZero d] {ν : PolyFun (Deg H) →ₗ[ℝ] ℝ} {N : ℕ} {Γ : ℝ}

variable (M) in
def IsTrim : Prop := ∃ k x ω, IsAmple (Y.all.rich H) k ∧ IsSlim M k x ω

theorem IsTrim.sheaf : IsTrim M → IsSheaf M | ⟨_, _, _, _, s⟩ => s.toIsSheaf

theorem IsTrim.pow (ι : Type) [Fintype ι] : IsTrim M → IsTrim (power M ι) | ⟨_, _, _, a, s⟩ => ⟨_, _, _, a, s.pow ι⟩

theorem IsTrim.eventually_exists_isSlim₂ (k : IsTrim M) (c) : ∀ᶠ x : ℝ in 𝓝[>] 0, ∃ k ω K, IsAmple (Y.all.rich H) k ∧ IsSlim M k x ω ∧ (1 : ℝ) ≤ K ∧ IsConvex (K • k - c).1 := by
  obtain ⟨k, y, ω, am, s⟩ := k
  obtain ⟨K, one, dom⟩ := ((eventually_ge_atTop 1).and (am.eventually c)).exists
  filter_upwards [Ioc_mem_nhdsGT s.mem.1] with x m
  exact ⟨k, ω, K, am, ⟨s.1, ⟨m.1, m.2.trans s.mem.2⟩, fun θ i z a b => (s.kernels θ i z a b).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge i.1 i.2 m.2) s.nonneg)), s.size⟩, one, dom.2⟩

theorem IsTrim.base (k : IsTrim M) (nef : IsConvex h.1) (p : IsConvex a.1) : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ᶠ ω in atTop, IsBase M h (a + h) x ω := by
  filter_upwards [k.eventually_exists_isSlim₂ (a + h)] with x ⟨k, ω, K, am, s, one, l⟩
  obtain ⟨C, -, base⟩ := exists_base d one
  exact (eventually_ge_atTop _).mono fun _ => (base s am nef (convex_of p) l).mono

theorem IsTrim.bases (k : IsTrim M) (nef : IsConvex h.1) (p : IsConvex (c - (N + 1) • h).1) : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ᶠ ω in atTop, Bases M h h c N x ω := by
  filter_upwards [k.eventually_exists_isSlim₂ c] with x ⟨k, ω, K, am, s, one, l⟩
  obtain ⟨C, -, base⟩ := exists_bases d one
  exact (eventually_ge_atTop (C * ω)).mono fun _ _ o m ι _ => (base s am nef convex_zero p l m ι).mono (by gcongr)

variable (X) in
def TestsBoundedBy (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) (h : Deg H) (A : ℝ) : Prop := ∀ x, IsTest X (extend ν ∘ₗ shift (-h)) h A 0 x

theorem extend_hilbert_eq_expectedLiftLength (Z : GradedSubmodules M) : (extend ν ∘ₗ shift (-h)) (shift (a + h) (hilbert h (a + h) Z)) = expectedLiftLength ν h Z a :=
  congrArg (extend ν) (funext fun _ => congrArg (hilbert h (a + h) Z) (by module))

theorem ray_next (l : n + 1 ≤ N := by omega) : ray h (a + h) n ⊆ ray h a N := ray_trans (m := 1) ⟨1, by simp, by simp⟩

variable (M ν h N Γ) in
structure Lawful : Prop where
  step ⦃α κ : Type⦄ [Fintype α] [Fintype κ] ⦃e a : Deg H⦄ ⦃u : Slide (power M α) (power M κ) e⦄ ⦃U Z V V' δ⦄ : IsConvex a.1 → IsConvex (a + e).1 → IsPair U Z h (ray h a N) δ →
    IsPair V V' h (ray h (a + e) N) δ → Step u U Z V V' (ray h a N) δ → |expectedLiftLength ν h V' (a + e) - expectedLiftLength ν h V (a + e) - (expectedLiftLength ν h Z a - expectedLiftLength ν h U a)| ≤ Γ * δ
  near ⦃κ : Type⦄ [Fintype κ] ⦃U Z : GradedSubmodules (power M κ)⦄ ⦃a : Deg H⦄ ⦃δ⦄ : IsConvex a.1 → IsNear (GradedSubmodules.mod U) h (ray h a N) δ →
    (∀ b ∈ ray h a N, ex (Z.1 b) (U.1 b) ≤ δ ∧ ex (U.1 b) (Z.1 b) ≤ δ) → |expectedLiftLength ν h Z a - expectedLiftLength ν h U a| ≤ Γ * δ

set_option maxHeartbeats 800000 in
variable (d) in
theorem eventually_lawful (A : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ᶠ Γ : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {ν h},
    X.IsBig H → IsTrim M → IsAmple (Y.all.rich H) h → TestsBoundedBy X ν h A → Lawful M h ν N Γ := by
  obtain ⟨n, stepWeightPower, nearby⟩ := ((eventually_stepWeightPower d).and (eventually_nearby d)).exists
  obtain ⟨C, stepWeightPower, nearby⟩ := (stepWeightPower.and nearby).exists
  filter_upwards [eventually_ge_atTop (n + 1)] with N l
  filter_upwards [eventually_ge_atTop (A * C)] with Γ large P _ X Y H M ν h big trim am test
  have := trim.sheaf.lengths
  refine ⟨fun α κ _ _ e a u U Z V V' δ p q x y t => ?_, fun κ _ U Z a δ p r near => ?_⟩
  · obtain ⟨z, b, b'⟩ := (((trim.pow α).base am.cv p).and ((trim.pow κ).base am.cv q)).exists
    obtain ⟨ω, b, b'⟩ := (b.and b').exists
    have := stepWeightPower big am b b' (add_right_comm ..) ⟨x.1, x.2.mono ray_next, x.3.mono ray_next⟩ ⟨y.1, y.2.mono ray_next, y.3.mono ray_next⟩ (t.mono ray_next) (test z)
    simp only [map_sub, extend_hilbert_eq_expectedLiftLength, zero_mul, add_zero, ← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right large (x.2.nonneg am))
  obtain ⟨z, b⟩ := ((trim.pow κ).base am.cv p).exists
  have := nearby big am b.exists.choose_spec (r.mono ray_next) (fun b m => near b (ray_next l m)) (test z)
  simp only [map_sub, extend_hilbert_eq_expectedLiftLength, zero_mul, add_zero, ← mul_assoc] at this
  exact this.trans (mul_le_mul_of_nonneg_right large (r.nonneg am))

variable (L : Lifting m M M' h)

variable (ν N Γ) in
def Lifting.Ranked : Prop := ∀ ⦃α κ : Type⦄ [Fintype α] [Fintype κ] ⦃t a : Deg H⦄ ⦃u : Slide (power M α) (power M κ) t⦄ ⦃δ⦄, IsConvex (a - t - h).1 → IsConvex (a - h).1 →
  IsNear (GradedSubmodules.mod u.range) h (ball h a N) δ → |dm (L.row u.range.1 a) - expectedLiftLength ν h u.range a| ≤ Γ * δ

variable {L} {u : Slide (power M α) (power M κ) t} (ranked : L.Ranked ν N Γ) (laws : Lawful M h ν N Γ) (sheaf : IsSheaf M) (Γ0 : 0 ≤ Γ)
  (am : IsAmple (Y.all.rich H) h)
include ranked laws sheaf Γ0 am

set_option maxHeartbeats 1600000 in
theorem Link.lift {e} {v : Slide (power M β) (power M α) s} (k : Link u e v h a R δ) (cv : IsConvex t.1) (l : n + (N + (d + 1)) ≤ R) (more : δ ≤ ε) (ε0 : 0 ≤ ε)
    (left : IsNear (GradedSubmodules.mod u.range) h (ball h (a + t) (n + (N + (d + 1)))) ε) (right : IsNear (GradedSubmodules.mod v.range) h (ball h a (n + (N + (d + 1)))) ε) :
    Link (L.slide u) (L.slide e) (L.slide v) h a n (5 * Γ * (1 + 2 * 2 ^ (d + 1)) * ε) := by
  have := sheaf.lengths; have := sheaf.plain.space; have nef := L.nef
  have start := convex_less nef k.start (n + 1)
  have valid {b : Deg H} (m : IsConvex ((n : ℝ) • h + (b - a)).1) : IsConvex (b - s - h).1 ∧ IsConvex (b - h).1 ∧ IsConvex (b + t - h).1 :=
    have p : IsConvex (b - s - h).1 := convex_add start m; have q : IsConvex (b - h).1 := convex_add p k.nef; ⟨p, q, convex_add q cv⟩
  refine ⟨k.nef, start, fun {b} m => ?_, fun {b} m => ?_⟩
  · obtain ⟨o, p, q⟩ := valid m
    have rows {x : Deg H} (c : IsConvex (x - b).1) := k.rows (b := x) (convex_add (convex_add m c rfl) (convex_smul nef (t := R - n) (sub_nonneg.2 (by norm_cast; omega))))
    refine ⟨L.slide_fix e e p p (add_zero b) fun x y c z => ((add_zero x).symm.trans z) ▸ (rows c).1, L.slide_fix u e p q rfl fun x y c z => z ▸ (rows c).2.1, ?_⟩
    rw [GradedSubmodules.inf_apply, ← L.row_range v o p, ← L.row_range e (convex_of p) p]
    exact le_inf (L.row_mono fun _ c => (rows c).2.2.trans inf_le_left) (Submodule.map_le_iff_le_comap.1 ((L.map_row_le (V := fun _ => ⊥) u p q rfl fun _ c =>
      Submodule.map_le_iff_le_comap.2 ((rows c).2.2.trans inf_le_right)).trans (L.row_bot q).le))
  obtain ⟨o, p, q⟩ := valid m.1
  replace left := left.mono (Γ' := ball h (b + t) (N + (d + 1))) fun _ i => ball_trans nef (ball_congr m) i le_rfl
  replace right := right.mono (Γ' := ball h b (N + (d + 1))) fun _ i => ball_trans nef m i
  have top : IsNear (GradedSubmodules.mod e.range) h (ball h b (N + (d + 1))) ε := isNear_iff.2 <| by
    rintro 𝔸 _ rfl x i; exact (k.koszulLength_range_nonpos 𝔸 sheaf nef (ball_trans nef m i)).trans ε0
  have small {c : Deg H} : ball h c N ⊆ ball h c (N + (d + 1)) := fun _ i => ball_mono nef i
  have on {c : Deg H} {n} : ray h c n ⊆ ball h c n := fun _ => ball_ray nef convex_zero
  have gap x (i : x ∈ ray h b (N + (d + 1))) : ex ((e.range ⊓ u.ker).1 x) (v.range.1 x) ≤ ε ∧ ex (v.range.1 x) ((e.range ⊓ u.ker).1 x) ≤ ε :=
    have i := ball_trans nef m (on i) l; ⟨(k.ex_le i).trans more, (Rk.real_eq_zero (k.rows i.1).2.2).trans_le ε0⟩
  have large : ε ≤ (1 + 2 * 2 ^ (d + 1)) * ε := le_mul_of_one_le_left ε0 (by simp)
  have step := laws.step (u := u) (a := b) (convex_add p nef) (convex_add q nef) ⟨inf_le_left, (right.mono on).close gap, top.mono (on.trans small) large⟩
    ⟨bot_le, isNear_bot (ε0.trans large), left.mono (on.trans small) large⟩ ⟨⟨inf_le_left, bot_le⟩,
      fun x => ⟨Submodule.map_le_iff_le_comap.2 inf_le_right, LinearMap.map_le_range.trans (u.range_apply rfl).ge⟩,
      fun x i => (Rk.real_eq_zero (le_sup_of_le_right (k.map (ball_trans nef m (on i))).ge)).trans_le (ε0.trans large), fun x i => by
        rw [← k.map (ball_trans nef m (on i)), ex_map, ex_of_le (show (e.range ⊓ u.ker).1 x ≤ _ from inf_le_left), ex_eq (e.range.1 x) (.comap ..)]; exact (sub_self _).trans_le (ε0.trans large)⟩
  rw [expectedLiftLength.eq_1 ν h ⊥, show hilbert h (b + t + h) (⊥ : GradedSubmodules (power M κ)) = 0 from (hilbert_ends am (sheaf.pow κ).toSheaf (convex_add q nef)).1, map_zero, map_zero] at step
  rw [← L.row_range v o p, ← L.row_range e (convex_of p) p, ← L.row_range u (convex_of p) q]
  linarith only [abs_le.1 step, abs_le.1 (laws.near (convex_add p nef) (right.mono (on.trans small)) fun x i => gap x (ray_mono (by omega) i)), abs_le.1 (ranked o p (right.mono small)),
    abs_le.1 (ranked (t := 0) (convex_of p) p (top.mono small)), abs_le.1 (ranked (t := t) (convex_of p) q (left.mono small)), mul_le_mul_of_nonneg_left large Γ0]

theorem Resolved.lift {K} (r : Resolved h R δ (d + 2 + n) u a) (cv : IsConvex t.1) (δ0 : 0 ≤ δ) (l : K + (N + (d + 1)) + (d + 2) * (d + 1) ≤ R) :
    Resolved h K (5 * Γ * (1 + 2 * 2 ^ (d + 1)) * ((d + 2) * 2 ^ (d + 1) * δ)) n (L.slide u) a := by
  induction n generalizing α κ t a with
  | zero => exact .zero
  | succ n ih =>
    have left := r.isNear sheaf L.nef _ (by omega) l
    obtain _ | @⟨_, _, _, β, _, _, s, _, _, e, v, k, r⟩ := r
    have right := r.isNear sheaf L.nef _ le_self_add l
    rw [sub_add_cancel] at right
    exact .succ (k.lift ranked laws sheaf Γ0 am cv (by omega) (le_mul_of_one_le_left δ0 (by norm_cast; exact Nat.mul_pos (by omega) (by positivity))) (by positivity) left right) (ih r k.nef)

end FormsAsCovers.Summit.Products.Rough
