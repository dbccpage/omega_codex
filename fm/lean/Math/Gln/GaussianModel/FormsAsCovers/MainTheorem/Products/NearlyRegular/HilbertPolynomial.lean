import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SubmoduleSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ProductAtLevel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.StabilityInterval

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
open Robustness.Ranks (IsWindow Band)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {Z U : GradedSubmodules M}

section

variable {N : Y.Mod H} [HasLengths M] [HasLengths N] {f : M ⟶ N}

theorem dim_map_eq_of_kerLen_eq_zero (z : kerLen f a = 0) (Z) : dm ((GradedSubmodules.map f Z).1 a) = dm (Z.1 a) := by simpa using! ex_of_null z (Z.1 a) ⊥

theorem koszulDefect_map_le_of_kerLen_eq_zero (𝔸 : Axes (Y.all.deg H) d) (z : ∀ n : ℕ, kerLen f (a + n • 𝔸.h) = 0) (Z) : submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.map f Z) a ≤ submoduleKoszulLength 𝔸.cen 𝔸.h Z a :=
  (submoduleKoszulLength_map_two_of_three 𝔸.mem f Z a).2.2.trans (add_le_of_nonpos_right (by
    simpa using le_of_abs_le ((abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (bot_le : ⊥ ≤ Z ⊓ pre f ⊥) a).trans (sum_nonpos fun T _ => (dim_submodule_mono inf_le_right).trans (z #T).le))))

end

abbrev unit (E : Y.Sheaf H) : E.M ⟶ rowsOf E.cx := toRowsOf E.cx.2

theorem lens_unit (E : Y.Sheaf H) (p : IsConvex a.1) : kerLen (unit E) a = 0 ∧ cokerLen (unit E) a = 0 := lens_toRowsOf _ (E.regular a p)

theorem IsPoly.shift {p : Deg H → ℝ} (k : IsPoly p) (g) : IsPoly (shift g p) := by
  obtain ⟨f, rfl⟩ := k
  exact ⟨Grand.PolyFun.shift g f, funext fun a => by simp [add_comm]⟩

theorem IsPoly.ext_at {p q : Deg H → ℝ} (k : IsPoly p) (l : IsPoly q) (am : IsAmple (Y.all.rich H) h) (c) (e : ∀ a, Dom (Y.all.rich H) h (a - c) → p a = q a) : p = q :=
  funext fun a => by simpa using congrFun ((k.shift c).ext (l.shift c) am fun a d => e _ (by simpa)) (a - c)

structure Constants (d : ℕ) [NeZero d] where
  {C₀ C : ℝ}
  {z : Fin (d + 1) → ℂ}
  {b o N : ℕ}
  one : 1 ≤ C₀ ∧ 1 ≤ C
  sum : ∑ n, z n = 1
  all (i : Transport.Frame.Case d) (h : i.G) : IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C₀ z σ
  two : 2 ≤ o
  window {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h} {σ : Stability (Y.Cx H)} : IsSharp (Y.all.rich H) h C₀ z σ →
    IsWindow (Y.all.rich H) h (exists_near d (d + 2)).choose b N C (σ.comap (tw _ _ (o • h)))
  shared {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H h} (am : IsAmple (Y.all.rich H) h) : IsSharp (Y.all.rich H) h C₀ z (Robustness.Exact.frame Y am)
  later : ∀ k ≥ o, ∃ b N, ∀ᶠ C in atTop, ∀ (i : Transport.Frame.Case d) {h z} {σ : Stability (i.𝔸.Mod i.c.R)}, FormsAsCovers.Rate.Moves i.𝒜 .univ → IsSharp i.A h C₀ z σ →
    IsWindow i.A h (3 * d + 2 + 2) b N C (σ.comap (tw _ _ (k • h)))

theorem nonempty_constants (d) [NeZero d] : Nonempty (Constants d) := by
  obtain ⟨one, sum, all⟩ := (Robustness.Exact.exists_frames d).choose_spec.choose_spec.1
  obtain ⟨⟨b, w⟩, b', w'⟩ := And.intro (Robustness.Ranks.eventually_window d (exists_near d (d + 2)).choose_spec.1) (Robustness.Ranks.eventually_window d (a := 3 * d + 2 + 2) (by omega))
  obtain ⟨o, ⟨N, two, -, w⟩, later⟩ := (w.and (eventually_forall_ge_atTop.2 w')).exists
  obtain ⟨C, l, w⟩ := ((eventually_ge_atTop 1).and (w (Robustness.Exact.exists_frames d).choose)).exists
  exact ⟨⟨one, l⟩, sum, all, two, fun {_ _ _ Y H _ _} => w ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ (Transport.Frame.moves Y H),
    fun Y _ _ am => ((Robustness.Exact.exists_frames d).choose_spec.choose_spec.2 Y am).choose_spec.1, fun k le => ⟨b', (later k le).imp fun _ w => w.2.2 _⟩⟩

irreducible_def constants (d) [NeZero d] : Constants d := (nonempty_constants d).some

section

variable [NeZero d] (am : IsAmple (Y.all.rich H) h)

def sharp : Stability (Y.Cx H) := Robustness.Exact.frame Y am

theorem sharp_eq_frame : sharp am = Robustness.Exact.frame Y am := rfl

theorem isSharp_sharp : IsSharp (Y.all.rich H) h (constants d).C₀ (constants d).z (sharp am) := (constants d).shared Y am

attribute [irreducible] sharp

abbrev frame : Stability (Y.Cx H) := (sharp am).comap (tw _ _ ((constants d).o • h))

include am in
theorem isFine_twist_of_two_le {D o} (E : Y.Sheaf H) (k : ∀ Z ∈ D, Summit.Model.Over.Kills E.M Z) (l : 2 ≤ o) : IsFine D h ((tw _ _ (o • h)).obj E.cx) :=
  isFine_sheaf E k (convex_of (convex_nsmul am.nef (o - 1)) (by rw [sub_nsmul _ (by omega)]; module))

@[irreducible] def span (E : Y.Sheaf H) (Z : GradedSubmodules E.M) : Spanned (frame am) ((exists_near d (d + 2)).choose • h) (GradedSubmodules.map (unit E) Z) :=
  have b := (isSharp_sharp am).narrow (isFine_twist_of_two_le am (D := ∅) E nofun (constants d).two).1
  (nonempty_spanned ((constants d).window (isSharp_sharp am)) ⟨b.1.mono, b.2.mono⟩ _).some

end

open Classical in
irreducible_def hilbert (h c : Deg H) (Z : GradedSubmodules M) : Deg H → ℝ := if p : NeZero d ∧ IsAmple (Y.all.rich H) h ∧ IsSheaf M ∧ IsConvex (c - h).1 then
  have := p.1; shift (h - c) (span p.2.1 (p.2.2.1.toSheaf.twist _ p.2.2.2) (twist Z _)).T.A.obj.chi else 0

variable [NeZero d]

theorem hilbert_eq (am : IsAmple (Y.all.rich H) h) (s : IsSheaf M) (p : IsConvex (c - h).1) (Z : GradedSubmodules M) :
    hilbert h c Z = shift (h - c) (span am (s.toSheaf.twist _ p) (twist Z _)).T.A.obj.chi := by rw [hilbert_def, dite_eq_left ⟨‹_›, am, s, p⟩]

theorem exists_hilbert_eq (h c : Deg H) (Z : GradedSubmodules M) : ∃ E : Y.Cx H, hilbert h c Z = E.obj.chi := by
  rw [hilbert_def]; split
  exacts [⟨_, (chi_twist ..).symm⟩, ⟨_, funext fun a => ((additive_chi a).zero (isZero_zero _)).symm⟩]

theorem isPart_span {σ : Stability (Y.Cx H)} {F} {Z : GradedSubmodules (rowsOf F)} (z : Spanned (σ.comap (tw _ _ g)) a Z) (n : σ.above (-(1 / 10)) ((tw _ _ g).obj F)) :
    IsPart σ ((tw _ _ g).obj F) ((tw _ _ g).obj z.T.A) :=
  have := Real.pi_gt_three
  ⟨.sub .base (z.T.tri.isExt.map (tw _ _ g)) (Slicing.above.mono (σ := σ.toSlicing) z.T.above),
    (z.T.tri.isExt.map (tw _ _ g)).above₁ n.mono (Slicing.above.mono (σ := σ.toSlicing) z.T.above le_rfl), Slicing.below.mono (σ := σ.toSlicing) z.T.below⟩

theorem isTame_of_below {κ m C} {E F : Y.Cx H} (b : Transport.Frame.Below (Y.all.rich H) h C 1 F E) (t : IsTame h κ m E) (nef : IsConvex h.1) : IsTame h κ (2 * C * m) F := fun θ i => by
  have := b.nonneg; have := i.1; have := size_nonneg h E; have := thin_nonneg (injective Y H) h (θ • h) E
  grw [mul_assoc, ← t θ i, Transport.gauge, (one_mul _).ge.trans b.size, thinAt, thin_le_of (c := C * Transport.gauge h θ E) (mul_nonneg b.nonneg (gauge_nonneg i.1.le))
    fun s u m => by grw [(one_mul _).ge.trans (b.loss s i.1.le i.2 (.refl (convex_smul nef i.1.le))), loss_le_thin u m]; rfl, Transport.gauge, ← sub_nonneg]
  ring_nf; positivity

theorem isTame_span {κ m F} (am : IsAmple (Y.all.rich H) h) {Z : GradedSubmodules (rowsOf F)} (z : Spanned (frame am) a Z) (t : IsTame h κ m ((tw _ _ ((constants d).o • h)).obj F)) :
    IsTame h κ (2 * |Transport.Frame.cutCostErrorConstant d (constants d).C₀| * m) ((tw _ _ ((constants d).o • h)).obj z.T.A) := by
  have := Real.pi_gt_three
  have b := (isSharp_sharp am).cut (Transport.Frame.moves Y H) (z.T.tri.isExt.map (tw _ _ ((constants d).o • h))) (Slicing.below.mono (σ := (sharp am).toSlicing) z.T.below) z.T.above
  rw [abs_of_nonneg b.nonneg]; exact isTame_of_below b t am.nef

variable (d) in
theorem exists_rounding : ∃ N : ℕ, ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h c : Deg H} {Z δ} (am : IsAmple (Y.all.rich H) h)
    (s : IsSheaf M) (p : IsConvex (c - h).1), IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → letI z := span am (s.toSheaf.twist _ p) (twist Z _)
    (frame am).mass ((frame am).lo (-(1 / 2)) z.T.Z) ≤ C * δ ∧ z.escape ((constants d).b • h) ≤ C * δ ∧
      ∀ a, IsConvex (a + (h - c)).1 → IsConvex (c + (d + 1) • h - a).1 → IsNear (GradedSubmodules.mod Z) h (ray h a N) δ → |hilbert h c Z a - dm (Z.1 a)| ≤ C * δ := by
  obtain ⟨q, D, D0, near⟩ := (exists_near d (d + 2)).choose_spec.2 (constants d).b (constants d).N _ (constants d).one.2
  refine ⟨q + 1, D, D0, fun {P _ X Y H M h c Z δ} am s p reg => ?_⟩
  have := s.lengths
  have le {a b} (k : IsConvex a.1) (r : IsNear (GradedSubmodules.mod Z) h (ray h b (q + 1)) δ) (m : a + (c - h) ∈ ray h b (q + 1)) :=
    (koszulDefect_map_le_of_kerLen_eq_zero am.axes (fun n => (lens_unit (s.toSheaf.twist _ p) (convex_add k (convex_nsmul am.nef n) rfl)).1) (twist Z _)).trans
      (submoduleKoszulLength_twist.trans_le (isNear_iff.1 r am.axes rfl _ m))
  obtain ⟨lo, esc, near⟩ := near am.axes (span am (s.toSheaf.twist _ p) (twist Z _)) ((constants d).window (isSharp_sharp am)) (fun _ => irregularity_sheafComplex_eq_zero _)
    fun j _ => le (convex_nsmul am.nef j) reg ⟨j - 1, abs_le.2 (by omega), by rw [IsAmple.axes_h]; module⟩
  refine ⟨lo, esc, fun a u v r => ?_⟩
  have := (near _ u (convex_of v (show (d + 2) • h - _ = _ by module)) fun j _ => le (convex_add u (convex_nsmul am.nef j) rfl) r
    ⟨j, abs_le.2 (by omega), by rw [IsAmple.axes_h]; module⟩).chi
  rw [dim_map_eq_of_kerLen_eq_zero (lens_unit _ u).1] at this
  rw [hilbert_eq am s p, congrArg (fun a => dm (Z.1 a)) (show a = a + (h - c) + (c - h) by module)]; exact this

theorem IsNear.mono {Γ Γ' ε} (n : IsNear M h Γ δ) (s : Γ' ⊆ Γ) (l : δ ≤ ε := by rfl) : IsNear M h Γ' ε := fun 𝔸 _ e a m => (n 𝔸 e a (s m)).trans l

theorem ray_trans {m n N} (k : a ∈ ray h c m) (l : m + n ≤ N := by omega) : ray h a n ⊆ ray h c N := by
  obtain ⟨i, p, rfl⟩ := k
  rintro _ ⟨j, q, rfl⟩; exact ⟨i + j, by rw [abs_le] at *; omega, by module⟩

theorem mem_ray {n} : c ∈ ray h c n := ⟨0, by simp⟩

theorem ray_mono {n N} (l : n ≤ N := by omega) : ray h c n ⊆ ray h c N := ray_trans (m := 0) mem_ray

theorem IsNear.nonneg [HasLengths M] {N} (n : IsNear M h (ray h c N) δ) (am : IsAmple (Y.all.rich H) h) : 0 ≤ δ :=
  (submoduleKoszulLength_nonneg (z := am.axes.cen) am.axes.mem ⊤ c).trans (fault_eq (M := M) ▸ n am.axes rfl c mem_ray)

theorem convex_ray {N n} (p : IsConvex (c - N • h).1) (nef : IsConvex h.1) (m : a ∈ ray h c n) (k : ℕ) (l : n + k ≤ N := by omega) : IsConvex (a - k • h).1 := by
  obtain ⟨j, q, rfl⟩ := m
  exact convex_add p (convex_smul nef (t := (N + j - k : ℤ)) (Int.cast_nonneg (by rw [abs_le] at q; omega)))

variable (d) in
theorem eventually_dim : ∀ᶠ N in atTop, ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h c : Deg H} {Z : GradedSubmodules M} {δ},
    IsAmple (Y.all.rich H) h → IsSheaf M → IsConvex (c - h).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
    ∀ a, a ∈ ray h c N ∨ Dom (Y.all.rich H) h (a - c) ∧ IsNear (GradedSubmodules.mod Z) h (ray h a N) δ → |hilbert h c Z a - dm (Z.1 a)| ≤ C * δ := by
  obtain ⟨n, D, D0, near⟩ := exists_rounding d
  filter_upwards [eventually_ge_atTop (d + n)] with N long
  obtain ⟨B, B0, extend⟩ := exists_extend (d + 1) N
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop (B * (D + 1))] with C l₁ l₂ P _ X Y H M h c Z δ am s p reg
  have := s.lengths; have δ0 := reg.nonneg am
  replace near := (near am s p (reg.mono ray_mono)).2.2
  rintro a (⟨j, l, rfl⟩ | ⟨dom, r⟩); swap
  · grw [← l₁]; exact near a (convex_of dom.plus) (convex_add dom.minus (convex_nsmul am.cv d)) (r.mono ray_mono)
  grw [← l₂, mul_assoc]
  refine extend (fun j => hilbert h c Z (c + j • h) - dm (Z.1 (c + j • h))) _ (fun j l => ?_) (fun j l => (near _ (convex_of (convex_nsmul am.nef (j + 1)))
    (convex_of (convex_smul am.nef (t := d + 1 - j) (sub_nonneg.2 (mod_cast l.le)))) (reg.mono (ray_trans (m := d) ⟨j, abs_le.2 (by omega), rfl⟩))).trans (by linarith)) j l
  obtain ⟨E, e⟩ := exists_hilbert_eq h c Z
  have zero : (fwdDiff h)^[d + 1] (hilbert h c Z) = 0 := by
    rw [← twisting_chi am.nef E, e]; generalize d + 1 = n, E.obj.chi = p
    induction n generalizing p with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, Module.End.mul_apply, ← ih]; exact congrArg (fwdDiff h)^[n] (by simp [twisting]; rfl)
  have k := (diff_le (z := am.axes.cen) (e := h) am.axes.mem Z _).trans (isNear_iff.1 reg am.axes rfl _ ⟨j, l, rfl⟩)
  rw [← abs_neg, ← zero_sub, ← show _ = (0 : ℝ) from congrFun zero (c + j • h)] at k
  refine (congrArg _ ?_).trans_le (k.trans (le_mul_of_one_le_left δ0 (by linarith)))
  simp only [fwdDiff_iter_eq_sum_shift, ← sum_sub_distrib, ← smul_sub]
  exact sum_congr rfl fun i _ => by rw [show c + (j + i • 1) • h = c + j • h + i • h by rw [nsmul_one]; module]

theorem hilbert_ends (am : IsAmple (Y.all.rich H) h) (E : Y.Sheaf H) (p : IsConvex (c - h).1) : hilbert h c (⊥ : GradedSubmodules E.M) = 0 ∧ hilbert h c (⊤ : GradedSubmodules E.M) = E.cx.obj.chi := by
  have chi {A B : Y.Cx H} (i : A ≅ B) : A.obj.chi = B.obj.chi := funext fun a => (additive_chi a).iso i
  have exact {Z : GradedSubmodules (E.twist _ p).M} {q} (k : IsPoly q) (e : ∀ a : Deg H, IsConvex a.1 → submoduleKoszulLength am.axes.cen h Z a = 0 ∧ dm (Z.1 a) = q a) : (span am _ Z).T.A.obj.chi = q := by
    obtain ⟨_, D, -, near⟩ := (exists_near d (d + 2)).choose_spec.2 (constants d).b (constants d).N _ (constants d).one.2
    have le {a : Deg H} (k : IsConvex a.1) := (koszulDefect_map_le_of_kerLen_eq_zero am.axes (fun n => (lens_unit _ (convex_add k (convex_nsmul am.nef n) rfl)).1) Z).trans (e a k).1.le
    refine (IsPoly.chi _).ext_at k am h fun a dom => ?_
    have u : IsConvex a.1 := convex_of dom.plus
    simpa [dim_map_eq_of_kerLen_eq_zero (lens_unit _ u).1, (e a u).2, sub_eq_zero] using ((near am.axes (span am _ Z) ((constants d).window (isSharp_sharp am)) (fun _ => irregularity_sheafComplex_eq_zero _)
      fun j _ => le (convex_nsmul am.nef j)).2.2 a u (convex_add dom.minus (convex_nsmul am.cv d) (show (d + 2) • h - a = _ by module))
      fun j _ => le (convex_add u (convex_nsmul am.nef j) rfl)).chi
  rw [hilbert_eq am (isSheaf_of E) p, hilbert_eq am (isSheaf_of E) p]
  refine ⟨congrArg _ (exact (Z := ⊥) (q := 0) ⟨0, rfl⟩ fun _ _ => ⟨submoduleKoszulLength_bot, Rk.real_self _⟩), (congrArg _ (exact (Z := ⊤) (.chi (E.twist _ p).cx) fun a k =>
    ⟨(isSheaf_of _).submoduleKoszulLength_top_eq_zero am.axes am.nef k, ((rounding (E.twist _ p) (Γ := {a | IsConvex a.1}) fun _ => id).chi_eq k).symm⟩)).trans ?_⟩
  rw [← chi (complexTwistIso E p), chi_twist]; ext; simp [add_assoc]

end FormsAsCovers.Summit.Products.Rough
