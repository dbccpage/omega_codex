import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.ResolvedImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.PowersAndTwists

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

variable {N : ℕ → ℕ} {C : ℕ → ℝ} {f : Copy w M M'} {g : Copy 1 M M₁}

variable (N C g) in
def Copy.Images : Prop := ∀ ⦃κ : Type⦄ [Fintype κ] ⦃Z : GradedSubmodules (power M κ)⦄ (L : ℕ) ⦃h c : Deg H⦄ ⦃δ⦄, IsAmple (X.self.all.rich H) h → 0 < δ → IsConvex (c - (N L + L) • h).1 →
  IsNear (GradedSubmodules.mod Z) h (ray h c (N L)) δ → ∃ (α : Type) (_ : Fintype α) (u : Slide (power M₁ α) (power M₁ κ) (c - (L + 1) • h)),
    Fills u.range.1 (g.rows Z) h c L (C L * δ) ∧ IsNear (GradedSubmodules.mod u.range) h (ray h c L) (C L * δ)

variable (N C) in
inductive Copy.Deep : ℕ → ∀ {Y : X.Over} {M : Y.Mod H}, Copy w M M' → Prop
  | zero {Y : X.Over} {M : Y.Mod H} {f : Copy w M M'} : IsSheaf M → IsSheaf M' → 0 < w → Deep 0 f
  | succ {n : ℕ} {Y Y₁ : X.Over} {M : Y.Mod H} {M₁ : Y₁.Mod H} {f : Copy w M M'} {g : Copy 1 M M₁} {k : Copy w M₁ M'} : IsSheaf M → g.Images N C → Deep n k →
    (∀ a u, f.lim a a u = k.lim a a (g.lim a a u)) → Deep (n + 1) f

theorem ex_injective {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {f : V →ₗ[Kᵐᵒᵖ] W} (i : Function.Injective f) (U U') :
    ex (Submodule.map f U) (Submodule.map f U') = ex U U' := by rw [ex_map, Submodule.comap_map_eq_of_injective i]

theorem uncurry_injective (a) : Function.Injective ((uncurry M κ ι).app a).hom := fun _ _ e => funext₂ fun k i => congrFun e (k, i)

theorem isNear_uncurry [HasLengths M] {Z : GradedSubmodules (power (power M ι) κ)} {Γ} : IsNear (GradedSubmodules.mod (GradedSubmodules.map (uncurry M κ ι) Z)) h Γ δ ↔ IsNear (GradedSubmodules.mod Z) h Γ δ :=
  isNear_iff.trans (.trans (forall₅_congr fun 𝔸 _ e _ _ => by rw [← e, koszulDefect_map_of_injective (z := 𝔸.cen) 𝔸.mem _ uncurry_injective]) isNear_iff.symm)

theorem range_uncurry (u : κ → α → (ι → M.obj a) →ₗ[Y.Cᵐᵒᵖ] ι → M.obj b) :
    (mat u).range.map ((uncurry M κ ι).app b).hom = (mat fun (p : κ × ι) (q : α × ι) => entries (u p.1 q.1) p.2 q.2).range := by
  refine (LinearMap.range_comp ..).symm.trans (.trans (congrArg _ (LinearMap.ext fun v => funext fun p => ?_))
    (LinearMap.range_comp_of_range_eq_top (f := ((uncurry M α ι).app a).hom) _ (LinearMap.range_eq_top.2 fun v => ⟨Function.curry v, rfl⟩)))
  change mat u v p.1 p.2 = mat (fun (p : κ × ι) (q : α × ι) => entries (u p.1 q.1) p.2 q.2) (fun q => v q.1 q.2) p
  rw [mat_apply, mat_apply, Fintype.sum_prod_type, Finset.sum_apply]
  exact sum_congr rfl fun i _ => (congr($(mat_entries (u p.1 i)) (v i) p.2)).symm.trans (mat_apply ..)

theorem pow_lim [DecidableEq ι] (f : Copy w M M') (u) : (f.pow ι).lim a b u = limAll f u := limAll_eq f u

theorem entries_pow [DecidableEq ι] (f : Copy w M M') (u : (ι → M.obj a) →ₗ[Y.Cᵐᵒᵖ] ι → M.obj b) (i j) :
    entries (α := ι) (γ := ι) ((f.pow ι).lim a b u) i j = f.lim a b (entries u i j) := by rw [pow_lim, limAll, entries_mat]

theorem subspaceCopy_pow_map_uncurry [DecidableEq ι] [∀ a, IsLat Y.C (M.obj a)] (f : Copy w M M') (p : IsConvex a.1) (V : Submodule Y.Cᵐᵒᵖ (κ → (power M ι).obj a)) :
    (copied (f.pow ι) V).map ((uncurry M' κ ι).app a).hom = copied f (V.map ((uncurry M κ ι).app a).hom) := by
  obtain ⟨u, l, z, e⟩ := exists_le_range_excess_eq_zero (f.pow ι) p V
  rw [e, (subspaceCopy_mono f (Submodule.map_mono l)).antisymm (subspaceCopy_le_of_excess_eq_zero f ((ex_injective (uncurry_injective a) ..).trans z)), ← mat_entries u, limAll_mat, range_uncurry, range_uncurry,
    subspaceCopy_range f p p, limAll_mat]
  exact congrArg (mat (α := κ × ι) (γ := κ × ι) · |>.range) (funext₂ fun _ _ => entries_pow ..)

def between {M₀ M₁ M₂ M₃ : Y.Mod H} (p : M₀ ⟶ M₁) (u : Slide M₁ M₂ t) (q : M₂ ⟶ M₃) : Slide M₀ M₃ t :=
  ⟨fun a b => (q.app b).hom ∘ₗ u.app a b ∘ₗ (p.app a).hom, fun _ _ _ _ x y _ _ => by simp only [LinearMap.comp_apply, hom_act, u.comm x y]⟩

theorem exists_curried (u : Slide (power M₁ α) (power M₁ (κ × ι)) t) :
    ∃ v : Slide (power (power M₁ ι) α) (power (power M₁ ι) κ) t, GradedSubmodules.map (uncurry M₁ κ ι) v.range = u.range := by
  obtain ⟨p, onto⟩ : ∃ p : power (power M₁ ι) α ⟶ power M₁ α, ∀ a b, (u.app a b ∘ₗ (p.app a).hom).range = (u.app a b).range := by
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
    exacts [⟨0, fun _ b => Subsingleton.elim (α := Submodule _ (κ × ι → M₁.obj b)) ..⟩,
      ⟨onPower α (entry i), fun _ _ => LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun v => ⟨fun a _ => v a, rfl⟩)⟩]
  exact ⟨between p u (tuple fun k => tuple fun i => entry (k, i)), GradedSubmodules.ext fun _ => (LinearMap.range_comp ..).symm.trans (onto ..)⟩

set_option maxHeartbeats 400000 in
theorem Copy.Images.pow (k : g.Images N C) (s : IsSheaf M) (s₁ : IsSheaf M₁) (ι : Type) [Fintype ι] [DecidableEq ι] : (g.pow ι).Images N C := fun κ _ Z L h c δ am pos first near => by
  have := s.lengths; have := s₁.lengths; have := s.plain.space
  obtain ⟨α, _, u, fills, reg⟩ := k L am pos first (isNear_uncurry.2 near)
  obtain ⟨v, e⟩ := exists_curried u
  rw [← e] at fills reg
  refine ⟨α, ‹_›, v, ⟨fun {b} m => (Submodule.map_le_map_iff_of_injective (uncurry_injective b) ..).1 ((fills.le m).trans (subspaceCopy_pow_map_uncurry g (convex_row am.cv first m) _).ge),
    fun {b} m => ?_⟩, isNear_uncurry.1 reg⟩
  rw [← ex_injective (uncurry_injective b), Copy.rows, subspaceCopy_pow_map_uncurry g (convex_row am.cv first m.1)]; exact fills.dense m

namespace Copy.Deep

theorem sheaves (k : f.Deep N C n) : IsSheaf M ∧ IsSheaf M' ∧ 0 < w := by
  induction k with
  | zero a b c => exact ⟨a, b, c⟩
  | succ s _ _ _ ih => exact ⟨s, ih.2⟩

theorem mono (k : f.Deep N C n) (l : m ≤ n := by omega) : f.Deep N C m := by
  induction k generalizing m with
  | zero a b c => exact Nat.le_zero.1 l ▸ .zero a b c
  | succ s c k e ih => obtain _ | m := m; exacts [.zero s k.sheaves.2.1 k.sheaves.2.2, .succ s c (ih (by omega)) e]

theorem trans {w'} (k : f.Deep N C n) (g : Copy w' M' M₁) (pos : 0 < w') (s : IsSheaf M₁) : (f.trans g).Deep N C n := by
  induction k with
  | zero a _ c => exact .zero a s (mul_pos pos c)
  | succ s c _ e ih => exact .succ s c ih fun a u => congrArg (g.lim a a) (e a u)

theorem pow (k : f.Deep N C n) (ι : Type) [Fintype ι] [DecidableEq ι] : (f.pow ι).Deep N C n := by
  induction k with
  | zero a b c => exact .zero (a.pow ι) (b.pow ι) c
  | succ s c k e ih =>
    exact .succ (s.pow ι) (c.pow s k.sheaves.1 ι) ih fun a u => by
      rw [pow_lim, pow_lim]; exact congrArg (mat (α := ι) (γ := ι)) (funext₂ fun i j => by rw [e, entries_pow])

end Copy.Deep

variable (f) in
def Copy.Resolves (N : ℕ) (C : ℝ) (n R : ℕ) : Prop := ∀ ⦃κ : Type⦄ [Fintype κ] ⦃Z : GradedSubmodules (power M κ)⦄ ⦃h c : Deg H⦄ ⦃δ⦄, IsAmple (X.self.all.rich H) h → 0 < δ → IsConvex (c - N • h).1 →
  IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → ∃ (α : Type) (_ : Fintype α) (t : Deg H) (u : Slide (power M' α) (power M' κ) t), IsConvex t.1 ∧ IsConvex (c - t - (R + 1) • h).1 ∧
    Fills u.range.1 (f.rows Z) h c R (C * (w * δ)) ∧ Resolved h R (C * (w * δ)) n u (c - t)

variable (f) in
def Copy.Continues (N : ℕ) (C : ℝ) (n R : ℕ) : Prop := ∀ ⦃α κ : Type⦄ [Fintype α] [Fintype κ] ⦃t h a : Deg H⦄ (u : Slide (power M α) (power M κ) t) ⦃δ⦄, IsAmple (X.self.all.rich H) h →
  0 < δ → IsConvex t.1 → IsConvex (a - N • h).1 → IsNear (GradedSubmodules.mod u.range) h (ray h (a + t) N) δ → Resolved h R (C * (w * δ)) n (f.slide u) a

set_option maxHeartbeats 800000 in
theorem Copy.Resolves.continues {N C} (k : f.Resolves N C n R) (s : IsSheaf M) (s' : IsSheaf M') : f.Continues N C (n + 1) R := fun α κ _ _ t h a u δ am pos cv first near => by
  have := s.lengths; have := s'.lengths; have := s.plain.space; have := s'.plain.space
  obtain ⟨β, _, r, v, nef, start, fills, next⟩ := k (Z := u.ker) am pos first <| isNear_iff.2 <| by
    rintro 𝔸 _ rfl b m
    rw [← zero_add δ]
    exact (submoduleKoszulLength_ker_le 𝔸 u b).trans (add_le_add ((s.pow α).submoduleKoszulLength_top_eq_zero 𝔸 am.cv (convex_row am.cv first (ball_ray am.cv convex_zero m).1)).le
      (isNear_iff.1 near 𝔸 rfl _ (m.imp fun _ => .imp_right fun e => by rw [← e]; module)))
  have row {b : Deg H} (p : IsConvex ((R : ℝ) • h + (b - a)).1) : IsConvex b.1 := convex_add (convex_add start p rfl) (convex_add nef am.cv rfl)
  obtain ⟨e, one⟩ : ∃ e : Slide (power M α) (power M α) 0, ∀ b, e.app b b = .id := ⟨.ofHom (𝟙 _), Slide.ofHom_app _⟩
  have top {b : Deg H} (p : IsConvex b.1) : (f.slide e).range.1 b = copied f ⊤ := by rw [f.slide_range e (convex_of p) p, e.range_apply (add_zero b), one, LinearMap.range_id]
  refine .succ (e := f.slide e) ⟨nef, start, fun {b} m => ?_, fun {b} m => ?_⟩ next
  · have p := row m; have q := convex_add p cv rfl
    rw [GradedSubmodules.inf_apply, top p, Slide.ker_apply _ rfl, f.slide_app e p p (add_zero b), f.slide_app u p q rfl, ← limAll_comp f p p, ← limAll_comp f p p, one]
    refine ⟨rfl, rfl, (fills.le m).trans (le_inf (subspaceCopy_mono f le_top) (LinearMap.le_ker_iff_map.2 ?_))⟩
    rw [← subspaceCopy_map f p q, u.ker_apply rfl, LinearMap.le_ker_iff_map.1 le_rfl, subspaceCopy_bot f q]
  · have p := row m.1; have q := convex_add p cv rfl
    have := fills.dense m
    rw [ex_of_le (fills.le m.1), length_subspaceCopy f p, u.ker_apply rfl] at this
    rw [top p, f.slide_range u (convex_of p) q, length_subspaceCopy f p, length_subspaceCopy f q, u.range_apply rfl, dim_range_eq_sub_dim_ker]; linarith only [this]

variable [NeZero d]

set_option maxHeartbeats 800000 in
theorem Copy.Images.resolves {k : Copy w M₁ M'} {L Γ} (cover : g.Images N C) (next : k.Continues L Γ n R) (e : ∀ a u, f.lim a a u = k.lim a a (g.lim a a u)) (s : IsSheaf M)
    (z : IsSheaf M₁ ∧ IsSheaf M' ∧ 0 < w) (Γ0 : 0 ≤ Γ) : f.Resolves (N (L + R) + (L + R + 1)) ((Γ + 1) * (|C (L + R)| + 1)) n R := fun κ _ Z h c δ am pos first near => by
  obtain ⟨s₁, s', w0⟩ := z
  have := s.plain.space; have := s₁.plain.space; have := s'.plain.space
  obtain ⟨α, _, u, fills, reg⟩ := cover (L + R) am pos (convex_less am.cv first _) (near.mono ray_mono)
  have more : C (L + R) * δ ≤ (|C (L + R)| + 1) * δ := by gcongr; linarith [le_abs_self (C (L + R))]
  have cv := convex_less am.cv first (L + R + 1)
  replace fills := fills.mono (n := R) am.cv more
  have eq {b : Deg H} (p : IsConvex ((R : ℝ) • h + (b - c)).1) := And.intro (k.slide_range (b := b) u (convex_add p (convex_nsmul am.cv (L + 1))) (convex_row am.cv first p))
    (subspaceCopy_subspaceCopy g (convex_row am.cv first p) k f (e b) (Z.1 b))
  refine ⟨α, ‹_›, _, k.slide u, cv, convex_of (convex_nsmul am.cv L), ⟨fun p => (eq p).1.trans_le ((subspaceCopy_mono k (fills.le p)).trans (eq p).2.le), fun p => ?_⟩,
    (next u am (δ := (|C (L + R)| + 1) * δ) (by positivity) cv (convex_of (convex_nsmul am.cv (R + 1))) (by rw [sub_add_cancel]; exact reg.mono ray_mono more)).mono ?_⟩
  · rw [Copy.rows, (eq p.1).1, ← (eq p.1).2, excess_subspaceCopy k (convex_row am.cv first p.1)]
    refine (mul_le_mul_of_nonneg_left (fills.dense p) w0.le).trans ?_
    rw [← sub_nonneg]; ring_nf; positivity
  · rw [← sub_nonneg]; ring_nf; positivity

theorem exists_resolves (N C n R) : ∃ L, ∃ Γ ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y' : X.Over} {H} {M : Y.Mod H} {M' : Y'.Mod H} {w} {f : Copy w M M'},
    f.Deep N C (n + 1) → f.Resolves L Γ n R := by
  induction n with
  | zero =>
    refine ⟨N (0 + R) + (0 + R + 1), (0 + 1) * (|C (0 + R)| + 1), by positivity, fun k => ?_⟩
    cases k with | succ s c k e => exact c.resolves (fun _ => by intros; exact .zero) e s k.sheaves le_rfl
  | succ n ih =>
    obtain ⟨L, Γ, Γ0, ih⟩ := ih
    refine ⟨N (L + R) + (L + R + 1), (Γ + 1) * (|C (L + R)| + 1), by positivity, fun k => ?_⟩
    cases k with | succ s c k e => exact c.resolves ((ih k).continues k.sheaves.1 k.sheaves.2.1) e s k.sheaves Γ0

end FormsAsCovers.Summit.Products.Rough
