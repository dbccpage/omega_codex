import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.FunctionalPreservation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.IteratedPreparation

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory QuaternionForms Grand.Limit RamanujanBound Finset Filter
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport (Same IsAmple Test Dom)

variable {P : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {Y Y' Y'' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H} {M'' : Y''.Mod H} {e h c : Deg H}
  {z : Fin k → Subring.center (Y.all.Alg H)} {A Z : GradedSubmodules M} {w w' : ℝ}

structure Copy.IsPrepared (f : Copy w M M') : Prop where
  deep [NeZero d] : f.Deep (exists_deep d).choose (exists_deep d).choose_spec.choose (d + 2 + (d + 2) + 1)
  exhausts [NeZero d] : f.Exhausts

structure Copy.IsSound (f : Copy w M M') : Prop where
  fine [NeZero d] : f.Fine (exists_deep d).choose (exists_deep d).choose_spec.choose

theorem Copy.IsPrepared.trans {f : Copy w M M'} (p : f.IsPrepared) (g : Copy w' M' M'') (pos : 0 < w') (s : IsSheaf M'') : (f.trans g).IsPrepared :=
  ⟨p.deep.trans g pos s, @fun _ => p.exhausts.trans p.deep.sheaves.1 p.deep.sheaves.2.1 g (fun _ _ => rfl) pos s⟩

theorem Copy.IsPrepared.pow {f : Copy w M M'} (p : f.IsPrepared) (κ : Type) [Fintype κ] [DecidableEq κ] : (f.pow κ).IsPrepared :=
  ⟨p.deep.pow κ, @fun _ => p.exhausts.pow p.deep.sheaves.1 κ⟩

theorem Copy.IsPrepared.exists_true [NeZero d] {f : Copy w M M'} (p : f.IsPrepared) {κ : Type} [Fintype κ] (Z : GradedSubmodules (power M κ)) {a b : Deg H} (cv : IsConvex a.1)
    (am : IsAmple (Y.all.rich H) (b - a)) : ∃ W : GradedSubmodules (power M' κ), ∀ c : Deg H, IsConvex (c - b).1 → W.1 c = First.copied f ((GradedSubmodules.gen (Z.1 a)).1 c) :=
  p.exhausts.exists_true p.deep.sheaves.1 p.deep.sheaves.2.1 Z cv am

theorem Copy.IsPrepared.twist {f : Copy w M M'} (p : f.IsPrepared) {g : Deg H} (c : IsConvex g.1) : (f.twist c).IsSound := ⟨.twist c (.deep p.deep)⟩

theorem IsSheaf.exists_prepared [NeZero d] (s : IsSheaf M) (big : X.IsBig H) {ε : ℝ} (pos : 0 < ε) : ∃ (Y' : X.Over) (M' : Y'.Mod H) (f : Copy 1 M M'),
    IsSheaf M' ∧ f.IsPrepared ∧ (∀ n₀, f.Keeps n₀) ∧ ∀ ⦃a : Deg H⦄, IsConvex a.1 → dim M' a = dim M a + ε * X.vol a ∧
      ∀ ⦃v : Deg H⦄ ⦃r δ : ℝ⦄, IsConvex v.1 → 0 < δ → Kernels M a (v + δ • (convex P).polar H) r → Kernels M' a v r :=
  let ⟨Y', M', f, deep, all, pads⟩ := (exists_deep d).choose_spec.choose_spec (d + 2 + (d + 2) + 1) s big pos; ⟨Y', M', f, deep.sheaves.2.1, ⟨deep, @fun _ => all⟩, pads.1, pads.2⟩

theorem eventually_copy (d : ℕ) [NeZero d] : ∀ᶠ N in atTop, ∀ K, ∀ᶠ C : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {k h : Deg H}
    {Y Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {Z : GradedSubmodules M} {Z' : GradedSubmodules M'} {w c t A B κ ω δ} {f : Copy w M M'}, Window X N K k h c → IsTest X t k A B κ →
    IsSlim M k κ ω → IsSlim M' k κ (w * ω) → f.IsSound → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → f.Tracks Z Z' (ray h c N) (w * δ) →
    |t (hilbert h c Z') - w * t (hilbert h c Z)| ≤ w * C * (A * δ + B * ω) :=
  (eventually_kept d (exists_deep d).choose (exists_deep d).choose_spec.choose).mono fun _ k K => (k K).mono fun _ k => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w t s s' p; exact k w t s s' p.fine

end FormsAsCovers.Summit.Products.Rough
