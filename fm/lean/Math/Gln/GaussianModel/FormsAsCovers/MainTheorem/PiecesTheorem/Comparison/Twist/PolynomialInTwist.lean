import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Twist.WeakModulesAndReads
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RoundScale

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open Shear (tw)
open scoped NNReal ENNReal
open Grand.Limit (Divisors)
open Grand.GradedComplexes FormsAsCovers.Tests.Mods

variable {P : Type} [Divisors P] {d b N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W h Φ : Deg H} {D : Scale ℕ (Y.all.rich H)}

set_option maxHeartbeats 800000 in
theorem Scale.IsOn.isPoly (on : D.IsOn z W h Φ b N) : D.IsPoly := fun i R _ _ _ E has => by
  let good (E : (Y.all.axes H).Mod R) := ∀ᶠ m in atTop, (D.κ m).Has (D.h m) E
  have power (n : ℕ) : (Y.all.cox H).form ((b * (n + 1)) • W) = (Y.all.cox H).form (b • W) ^ (n + 1) := by
    rw [mul_nsmul]; generalize b • W = V
    by_cases eff : 0 ≤ V.1
    · rw [← Nat.cast_smul_eq_nsmul ℝ, Tests.Cox.form_smul _ eff]
    have none {V : Deg H} (k : ¬0 ≤ V.1) : ((Y.all.cox H).form V).x = 0 := (@ite_eq_right_iff _ _ (_) _ _).2 (absurd · k)
    exact Grand.GradedComplexes.form_ext rfl ((none fun k => eff fun p => (nsmul_nonneg_iff n.succ_ne_zero).1 (k p)).trans ((congrArg (· ^ (n + 1)) (none eff)).trans (zero_pow n.succ_ne_zero)).symm)
  have nil {m} {E : (Y.all.axes H).Mod R} (k : (D.κ m).Has (D.h m) E) : Large.Nil ((Y.all.cox H).form (b • W)) E.obj := by
    rw [on.kind] at k; exact nil_iff.2 ⟨_, power _ ▸ kills_iff.2 (k.kill _ rfl)⟩
  have late {E : (Y.all.axes H).Mod R} (k : Large.Nil ((Y.all.cox H).form (b • W)) E.obj) (l : ∀ᶠ m in atTop, (D.κ m).loose.Has (D.h m) E) : good E := by
    obtain ⟨n, k⟩ := nil_iff.1 k
    filter_upwards [l, eventually_ge_atTop n] with m l large
    refine ⟨l.thick, ?_, l.unit⟩
    rw [on.kind]; rintro _ rfl
    exact kills_iff.1 (k.of_dvd ((pow_dvd_pow _ (Nat.le_succ_of_le large)).trans (power _).symm.dvd))
  have first : good E := late (nil has) <| .of_forall fun m => by
    rw [on.kind] at has ⊢
    refine ⟨(Far.Line.NarrowSectionsNearlyInvertibleOn.of_tendsto (D.ample i) ?_ (fun g n => ?_) has.thick).tendsto_thin _ _, nofun, has.unit⟩
    · rintro _ ⟨g, s, m, u, rfl⟩ _ ⟨g', s', m', u', rfl⟩
      exact ⟨g + g', _, Y.all.mul m m', u.mul u', Tests.Filtration.of_mul m m' rfl⟩
    obtain ⟨z, m, u⟩ := Y.exists_central (U := g.1) n
    exact ⟨_, ⟨g, _, m, u, rfl⟩, Tests.Filtration.of_mem ..⟩
  have twist {E} (k : good E) (g) : good ((tw _ R g).obj E) := k.mono fun m k => has_twisted (D.ample m) k g
  have add {A B C} (e : IsExt A B C) (a : good A) (b : good B) : good C ∧ D.t B = D.t A + D.t C :=
    have c : good C := late (.ext (e.map (ObjectProperty.ι _)).rot (nil b.exists.choose_spec) (nil a.exists.choose_spec).shift)
      ((a.and b).mono fun _ k => k.1.loose.of_le k.2.loose fun _ m => (m.le₃ e).trans (by linarith))
    let ⟨m, a, b, k⟩ := (a.and (b.and c)).exists; ⟨c, (D.natural m).add e a b k⟩
  have zero {Z : (Y.all.axes H).Mod R} (k : IsZero Z) : D.t Z = 0 := by
    have g : good Z := .of_forall fun _ => .zero k
    linarith [(add (A := Z) (B := Z) (C := Z) ⟨0, 0, 0, Pretriangulated.isomorphic_distinguished _ (Pretriangulated.contractible_distinguished Z) _
      (Pretriangulated.Triangle.isoMk _ _ (.refl _) (.refl _) k.isoZero (k.eq_of_src ..) (k.eq_of_src ..) (k.eq_of_src ..))⟩ g g).2]
  have key (n) : ∀ {M : ℕ → (Y.all.axes H).Mod R} (a), good (M 0) → IsKoszul (D.h i) n M → (fwdDiff 1)^[n] (fun j : ℕ => D.t ((tw _ R (a + j • D.h i)).obj (M 0))) = 0 := by
    induction n with
    | zero => exact fun _ _ k => funext fun _ => zero (Functor.map_isZero _ (k.1 0 le_rfl))
    | succ n ih =>
      intro M a g k
      rw [Function.iterate_succ_apply, ← ih (M := (M <| · + 1)) (a + D.h i) (add (k.2 0) (twist g _) g).1 k.tail]
      refine congrArg _ (funext fun j => ?_)
      rw [fwdDiff, show a + (j + 1) • D.h i = a + D.h i + j • D.h i by module, (add (k.ext (b := a + j • D.h i) (by abel)) (twist g _) (twist g (a + D.h i + j • D.h i))).2, add_sub_cancel_left]
  constructor
  · obtain ⟨e⟩ : Nonempty ((tw _ R ((0 : ℕ) • D.h i)).obj E ≅ E) := ⟨Shear.twZero (zero_nsmul _) E⟩
    obtain ⟨C, _, _, t⟩ := Pretriangulated.distinguished_cocone_triangle e.hom
    rw [(add ⟨_, _, _, t⟩ (twist first _) first).2, zero (Z := C) (Pretriangulated.Triangle.isZero₃_of_isIso₁ _ t e.isIso_hom), add_zero]
  obtain ⟨M, rfl, k⟩ := (Y.all.rich H).koszul (D.ample i).nef E
  simpa only [zero_add] using key _ 0 first k

end FormsAsCovers.Summit.Generic
