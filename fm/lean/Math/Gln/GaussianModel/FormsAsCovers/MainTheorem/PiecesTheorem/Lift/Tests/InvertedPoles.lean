import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.LiftOfRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.FullNorm

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset
open Grand.Limit (Divisors)

section

open Grand.GradedComplexes Robustness.Ranks Generic

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} [Ring R]
  [Algebra ℚ R] [BigLength R]

theorem act_factor (x y : Axes.Form 𝒜) {M : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} (k : ∀ a b, a + x.g + y.g = b → IsIso (M.act a b (x * y).x)) (a) : IsIso (M.act a (a + x.g) x.x) := by
  have := k a _ rfl; have := k (a - y.g) (a + x.g) (by abel)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _
    (mono_of_mono_fac ((Split.act_then (c := a + x.g + y.g) (by simpa using x.mem) y.x).trans (congrArg (M.act _ _ ·.x) (mul_comm y x))))
    (epi_of_epi_fac (h := M.act _ _ (x * y).x) (Split.act_then (a := a - y.g) (by simpa using y.mem) x.x))

theorem sec_factor (x y : Axes.Form 𝒜) {E : 𝔸.Mod R} (_ : IsIso (Shear.sec (x * y).cen (x * y).g E)) : IsIso (Shear.sec x.cen x.g E) := by
  exact isIso_sec.2 fun a => hasSum_le (fun j => (isoError_eq_zero_iff.2 (act_factor x y (M := Language.Thick.coh j E)
    (fun a _ e => by rw [← e, add_assoc]; exact isIso_act (X := E) (y := (x * y).cen) (g := (x * y).g) a j) a)).le) (hasSum_lossAt ..) hasSum_zero

theorem implies_factor (κ : Robustness.Ranks.Kind 𝒜) (x y : Axes.Form 𝒜) : Implies 𝔸 { κ with unit := {x * y} } { κ with unit := {x} } := fun L _ _ _ => by
  refine ⟨fun M k a _ e => ?_, fun h E k => ⟨k.1, k.2, fun _ e => ?_⟩, rfl⟩ <;> rw [Set.mem_singleton_iff.1 e]
  · have := act_factor x y (M := M) (fun a b e => by rw [show a = b - (x.g + y.g) by rw [← e]; abel]; exact k b _ rfl) (a - x.g)
    rwa [sub_add_cancel] at this
  exact sec_factor x y (k.3 _ rfl)

theorem RoundingTestNear.mono {κ h} {V : GrMod 𝒜 (ModuleCat.{0} R)} {t : 𝔸.Mod R → ℝ} {η δ v e} (k : RoundingTestNear κ h V t δ v e) (l : η ≤ δ) : RoundingTestNear κ h V t η v e :=
  fun _ _ ⟨fin, f, error⟩ near => k ⟨fin, f, fun n m => (error n m).trans l⟩ (near_iso near (.refl _) l)

end

open Robustness Fibres NumberField Generic

variable {P R : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] {Z : P → ℝ} {n N d : ℕ} [NeZero d] [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n]
  {pr : P → Graph.Pair n} {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {y z : Deg H}

theorem _root_.FormsAsCovers.Summit.Generic.IsAway.of_le {E : (Y.all.axes H).Mod R} (k : IsAway Y z E) (pos : 0 ≤ y.1) (le : y ≤ z) : IsAway Y y E := by
  have := sec_factor ((Y.all.cox H).form y) ((Y.all.cox H).form (z - y)) (E := E) (by
    rw [(Y.all.cox H).form_sub pos le]; exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (ObjectProperty.ι _) k.2 _)
  exact ⟨k.1, (ObjectProperty.ι _).map_isIso (Shear.sec ((Y.all.cox H).form y).cen ((Y.all.cox H).form y).g E)⟩

theorem _root_.FormsAsCovers.Summit.Generic.Doubles.of_le {Φ : Formula Z} {ξ χ τ} (pos : 0 ≤ y.1) (le : y ≤ z) : Generic.Doubles (R := R) Y y Φ ξ χ τ → Generic.Doubles Y z Φ ξ χ τ := by
  have sub {M} (k : Lives (R := R) Z Y z M) : Lives Z Y y M := k.imp_left (·.of_le pos le)
  refine .imp fun s k => ⟨fun l => ⟨?_, fun x M m => (k.1 l).2 x M (sub m)⟩, fun E m => k.2 E (m.of_le pos le)⟩
  intro _ _ _ e a b c; exact (k.1 l).1 e (sub a) (sub b) (sub c)

variable (d) in
theorem natural_of_any (Φ : PullbackFormula Z pr f σ) : ∀ᶠ H in polars P, ∀ {ξ} {X : Summit.Model P d} {Y : X.Over} {z W : Deg H} {t : Generic.Test (Y.all.axes H)}, W.1 = Z → Grand.Limit.IsConvex z.1 →
    0 ≤ z.1 → SeesOnly Y z (sharp pr) → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums Y z Φ.1 ξ (t (R := R))) →
    (∃ L, IsBounded Y z W t L) ∧ ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → Generic.IsNatural (Y.all.rich H) (kind Y z (b • W)) h t := by
  obtain ⟨H₀, cv, L, all⟩ := Φ.exists_bounded d
  filter_upwards [all, Link.sums_unique d Φ, polars_values (eventually_theories_of_rich (d := d) (Tests.Space.eventually_absorbs (Y := Near.Copy.whole P) cv))] with H all unique rich ξ X Y z W t e cz pz sees sums
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := Tests.exists_values
  obtain ⟨ρ, one, nef⟩ := rich Y R₀
  obtain ⟨s, other, bounded, natural⟩ := all Y e cz pz sees one (let ⟨_, k, e⟩ := nef; (congrArg Grand.Limit.IsConvex e).mp k) (exists_isTest Y H ξ).choose_spec
  subst e
  have same {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {b : ℕ} {h} {E : (Y.all.axes H).Mod R} (am : IsAmple (Y.all.rich H) h) (k : (kind Y z (b • W)).Has h E) : t E = s E :=
    unique cz pz sees (sums R) (other R) (isAway_of am k) (liesOn_of k Φ.eff.2)
  exact ⟨⟨_, fun b _ am R _ _ _ E k => same am k ▸ bounded b am R E k⟩, fun b _ am => (natural b am).imp fun _ k =>
    ⟨k.1, fun ε p => (k.2 ε p).imp fun _ k _ _ _ _ _ has => same am has ▸ k has⟩⟩

variable (d) in
theorem natural_of_sums (Φ : PullbackFormula Z pr f σ) (ξ) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {z W : Deg H} {t : Generic.Test (Y.all.axes H)}, W.1 = Z → Grand.Limit.IsConvex z.1 →
    0 ≤ z.1 → SeesOnly Y z (sharp pr) → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums Y z Φ.1 ξ (t (R := R))) →
    (∃ L, IsBounded Y z W t L) ∧ ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → Generic.IsNatural (Y.all.rich H) (kind Y z (b • W)) h t := (natural_of_any d Φ).mono fun _ k => @k ξ

end FormsAsCovers.Summit.Prime.Lift
