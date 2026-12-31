import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.TwistedTestLinear
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.DoubleTest02

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Grand (HasField frank)
open GaussianFoundations.Ideles (Place)
variable {n N : ℕ} (d : ℕ) [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [Graph.IsGauss (Grand.Fld n)] [NeZero N] [NeZero d] {P : Type} [Divisors P]
  {Z : P → ℝ} {pr pr' : P → Graph.Pair n} {φ : Cusp.GA (frank n) (Grand.Fld n) → ℂ} {a b : ℂ} {ρ : ℝ → ℝ} {s σ : ℝ}

set_option maxHeartbeats 800000 in
theorem eventually_linearDouble (Φ : Summit.Generic.PullbackFormula Z pr (weightOf N (a • φ) ρ) s) (Ψ : Summit.Generic.PullbackFormula Z pr' (weightOf N (b • φ) ρ) s) (tame : Tests.Cusp.IsTame N φ)
    (cut : IsCutoff σ ρ) (family : Infinity.True.IsFamily pr ∧ Infinity.True.IsFamily pr') (det : ∀ p, (pr' p).det = (pr p).det) (rank : 2 ≤ frank n) : ∀ᶠ H in polars P,
    ∀ {X : Summit.Model P d} {Y : X.Over} (D : Summit.Generic.Scale ℕ (Y.all.rich H)) {z B : Deg H} {lines ξ ζ l} {t τ : Summit.Generic.Test (Y.all.axes H)}, B.1 = Z → IsConvex z.1 → 0 ≤ z.1 →
      Summit.Generic.SeesOnly Y z (sharp pr) ∧ Summit.Generic.SeesOnly Y z (sharp pr') → (∀ i, ∃ k : ℕ, D.κ i = Summit.Generic.kind Y z (k • B)) → Fibres.points lines = ξ * ζ →
      (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Summit.Generic.Sums Y z Ψ.1 ζ (t (R := R)) ∧
        Summit.Generic.Doubles Y z Φ.1 ξ (t <| Tests.Cox.IsomorphismClass.out ·) (τ (R := R)) ∧ ∀ E : (Y.all.axes H).Mod R, D.t E = l⁻¹ * τ E) →
      IsLinearTest N φ [(pr, a), (pr', b)] ρ (pr · |>.det) lines l 1 D := by
  let ι := {𝔭 : Place (Grand.Fld n) // ↑N ∉ 𝔭.asIdeal}
  have one (𝔭 : ι) := isSpecial family.1 rank 𝔭.2
  have two (𝔭 : ι) : IsSpecial (special pr 𝔭.1) N pr' := (congrArg (fun c => IsSpecial (Summit.Cover.special (n := Graph.base n) c 𝔭.1) N pr') (funext det)).mp (isSpecial family.2 rank 𝔭.2)
  have left (𝔭) := (one 𝔭).isLocal (d := d) (cut.isShort (tame_smul tame a)); have right (𝔭) := (two 𝔭).isLocal (d := d) (cut.isShort (tame_smul tame b))
  filter_upwards [eventually_countable_forall.2 fun 𝔭 => Φ.doubles_special (d := d) (one 𝔭), eventually_countable_forall.2 fun 𝔭 => Ψ.sums_special d (two 𝔭),
    eventually_countable_forall.2 fun 𝔭 => Robustness.polars_values ((right 𝔭).bound.and ((left 𝔭).act.and ((left 𝔭).comp (right 𝔭) (one 𝔭).1.div).act))] with H doubles sums rules
  rintro X Y D z B lines ξ ζ l t τ rfl cz z0 sees kinds eq all R _ _ _
  obtain ⟨sum, double, value⟩ := all R
  have plain : (Robustness.theoryOf H R Y).IsTest (fun _ => True) 1 Period.Local.euler := (Y.all.cox H).isTest_chi (Y.all.regular H) _
  have test (x) := (Summit.Generic.exists_isTest Y H x).choose_spec R
  refine ⟨_, _, _, plain, fun M => funext fun g => ?_, test _, fun 𝔭 good i Q has on => ?_⟩
  · nth_rw 1 [← Tests.Cox.isoClass_out M]
    change Period.Local.euler ((Robustness.theoryOf H R Y).twist g.1 _) = _
    rw [Robustness.Link.twist_object, Period.Local.euler_ob_eq_chi]
    exact (Transport.Frame.chi_shift _ g 0).trans (congrArg _ (zero_add g))
  obtain ⟨⟨k, e⟩, ⟨_, bound⟩, first, both⟩ := And.intro (kinds i) (rules ⟨𝔭, good⟩ Y R)
  rw [e] at has
  have inner := (test ζ).mono (Q' := ((Y.all.cox H).sheaves (Y.all.regular H) R).LiesOn (special pr 𝔭)) fun _ _ => trivial
  rw [value, doubles ⟨𝔭, good⟩ cz z0 sees.1 double (bound inner) (fun M k => by
    simpa [FormsAsCovers.Tests.Cox.isoClass_out] using sums ⟨𝔭, good⟩ (E := M.out) cz z0 sees.2 sum k.1.1
      (by simpa [Robustness.LiesOn, FormsAsCovers.Tests.Cox.isoClass_out] using k.1.2) (by simpa [Robustness.LiesOn, FormsAsCovers.Tests.Cox.isoClass_out] using k.2))
    (Summit.Generic.isAway_of (D.ample i) has) (Summit.Generic.liesOn_of has Φ.eff.2) on, eq, map_mul]
  exact congrArg _ ((first (bound inner) _ _ on).trans (both inner _ _ on).symm)

omit [Graph.IsGauss (Grand.Fld n)] in
theorem exists_doubles {f g} (Φ : Summit.Generic.PullbackFormula (N := N) Z pr f s) (Ψ : Summit.Generic.PullbackFormula (N := N) Z pr' g σ) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {z : Deg H},
    IsConvex z.1 → 0 ≤ z.1 → Summit.Generic.SeesOnly Y z (sharp pr) ∧ Summit.Generic.SeesOnly Y z (sharp pr') → ∀ ξ {ζ} {t : Summit.Generic.Test (Y.all.axes H)},
    (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Summit.Generic.Sums Y z Ψ.1 ζ (t (R := R))) → ∃ τ : Summit.Generic.Test (Y.all.axes H),
      ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Summit.Generic.Doubles Y z Φ.1 ξ (t <| Tests.Cox.IsomorphismClass.out ·) (τ (R := R)) := by
  filter_upwards [Prime.Lift.First.isTest_double d Φ, Prime.Lift.First.isTest_double d Ψ] with H outer inner X Y z cz z0 sees ξ ζ t sums
  obtain ⟨⟨_, outer⟩, _, inner⟩ := And.intro (outer Y cz z0 sees.1 ξ) (inner Y cz z0 sees.2 ζ)
  choose τ k using fun (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] => (outer ((inner (R := R) ((Y.all.cox H).isTest_chi (Y.all.regular H) _)).2 _ (sums R))).1
  exact ⟨τ, k⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
