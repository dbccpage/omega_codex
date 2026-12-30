import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Densities.RoundTestDensities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageCommutes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.DoubleTest

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open Grand (HasField frank)
open GaussianFoundations.Ideles (Place)

variable {n N : ℕ} (d : ℕ) [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [Graph.IsGauss (Grand.Fld n)] [NeZero N] [NeZero d] {P : Type} [Divisors P]
  {Z : P → ℝ} {pr pr' : P → Graph.Pair n} {φ : Cusp.GA (frank n) (Grand.Fld n) → ℂ} {a b : ℂ} {ρ : ℝ → ℝ} {s σ : ℝ}

set_option maxHeartbeats 800000 in
theorem eventually_double (Φ : Summit.Generic.PullbackFormula Z pr (weightOf N (a • φ) ρ) s) (Ψ : Summit.Generic.PullbackFormula Z pr' (weightOf N (b • φ) ρ) s) (tame : Tests.Cusp.IsTame N φ) (cut : IsCutoff σ ρ)
    (family : Infinity.True.IsFamily pr ∧ Infinity.True.IsFamily pr') (det : ∀ p, (pr' p).det = (pr p).det) (rank : 2 ≤ frank n) : ∀ᶠ H in polars P,
    ∀ {X : Summit.Model P d} {Y : X.Over} (D : Summit.Generic.Scale ℕ (Y.all.rich H)) {z B : Deg H} {ξ ζ l} {t τ : Summit.Generic.Test (Y.all.axes H)}, B.1 = Z → IsConvex z.1 → 0 ≤ z.1 →
      Summit.Generic.SeesOnly Y z (sharp pr) ∧ Summit.Generic.SeesOnly Y z (sharp pr') → (∀ i, ∃ k : ℕ, D.κ i = Summit.Generic.kind Y z (k • B)) →
      (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], letI T := (Y.all.cox H).sheaves (Y.all.regular H) R
        (∀ x ∈ [ζ, ξ * ζ], ∃ β, T.IsTest (fun _ => True) β (T.op x Period.Local.euler)) ∧ Summit.Generic.Sums Y z Ψ.1 ζ (t (R := R)) ∧
          Summit.Generic.Doubles Y z Φ.1 ξ (t <| Tests.Cox.IsomorphismClass.out ·) (τ (R := R)) ∧ ∀ E : (Y.all.axes H).Mod R, D.t E = l⁻¹ * τ E) →
      IsSpecialTest N φ [(pr, a), (pr', b)] ρ (pr · |>.det) D := by
  let ι := {𝔭 : Place (Grand.Fld n) // ↑N ∉ 𝔭.asIdeal}
  have one (𝔭 : ι) := isSpecial family.1 rank 𝔭.2
  have two (𝔭 : ι) : IsSpecial (special pr 𝔭.1) N pr' := (congrArg (fun c => IsSpecial (Summit.Cover.special (n := Graph.base n) c 𝔭.1) N pr') (funext det)).mp (isSpecial family.2 rank 𝔭.2)
  have left (𝔭) := (one 𝔭).isLocal (d := d) (cut.isShort (tame_smul tame a)); have right (𝔭) := (two 𝔭).isLocal (d := d) (cut.isShort (tame_smul tame b))
  filter_upwards [eventually_countable_forall.2 fun 𝔭 => Φ.doubles_special (d := d) (one 𝔭), eventually_countable_forall.2 fun 𝔭 => Ψ.sums_special d (two 𝔭),
    eventually_countable_forall.2 fun 𝔭 => Robustness.polars_values ((right 𝔭).bound.and ((left 𝔭).act.and ((left 𝔭).comp (right 𝔭) (one 𝔭).1.div).act))] with H doubles sums rules
  rintro X Y D z B ξ ζ l t τ rfl cz z0 sees kinds all
  refine ⟨l, fun R _ _ _ => ?_⟩
  obtain ⟨tests, sum, double, value⟩ := all R
  obtain ⟨⟨_, inner⟩, β, outer⟩ := And.intro (tests ζ (by simp)) (tests (ξ * ζ) (by simp))
  refine ⟨β, _, outer, fun 𝔭 good i Q has on => ?_⟩
  obtain ⟨⟨k, e⟩, ⟨_, bound⟩, first, both⟩ := And.intro (kinds i) (rules ⟨𝔭, good⟩ Y R)
  rw [e] at has
  replace inner := inner.mono (Q' := ((Y.all.cox H).sheaves (Y.all.regular H) R).LiesOn (special pr 𝔭)) fun _ _ => trivial
  rw [value, doubles ⟨𝔭, good⟩ cz z0 sees.1 double (bound inner) (fun M k => by
    simpa [FormsAsCovers.Tests.Cox.isoClass_out] using sums ⟨𝔭, good⟩ (E := M.out) cz z0 sees.2 sum k.1.1
      (by simpa [Robustness.LiesOn, FormsAsCovers.Tests.Cox.isoClass_out] using k.1.2) (by simpa [Robustness.LiesOn, FormsAsCovers.Tests.Cox.isoClass_out] using k.2))
    (Summit.Generic.isAway_of (D.ample i) has) (Summit.Generic.liesOn_of has Φ.eff.2) on, map_mul]
  exact congrArg _ ((first (bound inner) _ _ on).trans (both inner _ _ on).symm)

set_option maxHeartbeats 800000 in
theorem eventually_twisted (Φ : Summit.Generic.PullbackFormula Z pr (weightOf N (a • φ) ρ) s) (tame : Tests.Cusp.IsTame N φ) (cut : IsCutoff σ ρ) (family : Infinity.True.IsFamily pr)
    (rank : 2 ≤ frank n) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} (D : Summit.Generic.Scale ℕ (Y.all.rich H)) {z B o : Deg H} {ξ l}, B.1 = Z → IsConvex z.1 → 0 ≤ z.1 →
      Summit.Generic.SeesOnly Y z (sharp pr) → (∀ i, ∃ k : ℕ, D.κ i = Summit.Generic.kind Y z (k • B)) → l ≠ 0 → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
        ∃ t, Summit.Generic.Sums (R := R) Y z Φ.1 ξ t ∧ ∀ E, t ((Shear.tw _ R o).obj E) = l * D.t E) → IsSpecialTest N φ [(pr, a)] ρ (pr · |>.det) D := by
  have one (𝔭 : {𝔭 : Place (Grand.Fld n) // ↑N ∉ 𝔭.asIdeal}) := isSpecial family rank 𝔭.2
  filter_upwards [eventually_countable_forall.2 fun 𝔭 => Φ.sums_special d (one 𝔭),
    eventually_countable_forall.2 fun 𝔭 => Robustness.polars_values ((one 𝔭).isLocal (d := d) (cut.isShort (tame_smul tame a))).act] with H sums acts
  rintro X Y D z B o ξ l rfl cz z0 sees kinds l0 all
  refine ⟨l, fun R _ _ _ => ?_⟩
  obtain ⟨⟨t, sum, value⟩, K, dom⟩ := And.intro (all R) ((IsAmple.polar (A := Y.all.rich H)).eventually o).exists
  have thick : (Robustness.theoryOf H R Y).IsThick fun _ => True := by constructor <;> simp
  obtain ⟨β, test⟩ : ∃ β, (Robustness.theoryOf H R Y).IsTest (fun _ => True) β ((Robustness.theoryOf H R Y).op ξ Period.Local.euler) :=
    ⟨_, (Summit.Generic.isTest_shifts Y H ξ).choose_spec.2 thick ((Y.all.cox H).isTest_chi (Y.all.regular H) _)⟩
  have div : o.1 ∈ (Robustness.theoryOf H R Y).Div := (Y.all.cox H).mem_div.2 ⟨o, rfl⟩
  refine ⟨β * Transport.cost d K, (Robustness.theoryOf H R Y).act ((Robustness.theoryOf H R Y).shift o) ((Robustness.theoryOf H R Y).op ξ Period.Local.euler),
    ⟨thick.additive_act test.1 _, mul_nonneg test.2 (Transport.cost_twist_constant_pos ..).le, fun {M} _ => ?_⟩, fun 𝔭 good i Q has on => ?_⟩
  · obtain ⟨E, rfl⟩ : ∃ E, Tests.Cox.ob E = M := ⟨_, Tests.Cox.isoClass_out M⟩
    have := test.2; have mass (E) : (Robustness.theoryOf H R Y).mass (Tests.Cox.ob E) = ‖E‖ := Tests.Cox.mass_isoClass
    grw [(Robustness.theoryOf H R Y).act_shift div, FormsAsCovers.Summit.Robustness.Link.twist_object, test.3 trivial, mass, mass, ← Transport.size_polar, Transport.size_tw (Y.all.rich H).mem dom,
      Transport.size_polar, mul_assoc]
  obtain ⟨k, e⟩ := kinds i
  rw [e] at has
  replace has : (Summit.Generic.kind Y z (k • B)).Has (D.h i) ((Shear.tw _ R o).obj Q) := FormsAsCovers.Summit.Robustness.Link.has_tw (D.ample i) has o
  rw [eq_inv_mul_iff_mul_eq₀ l0, ← value, sums ⟨𝔭, good⟩ cz z0 sees sum (Summit.Generic.isAway_of (D.ample i) has) (Summit.Generic.liesOn_of has Φ.eff.2)
    ((congrArg _ (FormsAsCovers.Summit.Robustness.Link.twist_object ..)).mp (((Robustness.theoryOf H R Y).thick_liesOn _).twist o.1 on)), ← FormsAsCovers.Summit.Robustness.Link.twist_object]
  exact ((acts ⟨𝔭, good⟩ Y R (test.mono fun _ _ => trivial) _ _ on).trans ((Robustness.theoryOf H R Y).act_shift div)).symm

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
