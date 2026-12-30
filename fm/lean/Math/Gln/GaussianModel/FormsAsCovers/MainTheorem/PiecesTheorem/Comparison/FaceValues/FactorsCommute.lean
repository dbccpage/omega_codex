import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.DoubleTestLinear
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.TwistedTestLinear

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
theorem eventually_twistedDouble (Φ : Summit.Generic.PullbackFormula Z pr (weightOf N (a • φ) ρ) s) (Ψ : Summit.Generic.PullbackFormula Z pr' (weightOf N (b • φ) ρ) s) (tame : Tests.Cusp.IsTame N φ) (cut : IsCutoff σ ρ)
    (family : Infinity.True.IsFamily pr ∧ Infinity.True.IsFamily pr') (det : ∀ p, (pr' p).det = (pr p).det) (rank : 2 ≤ frank n) : ∀ᶠ H in polars P,
    ∀ {X : Summit.Model P d} {Y : X.Over} (D : Summit.Generic.Scale ℕ (Y.all.rich H)) {z B o : Deg H} {lines ξ ζ l} {t τ : Summit.Generic.Test (Y.all.axes H)}, B.1 = Z → IsConvex z.1 → 0 ≤ z.1 →
      Summit.Generic.SeesOnly Y z (sharp pr) ∧ Summit.Generic.SeesOnly Y z (sharp pr') → (∀ i, ∃ k : ℕ, D.κ i = Summit.Generic.kind Y z (k • B)) →
      Fibres.points lines = ξ * ζ → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Summit.Generic.Sums Y z Ψ.1 ζ (t (R := R)) ∧
          Summit.Generic.Doubles Y z Φ.1 ξ (t <| Tests.Cox.IsomorphismClass.out ·) (τ (R := R)) ∧ ∀ E : (Y.all.axes H).Mod R, D.t E = l⁻¹ * τ ((Shear.tw _ R o).obj E)) →
      IsLinearTest N φ [(pr, a), (pr', b)] ρ (pr · |>.det) lines l (Products.Rough.shift o) D := by
  let ι := {𝔭 : Place (Grand.Fld n) // ↑N ∉ 𝔭.asIdeal}
  have one (𝔭 : ι) := isSpecial family.1 rank 𝔭.2
  have two (𝔭 : ι) : IsSpecial (special pr 𝔭.1) N pr' := (congrArg (fun c => IsSpecial (Summit.Cover.special (n := Graph.base n) c 𝔭.1) N pr') (funext det)).mp (isSpecial family.2 rank 𝔭.2)
  have left (𝔭) := (one 𝔭).isLocal (d := d) (cut.isShort (tame_smul tame a)); have right (𝔭) := (two 𝔭).isLocal (d := d) (cut.isShort (tame_smul tame b))
  filter_upwards [eventually_countable_forall.2 fun 𝔭 => Φ.doubles_special (d := d) (one 𝔭), eventually_countable_forall.2 fun 𝔭 => Ψ.sums_special d (two 𝔭),
    eventually_countable_forall.2 fun 𝔭 => Robustness.polars_values ((right 𝔭).bound.and ((left 𝔭).act.and ((left 𝔭).comp (right 𝔭) (one 𝔭).1.div).act))] with H doubles sums rules
  rintro X Y D z B o lines ξ ζ l t τ rfl cz z0 sees kinds split given R _ _ _
  obtain ⟨⟨sum, double, value⟩, K, dom⟩ := And.intro (given R) ((IsAmple.polar (A := Y.all.rich H)).eventually o).exists
  have thick : (Robustness.theoryOf H R Y).IsThick fun _ => True := by constructor <;> simp
  have div : o.1 ∈ (Robustness.theoryOf H R Y).Div := (Y.all.cox H).mem_div.2 ⟨o, rfl⟩
  have plain : (Robustness.theoryOf H R Y).IsTest (fun _ => True) 1 Period.Local.euler := (Y.all.cox H).isTest_chi (Y.all.regular H) _
  have test : (Robustness.theoryOf H R Y).IsTest (fun _ => True) (Transport.cost d K) ((Robustness.theoryOf H R Y).act ((Robustness.theoryOf H R Y).shift o) Period.Local.euler) := by
    refine ⟨thick.additive_act plain.1 _, (Transport.cost_twist_constant_pos ..).le, fun {M} _ => ?_⟩
    obtain ⟨E, rfl⟩ : ∃ E, Tests.Cox.ob E = M := ⟨_, Tests.Cox.isoClass_out M⟩
    have mass (E) : (Robustness.theoryOf H R Y).mass (Tests.Cox.ob E) = ‖E‖ := Tests.Cox.mass_isoClass
    grw [(Robustness.theoryOf H R Y).act_shift div, Robustness.Link.twist_object, plain.3 trivial, mass, mass, ← Transport.size_polar, Transport.size_tw (Y.all.rich H).mem dom, Transport.size_polar, one_mul]
  have all := (Summit.Generic.isTest_shifts Y H (Fibres.points lines)).choose_spec.2 thick plain
  refine ⟨_, _, _, test, fun M => funext fun g => ?_, (Summit.Generic.isTest_shifts Y H _).choose_spec.2 thick test, fun 𝔭 good i Q has on => ?_⟩
  · nth_rw 1 [← Tests.Cox.isoClass_out M]
    refine ((Robustness.theoryOf H R Y).act_shift div).trans ?_
    rw [Robustness.Link.twist_object, Robustness.Link.twist_object, Period.Local.euler_ob_eq_chi]
    exact (Transport.Frame.chi_shift _ o 0).trans ((Transport.Frame.chi_shift _ g _).trans (congrArg _ (by rw [zero_add, add_comm])))
  obtain ⟨⟨k, e⟩, ⟨_, bound⟩, first, both⟩ := And.intro (kinds i) (rules ⟨𝔭, good⟩ Y R)
  rw [e] at has
  replace has : (Summit.Generic.kind Y z (k • B)).Has (D.h i) ((Shear.tw _ R o).obj Q) := FormsAsCovers.Summit.Robustness.Link.has_tw (D.ample i) has o
  have inner := ((Summit.Generic.isTest_shifts Y H ζ).choose_spec.2 thick plain).mono (Q' := (Robustness.theoryOf H R Y).LiesOn (special pr 𝔭)) fun _ _ => trivial
  have moved := (congrArg _ (Robustness.Link.twist_object o Q)).mp (((Robustness.theoryOf H R Y).thick_liesOn _).twist o.1 on)
  rw [value, doubles ⟨𝔭, good⟩ cz z0 sees.1 double (bound inner) (fun M k => by
    simpa [FormsAsCovers.Tests.Cox.isoClass_out] using sums ⟨𝔭, good⟩ (E := M.out) cz z0 sees.2 sum k.1.1
      (by simpa [Robustness.LiesOn, FormsAsCovers.Tests.Cox.isoClass_out] using k.1.2) (by simpa [Robustness.LiesOn, FormsAsCovers.Tests.Cox.isoClass_out] using k.2))
    (Summit.Generic.isAway_of (D.ample i) has) (Summit.Generic.liesOn_of has Φ.eff.2) moved, ← Robustness.Link.twist_object]
  rw [show (Robustness.theoryOf H R Y).op (Fibres.points lines) ((Robustness.theoryOf H R Y).act ((Robustness.theoryOf H R Y).shift o) Period.Local.euler) =
    (Robustness.theoryOf H R Y).act ((Robustness.theoryOf H R Y).shift o) ((Robustness.theoryOf H R Y).op (Fibres.points lines) Period.Local.euler) from
      LinearMap.congr_fun ((Commute.all _ _).map (Robustness.theoryOf H R Y).act) _]
  refine congrArg _ (.trans ?_ ((both (all.mono fun _ _ => trivial) _ _ on).trans ((Robustness.theoryOf H R Y).act_shift div)).symm)
  rw [split, map_mul, Robustness.Link.twist_object]
  exact (first (bound inner) _ _ moved).trans (both inner _ _ moved).symm

theorem eventually_swap (tame : Tests.Cusp.IsTame N φ) (cut : IsCutoff σ ρ) (family : Infinity.True.IsFamily pr ∧ Infinity.True.IsFamily pr') {c}
    (det : (pr · |>.det) = c ∧ (pr' · |>.det) = c) (rank : 2 ≤ frank n) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {D : Summit.Generic.Scale ℕ (Y.all.rich H)} {lines l T},
    IsLinearTest N φ [(pr, a), (pr', b)] ρ c lines l T D → IsLinearTest N φ [(pr', b), (pr, a)] ρ c lines l T D := by
  let ι := {𝔭 : Place (Grand.Fld n) // ↑N ∉ 𝔭.asIdeal}
  have one (𝔭 : ι) : IsSpecial (Summit.Cover.special (n := Graph.base n) c 𝔭.1) N pr := det.1 ▸ isSpecial family.1 rank 𝔭.2
  have two (𝔭 : ι) : IsSpecial (Summit.Cover.special (n := Graph.base n) c 𝔭.1) N pr' := det.2 ▸ isSpecial family.2 rank 𝔭.2
  filter_upwards [eventually_countable_forall.2 fun 𝔭 => Robustness.polars_values ((one 𝔭).comm (cut.isShort (tame_smul tame a)) ((two 𝔭).isLocal (d := d) (cut.isShort (tame_smul tame b))))]
    with H comm X Y D lines l T h R _ _ _
  obtain ⟨x, y, χ, first, same, test, eq⟩ := h R
  exact ⟨x, y, χ, first, same, test, fun 𝔭 good i Q has on => (eq 𝔭 good i Q has on).trans (congrArg _ (comm ⟨𝔭, good⟩ Y R (test.mono fun _ _ => trivial) _ on))⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
