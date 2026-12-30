import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.DoubleTestSpecialFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.LinearDensityLimit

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
theorem eventually_linearTest (Φ : Summit.Generic.PullbackFormula Z pr (weightOf N (a • φ) ρ) s) (tame : Tests.Cusp.IsTame N φ) (cut : IsCutoff σ ρ) (family : Infinity.True.IsFamily pr)
    (rank : 2 ≤ frank n) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} (D : Summit.Generic.Scale ℕ (Y.all.rich H)) {z B o : Deg H} {lines l}, B.1 = Z → IsConvex z.1 → 0 ≤ z.1 →
      Summit.Generic.SeesOnly Y z (sharp pr) → (∀ i, ∃ k : ℕ, D.κ i = Summit.Generic.kind Y z (k • B)) → l ≠ 0 → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
        ∃ t, Summit.Generic.Sums (R := R) Y z Φ.1 (Fibres.points lines) t ∧ ∀ E, t ((Shear.tw _ R o).obj E) = l * D.t E) → 
      IsLinearTest N φ [(pr, a)] ρ (pr · |>.det) lines l (Products.Rough.shift o) D := by
  have one (𝔭 : {𝔭 : Place (Grand.Fld n) // ↑N ∉ 𝔭.asIdeal}) := isSpecial family rank 𝔭.2
  filter_upwards [eventually_countable_forall.2 fun 𝔭 => Φ.sums_special d (one 𝔭),
    eventually_countable_forall.2 fun 𝔭 => Robustness.polars_values ((one 𝔭).isLocal (d := d) (cut.isShort (tame_smul tame a))).act] with H sums acts
  rintro X Y D z B o lines l rfl cz z0 sees kinds l0 all
  intro R _ _ _
  obtain ⟨⟨t, sum, value⟩, K, dom⟩ := And.intro (all R) ((IsAmple.polar (A := Y.all.rich H)).eventually o).exists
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
  obtain ⟨k, e⟩ := kinds i
  rw [e] at has
  replace has : (Summit.Generic.kind Y z (k • B)).Has (D.h i) ((Shear.tw _ R o).obj Q) := FormsAsCovers.Summit.Robustness.Link.has_tw (D.ample i) has o
  rw [eq_inv_mul_iff_mul_eq₀ l0, ← value, sums ⟨𝔭, good⟩ cz z0 sees sum (Summit.Generic.isAway_of (D.ample i) has) (Summit.Generic.liesOn_of has Φ.eff.2)
    ((congrArg _ (FormsAsCovers.Summit.Robustness.Link.twist_object ..)).mp (((Robustness.theoryOf H R Y).thick_liesOn _).twist o.1 on)), ← FormsAsCovers.Summit.Robustness.Link.twist_object]
  rw [show (Robustness.theoryOf H R Y).op (Fibres.points lines) ((Robustness.theoryOf H R Y).act ((Robustness.theoryOf H R Y).shift o) Period.Local.euler) =
    (Robustness.theoryOf H R Y).act ((Robustness.theoryOf H R Y).shift o) ((Robustness.theoryOf H R Y).op (Fibres.points lines) Period.Local.euler) from
      LinearMap.congr_fun ((Commute.all _ _).map (Robustness.theoryOf H R Y).act) _]
  exact ((acts ⟨𝔭, good⟩ Y R (all.mono fun _ _ => trivial) _ _ on).trans ((Robustness.theoryOf H R Y).act_shift div)).symm

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
