import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.DoubleTestNatural
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.TupleLiftRelations

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Robustness Robustness.Ranks Fibres Grand.GradedComplexes NumberField
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Language (Rich)
variable {P : Type} [Divisors P] {Z D : P → ℝ}
variable {n N d : ℕ} [NeZero d] [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n}
  {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ}
variable {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W : Deg H}

variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {ξ : Tests.Poly P}

variable (Y) in
def Test.above (t : Generic.Test (X.self.all.axes H)) : Generic.Test (Y.all.axes H) := fun _ _ _ _ E => t ((FormsAsCovers.Summit.Prime.Lift.groundProper Y).cx (Tests.Space.polar H).2 E)

theorem op_shifts {Y' : X.Over} {χ χ'} {E : (Y.all.axes H).Mod R} {E' : (Y'.all.axes H).Mod R} (same : ∀ a, χ (ob ((Shear.tw _ _ a).obj E)) = χ' (ob ((Shear.tw _ _ a).obj E'))) (ζ) :
    (theoryOf H R Y).op ζ χ (ob E) = (theoryOf H R Y').op ζ χ' (ob E') := by
  suffices ∀ x, (theoryOf H R Y).act x χ (ob E) = (theoryOf H R Y').act x χ' (ob E') from this (MvPolynomial.aeval (theoryOf H R Y).log ζ)
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact congr($(map_zero (theoryOf H R Y).act) χ (ob E)).trans congr($(map_zero (theoryOf H R Y').act) χ' (ob E')).symm
  | add x y a b => exact congr($(map_add (theoryOf H R Y).act x y) χ (ob E)).trans (congr($a + $b).trans congr($(map_add (theoryOf H R Y').act x y) χ' (ob E')).symm)
  | single u c =>
    exact (Tests.Sheaves.act_single (T := theoryOf H R Y) u).trans (.trans (congrArg (c * ·) ((congrArg χ Tests.Cox.twist_isoClass).trans ((same _).trans (congrArg χ' Tests.Cox.twist_isoClass).symm)))
      (Tests.Sheaves.act_single (T := theoryOf H R Y') u).symm)

variable (Y) in
theorem Doubles.above (Φ : PullbackFormula Z pr f σ) (has : Φ.Within (Deg H)) (cz : IsConvex z.1) (pz : 0 ≤ z.1) {χ χ'} {t : Generic.Test (X.self.all.axes H)} (h : Doubles X.self z Φ.1 ξ χ (t (R := R)))
    (same : ∀ E : (Y.all.axes H).Mod R, IsAway Y z E → (theoryOf H R Y).LiesOn Z (ob E) → χ (ob ((FormsAsCovers.Summit.Prime.Lift.groundProper Y).cx (Tests.Space.polar H).2 E)) = χ' (ob E)) :
    Doubles Y z Φ.1 ξ χ' (t.above Y (R := R)) := by
  obtain ⟨s, term, sum⟩ := h
  let e := FormsAsCovers.Summit.Prime.Lift.groundProper Y; have m : H.1 ∘ id ∈ Deg H := (Tests.Space.polar H).2
  have c := e.commutes R Z m
  have mem {M : (theoryOf H R Y).Ob} (k : Lives Z Y z M) : Lives Z X.self z (ob (e.cx m (Tests.Cox.IsomorphismClass.out M))) :=
    ⟨Link.away_iso (e.isAway_directImage (z := z) m has.1 Φ.eff.2 pz k.1 (by rw [Robustness.LiesOn, Tests.Cox.isoClass_out]; exact k.2)) (Tests.Cox.outIso _).symm, c.liesOn has.1 Φ.eff.2 k.2 k.2⟩
  refine ⟨fun l M => s l (ob (e.cx m (Tests.Cox.IsomorphismClass.out M))), fun l => ⟨fun _ _ _ t x y z => (term l).1 (c.ext t x.2 z.2) (mem x) (mem y) (mem z), fun x M k o => ?_⟩, fun E a o =>
    (sum _ (e.isAway_directImage (z := z) m has.1 Φ.eff.2 pz a o) (e.liesOn_directImage m has.1 Φ.eff.2 o)).trans (tsum_congr fun l => congrArg _ (e.isoClass_directImage_out m E).symm)⟩
  refine ((term l).2 x _ (mem k) (c.liesOn (has.2 l x).1 (Φ.div l x).2 k.2 o)).trans ?_
  rw [← Tests.Sheaves.op_mul, ← Tests.Sheaves.op_mul]
  have move (a : Deg H) : ob ((Shear.tw _ _ a).obj (e.cx m (Tests.Cox.IsomorphismClass.out M))) = ob (e.cx m ((Shear.tw _ _ a).obj (Tests.Cox.IsomorphismClass.out M))) := by
    rw [← e.isoClass_directImage_out m ((Shear.tw _ _ a).obj _), ← Link.twist_object, ← Link.twist_object, Tests.Cox.isoClass_out]; exact (c.twist a.2 k.2).symm
  refine (op_shifts (E' := Tests.Cox.IsomorphismClass.out M) (fun a => (congrArg χ (move a)).trans (same _ (Link.away_tw k.1 a) ?_)) _).trans (congrArg _ (Tests.Cox.isoClass_out M))
  rw [← Link.twist_object, Tests.Cox.isoClass_out]; exact (Tests.Sheaves.thick_liesOn _).twist _ k.2

variable (Y) (Φ : PullbackFormula Z pr f σ) (has : Φ.Within (Deg H)) (cz : IsConvex z.1) (pz : 0 ≤ z.1) {s t : Generic.Test (X.self.all.axes H)}
include has cz pz

theorem sums_above (h : Sums X.self z Φ.1 ξ (t (R := R))) : Sums Y z Φ.1 ξ (t.above Y (R := R)) := Doubles.above Y Φ has cz pz (χ := Period.Local.euler) (χ' := Period.Local.euler) h fun E _ _ =>
  Period.Local.euler_ob_eq_chi.trans (((FormsAsCovers.Summit.Prime.Lift.groundProper Y).eulerChar_directImage (Tests.Space.polar H).2 E 0).trans Period.Local.euler_ob_eq_chi.symm)

theorem doubles_above {Ψ : Formula Z} {ζ} (k : Sums X.self z Ψ ζ (s (R := R))) (h : Doubles X.self z Φ.1 ξ (s <| Tests.Cox.IsomorphismClass.out ·) (t (R := R))) :
    Doubles Y z Φ.1 ξ (s.above Y <| Tests.Cox.IsomorphismClass.out ·) (t.above Y (R := R)) := h.above Y Φ has cz pz fun E away on => by
  obtain ⟨u, -, sum⟩ := k
  let e := FormsAsCovers.Summit.Prime.Lift.groundProper Y; have m : H.1 ∘ id ∈ Deg H := (Tests.Space.polar H).2
  have on' : Robustness.LiesOn (Z ∘ id) (Tests.Cox.IsomorphismClass.out (ob E)) := by rw [Robustness.LiesOn, Tests.Cox.isoClass_out]; exact on
  refine (sum _ ((e.isAway_directImage (z := z) m has.1 Φ.eff.2 pz away on).out cz pz) (by rw [Tests.Cox.isoClass_out]; exact e.liesOn_directImage m has.1 Φ.eff.2 on)).trans
    (.trans ?_ (sum _ (e.isAway_directImage (z := z) m has.1 Φ.eff.2 pz (away.out cz pz) on') (e.liesOn_directImage m has.1 Φ.eff.2 on')).symm)
  exact tsum_congr fun l => congrArg _ ((Tests.Cox.isoClass_out _).trans (e.isoClass_directImage_out m E).symm)

end FormsAsCovers.Summit.Generic
