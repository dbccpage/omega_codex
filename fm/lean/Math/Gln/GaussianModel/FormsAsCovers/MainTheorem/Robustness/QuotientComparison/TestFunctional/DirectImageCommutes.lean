import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageClass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.GlobalClass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestNatural
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.HilbertPolynomial

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Fibres Grand.GradedComplexes Generic NumberField
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso isoClass_out outIso)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Shear (tw)
open Period.Local (euler euler_ob_eq_chi)
open MvPolynomial (supported rename)
open Infinity.True.Finite (isClosed_thick)
variable {P P' R : Type} [Divisors P] [Divisors P'] {d d' : ℕ} [NeZero d] [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {Y' : X'.Over} {ρ : P' → P}
  {H : (convex P).Convex} {H' : (convex P').Convex} [Ring R] [Algebra ℚ R] [BigLength R] {z g : Deg H} {Z W V : P → ℝ} {ξ : Tests.Poly P}

section
variable {E F : (Y.all.axes H).Mod R}

theorem liesOn_iff_kills (p : 0 ≤ g.1) : LiesOn g.1 E ↔ ∃ b : ℕ, Kills ((Y.all.cox H).form (b • g)) (𝟙 E.obj) := by
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Tests.Cox.form_smul (Y.all.cox H) (g := g) p]
  exact (liesOn_iff p).trans (open Tests.Mods Large Infinity.True.Finite in nil_iff)

theorem twist_object (g : Deg H) (E : (Y.all.axes H).Mod R) : (theoryOf H R Y).twist g (ob E) = ob ((tw _ R g).obj E) := Tests.Cox.twist_eq (K := Y.all.cox H) (g := g) ..

theorem away_iso (k : IsAway Y z E) (e : E ≅ F) : IsAway Y z F := ⟨(Y.narrow H).triClass.iso e k.1, (Tests.Mods.avoidsClass _).iso ((ObjectProperty.ι _).mapIso e) k.2⟩

theorem away_tw (k : IsAway Y z E) (g) : IsAway Y z ((tw _ R g).obj E) := ⟨k.1.tw g, k.2.twist _⟩

end

variable {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n} {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ}
  (Φ : PullbackFormula Z pr f σ)

namespace Proper
variable (e : Proper Y Y' ρ) (m : H.1 ∘ ρ ∈ Deg H') {E : (Y'.all.axes H').Mod R}

theorem liesOn_directImage (mem : Z ∈ Deg H) (p : 0 ≤ Z) (o : LiesOn (Z ∘ ρ) E) : LiesOn Z (e.cx m E) :=
  (liesOn_iff_kills (g := ⟨Z, mem⟩) p).2 (((liesOn_iff_kills (g := e.deg m ⟨Z, mem⟩) fun _ => p _).1 o).imp fun b k => e.kills_directImage m (nsmul_nonneg p b) (by rwa [map_nsmul]))

theorem isAway_directImage (mem : Z ∈ Deg H) (p : 0 ≤ Z) (pz : 0 ≤ z.1) (k : IsAway Y' (e.deg m z) E) (o : LiesOn (Z ∘ ρ) E) : IsAway Y z (e.cx m E) := by
  obtain ⟨b, kill⟩ := (liesOn_iff_kills (g := e.deg m ⟨Z, mem⟩) fun _ => p _).1 o
  rw [← map_nsmul] at kill
  exact isAway_of .polar (e.has_cx m pz (nsmul_nonneg p b) H.2 .polar (has_of_away k kill))

theorem isoClass_directImage_out (E : (Y'.all.axes H').Mod R) : ob (e.cx m (ob E).out) = ob (e.cx m E) := ob_eq_ob_iff_nonempty_iso.2 (Far.Line.direct_iso _ (outIso E))

variable (R Z) in
theorem commutes : Commutes Z ρ id (theoryOf H' R Y') (theoryOf H R Y) (fun M : IsomorphismClass _ _ => ob (e.cx m M.out)) (Deg H) := by
  refine ⟨fun {u} i => ⟨(Y'.all.cox H').mem_div.2 ⟨e.deg m ⟨u, i⟩, rfl⟩, (Y.all.cox H).mem_div.2 ⟨⟨u, i⟩, rfl⟩⟩, fun t _ _ => Tests.Cox.ext_ob_iff_isExt.2 (Far.Line.direct_ext _ t),
    fun {u M} i o => ?_, fun {D M} i z _ l => e.liesOn_directImage m i z (by rwa [LiesOn, isoClass_out])⟩
  clear o
  induction M using IsomorphismClass.ind with | _ E =>
  exact (congrArg (fun M : IsomorphismClass _ _ => ob (e.cx m M.out)) (twist_object (e.deg m ⟨u, i⟩) E)).trans <| (e.isoClass_directImage_out m _).trans <| (ob_eq_ob_iff_nonempty_iso.2 (Far.Line.direct_tw (e.proper m).axes ⟨u, i⟩ E)).trans <|
    (twist_object ⟨u, i⟩ (e.cx m E)).symm.trans (congrArg _ (e.isoClass_directImage_out m E).symm)

theorem sums (k : Summit.Exact.Pulls ρ) (U) (has : Φ.Within (Deg H)) (poly : ξ ∈ supported ℝ (Deg H)) (pz : 0 ≤ z.1) {t : (Y.all.axes H).Mod R → ℝ} (h : Sums Y z Φ.1 ξ t) :
    Sums Y' (e.deg m z) (Φ.pull k U).1 (ξ.rename (· ∘ ρ)) fun E => t (e.cx m E) := by
  obtain ⟨s, term, sum⟩ := h
  have c := e.commutes R Z m
  have mem {M : (theoryOf H' R Y').Ob} (k : IsAway Y' (e.deg m z) (IsomorphismClass.out M) ∧ (theoryOf H' R Y').LiesOn (Z ∘ ρ) M) :=
    And.intro (away_iso (e.isAway_directImage m has.1 Φ.eff.2 pz k.1 (by rw [LiesOn, isoClass_out]; exact k.2)) (outIso _).symm) (c.liesOn has.1 Φ.eff.2 k.2 k.2)
  refine ⟨fun l M => s l (ob (e.cx m (IsomorphismClass.out M))), fun l => ⟨fun _ _ _ t x y z => (term l).1 (c.ext t x.2 z.2) (mem x) (mem y) (mem z), fun x M k o => ?_⟩, fun E a o => ?_⟩
  · refine ((term l).2 x _ (mem k) (c.liesOn (has.2 l x).1 (Φ.div l x).2 k.2 o)).trans ?_
    have := c.op has.1 Φ.eff.2 (mul_mem (has.2 l x).2 poly) (isTest_euler H R Y _).1 M k.2
    rw [show rename (· ∘ id) (Φ.ζ l x * ξ) = _ from MvPolynomial.rename_id_apply _, Tests.Sheaves.op_mul, map_mul, Tests.Sheaves.op_mul] at this
    refine this.trans (congrArg (fun χ => (theoryOf H' R Y').op _ ((theoryOf H' R Y').op _ χ) M) (funext fun M => ?_))
    exact euler_ob_eq_chi.trans ((e.eulerChar_directImage m _ 0).trans (congrArg _ (map_zero _)))
  exact (sum _ (e.isAway_directImage m has.1 Φ.eff.2 pz a o) (e.liesOn_directImage m has.1 Φ.eff.2 o)).trans (tsum_congr fun l => congrArg _ (e.isoClass_directImage_out m E).symm)

end Proper

variable (d) in
theorem sums_unique : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {z : Deg H}, IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) →
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {ξ} {t t' : (Y.all.axes H).Mod R → ℝ}, Sums Y z Φ.1 ξ t → Sums Y z Φ.1 ξ t' → ∀ ⦃E⦄, IsAway Y z E → LiesOn Z E → t E = t' E := by
  filter_upwards [polars_values (eventually_theories_of_rich (d := d) (term_unique (Ω := sharp pr) Φ.1 Φ.eff.1 Φ.eff.2 le_rfl))] with H rich X Y z cz pz sees R _ _ _ ξ t t' ⟨s, a, x⟩ ⟨s', b, y⟩ E away o
  rw [x E away o, y E away o]
  exact tsum_congr fun l => rich Y R ((isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).isFinite (sees R) (Y.all.regular H)) (a l) (b l)
    (fun _ a b => ⟨⟨a, b⟩, a, b⟩) _ (away_iso away (outIso E).symm) o

variable {ζ : Summit.Exact.Class P} (ext : Fibres.Extends pr W ζ f σ)
include ext

variable (d) in
theorem sums_slope {υ C : P → ℝ} (dV : V ∈ (whole P).Div) (le : V ≤ W ⊔ 0) (flat : IsConvex υ ∧ IsConvex (-υ)) (dC : C ∈ (whole P).Div) (pC : 0 ≤ C)
    (strict : ∀ p ∈ sharp pr, 0 < C p → υ p ≤ max (V p) 0) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {z : Deg H}, IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) →
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {ξ} {t : (Y.all.axes H).Mod R → ℝ}, Sums Y z Φ.1 ξ t → ∀ ⦃E⦄, IsAway Y z E → LiesOn Z E → LiesOn C E →
      ∀ ⦃Λ : ℝ⦄ ⦃a : Deg H⦄, a.1 = Λ • (υ ⊔ 0) →
        t ((tw _ R a).obj E) = t E + Λ * hilbertTest H d ζ (Summit.Exact.point V υ) (Fibres.derive H (Tests.Cox.const d 0) ξ E.obj.chi) := by
  filter_upwards [polars_values (eventually_theories_of_rich (d := d) (Φ.tendsto (D := Summit.Exact.point V υ) ext
    (Tests.Space.sup_div (Tests.Space.inf_div (Tests.Space.mem_div (Y := whole P) flat.1) dV) (zero_mem _)) ⟨le_sup_right, sup_le (inf_le_right.trans le) le_sup_right⟩ flat dC pC
    fun p m q => by have := strict p m q; show max (min (υ p) (V p)) 0 = _; grind))] with H rich X Y z cz pz sees R _ _ _ ξ t ⟨s, term, sum⟩ E away o oC Λ a eq
  have div : (theoryOf H R Y).Div = Deg H := Submodule.ext fun _ => (Y.all.cox H).mem_div.trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨_, m⟩, rfl⟩⟩
  obtain ⟨_, test⟩ := Tests.Sheaves.thick_top.exists_op (isTest_euler H R Y _) ξ
  obtain ⟨x, lim, slope⟩ := rich Y R ((isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).isFinite (sees R) (Y.all.regular H)) test term (away_iso away (outIso E).symm) o oC
  have chi : E.obj.chi = fun g : Deg H => euler ((theoryOf H R Y).twist g (ob E)) := funext fun g => by erw [twist_object, euler_ob_eq_chi, chi_twist, zero_add]; rfl
  rw [sum _ (away_tw away a) (by rw [← twist_object]; exact (Tests.Sheaves.thick_liesOn _).twist _ o), sum E away o, ← twist_object, eq, slope, chi]
  erw [derive_eq div, hilbertTest_eq div rfl (lim.mono_left Nat.hyperfilter_le_atTop)]

end FormsAsCovers.Summit.Robustness.Link
