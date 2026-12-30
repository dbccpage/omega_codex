import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.OneLevel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.PolynomialInTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.DoubleTest

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw)
open Grand.GradedComplexes (Kills)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Cox (ob IsomorphismClass)
open Robustness Fibres NumberField
open scoped Grand.GradedComplexes

variable {P : Type} [Divisors P] {Z : P → ℝ} {d : ℕ} [NeZero d]

section

variable {X : Summit.Model P d} (Y : X.Over) {H : (convex P).Convex} (z W h : Deg H) (Φ : Formula Z) (ξ : Tests.Poly P) {R L : Type} [Ring R] [Algebra ℚ R] [BigLength R]
  [Ring L] [Algebra ℚ L] [BigLength L]

local notation "𝐊" => Y.all.cox H
local notation "Nil" => IsNil h (kind Y z W) (Tests.Cox.form 𝐊 W)
local notation "Add" => Adds h (kind Y z W) (Tests.Cox.form 𝐊 W)

structure IsSeries (ν τ : (Y.all.axes H).Mod R → ℝ) (s : ℕ → (Y.all.axes H).Mod R → ℝ) : Prop where
  adds (l : ℕ) : Add (s l)
  sum {E} : Nil E → HasSum (s · E) (τ E)
  le : ∃ a : ℕ → ℝ, Summable a ∧ ∀ l E, Nil E → |s l E| ≤ a l * size h E
  piece (l x) {E} : Nil E → (theoryOf H R Y).LiesOn (Φ.F l x) (ob E) → s l E = (exists_shifts Y H (Φ.ζ l x * ξ)).choose.linearCombination ℝ fun a => ν ((tw _ _ a).obj E)

variable {Y z W h Φ ξ} {ν ν' τ τ' : (Y.all.axes H).Mod R → ℝ} {s s' : ℕ → (Y.all.axes H).Mod R → ℝ} {E : (Y.all.axes H).Mod R}

theorem form_nsmul (pos : 0 ≤ W.1) : ∀ b : ℕ, (𝐊).form (b • W) = (𝐊).form W ^ b
  | 0 => by rw [zero_smul, pow_zero]; exact (𝐊).form_zero
  | b + 1 => by rw [succ_nsmul, (𝐊).form_add (nsmul_nonneg pos b) pos, form_nsmul pos, pow_succ]

theorem isNil_of {b : ℕ} (pos : 0 ≤ W.1) (k : (kind Y z (b • W)).Has h E) : Nil E := ⟨k.loose, b, form_nsmul (Y := Y) pos b ▸ kills_iff.2 (k.kill _ rfl)⟩

theorem IsNil.lives (k : Nil E) (am : IsAmple (Y.all.rich H) h) (pos : 0 ≤ W.1) : IsAway Y z E ∧ (theoryOf H R Y).LiesOn W (ob E) := let ⟨b, e⟩ := k.2
  have has : (kind Y z (b • W)).Has h E := ⟨k.1.1, fun _ m => m ▸ kills_iff.1 ((form_nsmul (Y := Y) pos b).symm ▸ e), k.1.3⟩
  ⟨isAway_of am has, liesOn_of has pos⟩

namespace IsSeries

variable (k : IsSeries Y z W h Φ ξ ν τ s)
include k

theorem total : Add τ := fun _ _ _ e x y => (k.sum y).unique (by simpa only [k.adds _ e x y] using (k.sum x).add (k.sum (x.third e y)))

theorem add (c : ℝ) (k' : IsSeries Y z W h Φ ξ ν' τ' s') : IsSeries Y z W h Φ ξ (fun E => ν E + c * ν' E) (fun E => τ E + c * τ' E) fun l E => s l E + c * s' l E where
  adds l _ _ _ e x y := by simp only [k.adds l e x y, k'.adds l e x y]; ring
  sum n := (k.sum n).add ((k'.sum n).mul_left c)
  le := let ⟨⟨a, p, x⟩, b, q, y⟩ := And.intro k.le k'.le; ⟨_, p.add (q.mul_left |c|), fun l E n => by grw [abs_add_le, abs_mul, x l E n, y l E n]; linarith only⟩
  piece l x _ n o := by simp only [k.piece l x n o, k'.piece l x n o, Finsupp.linearCombination_apply, smul_eq_mul, mul_add, Finsupp.sum_add, Finsupp.mul_sum, mul_left_comm]

theorem twist (am : IsAmple (Y.all.rich H) h) (add : Add ν) (g) : IsSeries Y z W h Φ ξ (ν <| (tw _ _ g).obj ·) (τ <| (tw _ _ g).obj ·) (s · <| (tw _ _ g).obj ·) where
  adds l _ _ _ e x y := k.adds l (e.map _) (x.twist am g) (y.twist am g)
  sum n := k.sum (n.twist am g)
  le := let ⟨⟨a, p, x⟩, K, d⟩ := And.intro k.le (am.eventually g).exists
    ⟨_, p.abs.mul_right (cost _ K), fun l E n => (x l _ (n.twist am g)).trans
      ((mul_le_mul (le_abs_self _) (size_tw am.nef d E) (size_nonneg ..) (abs_nonneg _)).trans (mul_assoc ..).ge)⟩
  piece l x E n o := (k.piece l x (n.twist am g) ((congrArg _ ((𝐊).twist_eq (g := g) (reg := Y.all.regular H))).mp ((Tests.Sheaves.thick_liesOn _).twist _ o))).trans
    (congrArg (Finsupp.linearCombination ℝ · _) (funext fun a => add.iso ((n.twist am g).twist am a) (twSwap ..)))

theorem near {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop, ∀ E, Nil E → |τ E - ∑ i ∈ range n, s i E| ≤ ε * size h E := by
  obtain ⟨a, sum, le⟩ := k.le
  refine ((tendsto_sum_nat_add a).eventually_le_const pos).mono fun n l E m => ?_
  exact (((hasSum_nat_add_iff' n).2 (k.sum m)).norm_le_of_bounded (((summable_nat_add_iff n).2 sum).hasSum.mul_right (size h E)) fun _ => le _ E m).trans
    (mul_le_mul_of_nonneg_right l (size_nonneg ..))

end IsSeries

theorem adds_chi : Add fun E : (Y.all.axes H).Mod R => E.obj.chi 0 := fun _ _ _ e _ _ => (Y.all.axes H).chi_additive R 0 e

theorem chi_tw (E : (Y.all.axes H).Mod R) (a) : ((tw _ _ a).obj E).obj.chi 0 = E.obj.chi a := by simp [Large.chi]

set_option maxHeartbeats 800000 in
theorem IsSeries.isDouble {t : (Y.all.axes H).Mod L → ℝ} {r moves} {m b : ℕ} (first : IsSeries Y z W h Φ ξ (·.obj.chi 0) t r) (second : IsSeries Y z W h Φ ξ ν τ s) (add : Add ν)
    (am : IsAmple (Y.all.rich H) h) (pos : 0 ≤ W.1)
    (steps : ∀ l, ∃ k > 0, ∃ u : ℕ → Deg H, ∑ i ∈ range k, u i = W ∧ ∀ i, 0 ≤ (u i).1 ∧ ∃ x, ∃ c ≥ (0 : ℝ), (u i).1 ≤ c • Φ.F l x) :
    IsDouble ⟨⟨Y.all.rich H, ⟨R⟩⟩, moves, h, am, kind Y z (b • W)⟩ ν ((𝐊).form (m • W)) t τ := by
  refine ⟨fun k => first.total.isPoly am (isNil_of pos k) h am.nef, fun k => second.total.isPoly am (isNil_of pos k) h am.nef, fun p => ?_⟩
  obtain ⟨n, x, y⟩ := ((first.near p).and (second.near p)).exists
  refine ⟨n, r, s, fun l => ⟨?_, (second.adds l).isAdditive (κ := kind Y z (b • W)) fun _ => isNil_of pos, fun {δ} p dom => ?_⟩, fun E k => x E (isNil_of pos k), fun E k => y E (isNil_of pos k)⟩
  · obtain ⟨a, -, le⟩ := first.le
    have p : 0 < max (a l) 1 := by positivity
    refine ⟨_, p, fun ω => Adds.isFirm (κ := kind Y z (b • W)) (fun _ _ _ e x y => by simp only [first.adds l e x y, add_div]) (form_nsmul pos b).symm fun E k z _ => ?_⟩
    have := size_nonneg h E
    grw [abs_div, abs_of_pos p, div_le_iff₀' p, add_zero, le l E ⟨k, _, z⟩, ← le_max_left]
  obtain ⟨k, k0, u, rfl, o⟩ := steps l
  obtain ⟨q, n, n0, q0, small, prod⟩ : ∃ (q : ℝ) (n : ℕ), 0 < n ∧ 0 ≤ q ∧ (∀ j ≤ n, Dom (Y.all.rich H) ((2 * δ) • h) (∑ i ∈ range j, q • u (i % k))) ∧
      ∏ i ∈ range n, (𝐊).form (q • u (i % k)) = (𝐊).form (m • ∑ i ∈ range k, u i) := by
    obtain ⟨q, _ | n, k⟩ := exists_chain (b := m) 𝐊 am (g := u) (o · |>.1) k0 p dom
    · exact ⟨0, 1, one_pos, le_rfl, fun _ _ => by simpa using k.2.1 0 le_rfl, by rw [← k.2.2]; simpa using (𝐊).form_zero⟩
    exact ⟨q, _, n.succ_pos, k⟩
  refine ⟨n, fun i => (𝐊).form (q • u (i % k)), fun j => ∑ i ∈ range j, q • u (i % k), n0, fun i => by simp only [form_g, sum_range_succ_sub_sum], small, prod.symm.dvd, fun i e => ?_⟩
  obtain ⟨eff, x, c, c0, below⟩ := o (i % k)
  obtain ⟨f, supp, eq⟩ := exists_inner am (exists_shifts Y H (Φ.ζ l x * ξ)).choose
  have on {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} (k : Kills ((𝐊).form (q • u (i % k)) ^ e) (𝟙 E.obj)) : (theoryOf H R Y).LiesOn (Φ.F l x) (ob E) :=
    (((𝐊).liesOn_ord (g := q • u _) (smul_nonneg q0 eff)).2 (Tests.Mods.nil_of_pow (Tests.Mods.nil_of_kills k))).of_le (q * c)
      (fun p _ => (mul_le_mul_of_nonneg_left (below p) q0).trans_eq (mul_assoc ..).symm) (mul_nonneg q0 c0)
  refine ⟨f, supp, fun E has k => ?_, fun E has k => (second.piece l x (isNil_of pos has) (on k)).trans (eq _ (add.isPoly am (isNil_of pos has)))⟩
  simpa only [chi_tw] using! (first.piece l x (isNil_of pos has) (on k)).trans (eq _ (adds_chi.isPoly am (isNil_of pos has)))

end

variable {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n} {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ} (d) (Φ : PullbackFormula Z pr f σ)

theorem isTest_double : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {z : Deg H}, IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) → ∀ ξ, ∃ B,
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {β χ}, letI T := theoryOf H R Y; T.IsTest (Lives Z Y z) β χ →
      (∃ τ, Doubles Y z Φ.1 ξ χ τ) ∧ ∀ τ, Doubles Y z Φ.1 ξ χ τ → T.IsTest (Lives Z Y z) (B * β) (τ <| IsomorphismClass.out ·) := by
  filter_upwards [Φ.exists_double d] with H k X Y z cz pz sees ξ
  obtain ⟨a, sum, k⟩ := k Y cz pz sees ξ
  refine ⟨|∑' l, a l|, fun {R} _ _ _ β χ t => ?_⟩
  obtain ⟨s, term, le, eq⟩ := k t
  refine ⟨⟨_, s, term, fun _ _ _ => rfl⟩, fun τ sums => ?_⟩
  have has {M} (m : Lives Z Y z M) : HasSum (s · M) (τ (IsomorphismClass.out M)) := by
    rw [eq sums _ m.1 (by rw [Tests.Cox.isoClass_out]; exact m.2), Tests.Cox.isoClass_out]; exact (((sum.mul_right β).mul_right _).of_norm_bounded (le · M m)).hasSum
  exact ⟨fun _ _ _ e x y z => (has y).unique (by simpa only [(term _).1 e x y z] using (has x).add (has z)), mul_nonneg (abs_nonneg _) t.2, fun {M} m =>
    ((has m).norm_le_of_bounded ((sum.hasSum.mul_right β).mul_right _) (le · M m)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) t.2) (Tests.Sheaves.mass_nonneg ..))⟩

set_option maxHeartbeats 800000 in
theorem isDouble : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {z W h : Deg H} (am : IsAmple (Y.all.rich H) h), W.1 = Z → IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) →
    ∀ {R L : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Ring L] [Algebra ℚ L] [BigLength L] {ξ β χ τ} {t : Test (Y.all.axes H)}, Sums Y z Φ.1 ξ (t (R := R)) → Sums Y z Φ.1 ξ (t (R := L)) →
      (theoryOf H R Y).IsTest (Lives Z Y z) β χ → Doubles Y z Φ.1 ξ χ τ → ∀ (moves) (m b : ℕ) (F : Deg H →₀ ℝ) (ε : ℝ),
        letI θ (E) := F.linearCombination ℝ (fun a => t ((tw _ R a).obj E)) + ε * τ E; letI y := (Y.all.cox H).form W
        IsDouble ⟨⟨Y.all.rich H, ⟨R⟩⟩, moves, h, am, kind Y z (b • W)⟩ (fun E => F.linearCombination ℝ E.obj.chi + ε * χ (ob E)) ((Y.all.cox H).form (m • W)) (t (R := L)) θ ∧
          Adds h (kind Y z W) y (t (R := L)) ∧ Adds h (kind Y z W) y θ := by
  have := Φ.nonempty
  choose k pk g total div pos using Generic.exists_steps Φ.1
  filter_upwards [Φ.exists_double d, eventually_countable_forall.2 fun l => eventually_countable_forall.2 fun i => polars_mem (div l i)] with
    H terms mem X Y z W h am e cz pz sees R L _ _ _ _ _ _ ξ β χ τ t source target test double moves m b F ε
  subst e
  have lives {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} (k : IsNil h (kind Y z W) ((Y.all.cox H).form W) E) : Lives W Y z (ob E) :=
    (k.lives am Φ.eff.2).imp_left (·.out cz pz)
  have series {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {β χ τ} (t : (theoryOf H R Y).IsTest (Lives W Y z) β χ) (k : Doubles Y z Φ.1 ξ χ τ) :
      ∃ s, IsSeries Y z W h Φ.1 ξ (χ <| ob ·) τ s := by
    obtain ⟨a, sum, terms⟩ := terms Y cz pz sees ξ
    obtain ⟨s, term, le, eq⟩ := terms t
    replace sum := sum.mul_right β
    obtain ⟨C, dom⟩ := (am.eventually (Y.all.axes H).h).exists
    refine ⟨(s · <| ob ·), fun l _ _ _ e x y => (term l).1 (Tests.Cox.ext_ob_iff_isExt.2 e) (lives x) (lives y) (lives (x.third e y)), fun {E} m => ?_,
      ⟨_, sum.abs.mul_right (cost d C), fun l E m => ?_⟩, fun l x E m o => ?_⟩
    · rw [eq k E (m.lives am Φ.eff.2).1 (lives m).2]; exact ((sum.mul_right _).of_norm_bounded (le · _ (lives m))).hasSum
    · exact (le l _ (lives m)).trans ((mul_le_mul (le_abs_self _) ((Tests.Cox.mass_isoClass.trans (size_polar E).symm).trans_le (size_le am.nef dom E)) ((theoryOf H R Y).mass_nonneg _)
        (abs_nonneg _)).trans (mul_assoc ..).ge)
    exact ((term l).2 x _ (lives m) o).trans ((congrFun Tests.Sheaves.op_mul _).symm.trans ((exists_shifts Y H _).choose_spec χ E))
  have usual {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (k : Sums Y z Φ.1 ξ (t (R := R))) : ∃ s, IsSeries Y z W h Φ.1 ξ (·.obj.chi 0) (t (R := R)) s := by
    convert series (isTest_euler H R Y _) k using 4
    exact (((Y.all.axes H).chi_additive R 0).iso (Tests.Cox.outIso _)).symm
  obtain ⟨⟨_, first⟩, ⟨_, second⟩, _, third⟩ := And.intro (usual target) (And.intro (usual source) (series test double))
  obtain ⟨_, sum⟩ : ∃ s, IsSeries (R := R) Y z W h Φ.1 ξ (fun E => F.linearCombination ℝ E.obj.chi) (fun E => F.linearCombination ℝ fun a => t ((tw _ _ a).obj E)) s := by
    induction F using Finsupp.induction₂ with
    | zero => exact ⟨_, by simpa using second.add (-1) second⟩
    | add_single a c F _ _ k => exact ⟨_, by simpa only [chi_tw, map_add, Finsupp.linearCombination_single, smul_eq_mul] using k.choose_spec.add c (second.twist am adds_chi a)⟩
  refine ⟨?_, first.total, (sum.add ε third).total⟩
  refine first.isDouble (sum.add ε third) (fun _ _ _ e x y => ?_) am Φ.eff.2 fun l =>
    ⟨k l, pk l, fun i => ⟨_, mem l i⟩, Subtype.ext ((map_sum (Y.all.cox H).ord ..).trans (total l)), pos l⟩
  simp only [test.1 (Tests.Cox.ext_ob_iff_isExt.2 e) (lives x) (lives y) (lives (x.third e y)), Finsupp.linearCombination_apply,
    show ∀ a, Large.chi _ a = _ from fun a => (Y.all.axes H).chi_additive R a e, smul_add, Finsupp.sum_add]
  ring

end FormsAsCovers.Summit.Prime.Lift.First
