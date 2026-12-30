import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.DoubleTest02
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.NearlyRegularQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.Subquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.Defs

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
open FormsAsCovers.Summit.Far.Lift (huge numbers)
open Products.Rough (twisting)
open Robustness Fibres NumberField
open scoped Grand.GradedComplexes

theorem IsDouble.scale {r : ℕ} [NeZero r] {l : Stage r} {L : Type} [Ring L] [Algebra ℚ L] [BigLength L] {ν ν' z τ} {t : l.𝔸.Mod L → ℝ} {B : ℝ} (k : IsDouble l ν z t τ) (pos : 0 < B)
    (same : ∀ E, l.κ.Has l.h E → ν E = ν' E) : IsDouble l ν' z (t · / B) (τ · / B) := by
  have poly {P} {p : l.G → ℝ} (z : twisting ℝ l.h P p = 0) : twisting ℝ l.h P (p · / B) = 0 := by
    rw [show (p · / B) = B⁻¹ • p from funext fun _ => div_eq_inv_mul .., map_smul, z, smul_zero]
  have near {x y ε s} (k : |x - y| ≤ B * ε * s) : |x / B - y / B| ≤ ε * s := by rwa [← sub_div, abs_div, abs_of_pos pos, div_le_iff₀' pos, ← mul_assoc]
  refine ⟨fun h => poly (k.left h), fun h => poly (k.right h), fun p => ?_⟩
  obtain ⟨n, s, s', pair, x, y⟩ := k.near (mul_pos pos p)
  refine ⟨n, (s · · / B), (s' · · / B), fun i => ?_, fun E h => sum_div _ (s · E) B ▸ near (x E h), fun E h => sum_div _ (s' · E) B ▸ near (y E h)⟩
  obtain ⟨⟨C, p, firm⟩, add, chain⟩ := pair i
  refine ⟨⟨C / B, by positivity, by simpa only [div_div_div_cancel_right₀ pos.ne'] using firm⟩, fun _ _ _ e x y z => by simp only [add e x y z, add_div], fun p d => ?_⟩
  obtain ⟨k, y, d, k0, deg, dom, dvd, piece⟩ := chain p d
  refine ⟨k, y, d, k0, deg, dom, dvd, fun i b => ?_⟩
  obtain ⟨f, supp, left, right⟩ := piece i b
  have sum (p : l.G → ℝ) : f.sum (fun a x => x * p a) / B = (B⁻¹ • f).sum fun a x => x * p a := (div_eq_inv_mul ..).trans ((Finsupp.linearCombination ℝ p).map_smul B⁻¹ f).symm
  exact ⟨B⁻¹ • f, fun _ m => supp (Finsupp.support_smul m), fun E h z => by simp only [left E h z, sum], fun E h z => by simp only [right E h z, sum, same _ (has_tw l.ample h _)]⟩

variable {P : Type} [Divisors P] {Z : P → ℝ} {d : ℕ} [NeZero d]

section

variable {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W g h : Deg H} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R}

theorem _root_.FormsAsCovers.Summit.Generic.Doubles.out {Φ : Formula W.1} {ξ χ τ} (k : Doubles Y z Φ ξ χ τ) (am : IsAmple (Y.all.rich H) h) (cz : IsConvex z.1) (pz : 0 ≤ z.1)
    (n : IsNil h (kind Y z W) ((Y.all.cox H).form W) E) : τ E = τ (IsomorphismClass.out (ob E)) := by
  obtain ⟨⟨_, -, e⟩, x, y⟩ := And.intro k (n.lives am Φ.eff.2)
  rw [e _ (x.out cz pz) (by rwa [Tests.Cox.isoClass_out]), Tests.Cox.isoClass_out, e E x y]

theorem has_any {kill unit} (am : IsAmple (Y.all.rich H) h) (n : g ∈ (Y.all.rich H).nef) (k : Kind.Has ⟨injective Y H, kill, unit⟩ h E) : Kind.Has ⟨injective Y H, kill, unit⟩ g E :=
  ⟨ExactTestTheory.tendsto_thin am n k.1, k.2, k.3⟩

variable (d g) in
def weights : Deg H →₀ ℝ := ∑ n : Fin (d + 1), .single (n.1 • g + (numbers d).o • g) (((numbers d).z n).re / huge d)

theorem weights_chi : (weights d g).linearCombination ℝ E.obj.chi = (Far.Lift.charge g E).re / huge d := by
  simp [weights, Far.Lift.charge, sum_div, div_mul_eq_mul_div]

theorem charge_le (moves : Rate.Moves (Y.all.deg H) .univ) (am : IsAmple (Y.all.rich H) g) : |(Far.Lift.charge g E).re| + size g E ≤ huge d * size g E := by
  have sharp := ((numbers d).same ⟨Y.all.rich H, ⟨R⟩⟩).1 g am
  have le : ‖Far.Lift.charge g E‖ ≤ (numbers d).C * size g E := le_trans (le_trans (congrArg norm (.trans (by simp [Far.Lift.charge, Large.chi])
    (sharp.charge ((tw _ _ ((numbers d).o • g)).obj E)).symm)).le (Stability.norm_Z_le (Stability.comap _ (tw _ _ ((numbers d).o • g))) E)) (((numbers d).window ⟨Y.all.rich H, ⟨R⟩⟩ moves sharp).mass_le E)
  have big := (numbers d).big.1; have := size_nonneg g E
  grw [Complex.abs_re_le_norm, le, huge, ← pow_le_pow_right₀ (by linarith only [big]) (show 2 ≤ 10 by omega), ← show (numbers d).C + 1 ≤ (numbers d).C ^ 2 by nlinarith only [big]]
  linarith only

end

variable {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n} {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ} (d)

set_option maxHeartbeats 1000000 in
theorem exists_round (k K : ℕ) : ∃ (o b w e : ℕ) (C : ℝ), 0 < e ∧ ∀ {f : Tests.Global.Lattices n N → ℝ} {σ} {P : Type} [Divisors P] {Z} {pr : P → Graph.Pair n} (Φ : PullbackFormula Z pr f σ), ∀ᶠ H in polars P,
    ∀ {X : Summit.Model P d} {Y : X.Over} {z W g h : Deg H} {m : ℕ}, letI A := Y.all.rich H; letI κ := kind Y z (((b + 1) * m) • W); letI y := (Y.all.cox H).form W
    Rate.Moves (Y.all.deg H) .univ → IsAmple A g → W.1 = Z → IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) → IsConvex (h - g).1 → IsConvex (g - (d + 1) • z).1 →
    Dom A ((e : ℝ)⁻¹ • g) (((b + 1) * m) • W) → ∀ {R L : Type} [GaussianFoundations.Laurent.OpField R] [Algebra ℚ Rᵐᵒᵖ] [Ring L] [Algebra ℚ L] [BigLength L] {ξ β χ τ ε B} {s : (Y.all.axes H).Mod Rᵐᵒᵖ → ℝ} {t : Test (Y.all.axes H)},
    letI ν (E : (Y.all.axes H).Mod Rᵐᵒᵖ) := ((Far.Lift.charge g E).re + ε * s E) / huge d
    letI θ (E) := (weights d g).linearCombination ℝ (fun a => t ((tw _ Rᵐᵒᵖ a).obj E)) + ε / huge d * τ E
    Sums Y z Φ.1 ξ (t (R := Rᵐᵒᵖ)) → Sums Y z Φ.1 ξ (t (R := L)) → (theoryOf H Rᵐᵒᵖ Y).IsTest (Lives Z Y z) β χ → Doubles Y z Φ.1 ξ χ τ → 0 < B →
    (∀ E, IsNil h κ y E → s E = χ (ob E) ∧ |ε * s E| ≤ size g E ∧ |θ E| ≤ B * size h E) → (∀ E : (Y.all.axes H).Mod L, IsNil h κ y E → |t E| ≤ B * size h E) →
    ∀ {T : Halves _} (F : Lifter T κ g k ν L), (∀ s ∈ κ.U, T.ev s ∈ κ.U) → ∀ {S : (Y.all.axes H).Mod Rᵐᵒᵖ} {J : (Away Rᵐᵒᵖ κ).FullSubcategory} (p : coh 0 S ⟶ J.obj) [Epi p] {ω η}, 0 < η →
    (kind Y z (m • W)).Has h S → κ.Under h ω S → (∀ c ∈ between A h w, irreg S c ≤ η ∧ ∀ j < 0, S.obj.hl c j = 0) → Split.IsEven A J.obj {c | Dom A ((w : ℝ) • h) c} η →
      ∃ (E : (Y.all.axes H).Mod Rᵐᵒᵖ) (Q : (Y.all.axes H).Mod L), letI V := (tw _ _ (o • h)).obj E; letI M := module F J
        IsNear κ h K (J.obj.twist (o • h)) V (C * η) ∧ IsNear κ h K (M.twist (o • h)) Q (C * η) ∧ κ.Under h (C • ω) V ∧ κ.Under h (C • ω) Q ∧ |t Q / B - θ V / B| ≤ C * η ∧
        ∀ c, Dom A ((K : ℝ) • h) c → |len (M.obj (c + o • h)) - ν ((tw _ _ (c + o • h)).obj E)| ≤ C * η ∧ ∀ (𝔹) [Same (Y.all.axes H) 𝔹], Dom A h 𝔹.h → koszulHomologyLength₃ 𝔹 M (c + o • h) ≤ C * η := by
  obtain ⟨o, b, w, C, main⟩ := exists_quotient d k K
  obtain ⟨e, main, e0⟩ := (main.and (eventually_gt_atTop 0)).exists
  refine ⟨o, b, w, e, C, e0, fun {_ _ P} _ Z pr Φ => (isDouble d Φ).mono ?_⟩
  intro H all X Y z W g h m moves low eq cz pz sees le wide dom R L _ _ _ _ _ ξ β χ τ ε B s t source target test doubles pos bound bound' T F even S J p _ ω η η0 has under reg flat
  have am : IsAmple (Y.all.rich H) h := Split.ample_of low le
  obtain ⟨double, a₁, a₂⟩ := all am eq cz pz sees source target test doubles moves m ((b + 1) * m) (weights d g) (ε / huge d)
  subst eq
  have eff := Φ.eff.2
  have mem : (Y.all.cox H).form W ^ ((b + 1) * m) ∈ (kind Y z (((b + 1) * m) • W)).kill := (form_nsmul eff _).symm
  have firm {L : Type} [Ring L] [Algebra ℚ L] [BigLength L] {t : (Y.all.axes H).Mod L → ℝ} {h B ω ε} (add : Adds h (kind Y z W) ((Y.all.cox H).form W) t) (pos : 0 < B) (p : 0 ≤ ε)
      (le : ∀ E, IsNil h (kind Y z W) ((Y.all.cox H).form W) E → |t E| ≤ B * size h E) : IsFirm (kind Y z (((b + 1) * m) • W)) h (t · / B) ω ε :=
    Adds.isFirm (fun _ _ _ e x y => by simp only [add e x y, add_div]) mem fun E k z _ =>
      le_add_of_le_of_nonneg (by rw [abs_div, abs_of_pos pos, div_le_iff₀' pos]; exact le E ⟨k, _, z⟩) p
  have up {E : (Y.all.axes H).Mod Rᵐᵒᵖ} (k : IsNil g (kind Y z W) ((Y.all.cox H).form W) E) : IsNil h (kind Y z W) ((Y.all.cox H).form W) E := ⟨has_any low am.nef k.1, k.2⟩
  have lives {E} (k) := ((@up E k).lives am eff).imp_left (·.out cz pz)
  have unit (ω) := firm (t := fun E => (Far.Lift.charge g E).re + ε * s E) (h := g) (ω := ω) (fun _ _ _ e x y => by
    simp only [(bound _ (up x)).1, (bound _ (up y)).1, (bound _ (up (x.third e y))).1, test.1 (Tests.Cox.ext_ob_iff_isExt.2 e) (lives x) (lives y) (lives (x.third e y)), Far.Lift.charge,
      show ∀ a, Large.chi _ a = _ from fun a => (Y.all.axes H).chi_additive Rᵐᵒᵖ a e, Complex.ofReal_add, mul_add, sum_add_distrib, Complex.add_re]
    ring) (Far.Lift.huge_pos (r := d)) le_rfl fun E k => by grw [abs_add_le, (bound E (up k)).2.1, charge_le moves low]
  let l : Stage d := ⟨⟨Y.all.rich H, ⟨Rᵐᵒᵖ⟩⟩, moves, h, am, kind Y z (((b + 1) * m) • W)⟩
  let D : Data k l e L := ⟨g, low, le, T, _, F, ⟨⟨fun _ m => m ▸ dom, fun _ m => m ▸ cz⟩,
    fun _ m => m ▸ Split.nef_of (A := Y.all.rich H) (b := g - z) (add_mem (show g - (d + 1) • z ∈ (Y.all.rich H).nef from wide) (nsmul_mem (show z ∈ (Y.all.rich H).nef from cz) d)), unit⟩,
      has_any am low.nef, even _⟩
  have small : Dom (Y.all.rich H) ((e : ℝ)⁻¹ • h) (m • W) := (((smul_smul _ (e : ℝ)⁻¹ g ▸ dom.smul (show (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ)⁻¹ by positivity)).of_le low.nef
    (mul_le_of_le_one_left (by positivity) (Nat.cast_inv_le_one _))).add (.zero ((Y.all.rich H).nef.smul_mem (r := (e : ℝ)⁻¹) (x := h - g) (by positivity) le))).congr (by module) (by match_scalars; field)
  exact main D ⟨R, ‹_›, ‹_›, rfl⟩ η0 rfl (Split.spares (y := (Y.all.cox H).form z) cz (nef_trans (A := Y.all.rich H) (b := g) le wide)) small
    (fun _ o => o ▸ by rw [form_nsmul eff, form_nsmul eff, pow_mul']) (double.scale pos fun E k => by
      rw [weights_chi, ← (bound E (isNil_of eff k)).1, div_mul_eq_mul_div, ← add_div])
    (fun x p => ⟨firm a₁ pos (by positivity) bound', firm a₂ pos (by positivity) (bound · · |>.2.2)⟩) p has.loose (kills_iff.2 (has.kill _ rfl)) under reg flat

end FormsAsCovers.Summit.Prime.Lift.First
