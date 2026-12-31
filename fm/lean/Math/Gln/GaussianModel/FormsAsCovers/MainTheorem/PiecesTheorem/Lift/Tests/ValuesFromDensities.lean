import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.GrowthAndTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.FiniteTestHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ValueFromBracket
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.NaturalTests

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Summit.Prime.Strong Robustness Robustness.Ranks Fibres NumberField Generic
open FormsAsCovers.Tests.Cox (IsomorphismClass.out)
open GaussianFoundations.Laurent (Op)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Generic (kind reach PullbackFormula Sums SeesOnly)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)
open FormsAsCovers.Summit.Far.Lift (numbers huge)
open FormsAsCovers.Shear (tw twAdd twZero)
open Split (nef_of)


local notation "Cvx" => Grand.Limit.IsConvex

variable {P R : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Ring R] [Algebra ℚ R] [BigLength R]

theorem twist_add (M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces R)) (a x : Deg H) : Nonempty (M.twist (x + a) ≅ (M.twist a).twist x) :=
  have key {a a' b b' s} (e : a = a') (f : b = b') : M.act a b s ≫ eqToHom (congrArg M.obj f) = eqToHom (congrArg M.obj e) ≫ M.act a' b' s := by subst e f; simp
  ⟨GrMod.isoMk (fun b => eqToIso (congrArg M.obj (add_assoc b x a).symm)) fun _ _ _ => key (add_assoc ..).symm (add_assoc ..).symm⟩

theorem IsUnitTest.twist {z W h a : Deg H} {t} {x : ℝ} (k : IsUnitTest (Y.all.rich H) (kind Y z W) h t) (am : IsAmple (Y.all.rich H) h) (dom : Dom (Y.all.rich H) (x • h) a) :
    IsUnitTest (Y.all.rich H) (kind Y z W) h fun _ _ _ _ E => (cost d x)⁻¹ * t ((tw _ _ a).obj E) :=
  have pos := cost_twist_constant_pos d x
  ⟨(natural_twist k.1 am le_rfl a).smul (inv_pos.2 pos), fun has => by
    rw [abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos]; exact (k.2 (First.has_tw am has a)).trans (size_tw am.nef dom _)⟩

theorem twist_pole {E : (Y.all.axes H).Mod R} (y : Axes.Form (Y.all.deg H)) [IsIso (Shear.sec y.cen y.g E)] (a : Deg H) (j : ℕ) : letI F := (groundProper Y).cx (Tests.Space.polar H).2 E
    Nonempty ((tw _ _ (a + j • y.g)).obj F ≅ (tw _ _ a).obj F) := by
  induction j with
  | zero => rw [zero_nsmul, add_zero]; exact ⟨.refl _⟩
  | succ j ih =>
  let f := ((groundProper Y).proper (Tests.Space.polar H).2).axes
  exact ih.map fun i => (twAdd (a := y.g) (by module) _).symm ≪≫ (tw _ _ _).mapIso ((Far.Line.direct_tw f y.g E).some.symm ≪≫
    (Far.Line.direct_iso f (asIso (Shear.sec y.cen y.g E)).symm).some) ≪≫ i

set_option maxHeartbeats 1600000 in
theorem AreSizes.faceTestValueNear_of_over {K o T q J} (k : AreSizes d K o T q J) (large : Generic.reach d ≤ J) : ∃ C > (0 : ℝ), ∀ {B : Ground} {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H}
    {A : B.Tame tripleUltrafilter} {Q : Inner Y H A} {split} {p : Q.Poles split} {z₀ z W Φ g h a u x w : Deg H} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
    {S : Setting p z W Φ g J} {i Ξ δ} (c : B.Cell tripleUltrafilter), 0 < δ → IsCentre (S.R i) S.corner w o T q K S.x g h a Ξ δ → IsAmple (Y.all.rich H) u → (∀ n ≤ Generic.reach d, n • u + x ∈ Ξ) →
      (Cvx z₀.1 ∧ 0 ≤ z₀.1) ∧ z₀ ≤ z ∧ Cvx (Φ - z₀).1 → 0 ≤ W.1 → ∀ᶠ m in hyperfilter ℕ, letI V := ((S.R i).twist S.cv).module split c m; letI π := (S.D.w m + 1) • Φ
      ∀ {t θ} {b : ℕ} {η v e}, RoundingTestNear (kind Y z₀ (b • W)) (u + π) (V.twist (x + a)) t η v e → C * δ ≤ η → S.D.n m ≤ b → IsUnitTest (X.self.all.rich H) (kind X.self z (S.D.n' m • W)) (h + π) θ →
      (∀ E, (withExtraUnit Y z (S.D.n m • W) Φ S.y).Has (h + π) E → (kind Y z₀ (b • W)).Has (u + π) E → θ ((groundProper Y).cx (Tests.Space.polar H).2 E) = t ((tw _ _ x).obj E)) →
      RoundingTestNear (kind X.self z (S.D.n' m • W)) (h + π) (((groundMap Y H).res V).twist a) (θ ·) η v ((Scale.slack d + 1) * η + e) := by
  obtain ⟨C, C0, k⟩ := k
  refine ⟨C, C0, ?_⟩
  intro B P _ X Y H A Q split p z₀ z W Φ g h a u x w _ _ S i _ δ c pos centre am rows ⟨small, less, room⟩ pW
  filter_upwards [k S.D S.moves.2 S.cv c (S.weak i c) pos centre] with m ⟨E, has, rounds⟩ t θ b η v e worth le deep unit same
  have cz := nsmul_mem (show Φ ∈ (Y.all.rich H).nef from S.D.cvx)
  have high := centre.ample.add (cz (S.D.w m + 1)); have low := am.add (cz (S.D.w m + 1)); have η0 := (mul_pos C0 pos).trans_le le
  replace has := First.has_tw high has a
  have deeper {b : ℕ} (l : S.D.n m ≤ b) : (kind Y z (b • W)).Has _ ((tw _ _ a).obj E) := has_deeper pW l ⟨has.1, has.2, fun y m => has.3 y (.inr m)⟩
  have sub := implies_factor (𝔸 := Y.all.axes H) (kind Y z (b • W)) ((Y.all.cox H).form z₀) ((Y.all.cox H).form (z - z₀))
  rw [(Y.all.cox H).form_sub small.2 less] at sub
  replace sub : (kind Y z₀ (b • W)).Has _ _ := (sub _).2.1 _ _ (First.has_any high low.nef (deeper deep))
  have tiny {u v W} (cv : u ∈ (Y.all.rich H).nef) (nef : v ∈ (Y.all.rich H).nef) (room : Φ - v ∈ (Y.all.rich H).nef) :
      ∀ y ∈ (kind Y v W).unit, y.g ∈ (Y.all.rich H).nef ∧ u + (S.D.w m + 1) • Φ - y.g ∈ (Y.all.rich H).nef :=
    fun _ e => e ▸ ⟨nef, nef_of (b := u + (S.D.w m + 1) • Φ - v) (add_mem (add_mem cv room) (cz (S.D.w m)))⟩
  have more {V M : GrMod (Y.all.deg H) (ModuleCat.{0} (Op (c.Λ m).L)ᵐᵒᵖ)} {κ h n} : Casts V M κ h n (C * δ) → Casts V M κ h n η := fun ⟨x, f, k⟩ => ⟨x, f, (k · · |>.trans le)⟩
  obtain ⟨⟨reg, cast⟩, reg', cast'⟩ := And.intro (rounds (e := 0) centre.ample.nef (by simpa using centre.window) (zero_add a)) (rounds am.nef rows rfl)
  obtain ⟨one, two⟩ := rounds_ground (small.2.trans less) (nsmul_nonneg pW _) high (more (cast _ (tiny centre.ample.nef (S.D.fits m).nef S.D.big)))
    (First.isNear_rows (deeper (S.D.le m)) (First.cohTw E a).symm η0.le fun n i => (Transport.Frame.irreg_tw ..).trans_le ((reg n i).trans le))
  refine unit.roundingTestNear_of_isNear S.moves.1 high ⟨fun _ e => e ▸ (S.D.dom (Y := X.self) (m := m) (p := h) (.tail _ (.head _)) ⟨reach_pos d, large⟩ centre.le), fun _ e => e ▸ (S.D.fits m).nef⟩ η0 ?_ one two
    (same _ has sub ▸ worth (more (cast' _ (tiny am.nef small.1 room)))
      (First.isNear_rows (First.has_tw low sub x) ((twist_add (Language.Thick.coh 0 E) a x).some ≪≫ (GrMod.twistF _ _ x).mapIso (First.cohTw E a).symm ≪≫ (First.cohTw _ x).symm)
        η0.le fun n i =>
        (Transport.Frame.irreg_tw ..).trans_le ((Transport.Frame.irreg_tw ..).trans_le (by rw [add_assoc]; exact (reg' n i).trans le))))
  obtain ⟨q, pole, -⟩ := S.pole i
  rintro n - _ rfl
  suffices ∀ a b, a + z = b → Epi (((groundMap Y H).res (((S.R i).twist S.cv).module split c m)).act a b ((X.self.all.cox H).form z).x) from this (n • (h + (S.D.w m + 1) • Φ) - z + a) _ (by abel)
  rintro a _ rfl
  rw [show ((X.self.all.cox H).form z).x = X.self.all.of (a + z - a) 1 from (ite_eq_left (small.2.trans less)).trans (by rw [add_sub_cancel_left]; rfl),
    (groundMap Y H).res_act _ (Model.Over.mem_step (X.self.all.one (small.2.trans less)) a), map_one, ModuleCat.epi_iff_surjective]
  exact fun v => ((Inner.Poles.bijective c m pole a).2 v).imp fun v => congr($((((S.R i).twist S.cv).cone split c m).mul_eq (Model.Over.mem_step (q.sec pole) a)) v).trans

variable (d) in
noncomputable def weightNorm : ℝ := ∑ n, |((numbers d).z n).re|

theorem abs_charge_le {f : Fin (d + 1) → ℝ} {v e : ℝ} (k : ∀ n, |f n - v| ≤ e) : |∑ n, ((numbers d).z n).re * f n - v| ≤ weightNorm d * e := by
  rw [← one_mul v, ← Complex.one_re, ← (numbers d).sum, Complex.re_sum, sum_mul, ← sum_sub_distrib, weightNorm, sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => by grw [← mul_sub, abs_mul, k])

variable (d) (n L : ℕ) [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero L] [NeZero n]

set_option maxHeartbeats 3200000 in
theorem exists_values : ∃ (o b w e : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ {φ : Tests.Global.Lattices n L → ℝ} {σ}
    {P : Type} [Divisors P] {Z} {pr : P → Graph.Pair n} (Ψ : PullbackFormula Z pr φ σ), ∀ᶠ H in polars P, ∀ {B : Ground} {N' J}
    {X : Summit.Model P d} {Y : X.Over} {A : B.Tame tripleUltrafilter} {Q : Inner Y H A} {split} {p : Q.Poles split} {z W Φ g h row : Deg H} {ξ} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {I} {δ₂ : ℝ} {Θ' : Ray X.self H N'} {S : Setting p z W Φ g J} {c : B.Cell tripleUltrafilter} {s t τ : Generic.Test (X.self.all.axes H)}
    {β} {a : Bool → Deg H} {v : Bool → ℝ} {ε ρ ρ₂ l u e₁ e₂ e₃ B₁ B₂ κ : ℝ} {u₁ : Fin (d + 1) → ℝ},
    letI V (i m a) := ((groundMap Y H).res (((S.R i).twist S.cv).module split c m)).twist a; letI K (m) := kind X.self z (S.D.n' m • W); letI π (m) := (S.D.w m + 1) • Φ
    (∀ s ∈ injective X.self H, S.T.ev s ∈ injective X.self H) →
    W.1 = Z → Θ'.W = W → e < J → (∀ y ∈ [z, Θ'.z], Cvx y.1 ∧ SeesOnly X.self y (sharp pr)) → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
      Sums X.self Θ'.z Ψ.1 ξ (t (R := R)) ∧ (∃ (Ψ : Formula Z) (ζ : _), Sums X.self z Ψ ζ (s (R := R))) ∧ (theoryOf H R X.self).IsTest (Lives Z X.self z) β (s <| IsomorphismClass.out ·) ∧
        Generic.Doubles X.self z Ψ.1 ξ (s <| IsomorphismClass.out ·) (τ (R := R)) ∧ ∀ m (b : ℕ) (E : (X.self.all.axes H).Mod R), (kind X.self z (b • W)).Has (g + π m) E → |ε * s E| ≤ size (g + π m) E) →
    CanLift S.D.fits s ε → (∀ i, S.Sees { I with δ := δ₂ } false g (a i) g (d + (numbers d).o)) → S.Sees I true h row Θ'.𝔹.h (Generic.reach d) ∧ Cvx (h - Θ'.𝔹.h).1 →
    (∀ m, S.D.n' m = (b + 1) * S.D.n m ∧ S.D.n' m ≤ Θ'.β * (m + 1) ∧ Θ'.D.h m = Θ'.𝔹.h + π m) → Θ'.z ≤ z ∧ Cvx (Φ - Θ'.z).1 ∧ 0 < l →
    (∀ m {V : Type} [Ring V] [Algebra ℚ V] [BigLength V] {K : (X.self.all.axes H).Mod V}, (Θ'.D.κ m).Has (Θ'.D.h m) K → t K = l * Θ'.D.t K) →
    (∀ i, ∀ᶠ m : ℕ in hyperfilter ℕ, RoundingTestNear (K m) (g + π m) (V false m (a i)) (s ·) ρ₂ (v i) e₂) →
    (∀ k : Fin (d + 1), ∀ᶠ m : ℕ in hyperfilter ℕ, RoundingTestNear (K m) (h + π m) (V true m row) (t <| (tw _ _ ((k + (numbers d).o) • (g + π m))).obj ·) ρ (u₁ k) e₁) →
    (∀ᶠ m : ℕ in hyperfilter ℕ, RoundingTestNear (K m) (h + π m) (V true m row) (τ ·) ρ u e₃) →
    0 ≤ B₁ → firstNorm d B₁ B₂ ε < κ → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (b : ℕ) k (E : (X.self.all.axes H).Mod R), Cvx (k - Θ'.𝔹.h).1 →
      (∀ y ∈ [z, Θ'.z], (kind X.self y (b • W)).Has k E → |t E| ≤ B₁ * size k E) ∧ (Cvx (k - h).1 → (kind X.self z (b • W)).Has k E → |τ E| ≤ B₂ * size k E)) →
    Nonempty (Values I row Θ' S c s ε o w C ρ ρ₂ δ₂ a v e₂ ((∑ k, ((numbers d).z k).re * u₁ k + ε * u) / huge d / κ) ((weightNorm d * e₁ + |ε| * e₃) / huge d / κ) (l / κ)) := by
  obtain ⟨o, b, w, e, C, e0, one, doubles⟩ := exists_doubles (d := d) (n := n) (N := L)
  refine ⟨o, b, w, e, C, one, fun Ψ => ((doubles Ψ).and (natural_of_any d Ψ)).mono ?_⟩
  intro H ⟨doubles, natural⟩ B N' J X Y A Q split p z W Φ g h row ξ _ _ I δ₂ Θ' S c s t τ β a v ε ρ ρ₂ l u e₁ e₂ e₃ B₁ B₂ κ u₁ halves band supportCondition large sees tests can ends centre ray pole value
    second first double B0 heavy norm
  have ⟨⟨_, _, at', _⟩, _⟩ := centre
  have ⟨_, _, low, _⟩ := ends true
  have am : IsAmple (X.self.all.rich H) Θ'.𝔹.h := Θ'.ample.1
  have less : ∀ y ∈ [z, Θ'.z], Θ'.z ≤ y := by simpa using pole.1
  have sums (y m) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : Sums X.self y Ψ.1 ξ (t (R := R)) := Generic.Doubles.of_le Θ'.le.1 (less y m) (tests R).1
  have big := (sup_lt_iff.1 heavy).1; have pos := B0.trans_lt big
  replace doubles := doubles (Y := X.self) (g := g) (p := h) (s := s) (t := t) (τ := τ) (ε := ε) S.moves.1 low.ample at'.le band (S.D.fits 0).nef can.1.1
    (sees z (.head _)).2 (fun R _ _ _ => ⟨sums z (.head _) R, (tests R).2.1, (tests R).2.2.1, (tests R).2.2.2.1⟩) B0 heavy fun R _ _ _ b k E l has =>
      (norm R b k E (nef_trans (A := X.self.all.rich H) l centre.2)).imp (· z (.head _) has) (· l has)
  have unit (y m) (n : ℕ) (b) (l : b - Θ'.𝔹.h ∈ (X.self.all.rich H).nef) : IsUnitTest (X.self.all.rich H) (kind X.self y (n • W)) b fun _ _ _ _ E => t E / κ :=
    ⟨by simpa only [div_eq_inv_mul] using
      ((natural (Y := X.self) (t := t) band (sees y m).1 (Θ'.le.1.trans (less y m)) (sees y m).2 (sums y m)).2 n (Split.ample_of am l)).smul (inv_pos.2 pos), fun has => by
      rw [abs_div, abs_of_pos pos, div_le_iff₀' pos]; exact ((norm _ n b _ l).1 y m has).trans (mul_le_mul_of_nonneg_right big.le (size_nonneg ..))⟩
  have cz : Φ ∈ (X.self.all.rich H).nef := S.D.cvx; have more : Φ - z ∈ (X.self.all.rich H).nef := S.D.big
  have huge := Far.Lift.huge_pos (r := d)
  refine ⟨⟨can, ends, second, h, centre, fun _ _ _ _ E => t E / κ, fun m E => ((First.weights d (g + (S.D.w m + 1) • Φ)).linearCombination ℝ (fun a => t ((tw _ _ a).obj E)) +
    ε / Far.Lift.huge d * τ E) / κ, ?_, fun m V _ _ _ => ?_, unit, supportCondition, (ray · |>.2), ⟨pole.1, pole.2.1, div_pos pole.2.2 pos⟩, fun m _ _ _ _ _ k => by rw [value m k]; ring⟩⟩
  · filter_upwards [eventually_all.2 first, double] with m first double _ Q x y
    have key := abs_charge_le (d := d) (v := 0) fun k => (congrArg _ (sub_zero _)).trans_le (first k x y)
    simp only [sub_zero, mul_sub, sum_sub_distrib] at key
    simp only [First.weights, map_sum, Finsupp.linearCombination_single, smul_eq_mul, ← add_smul, div_mul_eq_mul_div, ← sum_div, ← add_div, ← sub_div, abs_div, abs_of_pos pos, abs_of_pos huge]
    grw [add_sub_add_comm, abs_add_le, key, ← mul_sub, abs_mul, double x y]
  have small := S.D.dom (Y := X.self) (m := m) (p := g) (.tail _ (.head _)) ⟨e0, large.le⟩ (by simp)
  rw [(ray m).1] at small ⊢
  exact doubles _ _ (nef_of (add_mem (nsmul_mem more (d + 1)) (nef_sub cz (S.D.wide m)))) small ((tests _).2.2.2.2 m) halves

end FormsAsCovers.Summit.Prime.Lift
