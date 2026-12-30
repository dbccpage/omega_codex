import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.DoubleTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageCommutes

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

theorem exists_refinement {g g' : ℕ → P → ℝ} {k k' : ℕ} (div : ∀ i, g i ∈ (whole P).Div ∧ g' i ∈ (whole P).Div) (pos : ∀ i, 0 ≤ g i ∧ 0 ≤ g' i) (a : ∑ i ∈ range k, g i = Z)
    (b : ∑ i ∈ range k', g' i = Z) : ∃ u : ℕ → P → ℝ, ∑ i ∈ range (k * k'), u i = Z ∧ ∀ i, u i ∈ (whole P).Div ∧ 0 ≤ u i ∧ u i ≤ g (i / k') ∧ u i ≤ g' (i % k') := by
  let c (i j) := ((∑ x ∈ range j, g' x) ⊔ ∑ x ∈ range i, g x) ⊓ ∑ x ∈ range (i + 1), g x
  have mem (i j) : c i j ∈ (whole P).Div := (whole P).inf_div ((whole P).sup_div (sum_mem fun _ _ => (div _).2) (sum_mem fun _ _ => (div _).1)) (sum_mem fun _ _ => (div _).1)
  refine ⟨fun i => c (i / k') (i % k' + 1) - c (i / k') (i % k'), ?_, fun i => ⟨sub_mem (mem _ _) (mem _ _), ?_⟩⟩
  · rw [← a, sum_range, sum_range, Fintype.sum_equiv finProdFinEquiv.symm _ (fun x : Fin k × Fin k' => c x.1 (x.2 + 1) - c x.1 x.2) fun _ => by rfl, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have low : 0 ≤ ∑ x ∈ range i, g x := sum_nonneg fun _ _ => (pos _).1
    have high : ∑ x ∈ range (i + 1), g x ≤ Z := a ▸ sum_le_sum_of_subset_of_nonneg (range_mono i.2) fun _ _ _ => (pos _).1
    rw [← sum_range fun j => c i (j + 1) - c i j, sum_range_sub]
    simp only [c, b, sum_range_zero, sup_eq_right.2 low, inf_eq_right.2 (le_sup_of_le_left high)]
    simp [sum_range_succ, (pos _).1]
  refine ⟨?_, ?_, ?_⟩ <;> intro p
  all_goals
    have x : 0 ≤ g (i / k') p := (pos _).1 p; have y : 0 ≤ g' (i % k') p := (pos _).2 p
    simp only [c, sum_range_succ, Pi.sub_apply, Pi.inf_apply, Pi.sup_apply, Pi.add_apply, Pi.zero_apply]; clear * - x y; grind only [max_def, min_def]

variable {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W : Deg H}

theorem isNatural_of (cz : IsConvex z.1) (pz : 0 ≤ z.1) (W0 : 0 ≤ W.1) {t : Generic.Test (Y.all.axes H)} {a : ℕ → ℝ} (sum : Summable a)
    {s : ℕ → ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], (theoryOf H R Y).Ob → ℝ}
    (test : ∀ l (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], (theoryOf H R Y).IsTest (Lives W.1 Y z) (a l) (s l R))
    (eq : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R), IsAway Y z E → (theoryOf H R Y).LiesOn W (ob E) → t E = ∑' l, s l R (ob E))
    (steps : ∀ l, ∃ k > 0, ∃ u : ℕ → Deg H, ∑ i ∈ range k, u i = W ∧ ∀ i, 0 ≤ (u i).1 ∧ ∃ ζ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] M, Lives W.1 Y z M →
      (theoryOf H R Y).LiesOn (u i) M → s l R M = (theoryOf H R Y).op ζ Period.Local.euler M) :
    IsBounded Y z W t (∑' l, a l) ∧ ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → IsNatural (Y.all.rich H) (kind Y z (b • W)) h t := by
  let K := Y.all.cox H
  have on {b : ℕ} {h} (am : IsAmple (Y.all.rich H) h) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} (k : (kind Y z (b • W)).Has h E) :
      Lives W.1 Y z (ob E) := ⟨(isAway_of am k).out cz pz, liesOn_of k W0⟩
  have le {b : ℕ} {h} (am : IsAmple (Y.all.rich H) h) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} (k : (kind Y z (b • W)).Has h E) (l) :
      ‖s l R (ob E)‖ ≤ a l * ‖E‖ := ((test l R).3 (on am k)).trans_eq (congrArg _ Tests.Cox.mass_isoClass)
  refine ⟨fun b h am R _ _ _ E k => eq R E (isAway_of am k) (on am k).2 ▸ (tsum_of_norm_bounded (sum.hasSum.mul_right _) (le am k)), fun b h am =>
    ⟨fun l R _ _ _ E => s l R (ob E), fun l => ⟨fun R _ _ _ _ _ _ e x y z => (test l R).1 (Tests.Cox.ext_ob_iff_isExt.2 e) (on am x) (on am y) (on am z), _, rfl, fun δ p dom => ?_⟩, fun ε p => ?_⟩⟩
  · obtain ⟨k, k0, u, e, all⟩ := steps l
    obtain ⟨q, m, pq, small, prod⟩ := exists_chain (b := b) K am (g := u) (all · |>.1) k0 p (e ▸ dom)
    refine ⟨m, fun i => K.form (q • u (i % k)), fun j => ∑ i ∈ range j, q • u (i % k), fun i => by simp only [form_g, sum_range_succ_sub_sum], small, by rw [prod, e], fun i => ?_⟩
    obtain ⟨pos, ζ, same⟩ := all (i % k)
    obtain ⟨F, eq⟩ := K.exists_degree (Y.all.regular H) ζ
    refine ⟨F, fun R _ _ _ E has kill => (same R _ (on am has) ?_).trans (eq R E)⟩
    have o : (theoryOf H R Y).LiesOn (K.ord (q • u (i % k))) (ob E) := (K.liesOn_ord (by rw [map_smul]; exact smul_nonneg pq pos)).2 (Tests.Mods.nil_of_kills kill)
    exact o.of_le q (fun _ _ => le_rfl) pq
  · obtain ⟨C, dom⟩ := (am.eventually (Y.all.axes H).h).exists
    obtain ⟨m, small⟩ := (((tendsto_sum_nat_add a).abs.mul_const (cost d C)).eventually_le_const (show _ < ε by simpa)).exists
    refine ⟨m, fun R _ _ _ E has => ?_⟩
    dsimp only
    rw [eq R E (isAway_of am has) (on am has).2, ← (sum.mul_right _ |>.of_norm_bounded (le am has)).sum_add_tsum_nat_add m, add_sub_cancel_left]
    refine (tsum_of_norm_bounded (((summable_nat_add_iff m).2 sum).hasSum.mul_right ‖E‖) fun _ => le am has _).trans ?_
    have := size_nonneg h E; have : 0 ≤ ‖E‖ := size_polar E ▸ size_nonneg ..
    grw [le_abs_self (tsum _), ← size_polar, size_le am.nef dom, ← mul_assoc, small]

variable (d) in
set_option maxHeartbeats 1600000 in
theorem natural_of_doubles {pr' f' σ'} (Φ : PullbackFormula Z pr f σ) (Ψ : PullbackFormula (n := n) (N := N) Z pr' f' σ') : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {z W : Deg H} {ξ ζ}
    {t τ : Generic.Test (Y.all.axes H)}, W.1 = Z → IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) → SeesOnly Y z (sharp pr') →
    (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums Y z Ψ.1 ζ (t (R := R)) ∧ Doubles Y z Φ.1 ξ (t <| Tests.Cox.IsomorphismClass.out ·) (τ (R := R))) →
    (∃ L, IsBounded Y z W τ L) ∧ ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → IsNatural (Y.all.rich H) (kind Y z (b • W)) h τ := by
  have := Φ.nonempty; have := Ψ.nonempty
  choose k pk g total div pos x c pc below using exists_steps Φ.1
  choose k' pk' g' total' div' pos' x' c' pc' below' using exists_steps Ψ.1
  choose u whole fine using fun l : ℕ × ℕ => exists_refinement (fun i => ⟨div l.1 i, div' l.2 i⟩) (fun i => ⟨pos l.1 i, pos' l.2 i⟩) (total l.1) (total' l.2)
  filter_upwards [Φ.exists_double d, Ψ.exists_double d, eventually_countable_forall.2 fun l => eventually_countable_forall.2 fun i => polars_mem (fine l i).1]
  rintro H first second mem X Y z W ξ ζ t τ rfl cz pz sees sees' given
  obtain ⟨⟨a, sa, first⟩, b, sb, second⟩ := And.intro (first Y cz pz sees ξ) (second Y cz pz sees' ζ)
  choose s term bound unique using fun (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] => second (R := R) (β := 1) (χ := Period.Local.euler) ((Y.all.cox H).isTest_chi (Y.all.regular H) _)
  have inner (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (l) : (theoryOf H R Y).IsTest (Lives W.1 Y z) |b l| (s R l) :=
    ⟨(term R l).1, abs_nonneg _, fun {M} m => (bound R l M m).trans (mul_le_mul_of_nonneg_right (by simp [le_abs_self]) (Tests.Sheaves.mass_nonneg ..))⟩
  choose v terms bounds _ using fun (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] l => first (inner R l)
  have outer (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (l : ℕ × ℕ) : (theoryOf H R Y).IsTest (Lives W.1 Y z) (|a l.1| * |b l.2|) (v R l.2 l.1) :=
    ⟨(terms R ..).1, by positivity, fun {M} m => (bounds R _ _ M m).trans (mul_le_mul_of_nonneg_right (by grw [← le_abs_self (a _)]) (Tests.Sheaves.mass_nonneg ..))⟩
  have both := sa.abs.mul_of_nonneg sb.abs (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  have lives {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} {D} (m : Lives D Y z (ob E)) (e) : Lives D Y z (ob ((Shear.tw _ _ e).obj E)) := by
    rw [← Link.twist_object]
    exact ⟨((FormsAsCovers.Infinity.True.Finite.isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).isFinite (sees R) (Y.all.regular H)).toIsThick.twist _ m.1,
      (Tests.Sheaves.thick_liesOn _).twist _ m.2⟩
  refine (isNatural_of cz pz Φ.eff.2 (Nat.pairEquiv.symm.summable_iff.2 both) (s := fun l R _ _ _ => v R l.unpair.2 l.unpair.1) (fun l R _ _ _ => outer R _)
    (fun R _ _ _ E away on => ?_) fun l => ?_).imp_left (⟨_, ·⟩)
  · have sums {M} (m : Lives W.1 Y z M) : HasSum (s R · M) (t (Tests.Cox.IsomorphismClass.out M)) := by
      rw [unique R (given R).1 _ m.1 (by rw [Tests.Cox.isoClass_out]; exact m.2), Tests.Cox.isoClass_out]; exact ((sb.abs.mul_right _).of_norm_bounded (inner R · |>.3 m)).hasSum
    have all {M} (m : Lives W.1 Y z M) : Summable fun l : ℕ × ℕ => v R l.2 l.1 M := (both.mul_right _).of_norm_bounded (outer R · |>.3 m)
    obtain ⟨w, -, -, same⟩ := first (R := R) (χ := (t <| Tests.Cox.IsomorphismClass.out ·)) (β := ∑' l, |b l|) ⟨fun _ _ _ e x y z => (sums y).unique
      (((sums x).add (sums z)).congr_fun fun l => (term R l).1 e x y z), tsum_nonneg fun _ => abs_nonneg _, fun m => (sums m).norm_le_of_bounded (sb.abs.hasSum.mul_right _) (inner R · |>.3 m)⟩
    rw [same (given R).2 E away on, ← same (τ := fun E => ∑' l, ∑' k, v R k l (ob E)) ⟨fun l M => ∑' k, v R k l M, fun l => ⟨fun _ _ _ e x y z =>
      (tsum_congr fun k => (terms R k l).1 e x y z).trans (((all x).prod_factor l).tsum_add ((all z).prod_factor l)), fun i M m o => ?_⟩, fun _ _ _ => rfl⟩ E away on]
    · exact ((Nat.pairEquiv.symm.tsum_eq fun l : ℕ × ℕ => v R l.2 l.1 (ob E)).trans (all ⟨away.out cz pz, on⟩).tsum_prod).symm
    obtain ⟨⟨E, rfl⟩, F, e⟩ := And.intro (show ∃ E, ob E = M from ⟨_, Tests.Cox.isoClass_out M⟩) (exists_shifts Y H (Φ.ζ l i * ξ))
    refine (tsum_congr fun k => (terms R k l).2 i _ m o).trans ?_
    simp only [← Tests.Sheaves.op_mul, e]
    exact (hasSum_sum fun a _ => (sums (lives m a)).mul_left (F a)).tsum_eq
  generalize l.unpair = l
  refine ⟨_, Nat.mul_pos (pk l.1) (pk' l.2), fun i => ⟨_, mem l i⟩, Subtype.ext ((map_sum (Y.all.cox H).ord ..).trans (whole l)), fun i => ⟨(fine l i).2.1,
    Φ.ζ l.1 (x l.1 (i / k' l.2)) * ξ * (Ψ.ζ l.2 (x' l.2 (i % k' l.2)) * ζ), fun R _ _ _ M m on => ?_⟩⟩
  obtain ⟨⟨E, rfl⟩, F, e⟩ := And.intro (show ∃ E, ob E = M from ⟨_, Tests.Cox.isoClass_out M⟩) (exists_shifts Y H (Φ.ζ l.1 (x l.1 (i / k' l.2)) * ξ))
  rw [(terms R l.2 l.1).2 _ _ m (on.of_le _ (fun p _ => ((fine l i).2.2.1 p).trans (below ..)) (pc ..)), ← Tests.Sheaves.op_mul, map_mul _ _ (_ * ζ), Module.End.mul_apply, e, e]
  exact congrArg (F.linearCombination ℝ ·) (funext fun a => ((term R l.2).2 _ _ (lives m a)
    ((lives ⟨m.1, on⟩ a).2.of_le _ (fun p _ => ((fine l i).2.2.2 p).trans (below' ..)) (pc' ..))).trans (by rw [Tests.Sheaves.op_mul]))

end FormsAsCovers.Summit.Generic
