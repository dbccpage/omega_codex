import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.TermOfCell

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits QuaternionForms RamanujanBound Ram RamanujanBound.Axes RamanujanBound.Axes.Large Transport Finset GenericFibreTheory.Rational Matrix
open GaussianFoundations.Laurent (OpField)
open Grand.Lift (Carrier)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Far.Lift (numbers huge huge_pos Lifts)
open FormsAsCovers.Summit.Generic (kind IsAway)
open scoped Grand.GradedComplexes

variable {P K R : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} [OpField K] [Algebra ℚ K] [Ring R] [Algebra ℚ R] [BigLength R] {z W h : Deg H}
  {T : Halves (X.self.all.deg H)}

instance : Fact (Root.odd X H).axes.Affine := (fun f : Root X.self H => (inferInstance : Fact f.axes.Affine)) (.odd X H)

theorem Halves.IsTrue.odd_eq_axes_ring (t : T.IsTrue) : T.od = (Root.odd X H).axes.ring := RingHom.ext <| DirectSum.Decomposition.inductionOn (X.self.all.deg H) (by simp) (fun x => by
  obtain ⟨s, m, e⟩ := Tests.Filtration.exists_of x.2
  rw [← e, (t m).1, ground_of m]) fun _ _ a b => by rw [map_add, map_add, a, b]

namespace Fits

variable (k : Fits X z W h) {t : Generic.Test (X.self.all.axes H)} {ε : ℝ}

theorem unit (Z) : ∀ c ∈ k.support.charts, c.u ∈ (kind X.self z Z).unit := fun _ m => congrArg Far.Lift.Chart.u (Set.mem_singleton_iff.1 m)

theorem exists_has (pos : 0 ≤ W.1) {E : (X.self.all.axes H).Mod R} (e : k.support.Has E) : ∀ᶠ b : ℕ in .atTop, (kind X.self z (b • W)).Has h E := by
  obtain ⟨n, l⟩ := Grand.GradedComplexes.nil_iff.1 (e.nil _ rfl)
  refine (Filter.eventually_ge_atTop n).mono fun b le => ⟨e.thick, fun _ m => ?_, fun _ m => Set.mem_singleton_iff.1 m ▸ e.inv k.chart rfl⟩
  rw [Set.mem_singleton_iff.1 m, ← Generic.kills_iff, ← Nat.cast_smul_eq_nsmul ℝ, (X.self.all.cox H).form_smul (g := W) pos]
  exact l.of_dvd (pow_dvd_pow _ le)

theorem isTest (pos : 0 ≤ W.1) {B : ℝ} (natural : ∀ b : ℕ, Generic.IsNatural (X.self.all.rich H) (kind X.self z (b • W)) h t) (tiny : huge d * |ε| * B ≤ 1)
    (norm : ∀ (b : ℕ) (E : (X.self.all.axes H).Mod R), (kind X.self z (b • W)).Has h E → |t E| ≤ B * size h E) : k.support.IsTest (R := R) (ε * t ·) := by
  refine ⟨fun _ _ _ e x y u => ?_, fun E e => ?_⟩
  · obtain ⟨b, x, y, u⟩ := ((k.exists_has pos x).and ((k.exists_has pos y).and (k.exists_has pos u))).exists
    rw [(natural b).add e x y u, mul_add]
  obtain ⟨b, e⟩ := (k.exists_has pos e).exists
  have := huge_pos (r := d); have := size_nonneg h E
  grw [abs_mul, norm b E e, ← mul_assoc, ← mul_assoc, tiny, one_mul]

variable (test : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], k.support.IsTest (R := R) (ε * t ·))

set_option maxHeartbeats 800000 in
theorem exists_lifter (true : T.IsTrue) (pos : 0 ≤ W.1) (V : Carrier K R) (len : 0 < (moduleLength R V.V).toReal) (b : ℕ) {N : ℕ} (le : (numbers d).N ≤ N)
    (scale : ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (V : Carrier K R) {E}, 0 < (moduleLength R V.V).toReal → IsAway X.self z E → Nil ((X.self.all.cox H).form W) E.obj →
      t ((Near.Second.wildTensorOnComplex V (Root.odd X H).axes 0).obj E) = (moduleLength R V.V).toReal * t E) :
    ∃ (L : Type) (_ : Ring L) (_ : Algebra ℚ L) (_ : BigLength L) (F : Lifter (R := Kᵐᵒᵖ) T (kind X.self z (b • W)) h N (fun Q => ((Far.Lift.charge h Q).re + ε * t Q) / huge d) L) (Λ : _),
      Lifts Λ ((k.probe (Root.odd X H) test).size V) ∧ F.Λ = pencils _ (k.unit _) ⋙ Λ := by
  obtain ⟨L, _, _, _, Λ, l⟩ := exists_spaces ((k.probe (Root.odd X H) test).isSylvester V)
  have := l.additive
  have eq := true.odd_eq_axes_ring
  obtain ⟨od, ev, p, q, r, s⟩ := T
  subst eq
  have order := (numbers d).order
  have three : (3 : ℝ) ≤ N := mod_cast by have := NeZero.pos d; omega
  have first : 1 ∈ Icc 1 N := mem_Icc.2 (by omega)
  have weighs {Q : (X.self.all.axes H).Mod Kᵐᵒᵖ} {η} (has : (kind X.self z (b • W)).Has h Q) (reg : ∀ n ∈ Icc 1 N, Frame.irreg Q (n • h) ≤ η) :=
    k.weighs (f := Root.odd X H) test pos has (fun n m => reg n (Icc_subset_Icc_right le m)) fun V => scale V
  refine ⟨L, ‹_›, ‹_›, ‹_›, ⟨pencils _ (k.unit _) ⋙ Λ, rank_pencils _ l, fun M => ?_, fun {M a Q η} away _ near => ?_, fun {M a Q η} away v _ has near => ?_⟩, Λ, l, rfl⟩
  · obtain ⟨n, m, e⟩ := rows_mem R (D := k.support) le (a := high k.support) (by simp)
    exact (l.len _).trans_le (((k.probe (Root.odd X H) test).size_le V (pencilOf (k.unit _) M)).trans
      ((congrArg (fun a => RamanujanBound.len (M.obj.obj a)) e).ge.trans (single_le_sum (f := fun n : ℕ => RamanujanBound.len (M.obj.obj (n • h))) (fun _ _ => len_nonneg _) m)))
  · refine (l.len _).trans_le ((size_pencils_le_of_roof (T := ⟨_, ev, p, q, r, s⟩) (k.unit _) V len le (weighs near.has near.irreg) away near.roof).trans ?_)
    have := (Frame.irreg_nonneg ..).trans (near.irreg 1 first); gcongr
  refine (congrArg (|· - _|) (l.len _)).trans_le ((abs_size_le (T := ⟨_, ev, p, q, r, s⟩) (k.unit _) V len le (weighs has fun n m => (near n m).2) away v fun n m => (near n m).1).trans ?_)
  exact le_mul_of_one_le_left ((Frame.irreg_nonneg ..).trans (near 1 first).2) (by linarith)

end Fits

end FormsAsCovers.Summit.Prime.Lift
