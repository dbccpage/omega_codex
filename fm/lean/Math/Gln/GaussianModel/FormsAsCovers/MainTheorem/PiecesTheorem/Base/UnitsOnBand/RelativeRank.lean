import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.VanishingJets
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.ExactBound
import Gln.GaussianModel.Foundations.Motives.Crossings.Width
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Rules Lin.Sub Filter Topology MeasureTheory Sheaf Places Graphs
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {A B D P Q : L.Sub Unit} {S : Set Site} {a b : ℝ}

theorem excAt_mul_le (x : Bdl A) (y : Bdl B) (p : Neutral P) (q : Neutral Q) (d : Neutral D) (le : D ≤ A ⊔ B) (oA : On S A) (oP : On S P) (oB : On Sᶜ B) (oQ : On Sᶜ Q) (v a) :
    (1 - rk B - excessAtDepth Q B v a) * excessAtDepth P A v a ≤ exc P (D ⊔ Q) := by
  have t {I : L.Sheaf Unit} (o : Sheaf.Lies S I) := tail_sup (I' := sheaf Q ⊔ sheaf B) ⟨S, o, Class.sup _ (lies_sheaf oQ) (lies_sheaf oB)⟩ v a
  have sum := Motives.Values.sheaf_sup_indep (On.indep_compl oA oB) x y
  have := excessAtDepth_le (P ⊔ Q) (A ⊔ B) (D ⊔ Q) (A ⊔ B) v a
  grw [excess_sup_le₂ P, excess_eq_zero₂.2 le_sup_right, excess_self₃, excAt_eq (Class.sup _ p.1 q.1) (Class.sup _ x y), excAt_eq (Class.sup _ d.1 q.1) (Class.sup _ x y), sheaf_sup p q,
    sheaf_sup d q, sup_assoc (sheaf D), sup_of_le_right (a := sheaf D) (le_sup_of_le_right (sheaf_mono (Class.sup _ x y) le)), sum, sup_sup_sup_comm, sup_left_comm (sheaf Q),
    t (Class.sup _ (lies_sheaf oP) (lies_sheaf oA)), t (lies_sheaf oA), tail_sheaf] at this
  simp [sheafCorank, x] at this
  rw [excAt_eq q.1 y, excAt_eq p.1 x, Nat.card_unique, Nat.cast_one]; linarith

theorem excAt_sup_const (p : Neutral P) (q : Neutral Q) (v) (z : 0 ≤ a) (l : a ≤ b) : (b - a) * excessAtDepth (P ⊔ Q) A v a ≤ b * (excessAtDepth P A v b + excessAtDepth Q A v b) := by
  have le (X) : excessUpToDepth X A v b ≤ b * excessAtDepth X A v b := by
    simpa [intervalIntegral.integral_of_le (z.trans l), z.trans l] using!
      intervalIntegral.integral_mono_on (μ := volume) (z.trans l) (monotone_excAt X A v).intervalIntegrable intervalIntegrable_const fun _ m => monotone_excAt X A v m.2
  have := intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const (monotone_excAt (P ⊔ Q) A v).intervalIntegrable fun _ m => monotone_excAt (P ⊔ Q) A v m.1
  rw [← Crossings.excTo_sub _ _ _ z l, intervalIntegral.integral_const, smul_eq_mul] at this
  linarith [le P, le Q, (Crossings.Clean.of_sheaf (v := v) p.1 q.1 (sheaf_sup p q)).excTo_sup A b, excessUpToDepth_nonneg (P ⊔ Q) A v a]

variable [RegularDivisors L] (c : GaussianFoundations.Curve L Z) [MovingDivisors c] [Graphs c]

def reach (A P : L.Sub Unit) (a : ℝ) : ℝ := c.drift A P a + rk P - rk A

variable {c} (x : c.Alg A) (bdl : Bdl A) (p : c.Alg P)
include x bdl p

theorem eventually_reach : ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → ∀ a, reach c A P a = excessAtDepth (y (c.tr (y.offset v) P)) A v (y.unit v * a) := by
  filter_upwards [c.eventually_drift x p, c.eventually_dom p] with y h d v u a
  have := h v u 1 (y.offset v) a; have b := c.C.bundle_of_constant (y.const (c.tr (y.offset v) P))
  simp only [c.tr_one, Z.exp_one, one_mul, mul_inv_cancel, inv_one] at this
  rw [reach, ← this, excAt_eq bdl b, excAt_eq b bdl, sup_comm, y.emb.rk_eq (y.dom_tr _ d), (c.tr _).rk_eq p]; ring

omit x bdl p in
theorem exists_pure {h : c.Point → Prop} (k : ∀ᶠ y in c.generic, h y) : ∃ (y : c.Point) (v : L.Place), h y ∧ 0 < y.unit v :=
  let ⟨y, v, a, b, _⟩ := c.exists_drift (X := (⊤ : L.Sub Unit)) (Class.top _) (Class.top _) k; ⟨y, v, a, b⟩

theorem eventually_reach' : ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → ∀ a, reach c A (c.tr (y.offset v)⁻¹ P) a = excessAtDepth (y P) A v (y.unit v * a) := by
  filter_upwards [c.eventually_drift x p, c.eventually_dom p] with y h d v u a
  have := h v u 1 1 a; have b := c.C.bundle_of_constant (y.const P)
  simp only [c.tr_one, Z.exp_one, one_mul, mul_one, inv_one] at this
  rw [reach, ← this, excAt_eq bdl b, excAt_eq b bdl, sup_comm, y.emb.rk_eq d, (c.tr _).rk_eq p]; ring

theorem reach_perm (g a) : reach c (perm g A) (perm g P) a = reach c A P a := by
  obtain ⟨y, v, ⟨e, f⟩, u⟩ := exists_pure ((eventually_reach x bdl p).and <|
    eventually_reach ((c.alg_perm (g := g)).2 x) (by simpa) ((c.alg_perm (g := g)).2 p))
  rw [e v u, f v u, c.tr_perm, y.map_perm, Crossings.excAt_move]

theorem reach_mem (a) : reach c A P a ∈ Set.Icc 0 (1 - rk A) :=
  let ⟨_, v, h, u⟩ := exists_pure (eventually_reach x bdl p)
  ⟨h v u a ▸ excAt_nonneg .., by have := (c.drift_le_rk x p a).2; simp at this; rw [reach]; linarith⟩

omit bdl in
theorem reach_le (q : c.Alg Q) (l : a ≤ b) : reach c A P a ≤ reach c A Q b + exc P Q := by
  have := c.drift_le x p x q b
  rw [excess_self₃] at this; rw [reach, reach]; linarith [c.monotone_drift x p l, excess_swap₂ P Q]

theorem reach_sup (q : c.Alg Q) (z : 0 ≤ a) (l : a ≤ b) : (b - a) * reach c A (P ⊔ Q) a ≤ b * (reach c A P b + reach c A Q b) := by
  obtain ⟨y, v, ⟨e, f, g, m, n⟩, u⟩ := exists_pure ((eventually_reach x bdl p).and <| (eventually_reach x bdl q).and <| (eventually_reach x bdl (Class.sup _ p q)).and <|
    (c.eventually_dom p).and (c.eventually_dom q))
  rw [e v u, f v u, g v u, (c.tr _).map_sup p q, y.emb.map_sup (y.dom_tr _ m) (y.dom_tr _ n)]
  have := excAt_sup_const (A := A) (c.C.neutral (y.const (c.tr (y.offset v) P))) (c.C.neutral (y.const (c.tr (y.offset v) Q))) v (mul_nonneg u.le z) (mul_le_mul_of_nonneg_left l u.le)
  exact le_of_mul_le_mul_left (by linarith) u

theorem reach_mul_le (x' : c.Alg B) (isBundleCondition : Bdl B) (q : c.Alg Q) (d : c.C D) (le : D ≤ A ⊔ B) (oA : On S A) (oP : On S P) (oB : On Sᶜ B) (oQ : On Sᶜ Q) (a) :
    (1 - rk B - reach c B Q a) * reach c A P a ≤ exc P (D ⊔ Q) := by
  have k := c.alg_of_const d
  obtain ⟨y, v, ⟨e, f, m, n, o⟩, u⟩ := exists_pure ((eventually_reach x bdl p).and <| (eventually_reach x' isBundleCondition q).and <| (c.eventually_dom p).and <|
    (c.eventually_dom q).and (c.eventually_dom k))
  rw [e v u, f v u, ← (c.tr (y.offset v)).exc_apply_apply p (Class.sup _ k q), (c.tr _).map_sup k q, c.tr_const d, ← y.emb.exc_apply_apply (y.dom_tr _ m) (Class.sup _ o (y.dom_tr _ n)),
    y.emb.map_sup o (y.dom_tr _ n), y.map_const d]
  exact excAt_mul_le bdl isBundleCondition (c.C.neutral (y.const _)) (c.C.neutral (y.const _)) (c.C.neutral d) le oA (y.on (c.on_tr _ oP)) oB (y.on (c.on_tr _ oQ)) ..

end FormsAsCovers.Summit.Prime
