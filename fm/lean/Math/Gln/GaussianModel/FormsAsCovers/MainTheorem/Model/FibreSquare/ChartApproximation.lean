import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.PencilDetection

namespace FormsAsCovers.Summit.Square
open Grand Grand.Limit FormsAsCovers.Graph Filter
open Twin (π)

variable {P B : Type} {d m : ℕ} [Meets d P] {b : P → B}

theorem eventually_between {E : ℕ → Type} [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)] (val : ∀ n, Twin b → Val (E n)) (unit : ∀ n φ, (val n · φ) ∈ Limit.units (Twin b))
    (X : Model P m) (h : ∀ n i, ∃ f, ∀ x, (val n x).comp f = X.val n (π i x)) {lo : P → ℝ} (le : ∀ p, majorant p ≤ lo p)
    (old : ∀ ⦃D⦄, IsConvex D → ∀ ε > 0, ∃ n Q, IsPolytope Q ∧ ∀ p, Q (X.val n p) - ε * lo p ≤ D p ∧ D p ≤ Q (X.val n p) + ε * weak p) {u : Twin b → ℝ} (c : Twin.Cone u) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ Q, IsPolytope Q ∧ ∀ x, Q (val n x) - ε * ∑ i, lo (π i x) ≤ u x ∧ u x ≤ Q (val n x) + ε * x.weak := by
  have bounds (x : Twin b) : 0 < majorant x ∧ majorant x ≤ ∑ i, lo (π i x) ∧ majorant x ≤ x.weak :=
    ⟨majorant_pos x, Finset.sum_le_sum fun _ _ => le _, Finset.sum_le_sum fun _ _ => Graph.le_weak _⟩
  induction c with intro ε z
  | pull i c =>
    obtain ⟨m, Q, q, l⟩ := old c ε z
    filter_upwards [eventually_ge_atTop m] with n k
    obtain ⟨⟨R, r, e⟩, f, h⟩ := And.intro (X.exists_isPolytope_comp_val_eq q n) (h n i)
    refine ⟨_, r.comp f, fun x => ?_⟩
    grw [h, show R (X.val n _) = _ from congrFun (e k) _, ← x.le_weak i, ← Finset.single_le_sum (fun _ _ => (majorant_pos _).le.trans (le _)) (Finset.mem_univ i)]
    exact l _
  | add _ _ a b =>
    filter_upwards [a _ (half_pos z), b _ (half_pos z)] with n ⟨_, p, l⟩ ⟨_, q, k⟩
    exact ⟨_, p.add q, fun x => by have := l x; have := k x; simp only [Pi.add_apply]; grind⟩
  | sup _ _ a b =>
    filter_upwards [a ε z, b ε z] with n ⟨_, p, l⟩ ⟨_, q, k⟩
    exact ⟨_, p.sup q, fun x => by have := l x; have := k x; simp only [Pi.sup_apply]; grind⟩
  | limit v _ k a =>
    filter_upwards [a _ (half_pos z) _ (half_pos z)] with n ⟨_, p, l⟩
    refine ⟨_, p, fun x => ?_⟩
    obtain ⟨⟨_, _, _⟩, ⟨_, _⟩, _, _⟩ := And.intro (bounds x) (And.intro (l x) ((abs_le (b := ε / 2 * majorant x)).1 (k _ (half_pos z) x)))
    constructor <;> nlinarith
  | @smul u c o _ a =>
    obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (half_pos z) c
    filter_upwards [a δ p] with n ⟨Q, q, l⟩
    obtain ⟨M, -, size⟩ := IsDivisor.exists_le (u := (Q <| val n ·)) (let ⟨_, ne, e⟩ := q; e ▸ (IsConvex.sup' ne fun φ _ => .of_unit (unit n φ)).isDivisor)
    obtain ⟨η, p, tiny⟩ := exists_pos_mul_lt (half_pos z) M
    obtain ⟨r, a, k⟩ := exists_rat_btwn (lt_add_of_pos_right c p)
    refine ⟨_, q.ratCast_mul (q := r) (mod_cast o.trans a.le), fun x => ?_⟩
    obtain ⟨w, s, t⟩ := bounds x
    have := abs_le.1 (show |(r - c) * Q (val n x)| ≤ ε / 2 * majorant x by
      grw [abs_mul, abs_of_pos (sub_pos.2 a), (sub_lt_iff_lt_add'.2 k).le, size, ← tiny, mul_left_comm, mul_assoc])
    rw [Pi.smul_apply, smul_eq_mul]; constructor
    · linear_combination this.2 + c * (l x).1 + ε / 2 * s + mul_le_mul_of_nonneg_right small.le (w.le.trans s)
    · linear_combination this.1 + c * (l x).2 + ε / 2 * t + mul_le_mul_of_nonneg_right small.le (w.le.trans t)

theorem Over.inscribes {S : Square b m} {X} (O : S.Over X) (h : X.NearlyContainsPolytopes) (e : X.weak = Graph.weak) : O.model.NearlyContainsPolytopes := fun _ c ε z => O.weak ▸
  (eventually_between O.model.val O.model.unit X (fun n i => ⟨_, fun x => AddMonoidHom.ext fun φ => congrFun ((O.hom i).val n φ) x⟩) (fun _ => le_rfl) (e ▸ h) c ε z).exists

end FormsAsCovers.Summit.Square
