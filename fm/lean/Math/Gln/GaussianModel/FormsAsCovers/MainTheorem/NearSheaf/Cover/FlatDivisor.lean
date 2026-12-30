import Gln.GaussianModel.FormsAsCovers.Period.FibreDegree
import Gln.GaussianModel.FormsAsCovers.NearClass.Nodes.NodeClass

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space Filter Finset
open FormsAsCovers.Period (FlatAt HasSummands eventually_flatAt)

variable {P ι : Type} {Y : Space P} {T : Sheaves P} {S U V Z z D D' E K fast : P → ℝ} {M : T.Ob} {t : T.Ob → ℝ} {a b B C : ℝ}

theorem exists_parts {F : ι → P → ℝ} (d : ∀ i, F i ∈ Y.Div) (pos : ∀ i, 0 ≤ F i) (s : Finset ι) (u : U ∈ Y.Div) (n : 0 ≤ U) (le : U ≤ ∑ i ∈ s, F i) :
    ∃ D : ι → P → ℝ, (∀ i, D i ∈ Y.Div ∧ 0 ≤ D i ∧ D i ≤ F i) ∧ U = ∑ i ∈ s, D i := by
  classical
  induction s using Finset.induction generalizing U with
  | empty => exact ⟨0, fun i => ⟨zero_mem _, le_rfl, pos i⟩, le_antisymm le n⟩
  | insert i s out ih =>
    have m := inf_div u (d i)
    rw [sum_insert out] at le
    obtain ⟨D, h, e⟩ := ih (sub_mem u m) (sub_nonneg.2 inf_le_left)
      (sub_le_comm.1 (le_inf (sub_le_self _ (sum_nonneg fun i _ => pos i)) (sub_le_iff_le_add.2 le)))
    refine ⟨Function.update D i (U ⊓ F i), fun j => ?_, by simp [sum_insert out, sum_update_of_notMem out, ← e]⟩
    obtain rfl | ne := eq_or_ne j i
    · rw [Function.update_self]; exact ⟨m, le_inf n (pos j), inf_le_right⟩
    · rw [Function.update_of_ne ne]; exact h j

theorem eventually_cut [Fintype ι] (concave : -V ∈ Y.Convex) (F : ι → P → ℝ) (d : ∀ i, F i ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ ⦃t a⦄, 0 ≤ a →
    T.Additive (T.LiesOn V) t → (∀ (i : Option ι) M, T.LiesOn V M → T.LiesOn (i.elim (V - ∑ i, F i ⊔ 0) F) M → |t M| ≤ a * T.mass M) →
      T.IsTest (T.LiesOn V) (a * T.cost 1 ^ 2) t := by
  have v := Y.Div.neg_mem_iff.1 (Space.mem_div concave)
  obtain ⟨D, h, e⟩ := exists_parts (Y := Y) (F := fun i : Option ι => i.elim (V - ∑ i, F i ⊔ 0) F ⊔ 0) (U := V ⊔ 0)
    (fun i => sup_div (i.rec (sub_mem v (sum_mem fun i _ => sup_div (d i) (zero_mem _))) d) (zero_mem _)) (fun _ => le_sup_right) univ
    (sup_div v (zero_mem _)) le_sup_right
    (sup_le (by rw [Fintype.sum_option]; exact sub_le_iff_le_add.1 le_sup_left) (sum_nonneg fun _ _ => le_sup_right))
  filter_upwards [eventually_all.2 fun i => eventually_div (h i).1, eventually_nef concave, eventually_nef (Y.sup_mem concave (zero_mem _))] with T d x y t a pos add le
  refine isTest_of_concave (fun i => ⟨d i, (h i).2.1⟩) x y e add pos fun i M m => le i M ?_ ?_ <;> rw [← liesOn_sup_zero]
  exacts [m.mono fun p _ => e ▸ single_le_sum (fun i _ => (h i).2.1) (mem_univ i) p, m.mono fun p _ => (h i).2.2 p]

def MeetOn (T : Sheaves P) (V z Z : P → ℝ) : Prop := ∀ M, T.LiesOn V M → T.LiesOn z M → T.LiesOn Z M

theorem MeetOn.res_add (h : MeetOn T V z Z) (add : T.Additive (T.LiesOn Z) t) (m : T.LiesOn V M) (x : T.Eff D ∧ Below D z) (y : T.Eff D' ∧ Below D' z) :
    T.res (D + D') t M = T.res D t M + T.res D' t M :=
  (thick_liesOn V).res_add x.1 y.1 (add.mono fun N n => h N n.1 (n.2.of_isBelow (x.2.add y.2))) m

theorem eventually_res_congr (u : U ∈ Y.Div) (d : D ∈ Y.Div) (d' : D' ∈ Y.Div) (p : 0 ≤ D) (p' : 0 ≤ D') (eq : ∀ p, 0 < U p → D p = D' p) :
    ∀ᶠ T in Y.rich, ∀ ⦃t M⦄, T.Additive (fun N => T.LiesOn U N ∧ T.LiesOn D N) t → T.LiesOn U M → T.res D t M = T.res D' t M := by
  filter_upwards [eventually_div d, eventually_div d', eventually_div (sup_div d d'),
    FormsAsCovers.Near.eventually_liesOn (S := D) u (sup_div d d') 1 zero_le_one fun p q _ => by simp [eq p q],
    FormsAsCovers.Near.eventually_liesOn (S := 0) (D := |D - D'|) u (sup_div (sub_mem d d') (neg_mem (sub_mem d d'))) 1 zero_le_one fun p q _ => by simp [eq p q]]
    with T d d' s x y t M add m
  refine FormsAsCovers.Near.res_eq_of_zero (thick_liesOn U) ⟨d, p⟩ ⟨d', p'⟩ s (add.mono fun N n => ⟨n.1, x N n.1 n.2⟩) (fun N a b => ?_) m
  have z := (y N a b).mass_eq le_rfl
  exact add.zero ⟨a, (thick_liesOn D).zero z⟩ z

theorem res_flat (h : FlatAt T S E) (k : T.IsTest (T.LiesOn S) a t) (m : T.LiesOn S (T.cone E M)) :
    T.res E t M = (exists_logPoly (2 * T.C)).choose.coeff 0 * t (T.cone E M) := by
  rw [res_apply, todd]
  generalize (exists_logPoly (2 * T.C)).choose = p
  obtain ⟨b, k⟩ := (thick_liesOn S).exists_act k (Polynomial.aeval (1 - T.shift (-E)) p.divX)
  conv_lhs => rw [← p.X_mul_divX_add, map_add]
  simp [act_shift (neg_mem h.1.1), h.test k m, -AddMonoidAlgebra.coe_algebraMap]

variable (T fast B C) in
def IsFlatDivisorConstantCost : Prop := ∃ ρ R, HasSummands T ρ ∧ 1 ≤ R ∧ T.Dom R ((2 * (B + 1)) • fast) ∧
  C = |(exists_logPoly (2 * T.C)).choose.coeff 0| * ρ * (T.cost 1 + 1) * (T.cost R + 1)

theorem exists_isFlatDivisorConstantCost (h : ∃ ρ, HasSummands T ρ) (d : fast ∈ T.Div) (B) : ∃ C, IsFlatDivisorConstantCost T fast B C :=
  have ⟨ρ, h⟩ := h; have ⟨R, l, d⟩ := exists_dom (T.Div.smul_mem (2 * (B + 1)) d); ⟨_, ρ, R, h, l, d, rfl⟩

theorem IsFlatDivisorConstantCost.nonneg : IsFlatDivisorConstantCost T fast B C → 0 ≤ C := by
  rintro ⟨ρ, R, h, l, -, rfl⟩
  have := h.1; have := T.cost_cut_constant_pos l; have := T.cost_cut_constant_pos le_rfl
  positivity

theorem eventually_res_le (u : U ∈ Y.Div) (s : S ∈ Y.Div) (e : E ∈ Y.Div) (pos : 0 ≤ E) (flat : Y.FlatOn {p | 0 < S p} E) (k : K ∈ Y.Div)
    (le : E ≤ K ⊔ 0) (on : ∀ p, 0 < U p → 0 ≤ K p) (below : Below K z) (deg : Y.Dominates 0 (K - b • fast)) (small : |b| ≤ B) :
    ∀ᶠ T in Y.rich, MeetOn T U z S → ∀ ⦃C a t M⦄, IsFlatDivisorConstantCost T fast B C → T.IsTest (T.LiesOn S) a t → T.LiesOn U M → |T.res E t M| ≤ C * a * T.mass M * |b| := by
  filter_upwards [eventually_flatAt s e pos flat, eventually_eff k, deg.eventually, eventually_countable_forall.2 fun n : ℕ =>
    eventually_twist (u := -((2 * n : ℝ) • (K ⊔ 0))) (v := (-(2 * n) : ℝ) • K) u (by divisor) (by divisor) fun p q => by simp [on p q]]
  rintro T flat eff deg twist meet _ a t M ⟨ρ, R, sum, one, dom, rfl⟩ test m
  have := sum.1; have := T.cost_cut_constant_pos one; have := T.cost_cut_constant_pos le_rfl; have := test.2; have := T.mass_nonneg M
  have : 0 ≤ B := (abs_nonneg b).trans small
  have lies {D} (d : T.Eff D) (l : T.LiesOn (K ⊔ 0) (T.cone D M)) : T.LiesOn S (T.cone D M) :=
    meet _ ((thick_liesOn U).cone d m) (.of_isBelow (T.liesOn_sup_zero ▸ l) below)
  have base := lies flat.1 ((liesOn_cone flat.1 M).mono fun p _ => le p)
  suffices |t (T.cone E M)| ≤ a * (ρ * ((T.cost 1 + 1) * ((T.cost R + 1) * T.mass M))) * |b| by
    grw [res_flat flat test base, abs_mul, this]; exact le_of_eq (by ring)
  have key (n : ℕ) (l : n * |b| ≤ B + 1) : |n * t (T.cone E M)| ≤ a * (ρ * ((T.cost 1 + 1) * ((T.cost R + 1) * T.mass M))) := by
    have big : T.Eff ((2 * n : ℝ) • (K ⊔ 0)) := ⟨T.Div.smul_mem _ eff.1, smul_nonneg (by positivity) eff.2⟩
    have dom : T.Dom R ((-(2 * n) : ℝ) • K) := by
      convert (dom.smul (c := -(n * b / (B + 1))) (a := 1) ?_).add ((deg 0 (by simp)).smul (c := -(2 * n)) le_rfl) using 1
      · ring
      · ext p; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
      · rwa [abs_neg, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (a := B + 1) (by positivity), div_le_one (by positivity)]
    have mass : T.mass (T.cone ((2 * n : ℝ) • (K ⊔ 0)) M) ≤ (T.cost R + 1) * T.mass M := by
      have := mass_third (T.ext_cone big M)
      rw [twist n M m] at this
      linarith [dom.mass_le one M]
    obtain ⟨x, y, -⟩ := flat.multiples test base n
    grw [← y, test.le x, sum.le big (T.kills_mono (T.kills_cone (flat.nsmul n).1 M) fun p _ => ?_), T.cone_comm big (flat.nsmul n).1,
      (flat.nsmul n).mass_cone (lies big (liesOn_cone big M).of_smul), mass]
    change 2 * (n • E p) ≤ 2 * n * (K ⊔ 0) p
    grw [nsmul_eq_mul, le p, mul_assoc]
  obtain rfl | ne := eq_or_ne b 0
  · simpa using eq_zero_of_bounded fun n => key n (by simp; positivity)
  have p := abs_pos.2 ne
  have := key ⌈|b|⁻¹⌉₊ (by grw [Nat.ceil_lt_add_one (by positivity), add_mul, inv_mul_cancel₀ p.ne']; linarith)
  grw [abs_mul, Nat.abs_cast, ← Nat.le_ceil] at this
  exact (inv_mul_le_iff₀' p).1 this

end FormsAsCovers.Summit.Near
