import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.FibreOnBand

noncomputable section

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter Topology
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
open GaussianFoundations.Ideles (Place)
open MvPolynomial (X)

variable {P ι : Type} {T : Sheaves P} {Y : Space P} {G D Z z w : P → ℝ} {M : T.Ob} {t : T.Ob → ℝ}

variable (T w) in
def signedRestriction : Module.End ℝ (T.Ob → ℝ) := T.res (w ⊔ 0) - T.res (w ⊔ 0 - w)

theorem signedRes_eq_formal (z) : signedRestriction T w t M = (T.formal z M).signed w t := rfl

theorem signedRes_eq_op {Q} (q : T.IsThick Q) (s : T.Small z w) (a : T.Additive Q t) (m : Q M) : signedRestriction T w t M = T.op (X w) t M := by
  have := q.op_X_add a m s.div s.neg.1.1
  rw [add_sub_cancel, ← q.res_eq_op s.pos.1 a m, ← q.res_eq_op s.neg.1 a m] at this
  exact sub_eq_of_eq_add this

theorem eventually_induct (s : Finset ι) {F : ι → P → ℝ} (d : ∀ i, F i ∈ Y.Div) (g : G ∈ Y.Div) (c : ℝ) (pos : 0 ≤ c) : ∀ᶠ T in Y.rich, ∀ Q : T.Ob → Prop,
    (∀ A B C, T.Ext A B C → T.LiesOn G A → T.LiesOn G B → T.LiesOn G C → Q A → Q C → Q B) → (∀ i ∈ s, ∀ M, T.LiesOn G M → T.LiesOn (F i) M → Q M) →
      (∀ M, T.LiesOn G M → T.LiesOn (G - c • ∑ i ∈ s, F i) M → Q M) → ∀ M, T.LiesOn G M → Q M := by
  let E (i : Option s) := i.elim (G - c • ∑ i ∈ s, F i) (c • F ·)
  obtain ⟨A, a, sum⟩ := exists_parts (Y := Y) (F := (E · ⊔ 0)) (D := G ⊔ 0) .univ (by rintro (_ | i) <;> simp only [E, Option.elim] <;> divisor) (fun _ => le_sup_right)
    (by divisor) le_sup_right (sup_le (.trans (by simp [E, ← Finset.smul_sum, s.sum_attach F]) (Finset.sum_le_sum fun _ _ => le_sup_left)) (Finset.sum_nonneg fun _ _ => le_sup_right))
  filter_upwards [eventually_all.2 fun i => eventually_div (a i).1] with T e Q ext each rest M m
  obtain ⟨r, b⟩ := exists_built (D := A) (fun i => ⟨e i, (a i).2.1⟩) (M := M) (by rwa [sum, liesOn_sup_zero])
  refine (?_ : T.LiesOn G M ∧ Q M).2
  clear m
  induction b with
  | zero z => exact ⟨(thick_liesOn _).zero z, rest _ ((thick_liesOn _).zero z) ((thick_liesOn _).zero z)⟩
  | ext x _ _ _ a b => exact have m := (thick_liesOn _).ext₂ x a.1 b.1; ⟨m, ext _ _ _ x a.1 m b.1 a.2 b.2⟩
  | of k =>
    obtain ⟨i, k⟩ := k
    have x := k.mono fun p _ => ((a i).2.2 p).trans inf_le_left
    have y := k.mono fun p _ => ((a i).2.2 p).trans inf_le_right
    rw [liesOn_sup_zero] at x y
    obtain _ | i := i
    exacts [⟨x, rest _ x y⟩, ⟨x, each i i.2 _ x (y.of_smul pos)⟩]

theorem eventually_in (g : G ∈ Y.Div) (d : D ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ ⦃M⦄, T.LiesOn G M → (T.formal D M).In (T.LiesOn (G ⊓ D)) :=
  (eventually_inf g d).mono fun _ h M k _ e b => h _ ((thick_liesOn G).cone e k) ((liesOn_cone e M).of_isBelow b)

theorem signedRes_eq_res_of_nonneg (d : D ∈ Y.Div) (n : 0 ≤ D) (g : G ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ ⦃t⦄, T.Additive (T.LiesOn (G ⊓ D)) t → ∀ ⦃M⦄, T.LiesOn G M → signedRestriction T D t M = T.res D t M :=
  (eventually_in g d).mono fun _ h _ a _ m => (h m).signed_nonneg (thick_liesOn _) a n

theorem signedRes_sum (g : G ∈ Y.Div) (d : D ∈ Y.Div) (s : Finset ι) {u : ι → P → ℝ} (a : ∀ i, u i ∈ Y.small .univ D) (b : w ∈ Y.small .univ D)
    (e : ∀ p, 0 < G p → w p = ∑ i ∈ s, u i p) :
    ∀ᶠ T in Y.rich, ∀ ⦃t⦄, T.Additive (T.LiesOn (G ⊓ D)) t → ∀ ⦃M⦄, T.LiesOn G M → signedRestriction T w t M = ∑ i ∈ s, signedRestriction T (u i) t M := by
  have r := sub_mem b (sum_mem (t := s) fun i _ => a i)
  filter_upwards [eventually_in g d, eventually_signed_sum (S := G ⊓ D) s (fun i _ => a i) r, eventually_signed_congr (inf_div g d) r] with T on sum same t add M m
  have := sum _ (on m) t add
  rwa [add_sub_cancel, same _ (on m) t 0 fun N k => add.zero (k.mono fun _ _ => inf_le_left) (k.mass_eq fun p => (le_or_gt (G p) 0).elim
    (fun l => inf_le_of_left_le (inf_le_of_left_le l)) fun l => inf_le_of_right_le (by simp [e p l])), map_zero, add_zero] at this

variable [Divisors P] {Ω : Set P} {d : ℕ} [NeZero d]

theorem below_on : Below w z → Below (on Ω w) (on Ω z) := .imp fun _ h => ⟨h.1, (h.2 ·)⟩

theorem inner_signedRes_eq_signed (m : w ∈ (whole P).Div) (b : Below w z) : ∀ᶠ I in inner Ω Z d, Pads z I → ∀ ⦃F M t⦄, Completes z I F M → I.S.Additive (I.S.LiesOn Z) t →
    signedRestriction I.S w t M = F.signed (on Ω w) (t ∘ I.ι) := by
  filter_upwards [eventually_inner_of_rich (eventually_small (mem_small.2 ⟨on_div m, below_on b⟩)), inner_whole (eventually_theories_of_rich (eventually_small (mem_small.2 ⟨m, b⟩)))] with I s k h F M t c a
  rw [Formal.signed, LinearMap.sub_apply, h.res_eq s.pos.1 s.pos.2 c a, h.res_eq s.neg.1 s.neg.2 c a]
  exact congr(I.S.res $((h.inside.pad_on k.pos.2).symm) t M - I.S.res $((h.inside.pad_on k.neg.2).symm) t M)

theorem inner_res (m : D ∈ (whole P).Div) (n : 0 ≤ D) (b : Below D z) : ∀ᶠ I in inner Ω Z d, Pads z I → ∀ ⦃F M t⦄, Completes z I F M → I.S.Additive (I.S.LiesOn Z) t →
    I.S.res D t M = F.signed (on Ω D) (t ∘ I.ι) := by
  filter_upwards [eventually_inner_of_rich (eventually_div (on_div m))] with I k h F M t c a
  rw [Formal.In.signed_nonneg (fun _ _ _ => I.liesOn _) (thick_liesOn _) (I.additive_iff.2 a) (u := on Ω D) (n ·), h.res_eq ⟨k, (n ·)⟩ (below_on b) c a, h.inside.pad_on b]

theorem isInside_node (h : IsNode Ω Z) : IsInside Ω Z := ⟨h.div, h.nonneg, fun p n => (h.nonneg p).antisymm' (not_lt.1 (mt (h.mem p) n))⟩

theorem Pads.completes {I : Inner Ω Z d} (h : Pads Z I) (M) : ∃ F, Completes Z I F M := h.exists_formal fun _ e => (liesOn_cone e M).of_isBelow

end FormsAsCovers.Summit.Near
