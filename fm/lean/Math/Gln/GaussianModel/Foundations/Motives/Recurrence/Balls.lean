import Gln.GaussianModel.Foundations.Motives.Recurrence.Imitations
import Gln.GaussianModel.Foundations.Galois.Roots.SparseExpectedRank

noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology Finset Equiv
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {ι : Type} [Finite ι] {K : SubField L} {R S T W : Set Site} {A B D I O I' O' U V X Y : L.Sub Unit}
  {E : L.Sub ι} {r s t η π : ℝ}

def Thin (R : Set Site) (E : L.Sub ι) : Prop := ∀ ⦃V : L.Sub Unit⦄, On R V → rk (E ⊓ V.pow ι) ≤ rk E * rk V

def Even (R : Set Site) (E : L.Sub ι) (V : L.Sub Unit) : Prop := On R V ∧ rk (E ⊓ V.pow ι) = rk E * rk V

@[simp] theorem even_top : Even R E ⊤ := by simp [Even]
@[simp] theorem even_bot : Even R E ⊥ := by simp [Even]
theorem Even.rk_inf (h : Even R X V) : rk (X ⊓ V) = rk X * rk V := by simpa using h.2

theorem Thin.of_on (o : On Rᶜ E) : Thin R E := fun _ v => (rk_inf_pow (On.indep_compl v o).symm).le

theorem Thin.even (h : Thin R E) (u : Even R E U) (v : Even R E V) : Even R E (U ⊔ V) ∧ Even R E (U ⊓ V) := by
  have a := (On R).sup u.1 v.1; have b := (On R).inf u.1 v.1
  have k : rk E * rk U + rk E * rk V ≤ rk (E ⊓ (U ⊔ V).pow ι) + rk (E ⊓ (U ⊓ V).pow ι) := by
    rw [← u.2, ← v.2, ← rk_sup_add_inf, pow_sup, pow_inf]; exact add_le_add (rk_mono (by order)) (rk_mono (by order))
  exact ⟨⟨a, (h a).antisymm (by linear_combination k + h b + rk E * rk_sup_add_inf U V)⟩, b,
    (h b).antisymm (by linear_combination k + h a + rk E * rk_sup_add_inf U V)⟩

def IsStep (R : Set Site) (D : L.Sub Unit) (t : ℝ) (I : L.Sub Unit) : Prop := ∀ ε > 0, ∃ (g : ℕ → Perm Site) (J k : ℕ),
  (∀ i, ∀ s ∈ R, g i s = s) ∧ 0 < J ∧ k ≤ (t + ε) * J ∧ dist I (sorted (fun i => perm (g i) D) J k) < ε

namespace IsStep
variable (h : IsStep R D t I)
include h

theorem induction (p : L.Sub Unit → Prop) (closed : IsClosed {V | p V}) (top : p ⊤) (bot : p ⊥) (lat : ∀ {U V}, p U → p V → p (U ⊔ V) ∧ p (U ⊓ V))
    (gen : ∀ g : Perm Site, (∀ s ∈ R, g s = s) → p (perm g D)) : p I := (Metric.mem_of_closed' closed).2 fun ε e =>
  have ⟨_, _, _, f, _, _, d⟩ := h ε e
  ⟨_, sorted_induction p top bot (fun a b => (lat a b).1) (fun a b => (lat a b).2) (fun i _ => gen _ (f i)) _, d⟩

theorem rk_le (o : On R V) (d : Disjoint V I) : rk (D ⊓ V) ≤ t * rk V := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨g, J, k, f, pos, l, near⟩ := h _ (half_pos e)
  have each j (m : j ∈ range J) : rk (sorted (fun i => perm (g i) (D ⊓ V)) J (j + 1)) ≤ (if j ∈ range k then rk V else 0) + ε / 2 := by
    have v : sorted (fun i => perm (g i) (D ⊓ V)) J (j + 1) ≤ V := sorted_le (fun i _ => by simp [On.fixed o (f i)]) j.succ_pos
    split
    · linarith [rk_mono v]
    have := excess_inf_right_le (sorted (fun i => perm (g i) D) J k) I V
    rw [d.symm.eq_bot, excess_bot₂] at this; rw [dist_comm] at near
    linarith [rk_mono (le_inf ((sorted_mono (fun i _ => (perm (g i)).mono inf_le_left) _).trans (sorted_antitone _ J (show k ≤ j + 1 by grind))) v),
      excess_le_dist₂ (sorted (fun i => perm (g i) D) J k) I]
  have := sum_le_sum each
  simp only [sum_rk_sorted, Emb.rk_eq, sum_add_distrib, sum_ite_mem, sum_const, card_range, nsmul_eq_mul] at this
  have c : (#(range J ∩ range k) : ℝ) ≤ k := mod_cast (card_le_card inter_subset_right).trans (card_range k).le
  have p : (0 : ℝ) < J := mod_cast pos
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right (c.trans l) (rk_nonneg V), mul_le_mul_of_nonneg_left (rk_le_one V) (mul_pos e p).le]) p

theorem map {P : Class L} (φ : PartialRankEmbedding P Ω) (d : P D) (i : P I) (c : ∀ g : Perm Site, (∀ s ∈ R, g s = s) → P (perm g D) ∧ φ (perm g D) = perm g (φ D)) :
    IsStep R (φ D) t (φ I) := fun ε e => by
  obtain ⟨g, J, k, f, pos, l, near⟩ := h ε e
  have := sorted_rel (j := J) (fun (X : L.Sub Unit) Y => P X ∧ φ X = Y) (by simp) (by simp) (by simp +contextual [P.sup]) (by simp +contextual [P.inf])
    (fun i _ => c (g i) (f i)) k
  exact ⟨g, J, k, f, pos, l, by rwa [← this.2, φ.dist_eq i this.1]⟩

theorem copy (k : Perm Site) : IsStep (k '' R) (perm k D) t (perm k I) := fun ε e =>
  have ⟨g, J, j, f, pos, l, near⟩ := h ε e
  ⟨fun i => k * g i * k⁻¹, J, j, fun i => Set.forall_mem_image.2 fun s m => by simp [f i s m], pos, l, by simpa [← (perm k).dist_eq I, perm_mul] using near⟩

end IsStep

structure Ball (R : Set Site) (X Y : L.Sub Unit) (r : ℝ) (I O : L.Sub Unit) : Prop where
  rk_eq : rk X = rk Y
  isCompl : IsCompl I O
  inner : IsStep R (X ⊓ Y) (rk Y - r) I
  outer : IsStep R (X ⊔ Y) (rk Y + r) O
  left : Even R X I ∧ Even R X O
  right : Even R Y I ∧ Even R Y O

theorem rk_parts (d : Disjoint I O) (V : L.Sub Unit) : rk (V ⊓ I ⊔ V ⊓ O) = rk (V ⊓ I) + rk (V ⊓ O) := by
  simp [← rk_sup_add_inf, (d.mono (inf_le_right (a := V)) (inf_le_right (a := V))).eq_bot]

theorem le_parts (d : Disjoint I O) (h : rk V ≤ rk (V ⊓ I) + rk (V ⊓ O)) : V ≤ V ⊓ I ⊔ V ⊓ O :=
  (eq_of_le_of_rk_le (by order) (h.trans (rk_parts d V).ge)).ge

namespace Ball
variable (h : Ball R X Y r I O)
include h

theorem near (x : Even R X V) (y : Even R Y V) (l : V ≤ I) : dist (X ⊓ V) (Y ⊓ V) ≤ 2 * r * rk V := by
  have := (rk_mono (show X ⊓ V ⊔ Y ⊓ V ≤ _ by order)).trans (h.outer.rk_le x.1 (h.isCompl.1.mono_left l))
  rw [rk_sup_eq_dist, x.rk_inf, y.rk_inf, h.rk_eq] at this; linarith

theorem far (x : Even R X V) (y : Even R Y V) (l : V ≤ O) : 2 * r * rk V ≤ dist (X ⊓ V) (Y ⊓ V) := by
  have := h.inner.rk_le x.1 (h.isCompl.1.symm.mono_left l)
  rw [inf_inf_distrib_right, rk_inf_eq_dist, x.rk_inf, y.rk_inf, h.rk_eq] at this; linarith

theorem commute (c : IsCompl I' O') (x : Even R X I' ∧ Even R X O') (y : Even R Y I' ∧ Even R Y O') :
    rk I ≤ rk (I ⊓ I') + rk (I ⊓ O') ∧ rk O ≤ rk (O ⊓ I') + rk (O ⊓ O') := by
  let p (V : L.Sub Unit) := rk V ≤ rk (V ⊓ I') + rk (V ⊓ O')
  have one : rk I' + rk O' = 1 := by simp [← rk_sup_add_inf, c.sup_eq_top, c.inf_eq_bot]
  have lat {U V} (u : p U) (v : p V) : p (U ⊔ V) ∧ p (U ⊓ V) := by
    have le V := (rk_parts c.1 V).ge.trans (rk_mono (show _ ≤ V by order))
    have super G : rk (U ⊓ G) + rk (V ⊓ G) ≤ rk ((U ⊔ V) ⊓ G) + rk (U ⊓ V ⊓ G) :=
      (rk_sup_add_inf ..).ge.trans (add_le_add (rk_mono (by order)) (rk_mono (by order)))
    simp only [p] at u v ⊢
    constructor <;> linarith [le (U ⊔ V), le (U ⊓ V), super I', super O', rk_sup_add_inf U V]
  have gen {X} (x : Even R X I' ∧ Even R X O') {g : Perm Site} (f : ∀ s ∈ R, g s = s) : p (perm g X) := by
    have e {V} (v : Even R X V) : rk (perm g X ⊓ V) = rk X * rk V := by rw [← v.rk_inf, ← (perm g).rk_eq (X ⊓ V), Hom.map_inf, On.fixed v.1 f]
    simp [p, e x.1, e x.2, ← mul_add, one]
  have ind {D t I} (h : IsStep R D t I) := h.induction p (isClosed_le (by fun_prop) (by fun_prop)) (by simp [p, one]) (by simp [p]) lat
  exact ⟨ind h.inner fun g f => by simpa using (lat (gen x f) (gen y f)).2, ind h.outer fun g f => by simpa using (lat (gen x f) (gen y f)).1⟩

theorem map {P : Class L} (φ : PartialRankEmbedding P Ω) (x : P X) (y : P Y) (i : P I) (o : P O) (on : ∀ {V : L.Sub Unit}, P V → On R V → On R (φ V))
    (c : ∀ {D : L.Sub Unit}, P D → ∀ g : Perm Site, (∀ s ∈ R, g s = s) → P (perm g D) ∧ φ (perm g D) = perm g (φ D)) : Ball R (φ X) (φ Y) r (φ I) (φ O) := by
  have e {X V : L.Sub Unit} (x : P X) (v : P V) (h : Even R X V) : Even R (φ X) (φ V) :=
    ⟨on v h.1, by rw [pow_unit, ← φ.map_inf x v, φ.rk_eq (P.inf x v), φ.rk_eq x, φ.rk_eq v, h.rk_inf]⟩
  exact ⟨by simp [x, y, h.rk_eq], .of_eq (by simp [← φ.map_inf i o, h.isCompl.inf_eq_bot]) (by simp [← φ.map_sup i o, h.isCompl.sup_eq_top]),
    by simpa [x, y] using h.inner.map φ (P.inf x y) i (c (P.inf x y)), by simpa [x, y] using h.outer.map φ (P.sup x y) o (c (P.sup x y)),
    h.left.imp (e x i) (e x o), h.right.imp (e y i) (e y o)⟩

theorem emb (σ : SitedFieldEmbedding L Ω) : Ball R (σ X) (σ Y) r (σ I) (σ O) := h.map (σ.toPartialRankEmbedding ⊤) trivial trivial trivial trivial (fun _ => σ.on) (by simp)

theorem copy (k : Perm Site) : Ball (k '' R) (perm k X) (perm k Y) r (perm k I) (perm k O) := by
  have e {X V : L.Sub Unit} (h : Even R X V) : Even (k '' R) (perm k X) (perm k V) :=
    ⟨On.image h.1 k, by simp only [pow_unit, ← Hom.map_inf, Emb.rk_eq, h.rk_inf]⟩
  exact ⟨by simp [h.rk_eq], .of_eq (by rw [← Hom.map_inf, h.isCompl.inf_eq_bot, Lax.map_bot]) (by rw [← Hom.map_sup, h.isCompl.sup_eq_top, Lax.map_top]),
    by simpa using h.inner.copy k, by simpa using h.outer.copy k, h.left.imp e e, h.right.imp e e⟩

end Ball

namespace Imitation
variable (e : Imitation K S)

theorem on (o : On Sᶜ E) : On T E → On (S ∪ T) (e E) := fun ⟨T, l, c, h⟩ => ⟨S ∪ T, Set.union_subset_union_right _ l, e.countable.union c,
  fun g f => by rw [← e.map_perm o fun s m => f s (.inl m), h g fun s m => f s (.inr m)]⟩

theorem thin (σ : SitedFieldEmbedding L Ω) (o : On Sᶜ E) (o' : On Tᶜ E) : Thin T (σ (e E)) := fun V v =>
  ((rk_reindex (.prodPUnit ι) _).trans_le (Sparse.of_field e.countable (σ.compPEmb e.toPartialRankEmbedding) o (fun g f => by simp [e.map_perm o f])
    (σ.on (e.on o o')) (X := V) (On.inr (by simpa)))).trans_eq' (by congr 1; ext; simp)

theorem even (a : On Sᶜ A) (h : IsStep R D t I) (l : S ⊆ R) (d : D = e A ⊔ A ∨ D = e A ⊓ A) (i : On S I) (o : On Sᶜ E) : Even S (e E) I := by
  let p (V : L.Sub Unit) := ∀ᶠ T in Site.large, ∀ E : L.Sub ι, On Sᶜ E → On Tᶜ E → Even T (e E) V
  have lat {U V} (u : p U) (v : p V) : p (U ⊔ V) ∧ p (U ⊓ V) := by
    constructor <;> filter_upwards [u, v] with T u v E o o'
    exacts [((e.thin (.id L) o o').even (u E o o') (v E o o')).1, ((e.thin (.id L) o o').even (u E o o') (v E o o')).2]
  have gen {V : L.Sub Unit} (v : On Sᶜ V) : p (e V) ∧ p V := by
    constructor <;> filter_upwards [eventually_on V, eventually_on (e V)] with T t t' E o o'
    · exact ⟨t', by rw [← e.map_pow v, ← e.map_inf o ((On _).pow v), e.rk_eq (by in_class), rk_inf_pow (On.indep_compl t o').symm, e.rk_eq o, e.rk_eq v]⟩
    · exact ⟨t, rk_inf_pow (On.indep (e.on o o') (On.inter v t) (by grind))⟩
  have closed : IsClosed {V | p V} := IsSeqClosed.isClosed fun V U k t => by
    simp only [Set.mem_ofPred_eq, p] at k ⊢
    filter_upwards [eventually_countable_forall.2 k] with T k E o o'
    exact IsClosed.mem_of_tendsto (s := {V | Even T (e E) V}) ((On.closed T Unit).and (isClosed_eq (by fun_prop) (by fun_prop))) t (.of_forall fun n => k n E o o')
  obtain ⟨T, cT, k⟩ := Site.exists_large <| h.induction p closed (by simp [p]) (by simp [p]) lat fun g f => by
    replace f s m := f s (l m)
    obtain rfl | rfl := d <;> simp [← e.map_perm a f, (gen (on_compl_of_fix a f)).elim lat]
  obtain ⟨g, f, off⟩ := exists_move e.countable (cT.mono Set.sdiff_subset) (Set.disjoint_sdiff_right (t := T)) E
  have := (k _ (on_compl_of_fix o f) (On.mono (On.inter (on_compl_of_fix o f) off) (by grind))).2
  exact ⟨i, by simpa [← (perm g).rk_eq (e E ⊓ _), e.map_perm o f, On.fixed i f] using this⟩

end Imitation

theorem Mixes.exc_eval_le_of_forPairs (h : Mixes S W B A 1 1) (r : rk B = rk A) {a b : Term S}
    (k : ForPairs W (rk A) 1 fun X Y => exc (a.eval X Y) (b.eval X Y) ≤ η) : exc (a.eval B A) (b.eval B A) ≤ η := by
  obtain ⟨l, c, e⟩ := (a.sup b).exists_rest (rk A)
  have e' {L : Lin} [Tensor L] {X Y : L.Sub Unit} (x y) : Term.total X Y (b :: l) = c - exc (a.eval X Y) (b.eval X Y) :=
    (congrArg (rk (b.eval X Y) + ·) (e x y)).trans (by simp [exc]; ring)
  linarith [e' r rfl, @h (b :: l) (c - η) (by simp) fun _ _ _ _ o o' x y d => by linarith [e' x y, k o o' x y d]]

theorem exists_threshold (p : 0 ≤ s) (l : s < t) (e : 0 < η) : ∃ J k : ℕ, 0 < J ∧ k ≤ t * J ∧ ∀ x, 0 ≤ x → x ≤ 1 →
    (x ≤ s → binTail x J k ≤ η) ∧ (t ≤ x → 1 - binTail x J k ≤ η) := by
  have d : 0 < (t - s) / 2 := by linarith
  obtain ⟨J, small, large⟩ := (((tendsto_hoeffding d).eventually_le_const e).and ((tendsto_natCast_atTop_atTop.const_mul_atTop d).eventually_ge_atTop 1)).exists
  have := J.cast_nonneg (α := ℝ)
  have up := Nat.ceil_lt_add_one (show 0 ≤ (s + t) / 2 * J by nlinarith)
  refine ⟨J, ⌈(s + t) / 2 * J⌉₊, Nat.cast_pos (α := ℝ) |>.1 (by nlinarith), by linarith, fun x h h' => ⟨fun k => ?_, fun k => ?_⟩⟩
  · exact (binTail_hoeffding h h' d.le ((Nat.le_ceil _).trans' (by nlinarith))).trans small
  · exact (one_sub_binTail_hoeffding h h' d.le (by nlinarith)).trans small

theorem Term.exists_sorted (a : ℕ → Term S) : ∀ J k, ∃ b : Term S, ∀ {L : Lin} [Tensor L] (X Y : L.Sub Unit), b.eval X Y = sorted (fun i => (a i).eval X Y) J k
  | _, 0 => ⟨top, by simp⟩
  | 0, _ + 1 => ⟨bot, by simp⟩
  | J + 1, k + 1 => have ⟨b, e⟩ := exists_sorted a J (k + 1); have ⟨c, f⟩ := exists_sorted a J k; ⟨b.sup (c.inf (a J)), by simp [e, f, sorted_succ]⟩

variable [Complete L]

theorem exists_tendsto {X : ℕ → L.Sub Unit} {c : ℝ} (h : ∀ n, dist (X n) (X (n + 1)) ≤ c * (rk (X (n + 1)) - rk (X n)) + 2 * 2⁻¹ ^ n) :
    ∃ I, Tendsto X atTop (𝓝 I) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (summable_of_sum_range_le (c := |c| + 4) (fun _ => dist_nonneg) fun n => ?_))
  refine (sum_le_sum fun n _ => h n).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub fun n => rk (X n), ← one_div]
  have : |rk (X n) - rk (X 0)| ≤ 1 := abs_sub_le_of_nonneg_of_le (rk_nonneg _) (rk_le_one _) (rk_nonneg _) (rk_le_one _)
  linarith [sum_geometric_two_le n, (le_abs_self _).trans ((abs_mul c _).trans_le (mul_le_of_le_one_right (abs_nonneg c) this))]

theorem exists_steps (mix : Mixes S W B A 1 1) (near : Mixes S W B A r π) (e : rk B = rk A) (b : On (S ∪ W) B) (a : On W A) (l : S ⊆ R)
    (cR : R.Countable) (cW : W.Countable) (d : Disjoint R W) (pos : 0 < r) (small : r ≤ rk A) :
    ∃ I O, IsCompl I O ∧ IsStep R (B ⊓ A) (rk A - r) I ∧ IsStep R (B ⊔ A) (rk A + r) O ∧ On S I ∧ On S O ∧ π ≤ rk I := by
  obtain ⟨g, c, -⟩ := exists_copies (ℕ × ℕ) cR cW cR d
  obtain ⟨u, mono, mem, lim⟩ := exists_seq_strictMono_tendsto' (half_lt_self pos)
  have zero : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have fix p s (m : s ∈ S) := c.fix p s (l m)
  choose J k p le law using fun n => exists_threshold (s := rk A - u (n + 1)) (t := rk A - u n) (η := 2⁻¹ ^ n) (by linarith [(mem (n + 1)).2])
    (by linarith [mono n.lt_succ_self]) (by positivity)
  choose J' k' p' le' law' using fun n => exists_threshold (s := rk A + u n) (t := rk A + u (n + 1)) (η := 2⁻¹ ^ n) (by linarith [(mem n).1])
    (by linarith [mono n.lt_succ_self]) (by positivity)
  choose i hi using fun n => Term.exists_sorted (fun i => .inf (.leaf true _ (fix (n, i))) (.leaf false _ (fix (n, i)))) (J n) (k n)
  choose o ho using fun n => Term.exists_sorted (fun i => .sup (.leaf true _ (fix (n, i))) (.leaf false _ (fix (n, i)))) (J' n) (k' n)
  simp only [Term.eval, Bool.cond_true, Bool.cond_false, ← Hom.map_inf, ← Hom.map_sup] at hi ho
  have test n η : ForPairs W (rk A) η fun X Y => (dist X Y ≤ 2 * u n → 1 - rk ((i n).eval X Y) ≤ 2⁻¹ ^ n ∧ rk ((o n).eval X Y) ≤ 2⁻¹ ^ n) ∧
      (2 * u (n + 1) ≤ dist X Y → rk ((i n).eval X Y) ≤ 2⁻¹ ^ n ∧ 1 - rk ((o n).eval X Y) ≤ 2⁻¹ ^ n) := fun Ω _ X Y x y ex ey _ => by
    replace c := c.comp (Prod.mk_right_injective n)
    replace law := law n _ (rk_nonneg (X ⊓ Y)) (rk_le_one _); replace law' := law' n _ (rk_nonneg (X ⊔ Y)) (rk_le_one _)
    simp only [hi, ho, c.rk_sorted ((On _).inf x y), c.rk_sorted ((On _).sup x y)]
    have := rk_inf_eq_dist X Y; have := rk_sup_eq_dist X Y
    exact ⟨fun _ => ⟨law.2 (by linarith), law'.1 (by linarith)⟩, fun _ => ⟨law.1 (by linarith), law'.2 (by linarith)⟩⟩
  have key {m n} (lt : m < n) {s t : Term S} (h : ∀ {Ω : Lin} [Tensor Ω] (X Y : Ω.Sub Unit),
      (s.eval X Y ≤ (o n).eval X Y ∨ (i n).eval X Y ≤ t.eval X Y) ∧ (s.eval X Y ≤ (i m).eval X Y ∨ (o m).eval X Y ≤ t.eval X Y)) :
      exc (s.eval B A) (t.eval B A) ≤ 2⁻¹ ^ m := mix.exc_eval_le_of_forPairs e fun Ω _ X Y x y ex ey d => by
    have : (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) lt.le
    have := excess_le_rk₂ (s.eval X Y) (t.eval X Y)
    have : exc (s.eval X Y) (t.eval X Y) ≤ 1 - rk (t.eval X Y) := sub_le_sub_right (rk_le_one _) _
    obtain z | z := le_total (dist X Y) (2 * u n)
    · have := (test n 1 x y ex ey d).1 z
      obtain h | h := (h X Y).1 <;> linarith [rk_mono h]
    · have := (test m 1 x y ex ey d).2 (by linarith [mono.monotone (show m + 1 ≤ n from lt)])
      obtain h | h := (h X Y).2 <;> linarith [rk_mono h]
  obtain ⟨I, tI⟩ := exists_tendsto (X := fun n => (i n).eval B A) (c := 1) fun n => by
    rw [dist_eq_two_mul_excess]; linarith [key n.lt_succ_self (s := i n) (t := i (n + 1)) (by simp)]
  obtain ⟨O, tO⟩ := exists_tendsto (X := fun n => (o n).eval B A) (c := -1) fun n => by
    rw [dist_comm, dist_eq_two_mul_excess]; linarith [key n.lt_succ_self (s := o (n + 1)) (t := o n) (by simp)]
  have on {D I : L.Sub Unit} {J k : ℕ → ℕ} (o : On (S ∪ W) D) (t : Tendsto (fun n => sorted (fun i => perm (g (n, i)) D) (J n) (k n)) atTop (𝓝 I)) : On S I :=
    On.of_tendsto_disjoint (T := fun n => ⋃ i, g (n, i) '' W) t
      (fun n => (On _).sorted fun i _ => On.mono (On.copy o (fix _)) (Set.union_subset_union_right _ (Set.subset_iUnion (fun i => g (n, i) '' W) i)))
      fun m n ne => Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => c.pairwise (by simp [ne])
  have succ := tendsto_add_atTop_nat 1
  have sub {X Y : ℕ → L.Sub Unit} {U V : L.Sub Unit} (x : Tendsto X atTop (𝓝 U)) (y : Tendsto Y atTop (𝓝 V)) (h : ∀ n, exc (X n) (Y n) ≤ 2⁻¹ ^ n) : U ≤ V :=
    have t := ((continuous_rk.tendsto _).comp (x.sup_nhds y)).sub ((continuous_rk.tendsto _).comp y)
    excess_eq_zero₂.1 ((exc_nonneg U V).antisymm' (le_of_tendsto_of_tendsto' t zero h))
  refine ⟨I, O, .of_le (sub (tI.inf_nhds (tO.comp succ)) tendsto_const_nhds fun n => key n.lt_succ_self (s := (i n).inf (o (n + 1))) (t := .bot) (by simp))
    (sub tendsto_const_nhds ((tI.comp succ).sup_nhds tO) fun n => key n.lt_succ_self (s := .top) (t := (i (n + 1)).sup (o n)) (by simp)),
    fun ε z => ?_, fun ε z => ?_, on ((On _).inf b (On.inr a)) (by simpa only [hi] using tI), on ((On _).sup b (On.inr a)) (by simpa only [ho] using tO), ?_⟩
  · obtain ⟨n, d, h⟩ := ((Metric.tendsto_nhds.1 tI ε z).and (lim.eventually_const_le (sub_lt_self r z))).exists
    exact ⟨_, J n, k n, fun i => c.fix (n, i), p n, (le n).trans (by gcongr ?_ * _; linarith), by rwa [dist_comm, ← hi]⟩
  · obtain ⟨n, d⟩ := (Metric.tendsto_nhds.1 tO ε z).exists
    exact ⟨_, J' n, k' n, fun i => c.fix (n, i), p' n, (le' n).trans (by gcongr ?_ * _; linarith [(mem (n + 1)).2]), by rwa [dist_comm, ← ho]⟩
  · simpa using le_of_tendsto_of_tendsto' ((zero.const_sub 1).const_mul π) ((continuous_rk.tendsto I).comp tI) fun n =>
      (@near [i n] (1 - 2⁻¹ ^ n) (by simp) fun _ _ X Y x y ex ey d => by
        simpa [Term.total, add_comm] using ((test n r x y ex ey d).1 (by linarith [(mem n).1])).1).trans (by simp [Term.total])

end GaussianFoundations.Motives.Recurrence
