import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Length
import Gln.GaussianModel.SteinbergForms.Leaf.Graded.Vitali

noncomputable section
namespace SteinbergForms.Leaf.Graded
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub MeasureTheory
variable {J E R ι : Type} [SemilatticeSup J] [OrderBot J] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [NormedAddCommGroup R]
  [NormedSpace ℝ R] [Finite ι] {K : Lin} [Tensor K] [ValuedField K] (μ : Measure E) (Δ : J → Set E) (pair : E → R →L[ℝ] ℝ) (P : J → K.Sub ι)
  (L : R → K.Mod ι)

structure Sloped : Prop extends Tiles Δ where
  continuous : Continuous pair
  onto (f : E →L[ℝ] ℝ) : ∃ u, ∀ a, pair a u = f a
  anti : Antitone P
  rk_eq (e) : rk (P e) = μ.real (Δ e)
  span_eq (r) : span (L r) = P ⊥
  bounded (r) : L r ≲ ball 0
  slope {e r r' c} : (∀ a ∈ Δ e, c ≤ pair a (r' - r)) → L r ⊓ sub (P e) ≤ twist c (L r')

structure Split (X : K.Mod ι) : Prop where
  span_eq : span X = P ⊥
  bounded : X ≲ ball 0
  le {s : Finset J} {e} (m : e ∉ s) : (s.cons e m : Set J).PairwiseDisjoint Δ →
    ∀ t < 1, X ⊓ sub (P e) ⊓ ((s.sup fun f => X ⊓ sub (P f)) ⊔ twist 1 X) ≤ twist t X

variable {μ Δ pair P L} {X X' Z : K.Mod ι} {x : ι → (Data.lin K).M} {r r' : R} {c t : ℝ} {e : J} {s : Finset J}
set_option linter.unusedSectionVars false

theorem Split.inf (h : Split Δ P X) (k : Split Δ P X') : Split Δ P (X ⊓ X') := by
  refine ⟨by simp [h.1, k.1], inf_le_left.trans_within h.2, fun m d t l => ?_⟩
  rw [Hom.map_inf (twist t)]
  refine le_inf (.trans ?_ (h.le m d t l)) (.trans ?_ (k.le m d t l)) <;> gcongr <;> simp

theorem Split.sum_le (h : Split Δ P X) (a : Antitone P) (d : (s : Set J).PairwiseDisjoint Δ) :
    ∑ e ∈ s, rk (P e) ≤ len (s.sup fun f => X ⊓ sub (P f)) (twist 1 X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons e s m ih =>
    have b := h.bounded
    have l : (s.sup fun f => X ⊓ sub (P f)) ≤ X := by simp
    rw [Finset.sum_cons, Finset.sup_cons, len_sup_eq _ _ _]
    refine add_le_add (le_of_tendsto (x := 𝓝[<] 1) (((continuous_mul_const (rk (P e))).tendsto' 1 _ (one_mul _)).mono_left inf_le_left) ?_)
      (ih (d.subset (Finset.subset_cons m)))
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t i
    have := len_twist_self (X ⊓ sub (P e)) i.1.le
    rw [Hom.map_inf span, h.1, span_sub, inf_eq_right.2 (a bot_le)] at this
    rw [← this, ← len_inf _ (_ ⊔ _)]
    exact len_mono_right _ (by rw [Hom.map_inf, twist_sub]; exact le_inf (h.le m d t i.2) (inf_le_of_left_le inf_le_right))

theorem exists_sum {M : J → K.Mod ι} (m : x ∈ s.sup M) : ∃ y : J → _, (∀ e ∈ s, y e ∈ M e) ∧ ∑ e ∈ s, y e = x := by
  classical
  induction s using Finset.induction generalizing x with
  | empty => simpa [eq_comm] using m
  | insert e s n ih =>
    obtain ⟨a, i, b, j, rfl⟩ := mem_sup.1 (Finset.sup_insert (f := M) ▸ m)
    obtain ⟨y, j, rfl⟩ := ih j
    exact ⟨Function.update y e a, by grind, by simp [n, Finset.sum_update_of_notMem]⟩

namespace Sloped
variable (S : Sloped μ Δ pair P L)
include S

theorem twist_le (h : ∀ a ∈ Δ e, t - c ≤ pair a (r' - r)) : twist c (L r) ⊓ sub (P e) ≤ twist t (L r') := by
  simpa [twist_twist] using twist_le_twist (le_refl c) (S.slope h)

theorem lipschitz : ∃ C, ∀ r r' t, twist t (L r) ≤ twist (t - C * dist r r') (L r') := by
  obtain ⟨C, h⟩ := (S.compact ⊥).exists_bound_of_continuousOn S.continuous.continuousOn
  refine ⟨C, fun r r' t => .trans (by simp [← span_le_iff, S.span_eq]) (S.twist_le (e := ⊥) (c := t) (r := r) fun a m => ?_)⟩
  simpa only [sub_sub_cancel_left, dist_eq_norm'] using neg_le_of_abs_le ((pair a).le_of_opNorm_le (h a m) (r' - r))

theorem exists_valuation (h : x ∈ twist c (L r)) (k : x ∉ twist t (L r)) : ∃ N : R → ℝ, Continuous N ∧ ∀ r, IsLUB {t | x ∈ twist t (L r)} (N r) := by
  obtain ⟨C, l⟩ := S.lipschitz
  choose N m using fun r' => Real.exists_isLUB (s := {t | x ∈ twist t (L r')}) ⟨_, l _ _ _ h⟩
    ⟨t + C * dist r' r, fun _ m => le_of_not_gt fun _ => k (twist_le_twist (by linarith) le_rfl (l _ r _ m))⟩
  exact ⟨N, (LipschitzWith.of_le_add_mul' C fun r r' => (m r).2 fun _ h => sub_le_iff_le_add.1 ((m r').1 (l _ _ _ h))).continuous, m⟩

theorem dense_ne {f y} {N M : R → ℝ} (d : Disjoint (Δ e) (Δ f)) (i : x ∈ sub (P e)) (j : y ∈ sub (P f)) (h : ∀ r, IsLUB {t | x ∈ twist t (L r)} (N r))
    (k : ∀ r, IsLUB {t | y ∈ twist t (L r)} (M r)) : Dense {r | N r ≠ M r} := fun r => by
  obtain ⟨g, α, β, a, l, b⟩ := geometric_hahn_banach_compact_closed (S.convex e) (S.compact e) (S.convex f) (S.compact f).isClosed d
  obtain ⟨u, o⟩ := S.onto g
  obtain q | q := ne_or_eq (N r) (M r); · exact subset_closure q
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun τ => r + τ • u) (.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) inf_le_left) ?_
  filter_upwards [self_mem_nhdsWithin] with τ (p : 0 < τ)
  have h : N (r + τ • u) ≤ N r + τ * α := (h _).2 fun t m => sub_le_iff_le_add.1 <| (h r).1 <|
    S.twist_le (fun z m => by simpa [o, p] using (a z m).le) (mem_inf.2 ⟨m, i⟩)
  have k : M r ≤ M (r + τ • u) - τ * β := (k _).2 fun t m => le_sub_iff_add_le.2 <| (k _).1 <|
    S.twist_le (fun z m => by simpa [o, p] using (b z m).le) (mem_inf.2 ⟨m, j⟩)
  exact ne_of_lt (by nlinarith)

variable [CompleteSpace R]

theorem mem_of_sum {x : J → _} {b} (d : (s : Set J).PairwiseDisjoint Δ) (h : ∀ e ∈ s, x e ∈ twist b (L r) ⊓ sub (P e))
    (k : ∑ e ∈ s, x e ∈ twist c (L r)) (m : e ∈ s) (l : t < c) : x e ∈ twist t (L r) := by
  classical
  by_contra n
  wlog o : ∀ f ∈ s, x f ∉ twist c (L r) generalizing s
  · rw [← s.sum_filter_add_sum_filter_not (x · ∈ twist c (L r)), add_mem_cancel_left (sum_mem (by simp))] at k
    exact this (d.subset (Finset.filter_subset _ s)) (fun e m => h e (Finset.filter_subset _ s m)) k
      (Finset.mem_filter.2 ⟨m, fun h => n (twist_le_twist l.le le_rfl h)⟩) (by simp)
  simp only [mem_inf] at h
  choose! N C V using fun f m => S.exists_valuation (h f m).1 (o f m)
  have D : ∀ᶠ r in residual R, ∀ e ∈ s, ∀ f ∈ s.erase e, N e r ≠ N f r := s.eventually_all.2 fun e i => (Finset.eventually_all _).2 fun f j =>
    have ⟨n, j⟩ := Finset.mem_erase.1 j
    residual_of_dense_open (isOpen_ne_fun (C e i) (C f j)) (S.dense_ne (d i j n.symm) (h e i).2 (h f j).2 (V e i) (V f j))
  obtain ⟨⟨A, L'⟩, u, l, l'⟩ := And.intro S.lipschitz (exists_between l)
  have n : N e r < u := l.trans_le' ((V e m r).2 fun _ i => le_of_not_gt fun l => n (twist_le_twist l.le le_rfl i))
  obtain ⟨q, D, n, w⟩ := (dense_of_mem_residual D).inter_nhds_nonempty ((((C e m).tendsto r).eventually_lt_const n).and
    ((Continuous.tendsto' (f := fun q => c - A * dist r q) (by fun_prop) r c (by simp)).eventually_const_lt l'))
  obtain ⟨j, i, least⟩ := s.exists_min_image (N · q) ⟨e, m⟩
  obtain ⟨v, p, a, b⟩ := ((eventually_lt_nhds ((least e m).trans_lt n)).and ((s.erase j).eventually_all.2 fun f m =>
    eventually_lt_nhds ((least f (s.erase_subset j m)).lt_of_ne (D j i f m)))).exists_gt
  replace k := twist_le_twist (a.trans w).le le_rfl (L' r q _ k)
  rw [← s.add_sum_erase _ i, add_mem_cancel_right] at k
  · exact p.not_ge ((V j i q).1 k)
  · exact sum_mem fun f m => let ⟨_, h, l, _⟩ := (V f (s.erase_subset j m) q).exists_between (b f m); twist_le_twist l.le le_rfl h

theorem split (c r) : Split Δ P (twist c (L r)) := by
  classical
  refine ⟨by simp [S.span_eq], by simp [S.bounded], fun {s e} m d t l x i => ?_⟩
  obtain ⟨i, j⟩ := mem_inf.1 i
  obtain ⟨_, j, z, k, o⟩ := mem_sup.1 j
  obtain ⟨y, j, rfl⟩ := exists_sum j
  rw [twist_twist] at k ⊢
  simpa using S.mem_of_sum (x := Function.update y e (-x)) (b := c) (r := r) d (by have := neg_mem i; grind)
    (by simpa [m, Finset.sum_update_of_notMem, ← o] using k) (s.mem_cons_self e) (add_lt_add_left l c)

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

theorem measure_le_len (h : Split Δ P X) (l : Z ≤ X) (k : ∀ f ∈ s, ∀ a, ∃ δ > 0, ∀ e ≥ f, Δ e ⊆ Metric.closedBall a δ → X ⊓ sub (P e) ≤ Z) :
    μ.real (⋃ f ∈ s, Δ f) ≤ len Z (twist 1 X) :=
  S.measure_le k fun _ m d => by simpa only [S.rk_eq] using (h.sum_le S.anti d).trans (len_mono_left (Finset.sup_le m) _)

theorem le_rk (s : Finset J) : μ.real (⋃ f ∈ s, Δ f) ≤ rk (s.sup P) :=
  (S.measure_le_len (S.split 0 0) (inf_le_left (b := sub (s.sup P))) fun _ m _ => ⟨1, one_pos, fun _ l _ =>
    inf_le_inf_left _ (sub_le_sub_iff_le.2 ((S.anti l).trans (Finset.le_sup m)))⟩).trans <|
    (len_le_mul_rk zero_le_one (twist_le_twist le_rfl inf_le_left)).trans ((one_mul _).trans_le (rk_mono (span_le_iff.2 inf_le_right)))

theorem sup_le_inf (s : Finset J) (e) : (s.sup fun f => P (f ⊔ e)) ≤ s.sup P ⊓ P e :=
  le_inf (Finset.sup_mono_fun fun _ _ => S.anti le_sup_left) (Finset.sup_le fun _ _ => S.anti le_sup_right)

theorem measure_add_le [DecidableEq J] (s : Finset J) (e) :
    μ.real (⋃ f ∈ s, Δ f) + rk (P e) ≤ μ.real (⋃ f ∈ insert e s, Δ f) + rk (s.sup fun f => P (f ⊔ e)) := by
  have := S.le_rk (s.image (· ⊔ e))
  simp only [Finset.set_biUnion_finset_image, S.sup, ← Set.iUnion_inter, Finset.sup_image] at this
  rw [S.rk_eq, ← measureReal_union_add_inter (S.compact e).measurableSet (s.isCompact_biUnion fun f _ => S.compact f).measure_ne_top
    (S.compact e).measure_ne_top, Finset.set_biUnion_insert, Set.union_comm]
  exact add_le_add_right this _

theorem rk_le (s : Finset J) : rk (s.sup P) ≤ μ.real (⋃ f ∈ s, Δ f) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert e s _ ih => rw [Finset.sup_insert, sup_comm]; linarith [S.measure_add_le s e, rk_mono (S.sup_le_inf s e), rk_sup_add_inf (s.sup P) (P e)]

theorem distrib (s : Finset J) (e) : s.sup P ⊓ P e = s.sup fun f => P (f ⊔ e) := by
  classical
  have := S.le_rk (insert e s)
  rw [Finset.sup_insert, sup_comm] at this
  exact (eq_of_le_of_rk_le (S.sup_le_inf s e) (by linarith [S.measure_add_le s e, S.rk_le s, rk_sup_add_inf (s.sup P) (P e)])).symm

theorem le_of_small (h : Split Δ P X) (k : ∀ f ∈ s, ∀ a, ∃ δ > 0, ∀ e ≥ f, Δ e ⊆ Metric.closedBall a δ → X ⊓ sub (P e) ≤ Z) : X ⊓ sub (s.sup P) ≤ Z := by
  have a := S.measure_le_len (Z := X ⊓ sub (s.sup P) ⊓ Z) h (inf_le_of_left_le inf_le_left) fun f m a => (k f m a).imp fun _ k =>
    ⟨k.1, fun e l i => le_inf (inf_le_inf_left _ (sub_le_sub_iff_le.2 ((S.anti l).trans (Finset.le_sup m)))) (k.2 e l i)⟩
  have b := rk_mono (span_le_iff.2 (inf_le_right : X ⊓ sub (s.sup P) ≤ _))
  have l : X ⊓ sub (s.sup P) ≤ X := inf_le_left
  have w := h.bounded
  generalize X ⊓ sub (s.sup P) = M at a b l
  refine (nakayama (t := 1) (Z := M ⊓ Z) (le_of_len (by within) ?_) one_pos).trans inf_le_right
  linarith [len_eq_of_le_left (inf_le_left : M ⊓ Z ≤ M) (twist 1 M), len_twist_self M zero_le_one, S.rk_le s,
    len_mono_right (M ⊓ Z) (twist_le_twist (le_refl 1) l)]

theorem saturated (r) (s : Finset J) : L r ⊓ sub (s.sup P) = s.sup fun f => L r ⊓ sub (P f) :=
  (S.le_of_small (twist_zero (L r) ▸ S.split 0 r) fun _ m _ => ⟨1, one_pos, fun _ l _ =>
    Finset.le_sup_of_le m (inf_le_inf_left _ (sub_le_sub_iff_le.2 (S.anti l)))⟩).antisymm <|
    Finset.sup_le fun _ m => inf_le_inf_left _ (sub_le_sub_iff_le.2 (Finset.le_sup m))

theorem concave (r r') (c c' : ℝ) (m : t ∈ Set.Icc 0 1) :
    twist c (L r) ⊓ twist c' (L r') ≤ twist (t * c + (1 - t) * c') (L (t • r + (1 - t) • r')) := by
  have h := (S.split c r).inf (S.split c' r')
  have key (ε) (p : 0 < ε) : twist ε (twist c (L r) ⊓ twist c' (L r')) ≤ twist (t * c + (1 - t) * c') (L (t • r + (1 - t) • r')) := by
    rw [twist_le_iff, twist_twist]
    refine (le_inf le_rfl (span_le_iff.1 (by rw [h.1]; simp))).trans (S.le_of_small (s := {⊥}) h fun _ _ a => ?_)
    obtain ⟨δ, q, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <|
      Metric.tendsto_nhds.1 ((S.continuous.clm_apply (continuous_const (y := r - r'))).tendsto a) ε p
    refine ⟨δ, q, fun e _ i => ?_⟩
    replace k (b) (m : b ∈ Δ e) := abs_lt.1 (k (i m))
    simp only [map_sub] at k
    have ⟨_, _⟩ := m
    obtain l | l := le_total (pair a r - pair a r') (c - c')
    · exact (inf_le_inf_right _ inf_le_left).trans (S.twist_le fun b j => by simp only [map_sub, map_add, map_smul, smul_eq_mul]; nlinarith [k b j])
    · exact (inf_le_inf_right _ inf_le_right).trans (S.twist_le fun b j => by simp only [map_sub, map_add, map_smul, smul_eq_mul]; nlinarith [k b j])
  exact le_of_len ⟨1, key 1 one_pos⟩ (ge_of_tendsto (x := 𝓝[>] 0) (((continuous_mul_const _).tendsto' 0 _ (zero_mul _)).mono_left inf_le_left)
    (eventually_nhdsWithin_of_forall fun ε p => len_le_mul_card (le_of_lt p) (key ε p)))

end Sloped
end SteinbergForms.Leaf.Graded
