import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorNorm
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TensorElementaryDivisors
import Gln.GaussianModel.MaassForms.AdicConstants.BoundedMatrices

noncomputable section

namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem apply_diag)

variable {K : Lin} [Tensor K] [ValuedField K] {a b c : Bop K} {S T : Set Site} {α : Type*} {ι : Type} [Finite ι] {t r : ℝ}

theorem val_injective : Function.Injective (val (K := K)) := fun _ _ => ext

theorem rank_nonneg (a : Bop K) : 0 ≤ a.rank := rk_nonneg _

theorem rank_le_one (a : Bop K) : a.rank ≤ 1 := rk_le_one _

@[simp] theorem rank_zero : (0 : Bop K).rank = 0 := by simp [rank]

@[simp] theorem rank_one : (1 : Bop K).rank = 1 := by simp [rank]

theorem dist_graph (a b : Bop K) : dist (val a).graph (val b).graph = 2 * (a - b).rank := by rw [Lin.Map.dist_graph, rank, map_sub]

theorem rank_sub_comm (a b : Bop K) : (a - b).rank = (b - a).rank := by linarith [dist_graph a b, dist_graph b a, dist_comm (val a).graph (val b).graph]

@[simp] theorem rank_neg (a : Bop K) : (-a).rank = a.rank := by simpa using rank_sub_comm 0 a

@[simp] theorem rank_eq_zero : a.rank = 0 ↔ a = 0 :=
  ⟨fun h => ext (Lin.Map.graph_injective (dist_eq_zero.1 (by rw [dist_graph]; simp [h]))), by rintro rfl; simp⟩

@[simp] theorem rank_perm (g : Equiv.Perm Site) (a : Bop K) : (g • a).rank = a.rank := by simpa [rank] using (perm g).rk_eq (val a).range

theorem rank_add_le (a b : Bop K) : (a + b).rank ≤ a.rank + b.rank := Lin.Map.rk_image_add_le (val a) (val b) ⊤

theorem rank_sub_le (a b : Bop K) : (a - b).rank ≤ a.rank + b.rank := by simpa [sub_eq_add_neg] using rank_add_le a (-b)

theorem rank_triangle (a b c : Bop K) : (a - c).rank ≤ (a - b).rank + (b - c).rank := by simpa using rank_add_le (a - b) (b - c)

theorem abs_rank_sub_le (a b : Bop K) : |a.rank - b.rank| ≤ (a - b).rank :=
  abs_sub_le_iff.2 ⟨by simpa using rank_triangle a b 0, by simpa [rank_sub_comm] using rank_triangle b a 0⟩

theorem rank_sum_le (s : Finset α) (a : α → Bop K) : (∑ j ∈ s, a j).rank ≤ ∑ j ∈ s, (a j).rank := Finset.le_sum_of_subadditive _ rank_zero.le rank_add_le ..

theorem range_mul (a b : Bop K) : (val (a * b)).range = (val a).image (val b).range := Lin.Map.image_comp (val b) (val a) ⊤

theorem rank_mul_le_left (a b : Bop K) : (a * b).rank ≤ a.rank := rk_mono ((range_mul a b).trans_le (Lin.Map.image_mono _ le_top))

theorem rank_mul_le_right (a b : Bop K) : (a * b).rank ≤ b.rank := by rw [rank, range_mul]; exact Lin.Map.rk_image_le ..

theorem rank_mul_add_rank_mul_le (a b c : Bop K) : (a * b).rank + (b * c).rank ≤ b.rank + (a * (b * c)).rank := by
  have := rk_mono (inf_le_inf_right (val a).ker ((range_mul b c).trans_le (Lin.Map.image_mono _ le_top)))
  simp only [rank, range_mul a]; linarith [(val a).rk_exact (val b).range, (val a).rk_exact (val (b * c)).range]

theorem le_rank_mul (a b : Bop K) : a.rank + b.rank - 1 ≤ (a * b).rank := by simpa [add_comm] using rank_mul_add_rank_mul_le a 1 b

theorem rank_mul_sub_mul_le (a b a' b' : Bop K) : (a * b - a' * b').rank ≤ (a - a').rank + (b - b').rank := by
  grw [rank_triangle _ (a' * b), ← sub_mul, ← mul_sub, rank_mul_le_left (a - a'), rank_mul_le_right a']

theorem rank_add_of_orthogonal (ha : a * a = a) (hb : b * b = b) (h : a * b = 0) (_ : b * a = 0) : (a + b).rank = a.rank + b.rank := (rank_add_le a b).antisymm (by simpa [mul_add, add_mul, ha, hb, h] using rank_mul_add_rank_mul_le a (a + b) b)

theorem rank_one_sub (h : a * a = a) : (1 - a).rank = 1 - a.rank := by
  have := le_rank_mul a (1 - a)
  have := rank_add_le a (1 - a)
  simp only [mul_sub, mul_one, h, sub_self, rank_zero, add_sub_cancel, rank_one] at *; linarith

instance : IsDedekindFiniteMonoid (Bop K) := ⟨fun {a b} e => by
  have i : b * a * (b * a) = b * a := by rw [mul_assoc, ← mul_assoc a, e, one_mul]
  have := (rank_mul_le_right a _).trans (rank_mul_le_left (b * a) b)
  rw [mul_assoc, e, mul_one, e, rank_one] at this
  exact (sub_eq_zero.1 (rank_eq_zero.1 (by linarith [rank_one_sub i, rank_nonneg (1 - b * a)]))).symm⟩

namespace On

@[simp] theorem zero : (0 : Bop K).On S := Class.HasMap.zero

@[simp] theorem one : (1 : Bop K).On S := Class.HasMap.one

theorem add (h : a.On S) (k : b.On S) : (a + b).On S := Class.HasMap.add h k

theorem sub (h : a.On S) (k : b.On S) : (a - b).On S := Class.HasMap.sub h k

theorem neg (h : a.On S) : (-a).On S := Class.HasMap.neg h

theorem mul (h : a.On S) (k : b.On S) : (a * b).On S := Class.HasMap.comp h k

theorem pow (h : a.On S) (n : ℕ) : (a ^ n).On S := by induction n <;> simp [pow_succ, mul, *]

theorem sum {s : Finset α} {a : α → Bop K} (h : ∀ j ∈ s, (a j).On S) : (∑ j ∈ s, a j).On S := Finset.sum_induction a (Bop.On S) (fun _ _ => add) zero h

theorem mono (h : a.On S) (l : S ⊆ T) : a.On T := GaussianFoundations.On.mono h l

theorem inter (h : a.On S) (k : a.On T) : a.On (S ∩ T) := GaussianFoundations.On.inter h k

theorem perm (h : a.On S) (g : Equiv.Perm Site) : (g • a).On (g '' S) := by simpa [Bop.On] using GaussianFoundations.On.image h g

theorem congr (h : a.On S) {g g' : Equiv.Perm Site} (e : ∀ s ∈ S, g s = g' s) : g • a = g' • a :=
  ext (Lin.Map.graph_injective (by simpa using GaussianFoundations.On.congr h e))

theorem fixed (h : a.On S) {g : Equiv.Perm Site} (e : ∀ s ∈ S, g s = s) : g • a = a := (h.congr (g' := 1) e).trans (one_smul ..)

theorem exists_countable (h : a.On S) : ∃ T ⊆ S, T.Countable ∧ a.On T := GaussianFoundations.On.exists_countable h

theorem of_near (h : ∀ ε > 0, ∃ b : Bop K, b.On S ∧ (a - b).rank ≤ ε) : a.On S := (On.closed S _).closure_subset <| Metric.mem_closure_iff.2 fun ε p =>
  let ⟨b, o, l⟩ := h (ε / 3) (by positivity)
  ⟨_, o, by linarith [dist_graph a b]⟩

theorem commute (h : a.On S) (k : b.On T) (d : Disjoint S T) : Commute a b := ext (Lin.Map.ext fun x => by simpa using apply_diag (GaussianFoundations.On.indep h k d) x)

theorem central (h : a.On ∅) (b : Bop K) : Commute a b := h.commute (on_univ _) (by simp)

theorem rank_mul (h : a.On S) (k : b.On T) (d : Disjoint S T) : (a * b).rank = a.rank * b.rank := by
  have k : GaussianFoundations.On T (val b).range := Class.HasMap.image k (Class.top _)
  rw [rank, range_mul, Adic.image_of_indep (GaussianFoundations.On.indep h k d)]; exact (GaussianFoundations.On.indep (Class.HasMap.image h (Class.top _)) k d).rk_inf

theorem of_mul_eq_one (h : a.On S) (e : a * b = 1) : b.On S := by
  obtain ⟨T, l, c, h⟩ := h.exists_countable
  refine ⟨T, l, c, fun g f => ?_⟩
  have : a * g • b = 1 := by rw [← h.fixed f, ← smul_mul', e, smul_one]
  rw [Hom.map_graph, ← val_perm, ← left_inv_eq_right_inv (mul_eq_one_comm.1 e) this]

end On

theorem exists_on (a : Bop K) : ∃ S : Set Site, S.Countable ∧ a.On S := GaussianFoundations.exists_on _

theorem exists_on_family [Countable α] (a : α → Bop K) : ∃ S : Set Site, S.Countable ∧ ∀ j, (a j).On S := GaussianFoundations.exists_on_family fun j => (val (a j)).graph

theorem exists_perm_off {β : Type*} [Countable α] [Countable β] (c : S.Countable) (a : α → Bop K) (h : ∀ j, (a j).On Sᶜ) (b : β → Bop K) :
    ∃ g : Equiv.Perm Site, (∀ j, g • a j = a j) ∧ ∀ j, (g • b j).On Sᶜ := by
  obtain ⟨g, e, o⟩ := exists_perm_off_family c (X := fun j => (val (a j)).graph) h fun j => (val (b j)).graph
  exact ⟨g, fun j => ext (Lin.Map.graph_injective (by simpa using e j)), by simpa [Bop.On] using o⟩

@[simp] theorem lattice_zero : (0 : Bop K).lattice = ⊥ := by simp [lattice]

@[simp] theorem lattice_one : (1 : Bop K).lattice = ball 0 := by simp [lattice]

@[simp] theorem lattice_neg (a : Bop K) : (-a).lattice = a.lattice := by simp [lattice]

theorem lattice_mul (a b : Bop K) : (a * b).lattice = (val a).act b.lattice := by simp [lattice]

theorem lattice_add_le (a b : Bop K) : (a + b).lattice ≤ a.lattice ⊔ b.lattice := act_add_le (val a) (val b) _

theorem lattice_sum_le (s : Finset α) (a : α → Bop K) : (∑ j ∈ s, a j).lattice ≤ s.sup fun j => (a j).lattice :=
  Finset.sum_induction a (·.lattice ≤ _) (fun a b h k => (lattice_add_le a b).trans (sup_le h k)) (by simp) fun _ => Finset.le_sup (f := fun j => (a j).lattice)

@[simp] theorem lattice_perm (g : Equiv.Perm Site) (a : Bop K) : (g • a).lattice = move g a.lattice := by simp [lattice, move_act]

@[simp] theorem span_lattice (a : Bop K) : span a.lattice = (val a).range := by simp [lattice]

theorem lattice_within (a : Bop K) : a.lattice ≲ ball 0 := within_ball_iff.2 a.exists_divisible

theorem act_within (a : Bop K) {M : K.Mod Unit} (w : M ≲ ball 0 := by within) : (val a).act M ≲ ball 0 := (w.act _).trans a.lattice_within

theorem On.lattice (h : a.On S) : Lies S a.lattice := Lies.act (lies_ball ..) h

variable (K) in
def power (t : ℝ) : (Bop K)ˣ where
  val := mk (scalarMap t) ⟨t, by simp [Divisible]⟩
  inv := mk ((scalarMap t).inv (scalarMap_bijective t)) ⟨-t, by
    rw [Divisible, ← act_le_act_iff (scalarMap_bijective t).1, ← act_comp]; simp⟩
  val_inv := ext (Lin.Map.comp_inv ..)
  inv_val := ext (Lin.Map.inv_comp ..)

@[simp] theorem val_power (t : ℝ) : val (power K t).1 = scalarMap t := rfl

@[simp] theorem on_power (S t) : (power K t).1.On S := by simp [Bop.On]

variable [Datum]

theorem norm_le_one_iff : ‖a‖ ≤ 1 ↔ a.lattice ≤ ball 0 := by simpa [Divisible, lattice] using norm_le_iff (a := a) (t := 0)

@[simp] theorem norm_power (t : ℝ) : ‖(power K t).1‖ = (ℓ : ℝ) ^ (-t) := by
  have h : ‖(power K t).1‖ ≤ (ℓ : ℝ) ^ (-t) := norm_le_iff.2 (by simp [Divisible])
  have k : ‖(power K t)⁻¹.1‖ ≤ (ℓ : ℝ) ^ (- -t) := norm_le_iff.2 (by
    rw [Divisible, ← act_le_act_iff (scalarMap_bijective t).1, ← act_mul, ← val_power, ← map_mul]; simp)
  have := norm_mul_le_of_le (le_refl ‖(power K t).1‖) k
  rw [Units.mul_inv, norm_one, Real.rpow_neg (by simp) (-t), le_mul_inv_iff₀ (Real.rpow_pos_of_pos (one_pos.trans one_lt) _)] at this
  linarith

theorem norm_le_of_lattice_le (h : a.lattice ≤ b.lattice) : ‖a‖ ≤ ‖b‖ := norm_le_of_forall (norm_nonneg _) fun _ l => h.trans (norm_le_iff.1 l.le)

theorem On.norm_mul (h : a.On S) (k : b.On T) (d : Disjoint S T) : ‖a * b‖ = ‖a‖ * ‖b‖ := by
  have key (a : Bop K) (s : ℝ) : 0 < (Prevaluation.of K).r s (val a) ↔ (ℓ : ℝ) ^ (-s) < ‖a‖ := by
    refine lt_iff_lt_of_le_iff_le (pol_le_iff.trans ?_)
    rw [norm_le_iff, Divisible, act_le_iff, act_le_iff]
    simp only [SetLike.le_def, mem_preact, Reduction.ValuationRanks.Valuations.smul_def,
      Reduction.ValuationRanks.Valuations.diag_unit, Hom.onMap_comp, Lin.Map.comp_apply]
    exact forall₂_congr fun x _ => (Prevaluation.OfValued.inv_mem (K := K) s 0 _).trans (by rw [add_zero])
  refine (norm_mul_le a b).antisymm (mul_le_of_forall_lt_of_nonneg (norm_nonneg _) (norm_nonneg _) fun x p l y p' l' => ?_)
  obtain rfl | p := p.eq_or_lt; · simp
  obtain rfl | p' := p'.eq_or_lt; · simp
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro (exists_rpow p) (exists_rpow p')
  rw [← Real.rpow_add (one_pos.trans one_lt), ← neg_add]
  refine ((key ..).1 ((mul_pos ((key ..).2 l') ((key ..).2 l)).trans_le ?_)).le
  simpa [Lin.Map.mul_eq_comp] using (Prevaluation.of K).le_r_tens (GaussianFoundations.On.indep k h d.symm) t s

theorem On.act_diag_le (h : a.On S) {M : K.Mod ι} (m : Lies Sᶜ M) (l : ‖a‖ ≤ (ℓ : ℝ) ^ (-t)) : (diag ι (val a)).act M ≤ twist t M := by
  obtain ⟨T, s, c, h⟩ := h.exists_countable
  obtain ⟨U, s', c', m⟩ := Lies.exists_countable m
  obtain ⟨R, i, rfl⟩ : ∃ R : K.Sub (ι ⊕ ι), Indep R (val a).graph ∧ (ValuedField.sub R).relImage (ball 0) = M := by
    obtain ⟨R, e⟩ := exists_image M
    obtain ⟨g, V, f, -, -, d, o⟩ := exists_perm_fresh c' c R
    exact ⟨Sited.perm g R, GaussianFoundations.On.indep o h (by sites), by rw [← Lies.fixed m f, ← e]; simp [move_sub]⟩
  have k : (diag _ (val a)).act (ValuedField.sub R) ≤ ValuedField.sub R := by
    rw [act_sub, sub_le_sub_iff_le, Lin.Map.image_le_iff]; exact fun _ m => Lin.Map.mem_preimage.2 (diag_mem i m)
  refine act_le_iff.2 fun y m => ?_
  obtain ⟨x, b, r⟩ := mem_relImage.1 m
  rw [mem_preact, Hom.map_relImage, twist_sub, twist_ball, add_zero, mem_relImage]
  refine ⟨diag _ (ValuedField.sub.onMap (val a)) x, mem_ball_iff.2 fun j => ?_, ?_⟩
  · simpa only [diag_apply] using (mem_preact _).1 (act_le_iff.1 (norm_le_iff.1 l) (mem_ball_iff.1 b j))
  · convert (mem_preact _).1 (act_le_iff.1 k r) using 0
    simp only [Lin.Sub.Rel, Reduction.ValuationRanks.Valuations.onMap_diag, diag_apply]; congr! with j; cases j <;> rfl

theorem On.act_le (h : a.On S) {M : K.Mod Unit} (m : Lies Sᶜ M) (l : ‖a‖ ≤ 1) : (val a).act M ≤ M := by simpa using h.act_diag_le (t := 0) m (by simpa)

theorem lattice_le_sup_ball (l : ‖a - b‖ ≤ (ℓ : ℝ) ^ (-t)) : a.lattice ≤ b.lattice ⊔ ball t := by
  simpa using (lattice_add_le b (a - b)).trans (sup_le_sup_left (norm_le_iff.1 l) _)

theorem exists_of_mem_closure {s : Set (Bop K)} (m : a ∈ closure s) (t : ℝ) : ∃ b ∈ s, a.lattice ≤ b.lattice ⊔ ball t :=
  (Metric.mem_closure_iff.1 m _ (Real.rpow_pos_of_pos (one_pos.trans one_lt) (-t))).imp fun b h => ⟨h.1, lattice_le_sup_ball (dist_eq_norm a b ▸ h.2.le)⟩

instance : IsIsometricSMul (Equiv.Perm Site) (Bop K) := ⟨fun g => .of_dist_eq fun a b => by simp [dist_eq_norm, ← smul_sub]⟩

theorem isClosed_on (S) : IsClosed {a : Bop K | a.On S} := IsSeqClosed.isClosed fun x a h l => by
  choose T s c h using fun n => On.exists_countable (h n)
  refine ⟨⋃ n, T n, Set.iUnion_subset s, Set.countable_iUnion c, fun g f => ?_⟩
  rw [Hom.map_graph, ← val_perm, tendsto_nhds_unique ((l.const_smul g).congr fun n => (h n).fixed fun s m => f s (Set.mem_iUnion_of_mem n m)) l]

theorem isClosed_rank_le (r : ℝ) : IsClosed {a : Bop K | a.rank ≤ r} := isClosed_of_closure_subset fun a m => by
  refine le_of_tendsto' (span_lattice a ▸ tendsto_lead_atTop a.lattice) fun t => ?_
  obtain ⟨b, h, l⟩ := exists_of_mem_closure m (t + 1)
  grw [lead_le_of_le_sup_ball l (lt_add_one t), rk_lead_le, span_lattice]; exact h

theorem isClosed_lattice_le (M : K.Mod Unit) : IsClosed {a : Bop K | a.lattice ≤ M} := isClosed_of_closure_subset fun a m =>
  le_of_forall_le_sup_ball (fun t => let ⟨_, h, l⟩ := exists_of_mem_closure m t; l.trans (sup_le_sup_right h _)) a.lattice_within

end SteinbergRankThree.Bop
