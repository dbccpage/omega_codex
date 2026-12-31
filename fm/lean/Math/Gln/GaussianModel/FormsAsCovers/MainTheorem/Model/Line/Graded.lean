import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.RationalFunctions
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Perfect

noncomputable section
namespace FormsAsCovers.Summit.Line
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open Near.Line (steps)
open scoped Pointwise

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {Λ c r μ δ : ℝ} {A B : Set F} {S : Finset ℚ} {T T' : Set ℚ} {N : ℚ → Set F}

theorem le_Rk [Serves K F] {I : Submodule Kᵐᵒᵖ F} (f : A.Finite) (p : 0 ≤ Λ) (h : ∀ b ∈ I, ‖b‖ ≤ r) : .ofReal (Λ * (excess K Λ A ∅ - r)) ≤ Rk (span Kᵐᵒᵖ A) I := by
  obtain rfl | p := p.eq_or_lt
  · simp
  have fin := Rk_ne_top (Submodule.fg_span (R := Kᵐᵒᵖ) f)
  refine ENNReal.le_of_forall_pos_le_add fun ε z _ => ?_
  obtain ⟨_, sub, ⟨Z, rfl⟩, l⟩ := Rk.exists_fg_near (X := span Kᵐᵒᵖ A ⊓ I) (Y := ⊥) (ne_top_of_le_ne_top (fin _) (Rk.mono_left inf_le_left)) (ENNReal.coe_ne_zero.2 z.ne')
  obtain ⟨y, m, d⟩ := exists_sample K Z.finite_toSet
  have k : Rk (span Kᵐᵒᵖ A) (ideal K y) ≤ Rk (span Kᵐᵒᵖ A) I + ε :=
    (Rk.triangle _ (_ ⊓ I) _).trans (add_le_add (Rk.self_inf ..).le (le_trans (Rk.anti_right (by simpa [span_le] using! d)) l.le))
  have := excess_le (K := K) (Λ := Λ) (S := A) (T := ∅) (y := y) (r := (Rk (span Kᵐᵒᵖ A) (ideal K y)).toReal / Λ) (by positivity) (by simp [mul_div_cancel₀ _ p.ne', fin])
  exact k.trans' (ENNReal.ofReal_le_of_le_toReal ((le_div_iff₀' p).1 (by linarith [h y (sub m).2])))

namespace Rational
variable [Algebra ℚ K] (R : Rational K F ℚ)

@[simps] def term (t : ℚ) : F →ₗ[Kᵐᵒᵖ] R.G := ⟨⟨(R.x t * emb F R.G ·), by simp [mul_add]⟩, fun a s => by simp [mul_assoc, R.const]⟩

def graded (T : Set ℚ) (N : ℚ → Set F) : Set R.G := ⋃ t ∈ T, R.term t '' N t

theorem mem_graded {z} : z ∈ R.graded T N ↔ ∃ t ∈ T, ∃ s ∈ N t, R.x t * emb F R.G s = z := by simp [graded]

theorem graded_mono (l : T ⊆ T') : R.graded T N ⊆ R.graded T' N := biUnion_subset_biUnion_left l

theorem graded_const : (R.graded T fun _ => A) = R.x '' T * emb F R.G '' A := by ext; simp [mem_graded, Set.mem_mul]

theorem finite_graded (f : ∀ t, (N t).Finite) : (R.graded S N).Finite := S.finite_toSet.biUnion fun t _ => (f t).image _

theorem span_graded : span Kᵐᵒᵖ (R.graded S N) = S.sup fun t => (span Kᵐᵒᵖ (N t)).map (R.term t) := by
  simp only [graded, Submodule.span_iUnion, Submodule.span_image, Finset.sup_eq_iSup]; rfl

@[simp] theorem ev_x (t) : ev (R.x t) = R.x t := let ⟨_, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even (R.x t); e.trans (R.fixed ..)

@[simp] theorem auxMap_x (t) : od (R.x t) = R.x t := let ⟨_, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd (R.x t); e.trans (R.fixed ..)

theorem od_image_graded : od '' R.graded T N = R.graded T (od '' N ·) := by simp [graded, image_iUnion, image_image]

theorem tens_graded : tens (R.graded T fun _ => A) (R.graded T' fun _ => B) ⊆ R.graded (T + T') fun _ => tens A B := by
  simp only [tens_subset, mem_graded]
  rintro _ ⟨t, i, a, j, rfl⟩ _ ⟨s, k, b, l, rfl⟩
  exact ⟨_, add_mem_add i k, _, mul_mem_tens j l, by simpa [AddChar.map_add_eq_mul] using (R.commute ..).mul_mul_mul_comm ..⟩

theorem excess_graded (p : 0 ≤ Λ) (l : S.card ≤ c) : excess K (Λ * c) (R.graded S fun _ => A) (R.graded S fun _ => B) ≤ excess K Λ A B :=
  le_excess fun y r z h => (emb F R.G).rank_map y ▸ excess_le z <| by
    grw [R.span_graded, Rk.finsetSup_le, Finset.sum_le_card_nsmul _ _ _ fun t m => (Rk.map_left ..).trans_le (h.trans' (Rk.anti_right ?_)), ← ENNReal.ofReal_nsmul, ← l]
    · exact ENNReal.ofReal_le_ofReal (by simp; linarith)
    exact sup_le (span_le.2 fun s n => Submodule.mem_sup_left (subset_span (R.mem_graded.2 ⟨t, m, s, n, rfl⟩))) fun s n =>
      Submodule.mem_sup_right (show _ ∣ _ * _ from R.commute t _ ▸ (map_dvd _ n).mul_right _)

variable [Serves K F]

theorem sum_le_Rk {w : ℚ → ℝ} (p : ∀ t, 0 ≤ w t) (f : ∀ t, (N t).Finite) (y : R.G) :
    .ofReal (∑ t ∈ S, w t * (excess K (w t) (N t) ∅ - ‖y‖)) ≤ Rk (span Kᵐᵒᵖ (R.graded S N)) (ideal K y) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert t S lt ih =>
    rw [Finset.sum_insert fun m => (lt t m).false, span_graded, Finset.sup_insert, ← span_graded, sup_comm, Rk.sup_left, add_comm, Rk.map_left]
    refine ENNReal.ofReal_add_le.trans (add_le_add ih (le_Rk (f t) (p t) fun b m => ?_))
    obtain ⟨z, m, _, ⟨v, rfl⟩, e⟩ := Submodule.mem_sup.1 m
    refine (R.isFree.leads R.commute (.id ℚ) t b (-z) (neg_mem ?_)).trans (by rw [← term_apply, ← e, add_neg_cancel_comm]; exact rank_mul_le_left ..)
    refine Submodule.span_induction (fun _ m => ?_) (zero_mem _) (fun _ _ _ _ => add_mem) (fun a _ _ m => ?_) m
    · obtain ⟨s, i, a, -, rfl⟩ := R.mem_graded.1 m
      exact Submodule.smul_mem _ (op a) (subset_span (mem_image_of_mem R.x (lt s i)))
    · simpa [R.const] using Submodule.smul_mem _ (op (emb K F a.unop)) m

theorem le_excess_graded (f : A.Finite) (p : 0 < Λ) (n : 0 < S.card) : excess K Λ A ∅ ≤ excess K (Λ * S.card) (R.graded S fun _ => A) ∅ := le_excess fun y r z h => by
  rw [Submodule.span_empty, bot_sup_eq] at h
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((R.sum_le_Rk (fun _ => p.le) (fun _ => f) y).trans h)
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact le_of_mul_le_mul_left (a := Λ * S.card) (by linarith) (by positivity)

theorem isStable_graded {κ : ℕ → ℕ} {N : ℚ → ℕ → Set F} {v : ℚ → ℝ} (pos : ∀ i, 0 < κ i) (p : ∀ t, 0 ≤ v t) (f : ∀ t i, (N t i).Finite)
    (h : ∀ t ∈ S, IsStable K late κ (N t) (v t)) : IsStable K late κ (fun i => R.graded S (N · i)) (∑ t ∈ S, v t) := fun Λ q => by
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩
  · have : Tendsto (fun i => ∑ t ∈ S, v t * excess K (κ i * v t) (N t i) ∅) late (𝓝 (∑ t ∈ S, v t)) := tendsto_finsetSum _ fun t m =>
      (p t).eq_or_lt.elim (fun e => by simp [← e]) fun z => by simpa [z.ne'] using (h t m _ z).const_mul (v t)
    filter_upwards [(this.div_const Λ).eventually_const_lt (sub_lt_self _ (sub_pos.2 l))] with i k
    refine lt_of_lt_of_le (b := min 1 ((∑ t ∈ S, v t) / Λ) + (∑ t ∈ S, v t * excess K (κ i * v t) (N t i) ∅) / Λ - (∑ t ∈ S, v t) / Λ) (by linarith) (le_excess fun y r z h => ?_)
    rw [Submodule.span_empty, bot_sup_eq] at h
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((R.sum_le_Rk (fun t => mul_nonneg (κ i).cast_nonneg (p t)) (f · i) y).trans h)
    simp only [mul_assoc, ← Finset.mul_sum, mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.2 (pos i))] at this
    simp only [← div_le_iff₀' q, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div, mul_div_right_comm] at this
    nlinarith [min_le_left 1 ((∑ t ∈ S, v t) / Λ), min_le_right 1 ((∑ t ∈ S, v t) / Λ), rank_le_one y, norm_nonneg y]
  obtain l | l := min_lt_iff.1 l
  · exact .of_forall fun _ => excess_le_one.trans_lt l
  filter_upwards [(tendsto_finsetSum S fun t m => h t m Λ q).eventually_lt_const (u := a) (by grw [min_le_right, ← Finset.sum_div]; exact l)] with i k
  refine k.trans_le' ((excess_biUnion ..).trans (Finset.sum_le_sum fun t _ => ?_))
  simpa [graded] using R.excess_graded (S := {t}) (A := N t i) (B := ∅) (mul_nonneg (κ i).cast_nonneg q.le) le_rfl

def toVariable : Near.Line.Variable K R.G := ⟨R.x, R.fixed, fun S y => le_trans (by simpa using R.isFree S 1 y) <| add_le_add_left
  (Rk_image_le (emb K F).toRingHom (.id R.G) (by simp [R.const]) (R.x '' S) (Y := ideal K y) (Y' := ideal F y) fun _ => id) _⟩

theorem exists_ray {e m n : ℕ} (V : Ray K F e μ δ) (p : 0 < μ) (q : 0 < m) (z : 0 < n) :
    ∃ W : Ray K R.G (e + 2) (μ * (n / 2)) δ, W.prod ⊆ R.graded (steps m 0 (2 * n)) fun _ => V.prod := by
  obtain ⟨U, sub⟩ := R.toVariable.exists_ray q z one_half_pos
  have this k : ∃ S : Finset ℚ, R.x '' S = U.V k := by
    obtain ⟨S, l, e⟩ := subset_image_iff.1 ((U.subset_prod (List.nodup_singleton k)).trans sub)
    exact ⟨((toFinite _).subset l).toFinset, by simpa using! e⟩
  choose S eq using this
  refine ⟨⟨fun k => U.V k * emb F R.G '' V.V k, fun k => ⟨1, U.one_mem k, _, ⟨1, V.one_mem k, rfl⟩, by simp⟩, fun k => (U.finite k).mul ((V.finite k).image _),
    (U.trivial.union V.trivial).subset fun k h => not_and_or.1 fun e => h (by simp [e, singleton_one]), fun k l n => ?_, fun {l k} h => (V.rich h).trans ?_⟩, ?_⟩
  · simp only [← eq]
    rintro _ ⟨_, ⟨t, -, rfl⟩, _, ⟨a, i, rfl⟩, rfl⟩ _ ⟨_, ⟨s, -, rfl⟩, _, ⟨b, j, rfl⟩, rfl⟩
    exact .mul (.of_fixed (R.fixed · t)) (Apart.mul (.of_fixed (R.fixed · s)) (Powers.apart_map _ (V.apart n a i b j)).symm).symm
  · have big : n / 2 ^ (2 * l) * (1 / 2) ≤ ((S (l, k)).card : ℝ) := (le_div_iff₀' (by positivity)).1 <| by
      have := (U.rich h).trans ((eq _ ▸ R.toVariable.excess_eq _ (by positivity)).trans_le (min_le_right ..))
      linarith [div_le_self (one_half_pos (α := ℝ)).le (one_le_pow₀ (n := l) one_le_two)]
    rw [← eq, ← graded_const]
    refine (R.le_excess_graded (V.finite _) (by positivity) (Nat.cast_pos.1 (big.trans_lt' (by positivity)))).trans (excess_mono ?_ le_rfl le_rfl)
    grw [← big, add_mul, pow_add]; exact le_of_eq (by ring)
  rintro s ⟨L, nodup, h⟩
  suffices (L.map fun k => U.V k * emb F R.G '' V.V k).prod = (L.map U.V).prod * emb F R.G '' (L.map V.V).prod from
    R.graded_const.ge (mul_subset_mul ((U.subset_prod nodup).trans sub) (image_mono (V.subset_prod nodup)) (this.le h))
  clear nodup h
  induction L with
  | nil => simp [singleton_one]
  | cons k L ih =>
    simp only [List.map_cons, List.prod_cons, ih, image_mul]
    refine Commute.mul_mul_mul_comm (.list_prod_right _ _ (List.forall_mem_map.2 fun j _ => eq j ▸ ?_)) ..
    exact Set.ext (by simp only [Set.mem_mul, exists_mem_image, (R.commute ..).eq]; grind)

end Rational
end FormsAsCovers.Summit.Line
