import Gln.Reciprocity.FontaineMazur.BaseCurve.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact
import Gln.Reciprocity.FontaineMazur.WeilPairing.PrimeTerms

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.BaseCurve

open Weil Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {S : (ℝ → ℝ) → E.Sub} {B B' M : ℝ → ℝ} {x m m' : ℝ} {δ δ' ϖ ϖ' : Λ}
  {p : ℕ}

structure IsSlab (x η : ℝ) (ψ : ℝ → ℝ) : Prop where
  isDivisor : IsDivisor ψ
  le : ∀ u, ψ u ≤ η
  near : ∀ u, 0 < ψ u → dist u x ≤ η

def Forces (S : (ℝ → ℝ) → E.Sub) (M B : ℝ → ℝ) (x : ℝ) (δ : Λ) : Prop :=
  ∀ᶠ η in 𝓝[>] 0, ∀ L ψ, IsDivisor L → IsSlab x η ψ → L + ψ ≤ M → (S (L + B)).red δ ≤ (S (L + ψ)).red δ

def Reach (S : (ℝ → ℝ) → E.Sub) (ϖ : Λ) (M B : ℝ → ℝ) (x m : ℝ) : Prop :=
  ∀ m' < m, ∃ (δ : Λ) (C : ℝ), 0 ≤ C ∧ 0 ≤ δ ∧ δ ≤ C • ϖ ∧ m' < size δ ∧ Forces S M B x δ

theorem Forces.zero : Forces S M B x 0 := .of_forall fun _ _ _ _ _ _ => by simp

theorem Forces.mono (h : Forces S M B x δ) (roch : RochBelow S (M + B')) (hB : IsDivisor B)
    (hB' : IsDivisor B') (le : B ≤ B') : Forces S M B' x δ := by
  filter_upwards [h] with η h L ψ hL hψ l
  exact (Sub.red_mono (roch.anti (hL.add hB) (hL.add hB') (by gcongr)
    (add_le_add (hψ.1.le_add_right.trans l) le_rfl)) _).trans (h L ψ hL hψ l)

theorem Forces.sup (h : Forces S M B x δ) (h' : Forces S M B x δ') : Forces S M B x (δ ⊔ δ') := by
  filter_upwards [h, h'] with η h h' L ψ hL hψ l
  exact Sub.red_le_depth_sup (h L ψ hL hψ l) (h' L ψ hL hψ l)

theorem Forces.add (h : Forces S M B x δ) (h' : Forces S (M + B) B' x δ') (roch : RochBelow S (M + B + B'))
    (hB : IsDivisor B) (hB' : IsDivisor B') (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') : Forces S M (B + B') x (δ + δ') := by
  filter_upwards [h, h'] with η h h' L ψ hL hψ l
  have lM : L ≤ M := hψ.1.le_add_right.trans l
  have l' : L + B + ψ ≤ M + B := by rw [add_right_comm]; gcongr
  have hLB := hL.add hB
  rw [← add_assoc]
  refine Sub.red_le_add_of_inf hδ hδ' (roch.anti hLB (hLB.add hB') hB'.le_add_right (by gcongr))
    (h L ψ hL hψ l) ((h' _ ψ hLB hψ l').trans (Sub.red_mono (le_inf ?_ ?_) _))
  · exact roch.anti hLB (hLB.add hψ.1) hψ.1.le_add_right (l'.trans hB'.le_add_right)
  · exact roch.anti (hL.add hψ.1) (hLB.add hψ.1) (add_le_add hB.le_add_right le_rfl) (l'.trans hB'.le_add_right)

namespace Reach

theorem zero : Reach S ϖ M B x 0 := fun _ h => ⟨0, 0, le_rfl, le_rfl, by simp, by simpa, .zero⟩

theorem of_le (h : Reach S ϖ M B x m) (le : m' ≤ m) : Reach S ϖ M B x m' := fun _ lt => h _ (lt.trans_le le)

theorem of_tendsto {f : ℕ → ℝ} (lim : Tendsto f atTop (𝓝 m)) (h : ∀ n, Reach S ϖ M B x (f n)) :
    Reach S ϖ M B x m := fun _ lt =>
  let ⟨n, hn⟩ := (lim.eventually_const_lt lt).exists
  h n _ hn

theorem mono (h : Reach S ϖ M B x m) (roch : RochBelow S (M + B')) (hB : IsDivisor B)
    (hB' : IsDivisor B') (le : B ≤ B') : Reach S ϖ M B' x m := fun _ lt =>
  let ⟨δ, C, h₁, h₂, h₃, h₄, h₅⟩ := h _ lt
  ⟨δ, C, h₁, h₂, h₃, h₄, h₅.mono roch hB hB' le⟩

theorem add (h : Reach S ϖ M B x m) (h' : Reach S ϖ (M + B) B' x m') (roch : RochBelow S (M + B + B'))
    (hB : IsDivisor B) (hB' : IsDivisor B') : Reach S ϖ M (B + B') x (m + m') := fun a lt => by
  obtain ⟨δ, C, hC, hδ, le, sz, f⟩ := h (m - (m + m' - a) / 2) (by linarith)
  obtain ⟨δ', C', hC', hδ', le', sz', f'⟩ := h' (m' - (m + m' - a) / 2) (by linarith)
  exact ⟨δ + δ', C + C', by positivity, add_nonneg hδ hδ', by rw [add_smul]; gcongr,
    by rw [size_add]; linarith, f.add f' roch hB hB' hδ hδ'⟩

theorem union (h : Reach S ϖ M B x m) (h' : Reach S ϖ' M B x m') (apart : ϖ ⊓ ϖ' = 0) :
    Reach S (ϖ + ϖ') M B x (m + m') := fun a lt => by
  obtain ⟨δ, C, hC, hδ, le, sz, f⟩ := h (m - (m + m' - a) / 2) (by linarith)
  obtain ⟨δ', C', hC', hδ', le', sz', f'⟩ := h' (m' - (m + m' - a) / 2) (by linarith)
  have := Depth.inf_eq_zero_of_le (Depth.smul_inf_smul_eq_zero apart hC hC') hδ hδ' le le'
  refine ⟨δ + δ', C + C', by positivity, add_nonneg hδ hδ', ?_, by rw [size_add]; linarith,
    Depth.sup_eq_add this ▸ f.sup f'⟩
  rw [smul_add]
  exact add_le_add (le.trans (smul_le_smul_of_nonneg_right (by linarith) (Depth.nonneg_left apart)))
    (le'.trans (smul_le_smul_of_nonneg_right (by linarith) (Depth.nonneg_right apart)))

theorem sum {s : Finset ℕ} {d : ℕ → Λ} {f : ℕ → ℝ} (apart : Depth.Apart s d)
    (h : ∀ p ∈ s, Reach S (d p) M B x (f p)) : Reach S (∑ p ∈ s, d p) M B x (∑ p ∈ s, f p) := by
  induction s using Finset.induction with
  | empty => exact zero
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp]
    exact (h p (by simp)).union (ih (apart.subset (by simp)) fun q hq => h q (by simp [hq]))
      (apart.inf_sum (by simp) (by simp) hp)

end Reach

theorem unit_depth_pos (P : PrimeDepths Λ) (hp : p.Prime) {b : ℝ} (hb : 0 < b) : 0 < b • P p :=
  Depth.pos_of_size_pos (smul_nonneg hb.le (P.nonneg p)) (by rw [size_smul]; exact mul_pos hb (size_pos (P.pos hp)))

namespace FermatBelow

theorem reach (h : FermatBelow ϖ p S (M + B)) (pos : 0 < ϖ) (hB : IsDivisor B) {j : ℤ} (hj : j ≠ 0)
    (cont : ContinuousAt B (x + j * log p)) :
    Reach S ϖ M B x (size ϖ * (min (exp x) (exp (x + j * log p)) * B (x + j * log p))) := fun m lt => by
  rcases lt_or_ge m 0 with neg | nonneg
  · exact Reach.zero m neg
  have sz := size_pos pos
  obtain ⟨δ, h₁, h₂⟩ := exists_between ((div_lt_iff₀' sz).2 lt)
  have hδ : 0 < δ := lt_of_le_of_lt (by positivity) h₁
  refine ⟨δ • ϖ, δ, hδ.le, smul_nonneg hδ.le pos.le, le_rfl, by rwa [size_smul, ← div_lt_iff₀ sz], ?_⟩
  have c : ContinuousAt (fun u => B (u + j * log p) - δ / min (exp u) (exp (u + j * log p))) x :=
    (cont.comp (f := fun u => u + j * log p) (by fun_prop)).sub
      (continuousAt_const.div (by fun_prop) (by positivity))
  obtain ⟨v, hv, lt⟩ := exists_between (sub_pos.2 ((div_lt_iff₀' (by positivity)).2 h₂))
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.1 (c.eventually_const_lt lt)
  filter_upwards [Ioo_mem_nhdsGT hv, Ioo_mem_nhdsGT hr] with η ηv ηr L ψ hL hψ l
  refine h hL hB hψ.1 (add_le_add (hψ.1.le_add_right.trans l) le_rfl) (l.trans hB.le_add_right) hj hδ fun u hu => ?_
  linarith [near ((hψ.near u hu).trans_lt ηr.2), hψ.le u, ηv.2]

theorem reach_sum {κ : Type} {j : κ → ℤ} (inj : j.Injective) (ne : ∀ k, j k ≠ 0) (hp : p.Prime) (pos : 0 < ϖ)
    (s : Finset κ) (h : FermatBelow ϖ p S (M + B)) (roch : RochBelow S (M + B)) (hB : IsDivisor B)
    (cont : ∀ k ∈ s, ContinuousAt B (x + j k * log p)) :
    Reach S ϖ M B x (∑ k ∈ s, size ϖ * (min (exp x) (exp (x + j k * log p)) * B (x + j k * log p))) := by
  classical
  have lp : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  induction s using Finset.induction generalizing M B with
  | empty => exact .zero
  | insert k s hk ih =>
    set U := Metric.closedBall (x + j k * log p) (log p / 2)
    have hU : IsClosed U := Metric.isClosed_closedBall
    have h₁ := hB.indicator hU.measurableSet
    have h₂ := hB.indicator hU.measurableSet.compl
    have e₁ : U.indicator B =ᶠ[𝓝 (x + j k * log p)] B :=
      eventually_of_mem (Metric.closedBall_mem_nhds _ (half_pos lp)) fun _ hu => indicator_of_mem hu _
    have e₂ : ∀ i ∈ s, Uᶜ.indicator B =ᶠ[𝓝 (x + j i * log p)] B := fun i hi => by
      refine eventually_of_mem (hU.compl_mem_nhds ?_) fun _ hu => indicator_of_mem hu _
      have : (1 : ℝ) ≤ |(j i : ℝ) - j k| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (inj.ne (ne_of_mem_of_not_mem hi hk)))
      rw [Metric.mem_closedBall, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos lp]
      nlinarith
    rw [← indicator_self_add_compl U B, ← add_assoc] at h roch
    have := ((h.mono h₂.le_add_right).reach pos h₁ (ne k) ((cont k (by simp)).congr e₁.symm)).add
      (ih h roch h₂ fun i hi => (cont i (by simp [hi])).congr (e₂ i hi).symm) roch h₁ h₂
    rw [indicator_self_add_compl] at this
    refine this.of_le (le_of_eq ?_)
    rw [Finset.sum_insert hk, e₁.eq_of_nhds]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [(e₂ i hi).eq_of_nhds])

theorem reach_primeTerm {P : PrimeDepths Λ} {b : ℝ} (h : FermatBelow (b • P p) p S (M + B)) (hp : p.Prime)
    (hb : 0 < b) (roch : RochBelow S (M + B)) (hB : Regular B) (h0 : 0 ≤ B) (cont : Continuous B) :
    Reach S (b • P p) M B x (b * primeTerm p B x) := by
  refine .of_tendsto (((hB.summable_primeTerm hp.two_le x).hasSum.tendsto_sum_nat.const_mul _).const_mul b) fun n => ?_
  have inj : (Sum.elim (fun i : ℕ => (i + 1 : ℤ)) fun i : ℕ => -(i + 1 : ℤ)).Injective := by
    rintro (i | i) (k | k) <;> simp <;> omega
  refine (reach_sum inj (by rintro (i | i) <;> simp <;> omega) hp (unit_depth_pos P hp hb)
    ((Finset.range n).disjSum (.range n)) h roch (.of_regular hB h0) fun _ _ => cont.continuousAt).of_le (le_of_eq ?_)
  rw [Finset.sum_disjSum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have l : 0 ≤ (i + 1) * log p := by positivity
  have e : exp ((i + 1) * log p) = (p : ℝ) ^ (i + 1) := by
    rw [← Nat.cast_succ, exp_nat_mul, exp_log (by exact_mod_cast hp.pos)]
  simp only [Sum.elim_inl, Sum.elim_inr, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_mul,
    ← sub_eq_add_neg, size_smul, P.size_eq hp]
  rw [min_eq_left (exp_le_exp.2 (by linarith)), min_eq_right (exp_le_exp.2 (by linarith)), exp_sub, e]
  ring

end FermatBelow

theorem slab_induction {Good : (ℝ → ℝ) → Prop} {K : Set ℝ} (hK : IsCompact K) (zero : Good 0)
    (add : ∀ ψ ψ', IsDivisor ψ → IsDivisor ψ' → Good ψ → Good ψ' → Good (ψ + ψ'))
    (slab : ∀ x ∈ K, ∃ η > 0, ∀ ψ, IsSlab x η ψ → Good ψ) {A : ℝ → ℝ} (hA : IsDivisor A) {C : ℝ}
    (hC : ∀ u, A u ≤ C) : Good (K.indicator A) := by
  have ind : ∀ {ψ : ℝ → ℝ} (V : Set ℝ), IsDivisor ψ → (∀ u, ψ u ≤ C) → ∀ u, V.indicator ψ u ≤ C :=
    fun V hψ le u => (indicator_le_self' (fun u _ => hψ.apply_nonneg u) u).trans (le u)
  obtain ⟨V, -, sub, h⟩ : ∃ V, MeasurableSet V ∧ K ⊆ V ∧
      ∀ ψ, IsDivisor ψ → (∀ u, ψ u ≤ C) → ψ.support ⊆ V → Good ψ := by
    refine hK.induction_on ⟨∅, .empty, le_rfl, fun ψ _ _ h => ?_⟩ (fun _ _ le ⟨V, hV, sub, h⟩ => ⟨V, hV, le.trans sub, h⟩)
      (fun _ _ ⟨V, hV, sub, h⟩ ⟨V', hV', sub', h'⟩ => ⟨V ∪ V', hV.union hV', union_subset_union sub sub', ?_⟩) fun x hx => ?_
    · rwa [Function.support_eq_empty_iff.1 (subset_empty_iff.1 h)]
    · intro ψ hψ le supp
      rw [← indicator_self_add_compl V ψ]
      refine add _ _ (hψ.indicator hV) (hψ.indicator hV.compl)
        (h _ (hψ.indicator hV) (ind _ hψ le) support_indicator_subset) (h' _ (hψ.indicator hV.compl) (ind _ hψ le) ?_)
      rw [support_indicator]
      exact fun u hu => (supp hu.2).resolve_left hu.1
    obtain ⟨η, hη, h⟩ := slab x hx
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hη), _, measurableSet_closedBall, le_rfl,
      fun ψ hψ le supp => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (C / η) 0)
    rw [max_lt_iff, div_lt_iff₀ hη] at hn
    have thin := hψ.smul (inv_pos.2 hn.2).le
    have one := h _ ⟨thin, fun u => (inv_mul_le_iff₀ hn.2).2 ((le u).trans hn.1.le),
      fun u hu => supp (right_ne_zero_of_mul hu.ne')⟩
    have : ∀ k : ℕ, Good ((k : ℝ) • (n : ℝ)⁻¹ • ψ) := fun k => by
      induction k with
      | zero => simpa
      | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact add _ _ (thin.smul k.cast_nonneg) thin ih one
    simpa only [smul_inv_smul₀ hn.2.ne'] using this n
  exact h _ (hA.indicator hK.measurableSet) (ind _ hA hC) (support_indicator_subset.trans sub)

end FontaineMazurTheory.BaseCurve
