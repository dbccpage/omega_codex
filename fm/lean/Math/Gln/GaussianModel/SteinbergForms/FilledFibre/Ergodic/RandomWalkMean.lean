import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.JointLaws
import Gln.GaussianModel.RankTwo.Foundations.Weights.DominatedConvergence

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Shtuka)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ}

namespace Ergodic
variable {z : Shtuka Cl n} {R c : ℝ} {C : Set SL(n, ℚ_[ℓ])}

theorem entry_le {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, ‖a i j‖ ≤ c) (l : ‖z.entry‖ ≤ R) : ‖(a • z).entry‖ ≤ R ^ c⁻¹ := by
  have p := Real.rpow_nonneg ((norm_nonneg _).trans l) c⁻¹
  simp only [pi_norm_le_iff_of_nonneg p, Shtuka.entry_smul, Shtuka.site_apply]
  refine fun i j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun k _ => ?_
  by_cases o : a i k = 0; · simpa [o]
  have q := inv_nonneg.2 ((norm_nonneg _).trans (h i k))
  rw [Roots.norm_smul o]
  exact (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (Roots.norm_lt_one _).le q (inv_anti₀ (norm_pos_iff.2 o) (h i k))).trans
    (Real.rpow_le_rpow (norm_nonneg _) (((norm_le_pi_norm _ j).trans (norm_le_pi_norm z.entry k)).trans l) q)

theorem continuous_entry (i j) : Continuous fun s : SL(n, ℚ_[ℓ]) => s.1 i j := continuous_subtype_val.matrix_elem i j

theorem exists_entry_le (h : IsCompact C) (l : R < 1) : ∃ R' < 1, ∀ s ∈ C, ∀ z : Shtuka Cl n, ‖z.entry‖ ≤ R → ‖(s • z).entry‖ ≤ R' := by
  obtain ⟨c, p, k⟩ := (h.image (continuous_pi fun i => continuous_pi (continuous_entry i))).isBounded.exists_pos_norm_le
  exact ⟨_, Real.rpow_lt_one (le_max_right R 0) (max_lt l one_pos) (inv_pos.2 p), fun s m z l => entry_le (a := s.1)
    (fun i j => ((norm_le_pi_norm (s.1 i) j).trans (norm_le_pi_norm (fun i j => s.1 i j) i)).trans (k _ ⟨s, m, rfl⟩)) (le_max_of_le_left l)⟩

theorem eventually_dist (h : IsCompact C) (l : R < 1) (p : 0 < c) :
    ∀ᶠ u in 𝓝 (1 : SL(n, ℚ_[ℓ])), ∀ s ∈ C, ∀ z : Shtuka Cl n, ‖z.entry‖ ≤ R → dist ((s * u⁻¹) • z).entry (s • z).entry < c := by
  obtain ⟨k, e, q⟩ := (((tendsto_rpow_atTop_of_base_lt_one (max R 0) (by simp) (max_lt l one_pos)).eventually_lt_const p).and (eventually_gt_atTop 0)).exists
  refine h.eventually_forall_of_forall_eventually fun s _ => ?_
  have t (i j) : ∀ᶠ x : SL(n, ℚ_[ℓ]) × SL(n, ℚ_[ℓ]) in 𝓝 (1, s), ‖(x.2 * x.1⁻¹).1 i j - x.2.1 i j‖ < k⁻¹ :=
    ((((continuous_entry i j).comp (continuous_snd.mul continuous_fst.inv)).sub ((continuous_entry i j).comp continuous_snd)).norm.tendsto _).eventually_lt_const
      (by simpa using q)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (t i)] with x t z l
  have := entry_le (a := (x.2 * x.1⁻¹).1 - x.2.1) (fun i j => (t i j).le) (le_max_of_le_left (c := 0) l)
  rw [inv_inv] at this; rw [dist_eq_norm]
  exact lt_of_le_of_lt (le_of_eq_of_le (congrArg _ (funext fun i => (z.site.map_sub ..).symm)) this) e

end Ergodic

variable [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} {s t : ℝ} [IsScaled V]
set_option linter.unusedSectionVars false

namespace Ergodic
variable {x : I → G × Shtuka Cl n} {h : I → G × SL(n, ℚ_[ℓ])}

def shift (x : I → G × Shtuka Cl n) (h : I → G × SL(n, ℚ_[ℓ])) (i : I) : G × Shtuka Cl n := ((h i).1, (h i).2 • (x i).2)

variable (𝒰) in
def Fine (𝔸 : I → Set (Roots ℂ_[ℓ])) (W : Set (Wall n)) (x : I → G × Shtuka Cl n) : Prop :=
  ∀ {C h}, IsCompact C → (∀ i, h i ∈ C) → Proper 𝒰 𝔸 (shift x h) ∧ Avoids 𝒰 W (shift x h)

theorem lenIn_mem (a : Bop K) (l : s ≤ t) : lenIn s t a ∈ Icc 0 (t - s) :=
  ⟨len_nonneg .., (len_mono_left inf_le_right _).trans (by simp [len_ball_ball l])⟩

theorem tendsto_lenIn {a : I → Bop K} (h : Limited 𝒰 a) (s t) : Tendsto (fun i => lenIn s t (a i)) 𝒰 (𝓝 (lenIn s t (limitBoundedOperator V a))) := by
  simp only [lenIn_eq_max]; exact ((tendsto_len_limitBoundedOperator V t h).sub (tendsto_len_limitBoundedOperator V s h)).max tendsto_const_nhds

end Ergodic
open SteinbergForms.Filling.Ergodic
variable {Y : Filled Γ V out y}

theorem Filled.Stationary.fine (S : Y.Stationary) (b r) {W} (c : W.Countable) : ∀ᶠ x in (Y.toric.vertex b r).mean.ae, Fine 𝒰 Y.disc W (Y.pt x) := by
  obtain ⟨R, l, h⟩ := S.bounded b r
  filter_upwards [h, (Y.toric.vertex b r).ae_le ((Y.mem_large (s := {x | _ ∧ _})).2 ⟨W, ∅, c, by simp, by simp, fun _ p a _ => And.intro p a⟩)]
    with x h ⟨p, a⟩ C g c m
  obtain ⟨R', l, k⟩ := exists_entry_le (c.image continuous_snd) l
  refine ⟨⟨⟨_, c.image continuous_fst, .of_forall fun i => ⟨_, m i, rfl⟩⟩, ⟨R', l, h.mono fun i h => k _ ⟨_, m i, rfl⟩ _ h.1⟩,
    by simpa [shift, Shtuka.sl_smul, Shtuka.base_smul] using p.base⟩, fun w i => (a w i).imp fun δ q => ⟨q.1, (q.2.and h).mono fun i h => ?_⟩⟩
  simpa [shift, Wall.abs, Shtuka.sl_smul, Shtuka.first, Shtuka.period_smul, Shtuka.second_smul h.2.2] using h.1

variable (Y) in
theorem Filled.exists_lattice_eq {D a} (h : a ∈ Y.forms D) : ∃ q ∈ Y.regular D, ∀ᶠ x in Y.large, (a x).lattice = (limFun V q (Y.pt x)).lattice := by
  obtain ⟨p, u, q, m, e⟩ := Y.fraction h
  refine ⟨q, m, e.mp (Y.mem_large.2 ⟨∅, {p}, by simp, by simp, by simpa, fun x _ _ k e => ?_⟩)⟩
  rw [← e, Bop.lattice_mul, k p rfl]; rfl

variable (Y) in
theorem Filled.length_unit {p} (h : p ∈ Y.units) (v : Y.List) : v.length 0 1 (limFun V p ∘ Y.pt) = 1 := by
  have : ∀ᶠ x in Y.large, lenIn 0 1 (limFun V p (Y.pt x)) = 1 :=
    Y.mem_large.2 ⟨∅, {p}, by simp, by simp, by simpa, fun x _ _ k => by simp [lenIn, k p rfl, len_ball_ball]⟩
  simpa [Frames.List.length] using v.mean.congr_ae (this.filter_mono v.ae_le)

namespace Walk
variable (W : Walk O Γ) (Y)

def law (o : O) : Weight G := .ofFinset _ _ (W.nonneg o)
instance (o) : (W.law o).IsMean := ⟨by simp [law, W.sum]⟩

def next (x : Y.Pt) (g : I → G) : Y.Pt := Y.pt.symm fun i => W.step (g i) (Y.pt x i)
abbrev kernel (x : Y.Pt) : Weight Y.Pt := (Weight.ulim 𝒰 fun i => W.law (out i)).map (W.next Y x)
abbrev mean (b r) := (Y.toric.vertex b r).mean.bind (W.kernel Y) (by simp; fun_prop)

variable {Y} {x : Y.Pt}

theorem fine {A} (h : Fine 𝒰 Y.disc A (Y.pt x)) (g) : Proper 𝒰 Y.disc (Y.pt (W.next Y x g)) ∧ Avoids 𝒰 A (Y.pt (W.next Y x g)) := by
  obtain ⟨C, c, m⟩ := W.compact
  have := h c fun i => m ((Y.pt x i).1 * g i)
  unfold shift at this; simpa [next, step] using this

theorem tendsto_kernel (f : I → G × Shtuka Cl n → ℝ) {F : Y.Pt → ℝ} (h : ∀ g, Tendsto (fun i => f i (Y.pt (W.next Y x g) i)) 𝒰 (𝓝 (F (W.next Y x g))))
    (b : Bdd F := by fun_prop) : Tendsto (fun i => W.law (out i) fun g => f i (W.step g (Y.pt x i))) 𝒰 (𝓝 (W.kernel Y x F)) :=
  Weight.tendsto_ultralimit₃ (fun i => W.law (out i)) (F := fun g => F (W.next Y x g)) (by simpa [next] using h) (b.comp _)

theorem length_eq {a : I → G × Shtuka Cl n → Bop K} (h : ∀ g, Limited 𝒰 fun i => a i (Y.pt (W.next Y x g) i)) (s t) :
    W.length 𝒰 out s t a (Y.pt x) = W.kernel Y x fun z => lenIn s t (limFun V a (Y.pt z)) := by
  simpa only [law, Weight.ofFinset_apply, length] using (W.tendsto_kernel (F := fun z => lenIn s t (limFun V a (Y.pt z))) (fun i z => lenIn s t (a i z))
    fun g => tendsto_lenIn (h g) s t).limUnder_eq

theorem ae_mean {b r} {p : Y.Pt → Prop} (h : ∀ᶠ x in (Y.toric.vertex b r).mean.ae, ∀ g, p (W.next Y x g)) : ∀ᶠ x in (W.mean Y b r).ae, p x := by
  rw [Weight.ae_iff]
  refine ((Y.toric.vertex b r).mean.congr_ae (f := fun x => (W.kernel Y x).prob {z | ¬p z}) (g := fun _ => 0) (h.mono fun x h => by simp [h])
    (.of_mem fun _ => ⟨Weight.prob_nonneg .., Weight.prob_le_one ..⟩)).trans (by simp)

variable (S : Y.Stationary) (b : SL(n, ℚ_[ℓ])) (r : Fin 2 → Fin n → ℝ)
include S

theorem mean_regular {D a} (h : a ∈ Y.regular D) (s t) :
    (W.mean Y b r fun z => lenIn s t (limFun V a (Y.pt z))) = (Y.toric.vertex b r).length s t (limFun V a ∘ Y.pt) := by
  obtain ⟨A, c, l⟩ := S.limited h
  obtain ⟨B, k⟩ := FilledFibreForms.bdd_lenIn (K := K) id s t
  rw [← S.length W b r s t h]
  refine Weight.congr_ae _ ((S.fine b r c).mono fun x f => (W.length_eq (fun g => l _ (W.fine f g).1 (W.fine f g).2) s t).symm)
    (show Bdd fun x => W.kernel Y x _ by fun_prop) ⟨B, fun x => ?_⟩
  have := Eventually.of_forall (f := 𝒰) fun i => (W.law (out i)).abs_le_const fun g => k (a i (W.step g (Y.pt x i)))
  simp only [law, Weight.ofFinset_apply] at this
  exact le_of_tendsto (tendsto_nhds_limUnder ⟨_, tendsto_ultrafilterLimitMean_of_le this⟩).abs this

theorem ae_weight (D) : ∀ᶠ x in (W.mean Y b r).ae, (Y.toric.vertex b r).weight x D = (Y.toric.vertex b r).height D := by
  obtain ⟨R, -, bdd⟩ := S.bounded b r
  have e (l) : ∀ᶠ x in (Y.toric.vertex b r).mean.ae, ∀ g, Y.ord (W.next Y x g) l = Y.ord x l := by
    filter_upwards [bdd, S.fine b r (countable_singleton l), (Y.toric.vertex b r).ae_le ((Y.mem_large (s := {x | Tendsto ..})).2
      ⟨{l}, ∅, by simp, by simp, by simp, fun _ p a _ => Y.tendsto_ord p a⟩)] with x h f t g
    refine tendsto_nhds_unique ((Y.tendsto_ord (W.fine f g).1 (W.fine f g).2).congr' (h.mono fun i h => ?_)) t
    simp [next, step, Wall.ord, Wall.abs, Shtuka.sl_smul, Shtuka.first, Shtuka.period_smul, Shtuka.second_smul h.2]
  refine W.ae_mean ?_
  filter_upwards [(Y.toric.vertex b r).ae_weight D, D.support.eventually_all.2 fun l _ => e l,
    eventually_all.2 fun k => eventually_all.2 fun i => e (b • .coord k i)] with x h a c g
  simp +contextual [← h, Frames.List.weight, Y.toric.metric_eq, c, Forms.weight, Finsupp.linearCombination_apply, Finsupp.sum, a]

variable [Unbounded (𝒰 : Filter I)]

omit S in
theorem ae_forall {f : ℕ → (I → G × Shtuka Cl n) → ℝ} (i : ∀ k, Weight.Internal 𝒰 (f k)) (p : ∀ k x, 0 ≤ f k x) (z : ∀ k, W.mean Y b r (f k ∘ Y.pt) = 0) :
    ∀ᶠ x in (W.mean Y b r).ae, ∀ k, f k (Y.pt x) ≤ 0 := by
  classical
  obtain ⟨w, _, e⟩ := Y.mean_eq b r
  let u (i) := (w i).bind (fun x => (W.law (out i)).map (W.step · x)) (by simp; fun_prop)
  have eq {F} (h : Weight.Internal 𝒰 F) : Weight.ulim 𝒰 u F = W.mean Y b r (F ∘ Y.pt) := by
    obtain ⟨B, f, t⟩ := h
    have := e (f := fun i x => W.law (out i) fun g => f i (W.step g x)) (F := fun x => W.kernel Y (Y.pt.symm x) (F ∘ Y.pt))
      (fun x => by simpa only [Equiv.apply_symm_apply] using W.tendsto_kernel (x := Y.pt.symm x) (F := F ∘ Y.pt) f (fun _ => t _) (B.comp _))
      (B.imp fun _ h _ => Weight.abs_le_const _ fun _ => h _)
    rw [tendsto_nhds_unique (Weight.tendsto_ultralimit₃ u t B) this]; simp
  have L (k) : Weight.IsLoeb 𝒰 u (f k) := .of_tendsto (i k).2.choose_spec (i k).1
  have M (N k : ℕ) : Weight.IsLoeb 𝒰 u fun x => N * ∑ j ∈ .range k, f j x := .const_mul _ <| by
    induction k with | zero => exact .const 0 | succ k h => simpa only [Finset.sum_range_succ] using h.add (L k)
  have q (N : ℕ) (x) : 0 ≤ N * ∑ j ∈ .range N, f j x := mul_nonneg N.cast_nonneg (Finset.sum_nonneg fun _ _ => p ..)
  obtain ⟨l, t⟩ := (Weight.isSigma_ulim_isLoeb 𝒰 u).lim (g := {x | ¬∀ k, f k x ≤ 0}.indicator fun _ => 1) (C := 1) (fun N => (M N N).min (.const 1))
    (fun N x => by simp [abs_of_nonneg (le_min (q N x) zero_le_one)]) fun x => by
      by_cases h : ∀ k, f k x ≤ 0; · simp [fun k => (h k).antisymm (p k x)]
      rw [indicator_of_mem h]; push Not at h; obtain ⟨k, h⟩ := h
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_gt_atTop k, (tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually_ge_atTop 1] with N a b
      exact min_eq_right (b.trans (by gcongr; exact Finset.single_le_sum (fun j _ => p j x) (Finset.mem_range.2 a)))
  have := le_of_tendsto' (b := 0) t fun N => (Weight.mono _ (fun _ => min_le_left ..) ((M N N).min (.const 1)).bdd (M N N).bdd).trans
    (by simp [fun k => (eq (i k)).trans (z k)])
  refine le_of_forall_pos_le_add (α := ℝ) fun ε e => ?_
  obtain ⟨U, i, a, c⟩ := l.up ε e
  exact (Weight.mono _ (g := U ∘ Y.pt) (fun x => a (Y.pt x)) (by fun_prop) (i.1.comp _)).trans (by linarith [eq i])

theorem ae_le : (W.mean Y b r).ae ≤ Y.large := fun s m => by
  obtain ⟨A, P, c, cP, u, h⟩ := Y.mem_large.1 m
  have fine {A} (c : A.Countable) := W.ae_mean (p := fun x => Proper 𝒰 Y.disc (Y.pt x) ∧ Avoids 𝒰 A (Y.pt x)) ((S.fine b r c).mono fun _ => W.fine)
  obtain rfl | e := P.eq_empty_or_nonempty; · exact (fine c).mono fun x k => h x k.1 k.2 (by simp)
  obtain ⟨p, rfl⟩ := cP.exists_eq_range e
  choose reg one B cB le using fun k => Y.mem_units.1 (u ⟨k, rfl⟩)
  choose C cC lim using fun k => S.limited (reg k)
  have t (k) (x : I → _) := tendsto_ultrafilterLimitMean 𝒰 fun i => 1 - lenIn 0 1 (p k i (x i))
  have e : ∀ᶠ x in (W.mean Y b r).ae, ∀ k, (ultrafilterLimitMean 𝒰 fun i => 1 - lenIn 0 1 (p k i (Y.pt x i))) = 1 - lenIn 0 1 (limFun V (p k) (Y.pt x)) :=
    (fine (countable_iUnion cC)).mono fun x h k => ultrafilterLimitMean_eq ((tendsto_lenIn (lim k _ h.1 fun l m => h.2 l (mem_iUnion_of_mem k m)) 0 1).const_sub 1)
  filter_upwards [e, fine c, fine (countable_iUnion cB), W.ae_forall b r (fun k => ⟨by fun_prop, fun i x => 1 - lenIn 0 1 (p k i x), t k⟩)
    (fun k x => Weight.nonneg _ fun i => by linarith [(lenIn_mem (p k i (x i)) zero_le_one).2]) fun k => by
      rw [Function.comp_def, Weight.congr_ae _ (e.mono fun _ e => e k), Weight.map_sub, W.mean_regular S b r (reg k), Y.length_unit (u ⟨k, rfl⟩)]; simp] with x e a v z
  refine h x a.1 a.2 (forall_mem_range.2 fun k => ?_)
  have d := Bop.deep_zero_iff.2 (le k _ v.1 fun l m => v.2 l (mem_iUnion_of_mem k m))
  replace z := z k; rw [e, FilledFibreForms.lenIn_eq (Bop.deep_iff.1 d), ← Bop.len, ← d.colen zero_le_one] at z
  exact (Bop.deep_iff.1 d).antisymm (nakayama (by simpa using (len_eq_zero).1 (z.antisymm (len_nonneg ..))) one_pos)

theorem mean_form {a} (h : a ∈ Y.ring) (s t) : (W.mean Y b r fun x => lenIn s t (a x)) = (Y.toric.vertex b r).mean fun x => lenIn s t (a x) := by
  obtain ⟨q, m, e⟩ := Y.exists_lattice_eq h.choose_spec
  replace e : ∀ᶠ x in Y.large, lenIn s t (a x) = lenIn s t (limFun V q (Y.pt x)) := e.mono fun _ e => by simp only [lenIn, e]
  rw [Weight.congr_ae _ (e.filter_mono (W.ae_le S b r)), W.mean_regular S b r m, Weight.congr_ae _ (e.filter_mono (Y.toric.vertex b r).ae_le)]; rfl

end Walk
end SteinbergForms.Filling
