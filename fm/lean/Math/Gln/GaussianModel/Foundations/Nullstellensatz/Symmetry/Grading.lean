import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Power

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois MeasureTheory GaussianFoundations.Flag Set Filter Topology

variable {L : Lin} {T U : Type} [MeasurableSpace T] [MeasurableSpace U] {S : Set Site}

theorem tendsto_pair_flagOf [Ranked L] (ρ : RankOneConstantFlag L) (u : Label L T) {I : Type*} {l : Filter I} [l.IsCountablyGenerated] {f : I → T → ℝ} {g : T → ℝ}
    {C : ℝ} (m : ∀ i, Measurable (f i)) (b : ∀ i t, |f i t| ≤ C) (o : Observable g) (h : ∀ t, Tendsto (f · t) l (𝓝 (g t))) :
    Tendsto (fun i => pair ρ (flagOf u (f i))) l (𝓝 (pair ρ (flagOf u g))) := by
  obtain ⟨D, d⟩ := o.2
  have := tendsto_integral_filter_of_norm_le_const (μ := u.law) (l := l) (F := fun i t => (f i t - g t) ^ 2)
    (.of_forall fun i => (((m i).sub o.1).pow_const 2).aestronglyMeasurable)
    ⟨(C + D) ^ 2, .of_forall fun i => .of_forall fun t => by rw [norm_pow]; gcongr; exact norm_sub_le_of_le (b i t) (d t)⟩
    (.of_forall fun t => ((h t).sub_const _).pow 2)
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun i => ?_) (by simpa using this.sqrt.mul_const ‖ρ‖))
  rw [← d2_flagOf u ⟨m i, C, b i⟩ o, Flag.pair_comm ρ, Flag.pair_comm ρ]; exact abs_pair_sub_le ..

namespace Symmetry

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem supermodular (y : Flag α) {A B A' B' : α} (i : A' ⊓ B = A) (s : A' ⊔ B = B') : y.meanOn B - y.meanOn A ≤ y.meanOn B' - y.meanOn A' := by
  subst i s
  refine ((y.integrates_meanOn _).sub (y.integrates_meanOn _)).le ((y.integrates_meanOn _).sub (y.integrates_meanOn _)) fun t => ?_
  have := rk_sup_add_inf (y t ⊓ A') (y t ⊓ B); rw [← inf_inf_distrib_left] at this
  split <;> linarith [rk_sup_add_inf A' B, rk_mono (le_inf_sup (a := y t) (b := A') (c := B))]

theorem entropy_le {y : Flag α} (h : IsWeight y) (c : ℝ) : entropy y + y.mean * c + y.mean ≤ rk (⊤ : α) * Real.exp c := by
  have i := h.choose_spec.integrable Real.continuous_negMulLog
  have := integral_mono_ae (i.add (y.integrable.mul_const (c + 1))) (integrable_const (Real.exp c)) (h.ae.mono fun x p => by
    obtain rfl | p := p.eq_or_lt; · simp [Real.exp_nonneg]
    have := Real.add_one_le_exp (c - x.log); rw [Real.exp_sub, Real.exp_log p, le_div_iff₀ p] at this
    simp only [Pi.add_apply, Real.negMulLog]; linarith)
  rw [integral_add' i (y.integrable.mul_const _), integral_mul_const] at this
  simpa [entropy, mean, mul_add, add_assoc] using this

end

variable [Tensor L] {X X' A A' : L.Sub Unit}

theorem excess_inf_sup_of_on_compl (x : On S X) (x' : On S X') (a : On Sᶜ A) (a' : On Sᶜ A') : exc (X' ⊓ A') (X ⊔ A) = exc X' X * exc A' A := by
  have e (Z : L.Sub Unit) : Z.right Unit = Z.left Unit := rfl
  rw [← excess_tensor₂ x' x a' a, Lin.Sub.tens, e, e, ← Lin.Sub.left_inf, ← Lin.Sub.left_sup, exc, exc, ← Lin.Sub.left_sup, rk_left, rk_left]; simp

variable [Complete L] {ρ ρ' : RankOneConstantFlag L} (h : IsState S ρ) (h' : IsState Sᶜ ρ')
include h h'

theorem le_piece (x : On S X) (x' : On S X') (a : On Sᶜ A) (a' : On Sᶜ A') (l : X ≤ X') (k : A ≤ A') :
    (ρ.meanOn X' - ρ.meanOn X) * (ρ'.meanOn A' - ρ'.meanOn A) ≤ (times ρ ρ').meanOn (X ⊔ X' ⊓ A') - (times ρ ρ').meanOn (X ⊔ X' ⊓ A) := by
  have corner {X A : L.Sub Unit} (x : On S X) (a : On Sᶜ A) (l : X ≤ X') (k : A ≤ A') :=
    isProduct_inf.rk_sup (On.indep_compl x a') (On.indep_compl x a) (On.indep_compl x' a) l k
  have bot : X' ⊓ A ⊔ X ⊓ A' = (X ⊔ A) ⊓ (X' ⊓ A') := eq_of_le_of_rk_le (by order) <| by
    have := excess_inf_sup_of_on_compl x x' a a'; rw [excess_of_ge₂ l, excess_of_ge₂ k, excess_eq_rank_sub_rank_inf₂, inf_comm _ (X ⊔ A), (On.indep_compl x' a').rk_inf] at this
    linarith [corner x a l k]
  let f := induce (X ⊔ A) (X' ⊓ A')
  have r {Y Z : L.Sub Unit} (y : On S Y) (z : On Sᶜ Z) : rk (f (Y ⊓ Z)) = rk (induce X X' Y) * rk (induce A A' Z) := by
    have := excess_inf_sup_of_on_compl x ((On S).inf y x') a ((On _).inf z a')
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at this
    rw [rk_induce l, rk_induce k]; refine (rk_induced ..).trans ?_
    convert this using 3 <;> first | order | (congr 1; order)
  have e {Y Z : L.Sub Unit} (y : On S Y) (z : On Sᶜ Z) : f (Y ⊓ Z) = f Y ⊓ f Z := eq_of_le_of_rk_le (f.inf_le ..) <| by
    have c := corner (X := Y ⊓ X' ⊔ X ⊓ X') (A := Z ⊓ A' ⊔ A ⊓ A') (by in_class) (by in_class) (by simp) (by simp)
    have m : rk (X' ⊓ (Z ⊓ A' ⊔ A ⊓ A') ⊔ (Y ⊓ X' ⊔ X ⊓ X') ⊓ A') ≤ rk (f Y ⊔ f Z).1 := rk_mono <| by
      rw [Indep.inf_sup (by indep) (by indep), Indep.sup_inf (by indep) (by indep)]; simp only [f, Between.val_sup, val_induce]; order
    have r₁ := r y (Class.top _); have r₂ := r (Class.top _) z; have s := rk_sup_add_inf (f Y) (f Z)
    rw [inf_top_eq] at r₁; rw [top_inf_eq] at r₂; rw [r₁, r₂, Between.rk_def (_ ⊔ _), ← bot] at s
    rw [r y z, eq_sub_of_add_eq' s]
    simp only [Between.rk_def, Map.top, Between.val_top, val_induce, inf_eq_left.2 l, inf_eq_left.2 k] at c m ⊢
    linarith [corner x a l k]
  have j : joint (ρ.map f) (ρ'.map f) = (ρ.map (induce X X')).law.prod (ρ'.map (induce A A')).law :=
    joint_eq _ _ fun s t => by simp [-Ici_prod_Ici, ← e (h.on s) (h'.on t), r (h.on s) (h'.on t)]
  have m := mean_mono (times_map_le h.bounded h'.bounded fun s t => e (h.on s) (h'.on t))
  rw [mean_times (.map h.bounded _) (.map h'.bounded _), pair, j, integral_prod_mul (fun x : ℝ => x) fun x : ℝ => x] at m
  rw [← mean_induce l, ← mean_induce k]
  refine m.trans (((one_mul _).symm.trans (mean_map_eq (f := f) (fun _ => (one_mul _).trans (rk_induced ..)) _)).trans_le (supermodular _ ?_ ?_))
  · exact le_antisymm (by order) (by rw [← bot]; clear bot; order)
  · rw [sup_assoc, sup_eq_right.2 (inf_le_inf_left X' k)]

theorem meanOn_layer (x : On S X) (x' : On S X') (a : On Sᶜ A) (l : X ≤ X') :
    (times ρ ρ').meanOn (X ⊔ X' ⊓ A) - (times ρ ρ').meanOn X = (ρ.meanOn X' - ρ.meanOn X) * ρ'.meanOn A := by
  have h₁ := le_piece h h' (Class.bot _) x (Class.bot _) (Class.top _) bot_le bot_le
  have h₂ := le_piece h h' x x' (Class.bot _) a l bot_le
  have h₃ := le_piece h h' x x' a (Class.top _) l le_top
  have h₄ := le_piece h h' x' (Class.top _) (Class.bot _) (Class.top _) le_top bot_le
  simp only [meanOn_top, meanOn_bot, inf_top_eq, inf_bot_eq, sup_bot_eq, bot_sup_eq, sup_top_eq, sup_eq_right.2 l, h.mean, h'.mean,
    mean_times_indep h.bounded h'.bounded fun s t => On.indep_compl (h.on s) (h'.on t)] at h₁ h₂ h₃ h₄
  linarith

theorem exists_finite [MeasurableSingletonClass T] (w : Label L (T × U)) (o : (w.map Prod.fst).In (On S)) (o' : (w.map Prod.snd).In (On Sᶜ))
    (a : ℕ → T) {n : T → ℕ} {N} (m : Measurable n) (b : ∀ t, n t < N) : ∃ ν : ProbabilityMeasure T,
      (∀ φ : T × U → ℝ, Observable φ →
        pair (times ρ ρ') (flagOf w fun p => φ (a (n p.1), p.2)) ≤ ∫ t, pair ρ' (flagOf (w.map Prod.snd) fun s => φ (t, s)) ∂ν) ∧
      ∀ ψ : T → ℝ, entropy ρ + ∫ t, ψ t ∂ν + 1 ≤ ∫ t, Real.exp (ψ (a (n t))) ∂(w.map Prod.fst).law := by
  set x := w.map Prod.fst
  have v k : MeasurableSet {t | n t < k} := m (t := Iio k) .of_discrete
  let W k := x {t | n t < k}
  have mono : Monotone W := fun _ _ l => x.mono (v _) fun _ => l.trans_lt'
  have bot : W 0 = ⊥ := by simp [W]
  have top : W N = ⊤ := by simp [W, b]
  have G := grades_chain mono bot top
  let r k := ρ.map (induce (W k) (W (k + 1)))
  have one : ∑ k ∈ .range N, (r k).mean = 1 := by simpa [h.mean] using G.mean ρ
  obtain ⟨ν, _, e⟩ := sum_dirac (w := fun k => (r k).mean) (fun k => integral_nonneg_of_ae (IsWeight.map h.bounded _).ae) a N
  refine ⟨⟨ν, isProbabilityMeasure_iff_real.2 (by simpa [one] using e 1)⟩, fun φ f => ?_, fun ψ => ?_⟩ <;> erw [e]
  · refine (integrates_pair ..).le (.sum _ fun k => (integrates_pair ..).mul _) fun t => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, one, h.mean, one_mul, sub_le_sub_iff_right,
      mean_times_indep h.bounded h'.bounded fun s t => On.indep_compl (h.on s) (h'.on t)]
    have g := f.comp (k := fun p : T × U => (a (n p.1), p.2)) (by fun_prop)
    set Z := flagOf w (fun p => φ (a (n p.1), p.2)) t with z
    have s := Finset.sum_range_sub (fun k => (times ρ ρ').meanOn (W k ⊓ Z)) N
    simp only [bot, top, top_inf_eq, bot_inf_eq, meanOn_bot, sub_zero] at s
    refine s.ge.trans (Finset.sum_le_sum fun k _ => ?_)
    have l := mono k.le_succ; have f := f.comp (measurable_prodMk_left (x := a k))
    rw [mean_induce l, ← meanOn_layer h h' (o _) (o _) (flagOf_mem o' _ _) l]
    refine supermodular _ (by rw [← inf_assoc]; exact congrArg (· ⊓ Z) (inf_eq_left.2 l)) ?_
    have v' k : MeasurableSet (α := T × U) _ := measurable_fst (v k)
    have f' : MeasurableSet (α := T × U) _ := measurable_snd (f.measurableSet t); have g' := g.measurableSet t
    simp only [W, z, x, flagOf_apply _ g, flagOf_apply _ f, Label.map_apply _ (v _), Label.map_apply _ (f.measurableSet t)]
    rw [← w.inter (v' _) g', ← w.inter (v' _) f', ← w.union (v' _) ((v' _).inter g'), ← w.union (v' _) ((v' _).inter f')]
    congr 1; ext p; simp only [mem_union, mem_inter_iff, mem_preimage, mem_ofPred_eq]; clear * -; grind
  · have i := G.integral ρ (h.bounded.choose_spec.integrable Real.continuous_negMulLog)
    have s := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => entropy_le (y := r k) (.map h.bounded _) (ψ (a k))
    simp only [Finset.sum_add_distrib, one, one_mul] at s i
    rw [entropy, ← i]; refine s.trans_eq ?_
    rw [← integral_map (f := fun k => Real.exp (ψ (a k))) m.aemeasurable .of_discrete, ← Measure.restrict_eq_self_of_ae_mem (μ := x.law.map n)
      (s := Finset.range N) ((ae_map_iff m.aemeasurable .of_discrete).2 (by simp [b])), setIntegral_finset _ IntegrableOn.finset]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
    rw [Between.rk_def, inf_eq_left.2 (mono k.le_succ), Between.val_top, x.rk_eq (v _), x.rk_eq (v _), map_measureReal_apply m .of_discrete,
      ← measureReal_sdiff (by clear * -; grind) (v _)]
    congr 1; ext t; simp [le_antisymm_iff]

end Symmetry

instance lemma72 : Lemma72 where
  out {L _ _ T _ _ _ _ _ S ρ ρ'} w h h' o o' := by
    let _ := TopologicalSpace.metrizableSpaceMetric T
    have := (w.map Prod.fst).nonempty
    obtain ⟨a, d⟩ := TopologicalSpace.exists_dense_seq T
    let n := SimpleFunc.nearestPtInd a
    have lim t : Tendsto (fun N => a (n N t)) atTop (𝓝 t) := SimpleFunc.tendsto_nearestPt (d t)
    choose μ first second using fun N => Symmetry.exists_finite h h' w o o' a (n N).measurable fun t => Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le a N t)
    obtain ⟨ν, -, l⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map μ) (by simp)
    have weak {f : T → ℝ} (c : Continuous f) : Tendsto (fun N => ∫ t, f t ∂μ N) (hyperfilter ℕ) (𝓝 (∫ t, f t ∂ν)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 l (.mkOfCompact ⟨f, c⟩)
    refine ⟨ν, inferInstance, fun φ c => ?_, fun ψ c => ?_⟩
    · have f : Observable φ := .of_continuous
      obtain ⟨C, b⟩ := f.2
      have k : Continuous fun t => pair ρ' (flagOf (w.map Prod.snd) fun s => φ (t, s)) := continuous_iff_continuousAt.2 fun t =>
        tendsto_pair_flagOf _ _ (by fun_prop) (fun _ _ => b _) .of_continuous fun s => Continuous.tendsto (f := fun t => φ (t, s)) (by fun_prop) t
      exact ⟨k, le_of_tendsto_of_tendsto' ((tendsto_pair_flagOf _ _ (by fun_prop) (fun _ _ => b _) f fun p =>
        (c.tendsto p).comp ((lim p.1).prodMk_nhds tendsto_const_nhds)).mono_left Nat.hyperfilter_le_atTop) (weak k) fun N => first N φ f⟩
    set Z := ∫ t, Real.exp (ψ t) ∂(w.map Prod.fst).law
    have p : 0 < Z := integral_exp_pos (Observable.integrable .of_continuous _)
    have k : Continuous fun t => Real.exp (ψ t - Z.log) := by fun_prop
    obtain ⟨-, C, b⟩ := Observable.of_continuous k
    have := le_of_tendsto_of_tendsto' (((weak (f := fun t => ψ t - Z.log) (by fun_prop)).const_add _).add_const _)
      ((tendsto_integral_filter_of_norm_le_const (F := fun N t => Real.exp (ψ (a (n N t)) - Z.log))
        (.of_forall fun N => Measurable.aestronglyMeasurable (by fun_prop)) ⟨C, .of_forall fun _ => .of_forall fun _ => b _⟩
        (.of_forall fun t => (k.tendsto t).comp (lim t))).mono_left Nat.hyperfilter_le_atTop) fun N => second N fun t => ψ t - Z.log
    simp only [Real.exp_sub, integral_div, Real.exp_log p] at this
    rw [div_self p.ne', integral_sub (Observable.integrable .of_continuous _) (integrable_const _), integral_const, probReal_univ, one_smul] at this
    linarith

end GaussianFoundations.Nullstellensatz
