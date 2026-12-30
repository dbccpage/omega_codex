import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Bernstein
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.TranslateLengths

namespace SteinbergForms.Canonical.Graph
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology Set Filling SteinbergForms.Atom
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open Cover.Points (step)
open scoped MatrixGroups NNReal

set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum] {m j : ℕ} [(m + 1).AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b} {𝓦 : Filter (Walk O Γ)}
  {φ ψ : Y.Pt → ℝ} {c d θ : ℝ}

variable (Y 𝓦) in
structure Under (φ : Y.Pt → ℝ) (c : ℝ) : Prop where
  bdd : Bdd φ
  le : ∀ᶠ w in 𝓦, ∃ z, Bdd z ∧ (∀ y, 0 ≤ z y ∧ w.kernel Y y φ ≤ c + z y) ∧ Y.gauss.mean z ≤ 0

theorem Under.add (h : Under Y 𝓦 φ c) (k : Under Y 𝓦 ψ d) : Under Y 𝓦 (fun x => φ x + ψ x) (c + d) := ⟨h.1.add k.1, by
  filter_upwards [h.2, k.2] with w ⟨x, a, l, p⟩ ⟨z, b, o, q⟩
  refine ⟨fun y => x y + z y, a.add b, fun y => ⟨add_nonneg (l y).1 (o y).1, ?_⟩, by rw [Weight.map_add]; linarith⟩
  have := h.1; have := k.1
  rw [Weight.map_add]; linarith [(l y).2, (o y).2]⟩

theorem Under.const_mul (h : Under Y 𝓦 φ c) (p : 0 ≤ d) : Under Y 𝓦 (d * φ ·) (d * c) := have := h.1; ⟨by fun_prop, h.2.mono fun w ⟨z, a, l, q⟩ =>
  ⟨(d * z ·), by fun_prop, fun y => ⟨mul_nonneg p (l y).1, by grw [Weight.const_mul, (l y).2, mul_add]⟩, by rw [Weight.const_mul]; exact mul_nonpos_of_nonneg_of_nonpos p q⟩⟩

variable [IsScaled V] [Unbounded (𝒰 : Filter I)] [IsTopologicalGroup G] [LocallyCompactSpace (G × SL(m + 1, ℚ_[ℓ]))] (S : Sound Y)
include S

theorem Sound.tidy : ∀ᶠ y in Y.gauss.mean.ae, Tidy Y y := by
  have := (S.sized.ae_tidy S.stationary).choose_spec.2 1 (by simp [Matrix.one_apply, apply_ite norm, ite_le_one])
  rw [Y.toric.move_one] at this; exact this.mono fun _ => And.left

theorem Sound.walk_le (w : Walk O Γ) (a : Bdd φ) (b : Bdd ψ) (h : ∀ᶠ x in Y.large, Tidy Y x → φ x ≤ ψ x) : Y.gauss.mean (w.kernel Y · φ) ≤ w.mean Y 1 0 ψ := by
  obtain ⟨_, -, -, T⟩ := (Super.zero (Y := Y) (𝒜 := ∅) (W := ∅)).tendsto_along S.sized
  refine le_of_eq_of_le ?_ ((w.mean Y 1 0).mono_ae ((w.ae_mean (Y.toric.vertex_zero ▸ S.tidy.mono fun x t => ((T x t).2 w).1)).mp (w.ae_le S.stationary 1 0 h)))
  simp [Y.toric.vertex_zero]

theorem Under.mono (h : Under Y 𝓦 ψ c) (a : Bdd φ) (l : ∀ᶠ x in Y.large, Tidy Y x → φ x ≤ ψ x) (o : c ≤ d) : Under Y 𝓦 φ d := ⟨a, h.2.mono fun w ⟨z, b, k, p⟩ => by
  have := h.1
  have B : Bdd fun x => max (φ x - ψ x) 0 := by fun_prop
  have x := S.walk_le w (ψ := fun _ => 0) B (by fun_prop) (l.mono fun _ h t => by simpa using h t)
  refine ⟨fun y => z y + w.kernel Y y fun x => max (φ x - ψ x) 0, by fun_prop, fun y => ⟨add_nonneg (k y).1 (Weight.const_le _ (fun _ => le_sup_right) B), ?_⟩, ?_⟩
  · have := (w.kernel Y y).mono (f := φ) (g := fun x => ψ x + max (φ x - ψ x) 0) fun _ => sub_le_iff_le_add'.1 le_sup_left
    rw [Weight.map_add] at this; linarith [(k y).2]
  rw [Weight.map_add]; exact add_nonpos p (x.trans (by simp))⟩

variable (X : SpectralGapData Γ) {e : O → ℝ} (e0 : ∀ o, 0 < e o) (small : Tendsto (e <| out ·) 𝒰 (𝓝 0))
include e0 small

theorem under_neg {D a} (h : Y.gauss.Integral D a) (t) : Under Y (X.walks e) (fun x => -lenIn (-Y.gauss.height D) t (a x)) (-Y.gauss.length (-Y.gauss.height D) t a) := by
  classical
  obtain ⟨q, reg, eq⟩ := Y.exists_lattice_eq h.mem
  have irr (w L) := S.irreducible w 1 0 D q reg t L
  simp only [Y.toric.vertex_zero] at irr
  replace irr (w L) := irr w L ⟨Y.regular_mem reg, by
    filter_upwards [h.le, eq] with x l e
    rw [← sub_zero (Y.gauss.weight ..), FilledFibreForms.norm_le_iff_ball] at l ⊢; exact e.ge.trans l⟩
  generalize -Y.gauss.height D = s at *
  refine Under.mono S (ψ := fun x => -lenIn s t (limFun V q (Y.pt x))) (c := -Y.gauss.length s t (limFun V q ∘ Y.pt)) ⟨by fun_prop, ?_⟩ (by fun_prop)
    (eq.mono fun _ e _ => by simp [lenIn, e]) (neg_le_neg (Weight.mono_ae _ (Y.gauss.ae_le (eq.mono fun _ e => by simp [lenIn, e]))))
  obtain ⟨⟨A, lim⟩, B, U, r, pos, near⟩ := And.intro (Y.regular_limited reg) (Y.regular_near reg)
  have sup : Super Y ∅ (A ∪ B) (fun i x => lenIn s t (q i x)) (fun x => lenIn s t (limFun V q x)) 0 :=
    ⟨fun x h => Ergodic.tendsto_lenIn (lim x h.1 fun l k => h.2 l (.inl (Finset.mem_union_left _ k))) s t, (FilledFibreForms.bdd_lenIn (K := K) id s t).imp fun _ h _ _ => le_of_abs_le (h _),
      ⟨0, le_rfl, by simp, fun _ _ => by simpa using! len_nonneg ..⟩, ⟨U, r, pos, fun x a y b γ g l => congrArg _ (near x y a.1 (fun l k => a.2 l (.inl (Finset.mem_union_right _ k)))
        b.1 (fun l k => b.2 l (.inl (Finset.mem_union_right _ k))) γ g l)⟩, by simp [SubOff]⟩
  obtain ⟨⟨W, mem, haar⟩, _, -, -, T⟩ := And.intro ((exists_haar (𝒜 := ∅) X S.sized e0 small univ_mem).choose_spec.2 sup) (sup.tendsto_along S.sized)
  generalize Y.gauss.length s t _ = c at irr
  filter_upwards [mem] with w k
  let F (y) := w.kernel Y y fun x => lenIn s t (limFun V q (Y.pt x))
  have bd : Bdd F := by fun_prop
  refine ⟨fun y => max (c - F y) 0, by fun_prop, fun y => ⟨le_sup_right, by rw [Weight.map_neg]; linarith [le_max_left (c - F y) 0]⟩, le_of_forall_gt_imp_ge_of_dense fun ε p => ?_⟩
  have ae : ∀ᶠ y in Y.gauss.mean.ae, ¬∀ g : I → G, w.length 𝒰 out s t q (fun i => (g i, (Y.pt y i).2)) ≤ c - ε := by
    simp only [Weight.ae_iff, not_not]; exact (le_of_not_gt fun h => by linarith [irr w _ h]).antisymm (Weight.prob_nonneg ..)
  refine (Y.gauss.mean.mono_ae (g := fun _ => ε) ?_).trans (by simp)
  filter_upwards [ae, S.tidy] with y h ty
  refine max_le (le_of_not_ge fun l => h fun g => ?_) p.le
  have A : Tendsto (fun i => along out w (fun i x => lenIn s t (q i x)) i (Y.pt y i)) 𝒰 (𝓝 (F y)) := by
    simpa only [Walk.law, Weight.ofFinset_apply] using! w.tendsto_kernel (x := y) (F := fun x => lenIn s t (limFun V q (Y.pt x))) (fun i x => lenIn s t (q i x))
      fun g => sup.tendsto _ (tidy_points (((T y ty).2 w).1 g) _)
  refine (A.congr_dist (f₂ := fun i => along out w (fun i x => lenIn s t (q i x)) i (g i, (Y.pt y i).2)) (Metric.tendsto_nhds.2 fun δ p => ?_)).limUnder_eq.trans_le (by linarith)
  filter_upwards [haar _ (tidy_points ty _) 0 (.of_forall fun _ _ _ => len_nonneg ..) {1} (by simp) (δ / 9) (by positivity)] with i ⟨μ, h⟩
  replace h (g) := abs_le.1 ((h 1 rfl).1 w k g)
  simp only [Prod.snd_one, one_smul] at h
  rw [Real.dist_0_eq_abs, abs_dist, Real.dist_eq, abs_lt]
  constructor <;> linarith [h (g i), h (Y.pt y i).1]

theorem under_len {a} (h : a ∈ Y.ring) (l : ∀ᶠ y in Y.gauss.mean.ae, ‖a y‖ ≤ 1) (θ) : (∀ᶠ x in Y.large, Tidy Y x → Deep 0 (a x)) ∧
    Under Y (X.walks e) (fun x => -lenIn 0 θ (a x)) (-Y.gauss.length 0 θ a) ∧ Under Y (X.walks e) (fun x => lenIn 0 θ (a x)) (Y.gauss.length 0 θ a) := by
  have ⟨D, mem⟩ := h
  have k := (Y.gauss.vanishes_iff_ae (t := Y.gauss.height D) mem).2 (l.mono fun _ h => Bop.deep_iff.1 (by simpa))
  have neg : Under Y (X.walks e) (fun x => -lenIn 0 θ (a x)) (-Y.gauss.length 0 θ a) := by
    simpa [Frames.List.length, lenIn, FilledFibreForms.len_twist_inf_ball] using under_neg S X e0 small (D := D) (a := pw (-Y.gauss.height D) * a) ⟨Y.mul_mem' (Y.const_mem _) mem, k.le.mono fun y h => by
      simpa [Deep] using (Deep.power (-Y.gauss.height D)).mul (θ := -Y.gauss.weight y D) (Bop.deep_iff.2 (FilledFibreForms.norm_le_iff_ball.1 h))⟩ (θ + -Y.gauss.height D)
  refine ⟨k.le.mono fun x h t => by simpa [Frames.List.weight, Y.gauss_metric, t.weight] using h, neg, by fun_prop, ?_⟩
  filter_upwards [neg.2] with w ⟨z, b, l, p⟩
  simp only [show ∀ y, (w.kernel Y y fun x => -lenIn 0 θ (a x)) = -w.kernel Y y fun x => lenIn 0 θ (a x) from fun _ => Weight.map_neg ..] at l
  refine ⟨fun y => z y + ((w.kernel Y y fun x => lenIn 0 θ (a x)) - Y.gauss.length 0 θ a), by fun_prop, fun y => by constructor <;> linarith [l y], ?_⟩
  have := S.walk_le w (φ := fun x => lenIn 0 θ (a x)) (by fun_prop) (by fun_prop) (.of_forall fun _ _ => le_rfl)
  rw [w.mean_form S.stationary _ _ h, Y.toric.vertex_zero] at this
  rw [Weight.map_add, Weight.map_sub]; exact add_nonpos p (by simpa using! this)

theorem cost_bdd_and_under_indicator_deep {v σ} (h : v ∈ integralFormColengthConeCost Y.toFibre) (k : σ ∈ Y.ring) (l : ∀ᶠ y in Y.gauss.mean.ae, ‖σ y‖ ≤ 1) (o : 0 ≤ θ) :
    Bdd (v θ) ∧ Under Y (X.walks e) ({x | Deep θ (σ x)}.indicator (v θ)) (Y.gauss.mean ({x | (σ x).lattice ≠ ball 0}.indicator (v θ))) := by
  have const (c) : Under Y (X.walks e) (fun _ => c) c := ⟨by fun_prop, .of_forall fun _ => ⟨fun _ => 0, by fun_prop, by simp⟩⟩
  induction h using Submodule.span_induction with
  | zero => exact ⟨⟨0, by simp⟩, by simpa [Pi.zero_def] using const 0⟩
  | add f g _ _ a b =>
    have := a.1; have := b.1
    exact ⟨a.1.add b.1, by simp only [Pi.add_def, indicator_add]; rw [Weight.map_add]; exact a.2.add b.2⟩
  | smul c f _ a =>
    have := a.1
    simp only [Pi.smul_def, NNReal.smul_def, smul_eq_mul, funext (indicator_const_mul _ (f θ) (c : ℝ))]
    exact ⟨by fun_prop, by rw [Weight.const_mul]; exact a.2.const_mul c.2⟩
  | mem _ h =>
  obtain ⟨a, ⟨h, i⟩, rfl⟩ := h
  have A := under_len S X e0 small h i θ; have B := under_len S X e0 small k l θ
  have C := under_len S X e0 small (mul_mem h k) (i.mp (l.mono fun _ l i => by simpa using norm_mul_le_of_le i l)) θ
  have bd : Bdd fun x => cost θ (a x) := by unfold cost; fun_prop
  have facts : ∀ᶠ x in Y.large, Tidy Y x → lenIn 0 θ (a x) + lenIn 0 θ (σ x) ≤ θ + lenIn 0 θ ((a * σ) x) ∧ lenIn 0 θ ((a * σ) x) ≤ lenIn 0 θ (σ x) := by
    filter_upwards [A.1, B.1, C.1] with x A B C t
    rw [lenIn_deep (A t), lenIn_deep (B t), lenIn_deep (C t), Pi.mul_apply]
    refine ⟨by linarith [(A t).len_le_mul θ (σ x), (B t).colen o], ?_⟩
    rw [Bop.len, Bop.lattice_mul]; exact len_act_ball_le (Bop.deep_iff.1 (A t)) (Bop.deep_iff.1 (B t))
  refine ⟨bd, (((const θ).add A.2.1).add (B.2.1.add C.2.2)).mono S (by fun_prop) (facts.mono fun x h t => indicator_apply_le' (fun (d : Deep ..) => ?_) fun _ => by linarith [h t]) ?_⟩
  · simp only [cost, lenIn_deep d.mono, d.len]; linarith [show 0 ≤ lenIn 0 θ ((a * σ) x) from len_nonneg ..]
  refine le_of_eq_of_le (by simp [Frames.List.length, cost]; ring) (Y.gauss.mean.mono_ae (f := fun x => cost θ (a x) + (lenIn 0 θ ((a * σ) x) - lenIn 0 θ (σ x))) ?_)
  filter_upwards [Y.gauss.ae_le facts, S.tidy] with x h t
  refine le_indicator_apply (fun _ => by linarith [h t]) fun u => ?_
  replace u : (σ x).lattice = ball 0 := of_not_not u
  simp [cost, lenIn, show (a x * σ x).lattice = (a x).lattice by rw [Bop.lattice_mul, u]; rfl, u, len_ball_ball o]

omit S e0 small in
theorem exists_form_unit_on_compact_deep_off [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (big : (10 * (m + 1)) ^ 6 ≤ ℓ) (L : Embeds Γ) {B C} (c : IsCompact C) (o : IsOpen B)
    (inv : ∀ γ ∈ Γ, ∀ w ∈ B, γ * w ∈ B) (sub : C ⊆ B) : Nearby j Γ fun Y M => ∀ θ ≥ 0, ∃ σ ∈ Y.ring,
      (∀ᶠ x in Y.gauss.mean.ae, ‖σ x‖ ≤ 1 ∧ Spot (rung M) Y (.diagonal (step j)) x (position j Y M x) ∧ ∀ γ ∈ Γ, γ * position j Y M x ∈ C → (σ x).lattice = ball 0) ∧
        ∀ᶠ x in Y.large, Tidy Y x → ∀ w ∉ B, Spot (rung M) Y (.diagonal (step j)) x w → Deep θ (σ x) := by
  obtain ⟨A, neat, mem, sub⟩ : ∃ A, IsOpenNullBoundary Γ A ∧ C ⊆ A ∧ closure A ⊆ B := by
    refine c.induction_on ⟨∅, ⟨isOpen_empty, ⟨⊤, by simp [Stable]⟩, by simp⟩, by simp⟩ (fun _ _ l => .imp fun _ h => ⟨h.1, l.trans h.2.1, h.2.2⟩) ?_ fun w m =>
      let ⟨A, h, m, l⟩ := exists_isOpenNullBoundary L inv (o.mem_nhds (sub m)); ⟨A, nhdsWithin_le_nhds (h.1.mem_nhds m), A, h, le_rfl, l⟩
    rintro _ _ ⟨A, ⟨o, ⟨U, s⟩, z⟩, a, b⟩ ⟨A', ⟨o', ⟨U', s'⟩, z'⟩, a', b'⟩
    exact ⟨A ∪ A', ⟨o.union o', ⟨U ⊓ U', fun γ m u h w => .imp (s γ m u h.1 w) (s' γ m u h.2 w)⟩, fun k => ((z k).and (z' k)).mono fun _ h m =>
      (frontier_union_subset _ _ m).elim (h.1 ·.1) (h.2 ·.2)⟩, union_subset_union a a', by simp [b, b']⟩
  obtain ⟨U, st⟩ := neat.2.1
  filter_upwards [eventually_isNearGraph big (det_step (j := j)) U.mem_nhds_one] with M ⟨s, U', le, c, _, nigh⟩ I O 𝒰 _ K _ _ V _ out y Y bumps circle θ θ0
  replace nigh := nigh bumps (by simpa [Cover.Points.step] using circle)
  have st' : Stable Γ U' A := fun γ m u h => st γ m u (le h)
  obtain ⟨e, int, unit, far⟩ := nigh.exists_cut L c neat st'
  have pow {a : Bop V.K} {t} (h : Deep t a) (k : ℕ) : Deep (k * t) (a ^ k) := by
    induction k with | zero => simpa using Deep.one | succ k ih => rw [pow_succ]; exact (ih.mul h le_rfl).mono (by push_cast; linarith)
  refine ⟨e ^ ⌈θ⌉₊, pow_mem (show e ∈ Y.ring from ⟨_, int.mem⟩) _, ?_, far.mono fun x far t w o spot => (pow (t := 1) ((far fun _ s =>
    nigh.mem_of_spot st'.closure.compl spot s (mt (sub ·) o)).mono (by simpa only [weight_term, t.ord, Y.gauss_height, mul_zero, add_zero, sub_zero] using Nat.one_le_cast.2 nigh.pos)) _).mono
      (by simpa using Nat.le_ceil θ)⟩
  filter_upwards [unit, Y.gauss.ae_le int.le] with x h l
  refine ⟨by simpa using pow (a := e x) (t := 0) (Bop.deep_zero_iff.2 (by simpa only [weight_term, h.1, mul_zero, add_zero, Real.rpow_zero] using l)) ⌈θ⌉₊, Classical.epsilon_spec h.2.1, fun γ a b => ?_⟩
  have := h.2.2 _ (by simpa [Prod.mk_one_one] using! st _ (inv_mem a) 1 (one_mem _) _ (mem b)) (Classical.epsilon_spec h.2.1)
  rw [Pi.pow_apply]
  induction ⌈θ⌉₊ with | zero => simp | succ k ih => rw [pow_succ, Bop.lattice_mul, this]; exact ih

end SteinbergForms.Canonical.Graph
