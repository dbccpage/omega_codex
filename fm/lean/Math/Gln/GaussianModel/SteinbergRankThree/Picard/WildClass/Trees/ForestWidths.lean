import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Forest
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.BrianconSkoda

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Set Flat
open scoped NNReal

variable [Datum] {σ : Scale} {A κ C : Type} [Fintype A] {ψ : Gt → ℝ} {S Z : Set Gt} {t : ℝ}

def logCostWidthConstant : ℕ := 2 * (graphCostWidth + 24)

def blowUp (a b : A) (S : Set Gt) : Line (A → Hs) (A → Γ) (A → G) := vert _ fun g z => Real.logb ℓ (graphsOf (hsMap a) (hsMap b) S twist g z)

namespace IsLogEdge

variable (h : IsLogEdge ψ) (a b : A)
include h

theorem ω_blowUp (g z) : (blowUp a b (support ψ)).ω g z = graphsOf (hsMap a) (hsMap b) (support ψ) twist g z := by
  rw [blowUp, Line.ω, log_vert (isVertical_graphsOf _ _ (measurableSet_support h.measurable) h.compact twist_pos twist_smul twist_eq_one isTrop_twist),
    rpow_logb (graphsOf_pos _ _ twist_pos ..)]

theorem close_blowUp (p : 0 < t) : ∃ C, Close C ((blowUp a b (support ψ)).weight (σ := σ) t) 1 := by
  obtain ⟨C, -, k⟩ := exists_pow_exponent_le_size_mul (σ := σ) (ℓ ^ 8)
  refine ⟨C * t, (k t p).mono fun i k g z => ?_⟩
  obtain ⟨δ, n⟩ := exists_nearest (hsMap a) (hsMap b) h.sparse g z
  have m : (blowUp a b (support ψ)).ω g z ∈ Icc 1 (ℓ ^ 8 : ℝ≥0) := by
    rw [h.ω_blowUp, n.graphsOf le_rfl twist_eq_one]; split
    exacts [⟨one_le_twist .., twist_le ..⟩, ⟨le_rfl, one_le_pow₀ one_lt_ell.le⟩]
  replace k := (pow_le_pow_left' m.2 _).trans k
  exact ⟨k.trans (mul_one _).ge, one_le_mul ((one_le_pow₀ m.1).trans k) (one_le_pow₀ m.1)⟩

theorem prod_parts (c : Gt → C) (F : Finset C) :
    ∏ k ∈ F, logWeight (σ := σ) (hsMap a) (hsMap b) ((c ⁻¹' {k}).indicator ψ) = logWeight (hsMap a) (hsMap b) ((c ⁻¹' F).indicator ψ) := by
  classical
  funext i g z
  obtain ⟨δ, n⟩ := exists_nearest (hsMap a) (hsMap b) h.sparse g z
  have k (Z : Set Gt) := n.logWeight (ψ := Z.indicator ψ) (by simp) i
  simp [k, indicator_apply, apply_ite (expo · i)]

end IsLogEdge

namespace ThickGraphForest

variable (D : ThickGraphForest σ A κ) {w : A → ℝ}

@[reducible] def split (i : Injective D.child) (c : Gt → C) (m : ∀ k, MeasurableSet (c ⁻¹' {k})) : ThickGraphForest σ A (κ × C) where
  parent e := D.parent e.1
  child e := D.child e.1
  ψ e := (c ⁻¹' {e.2}).indicator (D.ψ e.1)
  top := D.top
  isEdge e := (D.isEdge e.1).indicator (m _)
  parts := by
    rintro ⟨e, k⟩ ⟨_, l⟩ n h
    obtain rfl : e = _ := i h
    exact ⟨rfl, ((disjoint_singleton.2 (by simpa using n)).preimage c).mono support_indicator_subset support_indicator_subset,
      (D.isEdge e).sparse.mono le_rfl (by simp)⟩
  acyclic := D.acyclic.imp fun _ h e => h e.1
  tropical := D.tropical
  close := D.close

variable [Fintype κ]

def Roomy (w : A → ℝ) : Prop := ∀ Z : κ → Set Gt, (∀ e, MeasurableSet (Z e)) →
  Sheaf.Wide (D.top * ∏ e, logWeight (hsMap (D.parent e)) (hsMap (D.child e)) ((Z e).indicator (D.ψ e))) w

variable {D}

theorem Roomy.wide (h : D.Roomy w) : D.Wide w := fun F => by
  classical
  rw [mono, ← Fintype.prod_ite_mem]
  convert h (fun e => {_u | e ∈ F}) fun _ => .const _ with e
  by_cases m : e ∈ F <;> simp [m, edge, ← Pi.zero_def]

theorem Roomy.split [Fintype C] (h : D.Roomy w) (i) (c : Gt → C) (m) : (D.split i c m).Wide w := fun F => by
  classical
  have k := h (fun e => c ⁻¹' ({k | (e, k) ∈ F} : Finset C)) fun _ => by
    rw [← biUnion_preimage_singleton]; exact Finset.measurableSet_biUnion _ fun k _ => m k
  simp only [← (D.isEdge _).prod_parts, Finset.prod_filter] at k
  rwa [mono, ← Fintype.prod_ite_mem, Fintype.prod_prod_type]

end ThickGraphForest

variable [DecidableEq A]

abbrev atEnds (a b : A) (t : ℝ) : A → ℝ := Pi.single a t + Pi.single b t

omit [Datum] [Fintype A] in
theorem atEnds_nonneg (a b : A) (p : 0 ≤ t) : 0 ≤ atEnds a b t := add_nonneg (Pi.single_nonneg.2 p) (Pi.single_nonneg.2 p)

theorem piWeight_atEnds (a b : A) (n : ℕ) (p : 0 ≤ t) :
    ∀ᶠ i : σ in σ.𝒰, ∀ g z, piWeight (fun c => metric (atEnds a b (n * t) c)) i g z = ((canon (z a) * canon (z b)) ^ n) ^ expo t i := by
  have k (a) : ∀ c, 0 ≤ (Pi.single a (n * t) : A → ℝ) c := (Pi.single_nonneg (α := fun _ => ℝ)).2 (by positivity)
  filter_upwards [eventually_all.2 fun c => metric_add (σ := σ) (k a c) (k b c), eventually_exponent_nat_mul n t] with i e f g z
  have h (a) := piWeight_single a (n * t) i g z
  simp only [piWeight, Pi.add_apply, e, Finset.prod_mul_distrib] at h ⊢
  rw [h, h, f, ← mul_pow, pow_mul]

theorem IsLogEdge.needs_part (h : IsLogEdge ψ) (l : ∀ u, ψ u ≤ t) (m : MeasurableSet Z) (a b : A) :
    Needs (atEnds a b (logCostWidthConstant * t)) ((blowUp a b (support ψ)).weight (σ := σ) t * logWeight (hsMap a) (hsMap b) (Z.indicator ψ)) := by
  classical
  have p := (h.nonneg 1).trans (l 1)
  let ν := (graphCostWidth + 24) • ((hsMap a).line (polarisation.line G) + (hsMap b).line (polarisation.line G)) + blowUp a b (support ψ)
  have e (g z) : ν.ω g z = (canon (z a) * canon (z b)) ^ logCostWidthConstant * graphsOf (hsMap a) (hsMap b) (support ψ) twist g z := by
    have r (n : ℕ) (ν : Line _ (A → Γ) _) : (n • ν).ω g z = ν.ω g z ^ n := by induction n <;> simp [succ_nsmul, pow_succ, *]
    simp only [ν, Line.ω_add, r, Map.ω_line, ω_line, h.ω_blowUp, logCostWidthConstant, pow_mul, mul_pow _ _ 2]; rfl
  refine ⟨atEnds_nonneg a b (by positivity), .mul_right (.of_invariant fun _ _ _ _ => ?_) (keeps_logWeight _ _ _),
    (isNef_layers (h.indicator m) (a := hsMap a) (b := hsMap b) (ν := ν) (fun u => indicator_apply_le' (fun _ => l u) fun _ => p) fun U s g => ?_).congr
      ((IsMetric.pi fun _ => isMetric_metric _).toIsWeight.mul ((Line.isMetric _ t).toIsWeight.mul (isWeight_logWeight (h.indicator m).1 ..))) fun _ g => ?_⟩
  · simp only [Line.weight, h.ω_blowUp]; exact congrArg (· ^ _) (graphProd_smul _ _ (by simp [twist_smul]) ..)
  · replace s : U ⊆ support ψ := s.trans (by simp)
    convert ((nef_canons.pow (graphCostWidth + 24)).mul (nef_logGraphs h.sparse U (g a) (g b))).comp ((hsMap a).isFn.prodMk (hsMap b).isFn) using 2 with z
    obtain ⟨δ, n⟩ := exists_nearest (hsMap a) (hsMap b) h.sparse g z
    rw [e, logCostWidthConstant, two_mul, pow_add, mul_assoc, mul_assoc, n.graphsOf le_rfl twist_eq_one, n.graphsOf s logGap_of_far]
    refine congrArg (_ * ·) (congrArg (_ * ·) ((finprod_congr fun _ => finprod_eq_if).trans ((n.graphProd
      (F := fun u y z => if u ∈ support ψ then twist y z * if u ∈ U then logGap y z else 1 else 1)
        (by simp +contextual) (by simp +contextual [twist_eq_one, logGap_of_far])).trans ?_)).symm)
    split_ifs with x y y; exacts [rfl, rfl, (x (s y)).elim, (mul_one _).symm]
  · filter_upwards [piWeight_atEnds a b logCostWidthConstant p] with i k z _
    simp only [k, Pi.mul_apply, Line.weight, e, h.ω_blowUp, mul_pow _ _ (expo t i), mul_assoc]

theorem IsLogEdge.coprime {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (h : IsLogEdge ψ) (l : ∀ u, ψ u ≤ t) (p : 0 < t) (m : MeasurableSet Z)
    (T : DisjointFramings K A) {a b : A} (w : ∀ c, atEnds a b (graphCostWidth * (3 * t)) c < (T c).w) :
    T.ideal 1 ≤ T.ideal (graphWeight a b (Z.indicator ψ)) ⊔ T.ideal (graphWeight a b (Zᶜ.indicator ψ)) := by
  classical
  have q (Y) {g z δ} (n : Nearest (hsMap a) (hsMap b) (support ψ) g z δ) : graphGap a b (Y ∩ support ψ) g z = _ :=
    (finprod_congr fun _ => finprod_eq_if.trans (by convert rfl using 2 <;> rfl)).trans (n.graphsOf (inter_subset_right (s := Y)) gap_of_far)
  have k := Forests.skoda (L := T.label) (j := T.cocycle) (r := fun k => graphGap a b (![Z, Zᶜ] k ∩ support ψ)) (t := 2 * t) (w := 3 * t)
    (fun k => isNef_graphGap a b (.inter (by fin_cases k; exacts [m, m.compl]) (measurableSet_support h.measurable)) (h.isCompact inter_subset_right)
      (h.isEdge.sparse.mono le_rfl inter_subset_right)) (fun _ _ _ _ => graphGap_smul ..)
    (Needs.one.isWide fun c => sub_pos.2 (w c)) (fun _ => graphGap_le_one _ _ _) (Needs.one.keeps_mul _) (by
      have o : 0 ≤ 3 * t := by positivity
      filter_upwards [piWeight_atEnds a b graphCostWidth o,
        eventually_all.2 fun c => metric_add (σ := σ) (sub_pos.2 (w c)).le (atEnds_nonneg a b (mul_nonneg graphCostWidth.cast_nonneg o) c)] with i e f g z
      simp only [sub_add_cancel] at f
      simp only [← e g, piWeight, f, Finset.prod_mul_distrib, Pi.one_apply, mul_one]) (by positivity) (by linarith)
  refine (Forests.T_mono (.of_forall fun i g z => le_mul_of_one_le_right' (one_le_pow₀ ?_))).trans (k.trans (iSup₂_le fun x ⟨_, e⟩ => ?_))
  · obtain ⟨δ, n⟩ := exists_nearest (hsMap a) (hsMap b) h.sparse g z
    by_cases c : Lam.shift (g a) (g b) δ ∈ Z
    exacts [Finset.le_sup_of_le (Finset.mem_univ 1) (by simp [q _ n, c]), Finset.le_sup_of_le (Finset.mem_univ 0) (by simp [q _ n, c])]
  have r (k) (c : t ≤ x k) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, T.metric i g z * 1 * ∏ k, graphGap a b (![Z, Zᶜ] k ∩ support ψ) g z ^ expo (x k) i ≤
      T.metric i g z * gapWeight (hsMap a) (hsMap b) ((![Z, Zᶜ] k).indicator ψ) i g z := by
    filter_upwards [h.finite.eventually_all.2 fun y m => scaledExponent_mono (σ := σ) (((forall_mem_range (p := (· ≤ t))).2 l y m).trans c)] with i e g z
    obtain ⟨δ, n⟩ := exists_nearest (hsMap a) (hsMap b) h.sparse g z
    grw [mul_one, Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ {k}) fun _ _ _ => pow_le_one' (graphGap_le_one ..) _]
    rw [Finset.prod_singleton, q _ n, n.gapWeight (by simp)]
    split_ifs with s
    · rw [indicator_of_mem s.1]; exact mul_le_mul_right (pow_le_pow_right_of_le_one' (gap_le_one ..) (e _ ⟨_, rfl⟩)) _
    · rw [← support_indicator, notMem_support] at s
      rw [s]; simp
  rw [Fin.sum_univ_two] at e
  obtain c | c : t ≤ x 0 ∨ t ≤ x 1 := by grind
  exacts [le_sup_of_le_left (Forests.T_mono (r 0 c)), le_sup_of_le_right (Forests.T_mono (r 1 c))]

end SteinbergRankThree.Bundles
