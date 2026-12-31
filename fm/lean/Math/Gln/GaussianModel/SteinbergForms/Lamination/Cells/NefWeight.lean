import Gln.GaussianModel.SteinbergForms.Lamination.Forests.EdgeWeights
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.TriangleEdges
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.SchwarzLemma

noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function Finset
open SteinbergRankThree (AdicField)
open scoped NNReal

namespace Cells
variable [SteinbergRankThree.Datum] {σ : Scale} {P Γ H V J : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [OpensMeasurableSpace H] {K : Lin} [Tensor K]
  [ValuedField K] [AdicField σ K] {L : Cuts K P H} {s : L.Fun} {μ ρ : σ → H → P → ℝ≥0}

theorem le_inf_metric (a : IsMetric μ) (b : IsMetric ρ) (h : L.Le s μ) (k : L.Le s ρ) : L.Le s (μ ⊓ ρ) :=
  mul_one (μ ⊓ ρ) ▸ IsSchwarz.le_inf (ρ := 1) (IsMetric.const one_pos).isSchwarz a b (by rwa [mul_one]) (by rwa [mul_one])

theorem le_of_regions {𝕜} (w : IsWeight ρ) (inv : ∀ R g, ∀ᶠ i in σ.𝒰, ∀ y, ∀ z ∈ region P R, Conjugate 𝕜 y z → ρ i g y ≤ ρ i g z) (e : L.only .univ s = s)
    (h : ∀ R, ∃ μ, IsMetric μ ∧ L.Le s μ ∧ ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, μ i g z ≤ ρ i g z) : L.Le s ρ := by
  obtain ⟨b, l⟩ := exists_le e
  refine ⟨e, 𝕜, .of_regions fun R ε p => ?_⟩
  obtain ⟨μ, a, k, h⟩ := h R
  have k : L.Le s fun i g z => ρ i g z ⊔ (if SteinbergRankThree.Lam.level z ≤ R then 0 else 1) * stair b i g z :=
    (le_inf_metric a (isMetric_stair b) k l).mono fun _ => h.mono fun i h g o z _ => by
      split_ifs with r
      exacts [inf_le_of_left_le (le_sup_of_le_left (h g o z (SteinbergRankThree.Lam.level_le.1 r))), inf_le_of_right_le (by simp)]
  refine ⟨_, k.2.choose_spec.descend (w.sup (.mul (isWeight_of_le_one fun _ _ => by split_ifs <;> simp) (isMetric_stair b).1)) fun R g =>
    (inv R g).mono fun i h y z r c => sup_le_sup (h y z r c) (by simp only [stair, c.level_eq, le_rfl]), .of_forall fun i g _ z r => ?_⟩
  exact le_mul_of_one_le_of_le (one_le_size.2 p.le) (by simp [SteinbergRankThree.Lam.level_le.2 r])

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [Fintype J]

theorem mem_vanish_weight (X : Cross P Γ H V J) {v t w} (o : 0 ≤ t) (l : t < w) (h : ∀ θ, s ∈ L.vanish fun i g z => X.weight v {θ} g z ^ expo w i) :
    s ∈ L.vanish fun i g z => X.weight v .univ g z ^ expo t i := by
  classical
  have e := only_univ_of_vanish (h 0)
  choose τ wτ h using fun θ => show ∃ _, _ from h θ
  choose E B near using fun R => X.exists_nearest v R L.bounded
  choose c big using fun R => ((E R).eventually_all.2 fun θ _ => ((wτ θ).mul ((IsWeight.const (B R)).power (.expo w))).eventually_le R L.bounded).exists
  obtain ⟨_, tw⟩ := X.nef_twist v
  obtain ⟨μ, pay, le⟩ : ∃ μ, IsNefTimesTwistPower μ (X.twist v) w ∧ ∀ R, ∀ᶠ i : σ in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, stair c i g z ≤ μ i g z := by
    obtain ⟨μ, a, b⟩ := exists_nef_ge ((isMetric_stair (σ := σ) c).1.div ((tw.isMetric (X.twist_pos v)).power (.expo w))) L.bounded
    exact ⟨_, .of_nef a tw.isNef w, fun R => (b R).mono fun i b g k z r => (div_le_iff₀ (pow_pos (X.twist_pos v z) _)).1 (b g (subset_closure k) z r)⟩
  refine ⟨μ, pay.1, pay.le_of_approx (X.isSemiAfterTwist_twist_weight v _) o l fun η p => ?_⟩
  have W := ((IsMetric.const p).sup_left (X.isWeight (σ := σ) v .univ)).power (.expo w)
  obtain ⟨𝕜, a, b⟩ := (pay.isNef.eventually_seq.and (pay.mul (X.isSemiAfterTwist_twist_weight v .univ) (o.trans l.le) le_rfl (by simp)).isNef.eventually_seq).exists
  refine le_of_regions (𝕜 := 𝕜) (pay.1.mul W.1) (fun R g => ?_) e fun R => ?_
  · filter_upwards [(a R g).nefOn, (b R g).nefOn] with i a b y z r c
    simp only [(pow_left_mono _).map_max, mul_max]
    exact sup_le_sup (c.eq r b).le (mul_le_mul_left (c.eq r a).le _)
  have inf (S : Finset (J → P → ℝ≥0)) : ∃ π, IsMetric π ∧ L.Le s π ∧
      ∀ θ ∈ S, ∀ i g z, π i g z ≤ τ θ i g z * X.weight v {θ} g z ^ expo w i ⊔ stair c i g z * (X.weight v .univ g z ⊔ η) ^ expo w i := by
    induction S using Finset.induction with
    | empty => exact ⟨_, isMetric_stair _, (exists_le e).choose_spec, by simp⟩
    | insert θ S _ ih =>
      obtain ⟨π, a, b, k⟩ := ih
      have x := ((isMetric_stair c).mul W).sup_left ((wτ θ).mul ((X.isWeight v {θ}).power (.expo w)))
      exact ⟨_, x.inf a, le_inf_metric x a ((h θ).trans fun _ _ _ => le_sup_left) b,
        (forall_mem_insert ..).2 ⟨fun _ _ _ => inf_le_left, fun θ u i g z => inf_le_of_right_le (k θ u i g z)⟩⟩
  refine (inf ((Iic R).biUnion E)).imp fun π ⟨a, b, k⟩ => ⟨a, b, ?_⟩
  filter_upwards [le R, (Iic R).eventually_all.2 fun R _ => (E R).eventually_all.2 (big R)] with i le big g u z r
  have q := mem_Iic.2 (SteinbergRankThree.Lam.level_le.2 r)
  have x := SteinbergRankThree.Lam.level_le.1 (le_refl (SteinbergRankThree.Lam.level z))
  obtain ⟨θ, j, near⟩ := near _ g (subset_closure u) z x
  grw [← le g u z r]
  refine (k θ (mem_biUnion.2 ⟨_, q, j⟩) i g z).trans (sup_le ?_ le_rfl)
  grw [near, mul_pow, ← mul_assoc]
  exact mul_le_mul' (big _ q θ j g (subset_closure u) z x) (pow_le_pow_left' le_sup_left _)
end Cells

variable [Datum]

namespace Cells
variable {σ : Scale} {V : Type} [Fintype V] {e : Edge V} {U : Set Gd} {p : Fin 2 → ℕ} {t : Width} {u : ℝ}

def oneEdge (b : e.Bears U 1) (pos : ∀ j, 0 < p j) := cross (fun _ : Unit => e) (fun _ => b) (fun _ => p) fun _ => pos

theorem isNef_oneEdge {g z v} (b : (⟨.inr (g, z), v⟩ : Edge V).Bears U 1) (pos : ∀ j, 0 < p j) (l : ∀ j, (graphTwist * p j : ℕ) * u ≤ t j) :
    IsNef fun (i : σ) g y => metric t i (g v) (y v) * (oneEdge b pos).weight () .univ g y ^ expo u i := by
  have k (j) : IsNef fun (_ : σ) (_ : V → LeafGroup) (_ : V → Hs₂) => (canon (z j))⁻¹ := by
    obtain ⟨γ, e⟩ := exists_logForm_eq (z j)
    rw [← e, ← nnnorm_inv]; exact (isFn_const (Coef.eventually_mem _).exists.choose_spec).nef.isNef
  refine ((IsNef.prod (s := univ) fun j _ => ((k j).power (.const_mul (.expo u) (graphTwist * p j))).mul
    (((nef_canon_apply ⊥ j).comp (isFn_apply (A := fun _ : V => Hs₂) v)).isNef.power (.sub (n := fun i => graphTwist * p j * expo u i) (.expo (t j))))).mul
      (((oneEdge b pos).isSemiAfterTwist_twist_weight () .univ).isSemi.isNef u)).congr (((isMetric_metric t).1.eval (P := fun _ => Hs₂) (H := fun _ => LeafGroup) v).mul
        (((oneEdge b pos).isWeight () .univ).power (.expo u))) fun _ g => ?_
  filter_upwards [eventually_all.2 fun j => (scaledExponent_mono (l j)).and (eventually_exponent_nat_mul (graphTwist * p j) u)] with i h y _
  dsimp only; rw [mul_pow, ← mul_assoc]; congr 1
  simp only [oneEdge, cross, Edge.twist, pow_one, ← prod_pow, ← prod_mul_distrib, ← pow_mul, ← (h _).2, metric, Edge.ends, Sum.elim_inr]
  exact prod_congr rfl fun j _ => by rw [mul_right_comm, ← mul_pow, inv_mul_cancel_left₀ (canon_ne_zero _), pow_mul_pow_sub _ (h j).1]

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K (V → Hs₂) (V → LeafGroup)} {s : L.Fun} (b : e.Bears U 1) (pos : ∀ j, 0 < p j)

theorem vanish_le_ker (o : 0 < u) (l : ∀ j, t j ≤ p j * u) :
    (L.vanish fun i g y => (oneEdge b pos).weight () .univ g y ^ expo (3 * u) i) ≤ e.ker L (U ×ˢ Set.Iic t) := fun s h => by
  simp only [Edge.ker, Submodule.mem_iInf, Submodule.mem_comap]
  intro δ a Z meas k
  obtain rfl | ⟨g, x⟩ := Z.eq_empty_or_nonempty
  · simp
  have I (j) : IsIdeal (e.dist δ j · ^ p j) := let ⟨o, 𝕜, _, a, b, c⟩ := e.isIdeal δ j
    ⟨fun z => pow_le_one' (o z) _, 𝕜, _, fun z => pow_pos (a z) (p j), b.pow (p j), by simpa only [Pi.pow_def, mul_pow] using c.pow (p j)⟩
  have := vanishTo_sup (w := 3 * u) (t := fun _ => u) I (by positivity) (by simp; linarith) (only_mem_vanish_of_le meas h (.of_forall fun i g x z =>
    pow_le_pow_left' (((oneEdge b pos).weight_anti (Set.subset_univ {e.dist δ}) () g z).trans_eq
      ((Cross.weight_singleton ..).trans (ite_eq_left ⟨δ, rfl, (k g x).1⟩))) _))
  refine boxIdeal_anti (t := fun j => p j * u) (fun _ _ => e.dist_le_one ..) (le_trans (k g x).2 l) ?_
  simpa only [boxIdeal, vanishTo_pow] using this

theorem mem_vanish_single (o : L.only .univ s = s) (h : s ∈ e.ker L (U ×ˢ Set.Iic t)) (l : ∀ j, p j * u ≤ t j) (θ) :
    s ∈ L.vanish fun i g y => (oneEdge b pos).weight () {θ} g y ^ expo u i := by
  classical
  obtain ⟨S, few⟩ : ∃ S : Finset D'ˣ, ∀ g ∈ L.window, ∀ δ, e.dist δ = θ → e.addr δ g ∈ U → (∃ z, ∀ j, θ j z < 1) → δ ∈ S := by
    obtain ⟨z, k⟩ | k := _root_.em (∃ z, ∀ j, θ j z < 1)
    · obtain ⟨R, r⟩ := exists_region z
      exact (e.finite_near b.compact L.bounded R).imp fun S h g w δ a u _ => h g (subset_closure w) z r δ u (a ▸ k)
    · exact ⟨∅, fun _ _ _ _ _ => k.elim⟩
  simp only [Edge.ker, Submodule.mem_iInf, Submodule.mem_comap] at h
  rw [← o]; refine only_mem_of_fine .univ ?_
  filter_upwards [fine_mem (e.measurable_leaves b.compact.measurableSet θ), fine_mem L.isOpen_window.measurableSet,
    S.eventually_all.2 fun δ _ => fine_mem (L := L) ((e.continuous_addr δ).measurable b.compact.measurableSet)] with Y same win each _
  by_cases w : Y.pt ∈ L.window; swap
  · rw [only_congr Y.measurable .empty fun g k => iff_false_intro fun y => w ((win g y).1 k)]; simp
  by_cases k : Y.pt ∈ e.leaves U θ ∧ ∃ z, ∀ j, θ j z < 1
  · obtain ⟨⟨δ, rfl, a⟩, k⟩ := k
    replace each (g y) : e.addr δ g ∈ U := (each δ (few _ w δ rfl a k) g y).2 a
    rw [← Y.set.inter_self, ← only_only Y.measurable Y.measurable]
    refine Submodule.mem_comap.1 (SetLike.le_def.1 (iSup_le fun j s k => ?_) (h δ (fun j => p j * u) _ Y.measurable fun g y => ⟨each g y, l⟩))
    refine only_mem_vanish_of_le Y.measurable k ((eventually_exponent_nat_mul (p j) u).mono fun i q g y z => ?_)
    rw [q, pow_mul, Cross.weight_singleton, ite_eq_left ⟨δ, rfl, each g y⟩]
    exact pow_le_pow_left' (le_sup (f := fun j => e.dist δ j z ^ p j) (mem_univ j)) _
  · refine only_mem_vanish_of_le Y.measurable (mem_vanish_one.2 o) (.of_forall fun i g y z => one_le_pow₀ ?_)
    rw [Cross.weight_singleton]; split_ifs with a
    exacts [ge_of_eq (by_contra fun h => k ⟨(same g y).1 a, z, by obtain ⟨δ, rfl, -⟩ := a; exact e.lt_one_of_ne p h⟩), le_rfl]
end Cells

theorem exists_cellWeight : ∃ C > (1 : ℝ), ∃ U₀ ∈ 𝓝 (1 : Gd), ∀ U ⊆ U₀, IsCompact U → ∀ (σ : Scale) (t : Width), t.Pos → ∀ z : Hs₂,
    ∃ J : σ → (Fin 2 → LeafGroup) → (Fin 2 → Hs₂) → ℝ≥0, IsWeight J ∧ J ≤ 1 ∧ (∀ (γ : Fin 2 → Γ) i g y, J i (γ • g) (γ • y) = J i g y) ∧
      (IsNef fun i g y => metric (C • t) i (g 0) (y 0) * J i g y) ∧
      ∀ (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (L : Cuts K (Fin 2 → Hs₂) (Fin 2 → LeafGroup)),
        (∀ s, L.only .univ s = s → s ∈ Edge.ker ⟨.inr (1, z), 0⟩ L (U ×ˢ Set.Iic (C • t)) → s ∈ L.vanish J) ∧
        L.vanish J ≤ Edge.ker ⟨.inr (1, z), 0⟩ L (U ×ˢ Set.Iic t) := by
  obtain ⟨U₀, o, sp⟩ := eventually_smallSets.1 (eventually_sparse graphSpread)
  have c : (1 : ℝ) ≤ graphTwist := by simp [graphTwist]
  refine ⟨8 * graphTwist, by linarith, U₀, o, fun U l k σ t q z => ?_⟩
  have u := q.least
  have b := Edge.bears_of_sparse (V := Fin 2) ⟨.inr (1, z), 0⟩ k (sp U l)
  have this (j : Fin 2) : ∃ p : ℕ, 0 < p ∧ t j ≤ p * t.least ∧ p * t.least ≤ 2 * t j := ⟨_, Nat.ceil_pos.2 (div_pos (q j) u), (div_le_iff₀ u).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (div_pos (q j) u).le, add_one_mul, div_mul_cancel₀ _ u.ne', t.least_le j, two_mul]⟩
  choose p pos lo hi using this
  let X := Cells.oneEdge b pos
  refine ⟨fun i g y => X.weight () .univ g y ^ expo (3 * t.least) i, (X.isWeight ..).power (.expo _), fun _ _ _ => pow_le_one' (X.weight_le_one ..) _,
    by simp only [X.weight_smul, implies_true], Cells.isNef_oneEdge b pos fun j => ?_, fun K _ _ _ L => ⟨fun s o h => ?_, Cells.vanish_le_ker b pos u lo⟩⟩
  · rw [Nat.cast_mul, Pi.smul_apply, smul_eq_mul]; nlinarith [hi j, q j]
  · exact Cells.mem_vanish_weight X (w := 4 * t.least) (by positivity) (by linarith)
      (Cells.mem_vanish_single b pos o h fun j => by rw [Pi.smul_apply, smul_eq_mul]; nlinarith [hi j, q j])

end SteinbergForms.Lam
