import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.VanishingLines

noncomputable section
namespace SteinbergForms.Minors.Modules.TranslatedGraphModules
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Function Filter Topology Finset
open Definite.Wang
open SteinbergForms.Lam (IsSemiAfterTwist IsNefTimesTwistPower)
open Cell (simplex)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι J J' κ : Type} [Fintype J] [Fintype J'] [Fintype κ]

namespace Edge
variable (e : Edge ι) {g : ι → LeafGroup} {z : ι → Hs₂}

def weight (e : J → Edge ι) (t : J → ℝ) (i : σ) (g : ι → LeafGroup) (z : ι → Hs₂) : ℝ≥0 := ∏ j, (e j).gap g z ^ expo (t j) i

variable [Fintype ι]

theorem isWeight_gap : IsWeight fun _ : σ => e.gap :=
  ⟨fun R => ((Slide.isFn_pts e.τ).exists_mapsTo R).elim fun R' h => ((e.isStep_prod isKernel_gap R').comp (Slide.continuous_moves e.τ)
    (Slide.continuous_moves e.τ).measurable).map fun f _ (z : region _ R) => f ⟨_, h z.2⟩,
      fun g _ => ⟨0, .of_forall fun _ _ _ => by simpa using e.gap_le_one ..⟩⟩

theorem isWeight_weight (e : J → Edge ι) (t) : IsWeight (weight (σ := σ) e t) := .prod fun j _ => (e j).isWeight_gap.power (.expo _)

variable [DecidableEq ι] (T : DisjointFramings K ι)

private theorem nef_canons (S : Finset ι) : IsNef fun (_ : σ) (_ : ι → LeafGroup) (z : ι → Hs₂) => ∏ a ∈ S, ∏ j, canon (z a j) :=
  .prod fun a _ => .prod fun j _ => ((Lam.nef_canon_apply ⊥ j).comp (isFn_apply a)).isNef

theorem canon_prod_pow_gap_bound : IsSemiAfterTwist σ (fun z => (∏ a, ∏ j, canon (z a j)) ^ unitThicknessGraphCostWidth) e.gap := by
  refine ⟨e.isWeight_gap, e.gap_le_one, ?_⟩
  convert (Lam.IsSemi.of_nef ((nef_canons (σ := σ) {e.a, e.b}ᶜ).pow unitThicknessGraphCostWidth)).mul
    ⟨e.graph.isWeight_ω, .of_forall fun _ R g => (e.graph.nef g R).imp fun _ => .imp_right (·.mono bot_le)⟩ using 3
  rw [← prod_compl_mul_prod {e.a, e.b}, prod_pair e.ne, mul_pow, mul_assoc]
  simp only [graph_ω, Minors.Edge.twist, Picard.Line.nsmul_ω, Picard.Line.sum_ω, Picard.Line.add_ω, PiLine.canon_ω, prod_mul_distrib]

theorem sub_mono {ρ τ} (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ τ i g z) : T.source.sub (T.sectionsIn ρ) ≤ T.source.sub (T.sectionsIn τ) :=
  T.source.sub_mono (Forests.T_mono (l.mono fun _ l g z => mul_le_mul_right (l g z) _))

theorem ideal_le_D {ρ t} (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ e.gap g z ^ expo t i) {α : Profile 𝔾}
    (h : ∀ u, 0 < α u → u ∈ e.V ∧ α u ≤ t) : T.source.sub (T.sectionsIn ρ) ≤ e.D T α := by
  refine (T.source.sub_mono fun s a => Lam.Edge.mem_ker.2 fun δ u Z z k => ?_).trans ((T.sub_ker_graph e.ne _).trans_le inf_le_right)
  obtain rfl | ⟨g, y⟩ := Z.eq_empty_or_nonempty; · simp
  have p : 0 < u 0 + u 1 := add_pos ((k g y).1 0) ((k g y).1 1)
  have lt : u 0 + u 1 < t := (k g y).2.trans_le (h _ (p.trans (k g y).2)).2
  obtain ⟨c, a⟩ := Cuts.mem_span_le.1 a.2
  simp only [← mul_assoc] at a
  refine Lam.vanishTo_sup (Lam.Nets.isIdeal_dist e.ends δ) (p.trans lt).le (by simpa)
    (Cuts.only_mem_vanish_of_le z ⟨_, ((IsMetric.size c).mul T.isMetric).1, a⟩ (l.mono fun i l g y z => (l g z).trans (pow_le_pow_left' ?_ _)))
  exact e.gap_le (h _ (p.trans (k g y).2)).1

variable (e : J → Edge ι) {α : J → Profile 𝔾} {s t : J → ℝ}

theorem ideal_weight_le (j) {α : Profile 𝔾} :
    (∀ u, 0 < α u → u ∈ (e j).V ∧ α u ≤ t j) → T.source.sub (T.sectionsIn (weight e t)) ≤ (e j).D T α :=
  (e j).ideal_le_D T (.of_forall fun _ _ _ =>
    (prod_le_prod_of_subset_of_le_one (subset_univ {j}) fun _ _ _ => pow_le_one' (Edge.gap_le_one ..) _).trans (by simp))

structure IsFan : Prop where
  injective : Injective fun j => (e j).b
  ne (j k) : (e j).b ≠ (e k).a

variable (α s) in
structure Above : Prop where
  sparse (j) : Lam.Sparse Lam.graphSpread (simplex (G := 𝔾) (α j)).supp
  le (j) : ∀ u ∈ (e j).V, s j ≤ α j u
  wide (a i) : Lam.unitThicknessEdgeWidthCost * ∑ j, (α j).peak < (T a).w i

variable {T e}

theorem Above.le_ideal_of_isFan (h : Above T e α s) (f : IsFan e) (l : ∀ j, t j < s j) :
    T.source.space ⊓ ⨅ j, (e j).D T (α j) ≤ T.source.sub (T.sectionsIn (weight e t)) := by
  classical
  have fit := T.fits_of_sparse (e := (e · |>.ends)) ⟨f.injective, fun v => if ∃ j, (e j).b = v then 1 else 0, by simp [f.ne]⟩ h.sparse fun a i => by
    refine (h.wide a i).trans_le' ?_
    gcongr with j
    rw [Lam.Nets.peak_simplex]
    exact mul_le_of_le_one_left (α j).peak_nonneg (by have := (e j).ne; simp only [Lam.Edge.deg, Sum.elim_inl, Nat.cast_le_one]; clear * - this; grind)
  refine le_trans (le_inf (inf_le_of_left_le ?_) (Finset.le_inf fun j _ => (inf_le_inf_left _ (iInf_le _ j)).trans (T.sub_ker_graph (e j).ne _).ge))
    (le_of_tendsto (Lam.Nets.tendsto_stepWeight fit .one (by simp) h.sparse univ) ?_)
  · rw [T.sectionsIn_one, ← inf_top_eq (Label.sections ..), Label.Source.sub_sections_inf, Label.Source.sub_top]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun j => eventually_lt_nhds (half_pos (sub_pos.2 (l j))))] with ε o l
  refine sub_mono T ((eventually_all.2 fun j => Lam.Nets.stepWeight_le (e j).ends (h.sparse j) o (t j)).mono fun i k g z => ?_)
  simp only [one_mul, Finset.prod_apply]
  refine prod_le_prod fun j _ => ?_
  by_cases x : (e j).gap g z = 1
  · rw [x, one_pow]; exact Lam.Nets.stepWeight_le_one _ (h.sparse j) ..
  obtain ⟨γ, p, x⟩ := (e j).exists_gap_eq x
  rw [x]; exact k j γ g z (le_trans (by linarith [l j]) (h.le j _ p))

theorem Above.le_ideal (h : Above T e α s) (col : J → κ) (f : ∀ k, IsFan fun j : {j // col j = k} => e j) {p : κ → ℝ} (o : ∀ k, 0 ≤ p k) (one : ∑ k, p k = 1)
    (pos : ∀ j, 0 ≤ t j) (l : ∀ j, t j < s j * p (col j)) (wide : ∀ a i, unitThicknessGraphCostWidth * ∑ j, t j < (T a).w i) :
    T.source.space ⊓ ⨅ j, (e j).D T (α j) ≤ T.source.sub (T.sectionsIn (weight e t)) := by
  classical
  have this (j) : Tendsto (fun u : ℝ => ⌈t j / u⌉₊ * (u * (1 + u))) (𝓝[>] 0) (𝓝 (t j)) := by
    convert ((tendsto_nat_ceil_mul_div_atTop (pos j)).comp tendsto_inv_nhdsGT_zero).mul ((tendsto_id.const_add 1).mono_left nhdsWithin_le_nhds) using 2
      <;> simp [div_eq_mul_inv, mul_assoc]
  choose x b l using fun j => ((tendsto_id.mul_const _).eventually_const_lt (l j)).exists_lt
  obtain ⟨u, (q : 0 < u), l, wide⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 fun j => (this j).eventually_lt_const (l j)).and
    (eventually_all.2 fun a => eventually_all.2 fun i => ((tendsto_finsetSum _ fun j _ => this j).const_mul _).eventually_le_const (wide a i)))).exists
  have lt : u < u * (1 + u) := by nlinarith
  generalize u * (1 + u) = v at *
  have c : IsSemiAfterTwist σ (fun z => (∏ a, ∏ j, canon (z a j)) ^ (unitThicknessGraphCostWidth * ∑ j, ⌈t j / u⌉₊)) fun g z => ∏ j, (e j).gap g z ^ ⌈t j / u⌉₊ := by
    simpa only [prod_pow_eq_pow_sum, pow_mul] using IsSemiAfterTwist.prod (S := univ) fun j _ => (e j).canon_prod_pow_gap_bound.pow (σ := σ) ⌈t j / u⌉₊
  refine le_trans ?_ ((T.source.sub_mono (Minors.Edge.iInf_ideal_le T (fun k => isWeight_weight (J := {j // col j = k}) (e ·) (x ·)) c q.le lt
    (by simpa [mul_assoc, sum_mul] using wide) ?_)).trans (sub_mono T ?_))
  · rw [T.source.sub_sections_inf, ← inf_univ_eq_iInf (α := κ)]
    refine inf_induction (p := (_ ≤ T.source.sub ·)) (by simp) (fun _ a _ b => (le_inf a b).trans (T.source.sub_inf ..).ge) fun k _ => ?_
    refine (inf_le_inf_left _ (le_iInf_comp _ Subtype.val)).trans (le_ideal_of_isFan ⟨(h.sparse ·), (h.le ·), fun a i => (h.wide a i).trans_le' ?_⟩ (f k) (b ·))
    rw [← Fintype.sum_fiberwise col]; gcongr _ * ?_
    exact single_le_sum (f := fun k => ∑ j : {j // col j = k}, (α j).peak) (fun _ _ => sum_nonneg fun _ _ => Divisor.peak_nonneg _) (mem_univ k)
  · have this (j) : ∀ᶠ i : σ in σ.𝒰, (⌈t j / u⌉₊ * expo v i : ℕ) ≤ expo (x j) i * p (col j) := by
      have v := q.trans lt
      filter_upwards [((tendsto_exponent_div v.le).const_mul _).eventually_lt ((tendsto_exponent_div (pos_of_mul_pos_left ((l j).trans_le' (by positivity)) (o _)).le).mul_const _)
        (l j)] with i l
      contrapose! l; push_cast at l; grw [← mul_div_assoc, div_mul_eq_mul_div, id, l]
    filter_upwards [eventually_all.2 this] with i l g z
    simpa only [pow_mul, prod_pow, weight] using exists_prod_pow_le col (fun j => (e j).gap_le_one g z) o one l
  filter_upwards [eventually_all.2 fun j => scaledExponent_mono ((div_le_iff₀ q).1 (Nat.le_ceil (t j / u))), eventually_all.2 fun j => eventually_exponent_nat_mul ⌈t j / u⌉₊ u] with i a b g z
  simp only [← prod_pow, ← pow_mul, ← b]
  exact prod_le_prod fun j _ => pow_le_pow_right_of_le_one' (Edge.gap_le_one ..) (a j)

theorem Above.le_ideal_mul {e' : J' → Edge ι} {α' s' t'} (h : Above T (Sum.elim e e') (Sum.elim α α') (Sum.elim s s')) (f : IsFan e) {x : ℝ} (o : 0 ≤ x)
    (one : Fintype.card J' * x ≤ 1) (l : ∀ j, t j ∈ Set.Ico 0 (s j * (1 - Fintype.card J' * x))) (l' : ∀ j, t' j ∈ Set.Ico 0 (s' j * x))
    (wide : ∀ a i, unitThicknessGraphCostWidth * (∑ j, t j + ∑ j, t' j) < (T a).w i) :
    T.source.space ⊓ ((⨅ j, (e j).D T (α j)) ⊓ ⨅ j, (e' j).D T (α' j)) ≤ T.source.sub (T.sectionsIn (weight e t * weight e' t')) := by
  refine le_trans (by simp [iInf_sum]) ((h.le_ideal (t := Sum.elim t t') Sum.getRight? (fun k => ⟨?_, ?_⟩) (p := (·.elim (1 - Fintype.card J' * x) fun _ => x))
    (Option.rec (sub_nonneg.2 one) fun _ => o) (by simp) (Sum.rec (l · |>.1) (l' · |>.1)) (Sum.rec (l · |>.2) (l' · |>.2)) (by simpa using wide)).trans
      (sub_mono T (by simp [weight]))) <;> rintro ⟨j | j, rfl⟩ ⟨k | k, ⟨⟩⟩
  exacts [fun e => by cases f.injective e; rfl, fun _ => rfl, f.ne j k, (e' j).ne.symm]

end Edge

end SteinbergForms.Minors.Modules.TranslatedGraphModules
