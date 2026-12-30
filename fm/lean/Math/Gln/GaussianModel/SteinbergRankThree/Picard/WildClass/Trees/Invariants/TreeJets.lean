import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Invariants.Corank
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Invariants.SignedSum
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.WideForest

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory Finset Function

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {f : RealForm}

namespace TestTree

variable {𝒯 : TestTree K}

variable (𝒯) in
def fibre : ℝ := 𝒯.W.frame.unit * 𝒯.τ ^ 2

theorem Roomy.exists_quadratic (h : 𝒯.Roomy) : ∃ C : ℝ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {X : 𝒯.Star ι} (T : X.Tree κ),
    ∃ a : _ → ℝ, (∀ b, |a b| ≤ C * (1 + Fintype.card κ) * (1 + ∑ i, (X.peak i + 1))) ∧
      T.woods.Quadratic T.framings.label (fun b => (T.framings b).w) (rate ^ 2 * 𝒯.fibre ^ Fintype.card κ * T.jets) a := by
  obtain ⟨C, c, k⟩ := ThickGraphForest.exists_corank K
  refine ⟨C * (1 + 𝒯.τ), fun {ι κ} _ _ _ _ X T => ?_⟩
  have p (i) : 0 ≤ X.peak i + 1 := (T.bound_pos (.inl i)).le
  have t := 𝒯.τ_pos
  obtain ⟨a, l, q⟩ := k T.woods T.framings.label (h := Sum.elim (X.peak · + 1) fun j => X.peak (T.up j) + 1 + 𝒯.τ) (w := fun b => (T.framings b).w) rfl
    T.le_bound (Sum.rec p fun _ => add_nonneg (p _) t.le) (by simp) fun b => by
      have l := T.load_le h b
      have n := sum_nonneg (s := univ) fun e _ => atEnds_nonneg (T.parent e) (some e) (T.bound_pos e).le b
      rw [logCostWidthConstant] at l; push_cast at l
      change _ * ∑ e, atEnds (T.parent e) (some e) (T.bound e) b < _
      linarith [(T.framings b).pos]
  refine ⟨a, fun b => (l b).trans ?_, ?_⟩
  · have s := sum_nonneg (s := univ) fun i _ => p i
    have m (j) := single_le_sum (fun i _ => p i) (mem_univ (T.up j))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc]
    grw [sum_le_card_nsmul univ _ _ fun j _ => add_le_add_left (m j) 𝒯.τ, card_univ, nsmul_eq_mul]
    gcongr
    have n := (Fintype.card κ).cast_nonneg (α := ℝ)
    nlinarith [mul_nonneg t.le s]
  · convert q using 1
    have u (b) : (T.framings b).label.unit * (haarRatio / 2) = (T.framings b).frame.unit := (mul_div_assoc ..).symm
    rw [DisjointFramings.label, Apart.unit_pi, ← card_univ (α := Option _), ← prod_const (haarRatio / 2), ← prod_mul_distrib]
    simp only [u, Fintype.prod_option, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, profile, Lists.integral_indicator_sq (T.measurable _),
      Star.Tree.jets, Star.jets, prod_mul_distrib, fibre, mul_pow, prod_const, card_univ]
    change _ = X.root.frame.unit * ((∏ i, (X.leaf i).frame.unit) * ∏ _ : κ, 𝒯.W.frame.unit) * _ * _
    rw [prod_const, card_univ]; ring

namespace Star.Tree

omit [TatePeriod] [DecidableEq ι] [DecidableEq κ] in
theorem jets_nonneg {X : 𝒯.Star ι} (T : X.Tree κ) : 0 ≤ T.jets :=
  mul_nonneg (mul_nonneg X.root.frame.unit_pos.le (prod_nonneg fun _ _ => mul_nonneg (Frame.unit_pos _).le (by positivity))) (by positivity)

variable {X : 𝒯.Star ι} (T : X.Tree κ) (τ : Twist K)

@[reducible] def row : (τ.exists_stage κ T.framings.source.countable).choose.Row (Option (ι ⊕ κ)) :=
  ⟨fun a => (T.framings a).label, (some <| .inr ·), T.framings.apart, fun a => (τ.exists_stage κ T.framings.source.countable).choose_spec.mono_right
    (Set.subset_iUnion_of_subset a (Set.union_subset (T.framings a).source.label_subset (T.framings a).source.chart_subset))⟩

end Star.Tree

theorem Roomy.exists_numbers (room : 𝒯.Roomy) {τ : Twist K} [τ.Sound] [τ.Leading] (deg : τ.HasDegree) (s : IsSteinberg f.φ) (b : ∀ h s, |f.φ h s| ≤ 1)
    (number : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {X : 𝒯.Star ι} (T : X.Tree κ) (s),
      T.number s = (T.row τ).euler f s (T.roomy room).wide) :
    ∃ d > 0, ∃ E, ∃ c ≠ 0, 𝒯.Numbers d E fun u => c * ∫ y, cochainMul f.φ f.φ u y ∂Γ.prob := by
  classical
  obtain ⟨C, quad⟩ := room.exists_quadratic
  obtain ⟨c, n, signed⟩ := τ.exists_signed s b
  have m := (f.moments deg).2
  have p : 0 < 𝒯.fibre := mul_pos (Frame.unit_pos _) (pow_pos (TestTree.τ_pos _) 2)
  have r := rate_pos
  generalize 𝒯.fibre = x at *
  refine ⟨rate * x * ∑ S, f.share τ S * f.offset S, by positivity,
    rate ^ 2 * x * ((2 * 𝒯.W.w + 2 * C) * ∑ S, f.share τ S * f.offset S + |∑ S, f.share τ S * f.offset S ^ 2|), c * (rate * x) ^ 2 / 2, by positivity,
    fun {ι} _ X T => ?_, fun T => ?_, fun u ε e => ?_, fun T s => ?_⟩
  · obtain ⟨a, l, q⟩ := quad T
    have j := T.jets_nonneg
    have o : 1 ≤ 1 + ∑ i, (X.peak i + 1) := le_add_of_nonneg_right (sum_nonneg fun i _ => (T.bound_pos (.inl i)).le)
    have w : X.width = rate * (∑ b, (T.framings b).w - 𝒯.W.w) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_one, ← add_assoc]
      exact .symm ((congrArg _ (add_sub_cancel_right _ 𝒯.W.w)).trans (by rw [mul_add, mul_sum]; rfl))
    simp only [number T]
    rw [(T.row τ).sum_one f _ deg q, w]
    replace l := l ((T.row τ).active 0)
    generalize ∑ S, f.share τ S * f.offset S = y, ∑ S, f.share τ S * f.offset S ^ 2 = z, 1 + ∑ i, (X.peak i + 1) = t, a ((T.row τ).active 0) = a at *
    calc _ = |rate ^ 2 * x * T.jets * ((2 * 𝒯.W.w + a) * y + z)| := by rw [Fintype.card_fin]; congr 1; ring
      _ ≤ rate ^ 2 * x * T.jets * ((2 * 𝒯.W.w * t + C * 2 * t) * y + |z| * t) := by
        have := 𝒯.W.pos
        grw [abs_mul, abs_add_le, abs_mul _ y, abs_add_le, l, abs_of_pos m, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
        gcongr _ * ((?_ + ?_) * _ + ?_) <;> first | exact le_mul_of_one_le_right (by positivity) o | norm_num
      _ = _ := by ring
  · obtain ⟨a, -, q⟩ := quad T
    simp only [number T]; rw [(T.row τ).sum_two f _ deg q, Fintype.card_fin]; ring
  · obtain ⟨V, v, k⟩ := signed u (2 * ε / (rate * x) ^ 2) (by positivity)
    refine ⟨V, v, fun ι _ X T h => ?_⟩
    obtain ⟨a, -, q⟩ := quad T
    have j := T.jets_nonneg
    simp only [number T]
    refine le_of_eq_of_le (by rw [Fintype.card_fin]; congr 2; ring)
      ((k (T.row τ) (T.roomy room).wide q (by positivity) fun z m => ?_).trans_eq (by rw [Fintype.card_fin]; field_simp))
    have t (j) := graphTube_trans (Set.mem_iInter₂.1 m (.inl (T.up j)) (mem_univ _)) (Set.mem_iInter₂.1 m (.inr j) (mem_univ _))
    refine graphTube_mono _ _ ?_ (graphTube_trans (graphTube_symm (t 0)) (t 1))
    rintro _ ⟨_, ⟨b', s', a', m', rfl⟩, y, ⟨b, s, a, m, e : b * a = _⟩, rfl⟩
    simpa [e] using h a m a' m' b (Set.support_indicator_subset s) b' (Set.support_indicator_subset s')
  · obtain ⟨a, -, q⟩ := quad T
    rw [number T, (T.row τ).euler_eq]
    exact f.number_eq_zero ((T.row τ).saturates _ _).modulo ((T.row τ).hasDim _ q) (by simp) s

end SteinbergRankThree.Picard.Wild.TestTree
