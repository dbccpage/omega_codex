import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.TranslateJets
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Weight
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Ordinary

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta.Upper
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam MulOpposite MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ε w₀ w : ℝ}

theorem norm_only_le {L : Cuts K AffineLeaf AffineTransversal} {α : Type} {F : Finset α} {T : α → Set AffineTransversal} {X s y} (p : 0 ≤ ε) (m : MeasurableSet X)
    (m' : ∀ a, MeasurableSet (T a)) (c : ∀ x ∈ L.window, x ∈ X → ∃ a ∈ F, x ∈ T a) (h : ∀ a ∈ F, ‖L.only (T a) s y‖ ≤ ε) : ‖L.only X s y‖ ≤ ε := by
  induction F using Finset.cons_induction generalizing X with
  | empty => simpa [Cuts.only_congr (L := L) m .empty (by simpa using c)]
  | cons a F _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [← Set.sdiff_union_inter X (T a), Cuts.only_union (m.diff (m' a)) (m.inter (m' a)) Set.disjoint_sdiff_inter, LinearMap.add_apply, Jets.coe_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (ih (m.diff (m' a)) (fun x w k => by simpa [k.2] using c x w k.1) h.2) ?_)
    grw [← Cuts.only_only m (m' a), Cuts.only_apply, norm_mul_le, L.norm_cut, h.1, one_mul]

theorem le_substitutionOp {L : Cuts K AffineLeaf AffineTransversal} {s} (h : L.Le s (weight w₀ w)) (a) : L.Le (substitutionOp L a s) (weight w₀ w) :=
  h.app (isMetric_weight ..).toIsWeight (isOper_slide _) <| .of_forall fun 𝕜 R ε p =>
    ((isFn_slide (𝕜 := 𝕜) (matL a)).exists_mapsTo R).imp fun R' k => .of_forall fun i x _ f m y r =>
      (m.2 _ (k r)).trans (by rw [weight_slide]; exact le_mul_of_one_le_left' (one_le_size.2 p.le))

theorem exists_points (L : Lam.Label K AffineLeaf Aff AffineTransversal) (w₀ w z η r y) (p : 0 < ε) : ∃ S : Finset AffineLeaf, ∀ᶠ t : ℝ in atBot,
    ∀ s ∈ L.sections (bundle w₀), L.Le s (weight w₀ w) → ∀ {T X} (F : Finset D), MeasurableSet T → MeasurableSet X → T ⊆ L.window →
      (∀ x ∈ L.window, x ∈ X → ∃ a ∈ F, x ∈ Aff.ofShift a • T) → (∀ a ∈ F, ∀ y ∈ S, ‖box L.toCuts T z η r (substitutionOp _ (-a) s) y‖ ≤ (ℓ : ℝ) ^ t) →
        ‖box L.toCuts X z η r s y‖ ≤ ε := by
  obtain ⟨⟨R, hz⟩, ⟨R', hy⟩, u, rfl⟩ := And.intro (exists_region z) (And.intro (exists_region y) (Bop.exists_rpow p))
  obtain ⟨C, move⟩ := exists_bdd_box_smul L hz η r R'
  obtain ⟨C', bd⟩ := exists_bdd_box L.toCuts hz η r (R + 1 + 1)
  obtain ⟨t₀, le⟩ := (isMetric_weight (σ := σ) w₀ w).le (R + 1) (1, 0)
  obtain ⟨S, c, -, circles⟩ := Jets.exists_jets L.toJets (z := (z, 0)) (R := R + 1) (mem_region_aff.2 ⟨region_mono R.le_succ hz, by simp⟩)
    (t₀ + C' + C + Fintype.card (Var AffineLeaf) * (R' + 1) + u)
  refine ⟨S, (eventually_le_atBot (t₀ + C' - c)).mono fun t l s sec h T X F mT mX win cover small =>
    norm_only_le p.le mX (fun a => mT.const_smul _) cover fun a k => ?_⟩
  have := circles _ _ (bd T _ _ ((le_substitutionOp h (-a)).bdd (le.mono fun _ h _ _ => h))) fun y m =>
    (small a k y m).trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le l)
  have := (move r le_rfl w₀ _ (-a) a T s sec mT win this).norm_le hy
  rw [add_neg_cancel, substitutionOp_zero] at this
  exact this.trans_eq (congrArg _ (by ring))

theorem eventually_jet_le (L : Jets K AffineLeaf) (z η r y) : ∀ᶠ C in atTop, ∀ᶠ i in σ.𝒰, ∀ 𝕜 f t, IsFn 𝕜 f →
    (∀ d e, d.degree < expo η i → e.degree < expo r i → ‖boxCoeff z f d e‖₊ ≤ Lam.size t i) →
      ∀ u, ‖L.jet i y (boxPoly (expo η i) (expo r i) z f) u‖₊ ≤ Lam.size (t + C) i := by
  obtain ⟨⟨R, hy⟩, 𝕜₀, lin⟩ := And.intro (exists_region y) (isOper_boxPoly (σ := σ) η r z).linear
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro ((IsCount.expo (σ := σ) η).pow_le_size (height z ⊔ ℓ ^ R)) ((IsCount.expo (σ := σ) r).pow_le_size (1 ⊔ ℓ ^ R))
  filter_upwards [eventually_ge_atTop (a + b + ((R + 1) * Fintype.card (Var AffineLeaf) : ℕ))] with C l
  filter_upwards [ha, hb, lin] with i ha hb lin 𝕜 f t fn h u
  have fn' := (lin _ le_sup_left).isFn (fn.mono le_sup_right)
  rw [Dim.jet_eq L fn']
  refine (Dim.jet_le L hy (t := t + a + b) ⟨fn', fun y m => ?_⟩ u).trans (Lam.size_mono (by linarith))
  grw [boxPoly_le_of_coeff fn h, mem_region_iff_height.1 (mem_region_aff.1 m).1, (mem_region_aff.1 m).2, ha, hb, size_add, size_add]

theorem thetas_le_span (L : Lam.Label K AffineLeaf Aff AffineTransversal) : thetas L w₀ w ≤ .span _ {s | s ∈ L.sections (bundle w₀) ∧ L.Le s (weight w₀ w)} := fun s h => by
  obtain ⟨m, t, l⟩ := mem_thetas.1 h
  have e : op (dilate K t) • op (dilate K (-t)) • s = s := by simp [smul_smul, ← op_mul, ← dilate_add]
  exact e ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.smul_mem _ _ m, Cuts.le_dilate.1 (e.symm ▸ l)⟩)

end SteinbergRankThree.Coordinates.Theta.Upper
