import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.BaseFunctions.ManyConditions
import Gln.GaussianModel.SteinbergForms.FilledFibre.ChowGenericFibre.FractionJetBoundCost
import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.MatrixCounts
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.ThetaConfiguration

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep Copies)
open SteinbergForms.Leaf (Pt toC)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {n k : ℕ} {θ ε r d : ℝ} {w : Cl} {U a y : Bop K}

section
variable (H : Copies 2 U 1)

def graphKernelOperator (a : Bop K) : Bop K := a * H.w 0 - H.w 1

theorem deep_graphOperator (h : Deep 0 a) : Deep 0 (graphKernelOperator H a) := (h.mul (H.deep_w 0)).sub (H.deep_w 1)

theorem len_le_len_graphOperator_mul (h : Deep 0 a) (k : Deep θ (H.v 0 * H.w 0 * y)) : y.len θ ≤ (graphKernelOperator H a * y).len θ := by
  have u : Deep θ (H.w 0 * y) := ((H.deep_w 0).mul k).of_eq (by simp [← mul_assoc, H.w_mul_v, H.mul_w])
  have e := congr($H.sum * y); rw [Fin.sum_univ_two] at e
  have : Deep θ (y - -H.v 1 * (graphKernelOperator H a * y)) := (k.add (((H.deep_v 1).mul h le_rfl).mul u)).of_eq (by rw [graphKernelOperator]; linear_combination (norm := noncomm_ring) e)
  grw [Bop.len_le_add θ y (-H.v 1 * (graphKernelOperator H a * y)), this.len, add_zero]
  exact (H.deep_v 1).neg.len_mul_left _

end

variable [AdicField σ K]

set_option maxHeartbeats 400000 in
theorem exists_lines (H : Copies 2 U 1) (pU : IsProj U) (rU : U.rank = 2⁻¹) {S T Z Z' : Set Site} {a : Cl → Bop K} {A} (h : Sheets.Zeros.Lifts (σ := σ) Z' a A)
    (cZ' : Z'.Countable) (cS : S.Countable) (cT : T.Countable) (cZ : Z.Countable) (oH : H.On T) (oa : ∀ w, ‖w‖ ≤ 1 → (a w).On Z) (dZ : Disjoint Z (S ∪ T)) (dT : Disjoint T S)
    (hr : r ∈ Ioo 0 1) (pε : 0 < ε) (pθ : 0 < θ) : ∃ l : Lines K, T ⊆ l.sites ∧ Disjoint l.sites S ∧ l.Solves 2⁻¹ ∧
      ∀ w, ‖w‖ ≤ r → ∀ y, Deep 0 y → (graphKernelOperator H (a w) * y).len θ ≤ cost (l.lattice w) θ y.lattice + θ * ε := by
  obtain ⟨n, η, R, E, X, pη, full, dR, pE, oE, rE, nX, -, read⟩ := exists_const_acts_on_jets h cZ' (cZ.union (cS.union cT)) hr.1 hr.2 pε pθ
  simp only [disjoint_union_left] at dR
  have sR : (R.sites : Set Site) ⊆ (S ∪ T)ᶜ := (dR.2.2.1.union_left dR.2.2.2).subset_compl_left
  obtain ⟨B, cB, oB⟩ := X.exists_on
  obtain ⟨N, -, iN, dN⟩ := Stage.exists_room ((cZ.union R.sites.countable_toSet).union (cS.union cT))
  obtain ⟨g, fix, into⟩ := Limit.exists_perm_into (T := N) (cZ.union R.sites.countable_toSet) cB (by rwa [(dN.mono_left subset_union_left).symm.sdiff_eq_left])
  have oX : (g • X).On (S ∪ T)ᶜ := (oB.perm g).mono (into.trans (union_subset (inter_subset_right.trans (union_subset dZ.subset_compl_right sR))
    (dN.mono_left subset_union_right).subset_compl_left))
  obtain ⟨C, oC⟩ := Copies.exists_off (k := n + 1) pE .one (by simp [rE]) (cZ.union (cS.union cT))
    (oE.mono (dR.2.1.union_left (dR.2.2.1.union_left dR.2.2.2)).subset_compl_left) .one
  have ow (j) : (C.w j).On (S ∪ T)ᶜ := (oC j).2.mono (compl_subset_compl.2 subset_union_right)
  obtain ⟨F, cF, xF, wF, rF⟩ := Discs.exists_many ((Discs.many_on (g • X)).and ((eventually_all.2 (Discs.many_on <| C.w ·)).and (Discs.many_subset R.sites.countable_toSet)))
  have on {c : Bop K} (x : c.On F) (y : c.On (S ∪ T)ᶜ) : c.On (T ∪ F ∩ (S ∪ T)ᶜ) := (x.inter y).mono subset_union_right
  have part (j i) := (on (wF j) (ow j)).mul ((oH i).2.mono subset_union_left)
  have int (j i) : Deep 0 (C.w j * H.w i) := (C.deep_w j).mul (H.deep_w i)
  let l : Lines K := ⟨n, η, pη, R, full, _, cT.union (cF.mono inter_subset_left), subset_union_of_subset_right (subset_inter rF sR) _,
    fun j => g • X * (C.w j * H.w 0) - C.w j * H.w 1, fun j => Bop.deep_zero_iff.1 ((((Bop.deep_zero_iff.2 nX).perm g).mul (int j 0)).sub (int j 1)),
    fun j => ((on xF oX).mul (part j 0)).sub (part j 1)⟩
  refine ⟨l, subset_union_left, dT.union_left (disjoint_left.2 fun _ h k => h.2 (.inl k)), fun w b => ?_, fun w b y dy => ?_⟩
  · have oU : U.On T := by simpa [H.w_mul_v] using (oH 0).2.mul (oH 0).1
    have com {c : Bop K} (o : c.On (S ∪ T)ᶜ) := oU.commute o (disjoint_compl_right_iff_subset.2 subset_union_right)
    obtain ⟨e, p, r, kill⟩ := Bop.exists_right_proj (∑ j, C.v j * (l.op w * l.cond j))
    have half := Bop.rank_mul_le_left U (∑ j, C.v j * (l.op w * l.cond j))
    rw [show U * ∑ j, C.v j * (l.op w * l.cond j) = ∑ j, C.v j * (l.op w * l.cond j) from (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun j _ => by
      rw [(com ((oC j).1.mono (compl_subset_compl.2 subset_union_right))).left_comm, (com (c := l.op w) ((on_ordOp ..).mono sR)).left_comm]
      simp only [l, mul_sub U, (com oX).left_comm, (com (ow j)).left_comm, H.mul_w])] at half
    refine ⟨1 - e, p.compl, by rw [Bop.rank_one_sub p.idem]; linarith, fun j => ?_⟩
    have k : C.w j * ∑ j, C.v j * (l.op w * l.cond j) = l.op w * l.cond j := by
      simp only [Finset.mul_sum, ← mul_assoc, C.w_mul_v]; simpa using! congr($((read w b).1) * l.cond j)
    rw [← k, mul_assoc, mul_one_sub, kill]; simp
  have b' := b.trans hr.2.le
  have ds := deep_graphOperator H (Bop.deep_zero_iff.2 (h.norm_value b'))
  obtain ⟨z, ez⟩ := Bop.exists_lattice (y.lattice ⊓ twist θ (l.lattice w)) (.of_le (inf_le_left.trans (Bop.deep_iff.1 dy)))
  have dz : z.lattice ≤ ball 0 := ez.trans_le (inf_le_left.trans (Bop.deep_iff.1 dy))
  have piece (j) : (C.w j * (graphKernelOperator H (a w) * z)).len θ ≤ θ * ε * E.rank := by
    have f {c : Bop K} (o : c.On R.sites) : g • c = c := o.fixed fun s i => fix s (.inr i)
    have x := (l.le_lattice b' dz).1 (ez.trans_le inf_le_right) j
    have k := (read w b').2 b (g⁻¹ • (C.w j * H.w 0 * z)) (g⁻¹ • (C.w j * H.w 1 * z)) (Bop.deep_zero_iff.1 (((int j 0).mul (Bop.deep_iff.2 dz)).perm _))
    rw [← Bop.len_perm g, ← Bop.len_perm g θ (_ * _)] at k
    simp only [smul_sub, smul_mul', smul_inv_smul, f oE, f (on_ordOp R _), (oa w b').fixed fun s i => fix s (.inl i), ← mul_assoc E, C.mul_w] at k
    simp only [← Bop.lattice_mul, ← Bop.deep_iff] at x
    rw [← mul_assoc (g • X), ← sub_mul, show ((ordOp K R fun _ => jetMat n _ w) * ((g • X * (C.w j * H.w 0) - C.w j * H.w 1) * z)).len θ = 0 from x.len, zero_add] at k
    simpa only [graphKernelOperator, mul_sub, sub_mul, mul_assoc, ((oa w b').commute (oC j).2 (disjoint_compl_right_iff_subset.2 subset_union_left)).left_comm] using k
  have sum := (Finset.le_sum_of_subadditive (fun x : Bop K => x.len θ) Deep.zero.len.le (Bop.len_add_le (θ := θ)) .univ fun j => C.v j * (C.w j * (graphKernelOperator H (a w) * z))).trans
    (Finset.sum_le_sum fun j _ => ((C.deep_v j).len_mul_left (t := θ) _).trans (piece j))
  simp only [← mul_assoc (C.v _), ← Finset.sum_mul, C.sum, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_succ] at sum
  have w₁ := l.within (Bop.deep_iff.1 dy) w θ; have := Bop.ball_le_preact (Bop.deep_zero_iff.1 ds) θ
  rw [Bop.len_mul] at sum ⊢
  grw [len_triangle y.lattice z.lattice _ (by rw [ez]; within), sum, ez, len_inf]
  exact add_le_add le_rfl (by linear_combination θ * ε * rE.le)

def gauge (k : ℕ) : Cl := (IsAlgClosed.exists_pow_nat_eq (ℓ : Cl) (Nat.pos_of_neZero (4 * ℓ ^ k))).choose

theorem norm_gauge (k) : ‖gauge k‖ = (ℓ : ℝ) ^ (-(4 * ℓ ^ k : ℝ)⁻¹) := by
  have e : ‖gauge k‖ ^ (4 * ℓ ^ k) = (ℓ : ℝ)⁻¹ := by
    rw [← norm_pow, show gauge k ^ _ = _ from (IsAlgClosed.exists_pow_nat_eq (ℓ : Cl) (Nat.pos_of_neZero (4 * ℓ ^ k))).choose_spec,
      ← map_natCast (algebraMap ℚ_[ℓ] Cl), norm_algebraMap', Padic.norm_p]
  rw [← Real.pow_rpow_inv_natCast (norm_nonneg (gauge k)) (NeZero.ne (4 * ℓ ^ k)), e, Real.rpow_neg_eq_inv_rpow]; push_cast; rfl

theorem gauge_pos (k) : 0 < ‖gauge k‖ := norm_gauge k ▸ Real.rpow_pos_of_pos Leaf.ell_gt_zero _

theorem gauge_mem (k w) (h : ‖w‖ ≤ 1) : 1 + gauge k * w ∈ Sheets.disc k := by
  have := Leaf.ell_gt_zero
  grw [Sheets.disc, mem_ofPred, add_sub_cancel_left, norm_mul, h, mul_one, norm_gauge, ← Real.rpow_mul_natCast this.le, ← Real.rpow_neg_one (ℓ : ℝ)]
  exact (congrArg _ (by push_cast; field_simp)).le

def abscissa (k : ℕ) (y : Leaf.Roots ℂ_[ℓ]) : ℂ_[ℓ] := (y ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1) / toC (gauge k)

theorem abscissa_up (k) (y : Leaf.Roots Cl) : abscissa k (Leaf.Roots.up y) = toC ((Sheets.level k y - 1) / gauge k) := by simp [abscissa, Sheets.level]

theorem norm_abscissa {y} (h : ‖y‖ ≤ (ℓ : ℝ) ^ (-d)) (l : d ≤ 1) (k) : ‖abscissa k y‖ ≤ (ℓ : ℝ) ^ ((4⁻¹ - d) / ℓ ^ k) := by
  have p := Leaf.ell_gt_zero; have z : ℓ ≠ 0 := (Fact.out : Nat.Prime ℓ).ne_zero
  have := (le_max_left ..).trans (Leaf.Roots.max_norm ((ℓ : ℚ_[ℓ])⁻¹ ^ k • y)).le
  grw [Leaf.Roots.norm_smul (by simp [z]), Leaf.Roots.smul_apply, mul_one, h, ← Real.rpow_mul p.le, ← Real.rpow_neg_one (ℓ : ℝ)] at this
  rw [abscissa, norm_div, Leaf.norm_toC, div_le_iff₀ (gauge_pos k), norm_gauge, ← Real.rpow_add p, show (4⁻¹ - d) / ℓ ^ k + -(4 * ℓ ^ k : ℝ)⁻¹ = -(d / ℓ ^ k) by ring]
  exact this.trans (max_le (by simp [div_eq_mul_inv]) (Real.rpow_le_rpow_of_exponent_le Leaf.ell_gt.le
    (neg_le_neg (div_le_one_of_le₀ (l.trans (one_le_pow₀ Leaf.ell_gt.le)) (by positivity)))))

variable [NeZero n] {Y : Set (Pt n)}

theorem analytic_abscissa (k) (t : Local.Tame Y) (p : 0 < r) : ∃ f ∈ Leaf.analytic Y, ∀ z ∈ Y, ‖toC (f z) - abscissa k z.base‖ ≤ r := by
  obtain ⟨f, m, h⟩ := (bounded_of_tame t).family_base.near ((ℓ : ℚ_[ℓ])⁻¹ ^ k) _ (mul_pos p (gauge_pos k))
  refine ⟨(gauge k)⁻¹ • (f - 1), Subalgebra.smul_mem _ (sub_mem m (one_mem _)) _, fun z i => ?_⟩
  simpa [abscissa, inv_mul_eq_div, ← sub_div, div_le_iff₀ (gauge_pos k)] using h z i

theorem near_abscissa (k) (p : 0 < r) : ∃ δ > 0, ∀ x y, ‖x - y‖ ≤ δ → ‖abscissa k y - abscissa k x‖ ≤ r := by
  obtain ⟨δ, q, h⟩ := Metric.uniformContinuous_iff_le.1 (Leaf.Roots.uniformContinuous_apply (K := ℂ_[ℓ]) ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) _ (mul_pos p (gauge_pos k))
  refine ⟨δ, q, fun x y l => ?_⟩
  simpa [abscissa, ← sub_div, div_le_iff₀ (gauge_pos k), dist_eq_norm] using h ((dist_eq_norm' y x).trans_le l)

end SteinbergForms.Filling.Chow
