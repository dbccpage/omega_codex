import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.SmallForms
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.SquareMatricesCost
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta.Upper
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Half Lam MulOpposite Matrix Many.Length
open Fintype (card)
open scoped Kronecker

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {α β B : Type} [Finite α] [Finite β] {S : Set Site} {t : ℝ}

theorem exists_proj_passes (s : S.Countable) {y c : α → Bop K} (n : ∀ a, ‖y a‖ ≤ 1) (o : ∀ a, (y a).On Sᶜ) (o' : ∀ a, (c a).On Sᶜ) (p : 0 < t) :
    ∃ e : Bop K, e.On Sᶜ ∧ (1 - e).rank ≤ opLen (fun a => (y a).val.ker) c / t ∧ ∀ a, ‖y a * c a * e‖ ≤ (ℓ : ℝ) ^ t := by
  obtain ⟨Q, l, r⟩ := exists_lat_le_lead t (passes (fun a => (y a).val.ker) c)
  obtain ⟨e, k, i, rfl⟩ := Bop.exists_proj Q
  obtain ⟨g, fix, off⟩ := Bop.exists_perm_off s _ (fun a => (o a).mul (o' a)) fun _ : Unit => e
  refine ⟨g • e, off (), ?_, fun a => ?_⟩
  · have := mul_excess_lead_le _ _ p.le (within_passes (fun a => (y a).val.ker) c)
    rw [← smul_one g, ← smul_sub, Bop.rank_perm, Bop.rank_one_sub i, le_div_iff₀' p]
    simpa [← r, excess_eq_rank_sub_rank_inf₂, Bop.rank, opLen] using this
  · have : e.lattice ≤ lat e.val.range := le_inf (span_le_iff.1 (by simp)) (Bop.norm_le_one_iff.1 k)
    rw [← fix, ← smul_mul', Bop.norm_perm, ← neg_neg t, Bop.norm_le_iff]
    have := act_mono (y a).val ((le_passes ..).1 (((twist t).mono this).trans l) a)
    rw [act_sup, act_sub] at this
    simpa [Divisible, twist_le_iff, Bop.lattice] using this.trans (sup_le (sub_le_ball_iff.2 (le_bot_iff.1 (Lin.Map.image_le_iff.2 le_rfl))) (Bop.norm_le_one_iff.1 (n a)))

variable {σ : Scale} [AdicField σ K] {ι : σ → Type} [∀ i, Fintype (ι i)]

theorem cost_colength_comp_le (s : IsSpace ι) (Y : α → K.Sub Unit) {c : α → ∀ i, Matrix (ι i) (ι i) Cl} (h : ∀ a, Ordinary (c a)) (f : β → α) :
    (cost (fun b => Y (f b)) fun b => c (f b)) ≤ cost Y c := by
  classical
  obtain ⟨R, one, o, e⟩ := s.cost_exists_chart_markedLength_eq Y
  have := opLen_ordOp (fun b => Y (f b)) s (fun b => o (f b)) fun b => h (f b)
  rw [ordOp_eq_one.2 one, Bop.rank_one, one_mul] at this
  rw [← this, e h]
  unfold opLen
  refine len_mono_right _ ?_ (within_passes ..)
  rw [le_passes]; exact fun b => (le_passes Y fun a => ordOp K R (c a)).1 le_rfl (f b)

def row [DecidableEq B] (q : B → ∀ i, Matrix (ι i) (ι i) Cl) (γ : B) (i : σ) : Matrix (B × ι i) (B × ι i) Cl :=
  .of fun u v => if γ = u.1 then q v.1 i u.2 v.2 else 0

variable [Fintype B] [DecidableEq B]

omit [∀ i, Fintype (ι i)] in
theorem row_eq (q : B → ∀ i, Matrix (ι i) (ι i) Cl) (γ) : row q γ = fun i => ∑ b, single γ b (1 : Cl) ⊗ₖ q b i := by
  ext; simp [row, Matrix.sum_apply, single_apply, ite_and]

omit [∀ i, Fintype (ι i)] in
theorem ordinary_row {q : B → ∀ i, Matrix (ι i) (ι i) Cl} (h : ∀ b, Ordinary (q b)) (γ) : Ordinary (row q γ) :=
  row_eq q γ ▸ .sum fun b _ => .kronecker (.const _) (h b)

theorem mostly_rows [∀ i, DecidableEq (ι i)] [Nonempty B] (sp : IsSpace fun i => B × ι i) {R : Chart ι} (one : ordOp K R (fun _ => 1) = 1)
    (s : S.Countable) (d : Disjoint S R.sites) {π : Bop K} (oπ : π.On S) (nπ : ‖π‖ ≤ 1) {y : α → Bop K} (n : ∀ a, ‖y a‖ ≤ 1)
    (o : ∀ a, (y a).On (S ∪ R.sites)ᶜ) {q : α → B → ∀ i, Matrix (ι i) (ι i) Cl} (h : ∀ a b, Ordinary (q a b)) (p : 0 < t) :
    Mostly (card B * (π.rank * ((cost (fun k : α × B => (y k.1).val.ker) fun k => row (q k.1) k.2) / t)))
      fun x => ∀ a, ‖y a * π * ∑ b, ordOp K R (q a b) * x b‖ ≤ (ℓ : ℝ) ^ t := by
  obtain ⟨T, cT, oT⟩ := Bop.exists_on_family y
  obtain ⟨R', d', one'⟩ := exists_chart_one K (ι := fun _ : σ => B) (.const _) (.of_forall fun _ => ‹_›) ((s.union cT).union R.sites.countable_toSet)
  simp only [Set.disjoint_union_left, Finset.disjoint_coe] at d'
  obtain ⟨⟨dS, dT⟩, dR⟩ := d'
  let E (γ b : B) := ordOp K R' fun _ => single γ b 1
  have ord (γ b : B) : Ordinary fun _ : σ => single γ b (1 : Cl) := .const _
  have hE (γ b b' : B) : E γ b * E b' γ = if b = b' then E γ γ else 0 := by rw [← ordOp_mul]; split_ifs with e <;> simp [e, E]
  have sum : ∑ γ, E γ γ = 1 := by rw [← ordOp_sum R' fun γ _ => ord γ γ, ← ordOp_eq_one.2 one']; simp [sum_single_one]
  have eq (a γ) : ordOp K (R'.tens R dR.symm) (row (q a) γ) = ∑ b, ordOp K R (q a b) * E γ b := by
    rw [row_eq, ordOp_sum (R'.tens R dR.symm) (a := fun b i => single γ b (1 : Cl) ⊗ₖ q a b i) fun b _ => (ord γ b).kronecker (h a b)]
    exact Finset.sum_congr rfl fun b _ => (ordOp_kronecker _ _ _ (ord γ b) (h a b)).trans (commute_ordOp _ _ dR.symm ..)
  obtain ⟨e, oe, r, l⟩ := exists_proj_passes (α := α × B) s (fun k => n k.1) (fun k => (o k.1).mono (by simp))
    (c := fun k => ordOp K (R'.tens R dR.symm) (row (q k.1) k.2)) (fun k => (on_ordOp ..).mono (by sites)) p
  rw [opLen_ordOp _ sp (fun k => by have := o k.1; have := oT k.1; sites) fun k : α × B => ordinary_row (h k.1) k.2,
    ordOp_eq_one.2 (chart_one_tens one' (ordOp_eq_one.1 one) _), Bop.rank_one, one_mul] at r
  refine .of_ker (fun γ => (π * (1 - e)) • ∑ b, E b γ • LinearMap.proj b) ?_ fun x z int a => ?_
  · have := π.rank_nonneg
    grw [← r, ← oπ.rank_mul (.sub .one oe) disjoint_compl_right, dim_mono (B := .pi .univ fun _ => .span _ {π * (1 - e)})]
    · simp [dim_pi, dim_span_op, ENNReal.ofReal_mul]
    · rintro _ ⟨x, -, rfl⟩ γ -; exact Submodule.mem_span_singleton.2 ⟨op _, rfl⟩
  have fix (γ) : e * (π * ∑ b, E b γ * x b) = π * ∑ b, E b γ * x b := by
    rw [← (oπ.commute oe disjoint_compl_right).left_comm, eq_comm]
    simpa [mul_sub, sub_mul, sub_eq_zero, mul_assoc] using z γ
  have : y a * π * ∑ b, ordOp K R (q a b) * x b = ∑ γ, y a * ordOp K (R'.tens R dR.symm) (row (q a) γ) * e * (π * ∑ b, E b γ * x b) := by
    simp only [mul_assoc, fix]
    simp only [← (oπ.commute_ordOp (R'.tens R dR.symm) (by sites) _).left_comm, ← Finset.mul_sum]
    congr 2
    simp only [eq, Finset.sum_mul_sum, mul_assoc, ← mul_assoc (E _ _), hE]
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, ← Finset.sum_mul, sum]
  rw [this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun γ _ => ?_
  have : ‖∑ b, E b γ * x b‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => by
    grw [norm_mul_le, int, mul_one]
    exact norm_ordOp_le_one _ (C := 1) (.of_forall fun _ u v => by rw [single_apply]; split_ifs <;> simp)
  grw [norm_mul_le, l (a, γ), norm_mul_le, nπ, this]; simp

end SteinbergRankThree.Coordinates.Theta.Upper
