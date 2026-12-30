import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.ClosedSpans
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Bounded
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices
import Gln.GaussianModel.SteinbergRankThree.Adic.SaturatedComplete

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Half.Coef Filter Matrix IsUltrametricDist
open scoped Kronecker

variable [Datum] {σ : Scale} {ι U : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (U i)] {α β : Type} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {R : Chart ι} {R' : Chart U} {Λ : ∀ i, Set (α → ι i → Cl)} {s : α → Bop K} {𝕜 : Coef}

theorem ordOp_tens_mul_fst [∀ i, DecidableEq (U i)] (d) {q y} (h : Ordinary q) (k : Ordinary y) :
    ordOp K (R.tens R' d) q * ordOp K R y = ordOp K (R.tens R' d) fun i => q i * y i ⊗ₖ 1 := by
  classical
  conv_lhs => rw [← ordOp_mul_one _ q]
  simp only [← one_kronecker_one]
  rw [ordOp_mul _, ordOp_kronecker .., ordOp_kronecker .., mul_assoc, (commute_ordOp R' R d.symm ..).right_comm, ordOp_one_mul]

theorem ordOp_tens_mul_snd [∀ i, DecidableEq (ι i)] (d) {q y} (h : Ordinary q) (k : Ordinary y) :
    ordOp K (R.tens R' d) q * ordOp K R' y = ordOp K (R.tens R' d) fun i => q i * 1 ⊗ₖ y i := by
  classical
  conv_lhs => rw [← ordOp_mul_one _ q]
  simp only [← one_kronecker_one]
  rw [ordOp_mul _, ordOp_kronecker .., ordOp_kronecker .., mul_assoc, mul_assoc, ordOp_one_mul]

namespace Spanned

private def flat (𝕜 : Coef) (A : Finset α) (n : Type) : (α → n → Cl) →ₗ[𝕜.int] A × n → Cl := ⟨⟨fun v p => v p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private theorem factor [∀ i, DecidableEq (ι i)] [DecidableEq α] (h : Spanned R Λ s) {A : Finset α} {y t w : ∀ i, Matrix (A × ι i) (A × ι i) Cl} {r : Cl}
    (oy : Ordinary y) (ot : Ordinary t) (b : ‖fun a : A => s a‖ ≤ ‖r‖) (e : ∀ᶠ i in σ.𝒰, y i * (t i + w i) = 1)
    (p : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ∀ u, ‖(t i *ᵥ fun p => v p.1 p.2) u‖ ≤ 1) (l : ∀ᶠ i in σ.𝒰, 𝕜.columns (w i) ≤ 𝕜.cube _ (r⁻¹ ^ σ.N i)) :
    ∃ x : A → Bop K, (∀ b, ‖x b‖ ≤ 1) ∧ (∀ S, ↑R.sites ⊆ S → (∀ a ∈ A, (s a).On S) → ∀ b, (x b).On S) ∧
      ∀ a : A, (ordOp K R fun _ => 1) * s a = (ordBlocks K R y *ᵥ x) a := by
  have ow := ((isOrdLat_cube (.pow_N _)).over l).ordinary
  refine ⟨(ordBlocks K R fun i => t i + w i) *ᵥ fun a : A => s a, fun a => ?_,
    fun S l o b => .sum fun a _ => ((on_ordOp ..).mono l).mul (o a a.2), fun a => ?_⟩
  · rw [ordBlocks_add R ot ow, add_mulVec]
    refine (norm_add_le_max ..).trans (max_le (h.test _ _ _ (fun _ _ => ot.submatrix ..) (p.mono fun i p v m => ?_)) ?_)
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => by simpa [mulVec, dotProduct, Fintype.sum_prod_type, Blocks.equiv] using p v m (a, u)
    · exact (Bop.norm_mulVec_le (r := ‖r‖⁻¹) (by positivity) (norm_nonneg r) (norm_ordBlocks_le R (by positivity) (l.mono fun i l u v => by
        simpa using (columns_le_cube.1 l u v).2)) (fun a => (norm_le_pi_norm _ a).trans b) a).trans inv_mul_le_one
  · rw [mulVec_mulVec, ← ordBlocks_mul R oy (ot.add ow), ordBlocks_congr R e, ordBlocks_one, mulVec_diagonal]

theorem exists_near [∀ i, DecidableEq (ι i)] (h : Spanned R Λ s) (A : Finset α) (k : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ∀ a ∈ A, ∀ u, v a u ∈ 𝕜) {ε : ℝ}
    (p : 0 < ε) : ∃ (y : A → α → ∀ i, Matrix (ι i) (ι i) Cl) (x : A → Bop K), (∀ b i w, (fun a u => y b a i u w) ∈ Submodule.span 𝕜.int (Λ i)) ∧
      (∀ b, ∀ a ∈ A, Ordinary (y b a)) ∧ (∀ b, ‖x b‖ ≤ 1) ∧ (∀ S, ↑R.sites ⊆ S → (∀ a ∈ A, (s a).On S) → ∀ b, (x b).On S) ∧
      ∀ a ∈ A, ‖(ordOp K R fun _ => 1) * s a - ∑ b, ordOp K R (y b a) * x b‖ ≤ ε := by
  classical
  obtain ⟨δ, hδ, z, small⟩ := 𝕜.exists_norm_le p
  obtain ⟨r, hr, -, big⟩ := 𝕜.exists_le_norm (max ‖δ‖ ‖fun a : A => s a‖)
  rw [max_le_iff] at big
  have := k.mono fun i k => exists_factors (M := (Submodule.span 𝕜.int (Λ i)).map (flat 𝕜 A _) ⊔ 𝕜.cube _ (δ ^ σ.N i)) (by
    refine (Submodule.forall_mem_sup ..).2 ?_
    rintro _ ⟨v, m, rfl⟩ w c u
    refine add_mem ?_ (c u).1
    induction m using Submodule.span_induction with
    | mem v m => exact k v m _ u.1.2 _
    | zero => exact zero_mem _
    | add v w _ _ a b => exact add_mem a b
    | smul c v _ a => exact mul_mem c.2.1 a)
    le_sup_right (pow_mem hδ _) (pow_mem hr (σ.N i)) (pow_ne_zero _ z) (by grw [norm_pow, norm_pow, big.1])
  simp only [skolem, eventually_and, ← inv_pow] at this
  obtain ⟨Y, t, w, e, tests, bt, bw, one⟩ := this
  have oY := ((isOrdLat_cube (.pow_N r)).over (e.mono fun _ e => e.trans_le inf_le_right)).ordinary
  obtain ⟨x, n, sites, f⟩ := h.factor oY ((isOrdLat_cube (.pow_N _)).over bt).ordinary big.2 one
    (tests.mono fun i t v m => t _ (Submodule.mem_sup_left ⟨v, Submodule.subset_span m, rfl⟩)) bw
  have : ∀ᶠ i in σ.𝒰, ∃ y : A × ι i → Submodule.span 𝕜.int (Λ i), 𝕜.columns (Y i - of fun u v => (y v).1 u.1 u.2) ≤ 𝕜.cube _ (δ ^ σ.N i) := by
    refine e.mono fun i e => ?_
    obtain ⟨a, b, l, l', e⟩ := exists_add_of_columns_le (e.trans_le inf_le_left)
    choose y m k using columns_le.1 l
    exact ⟨fun v => ⟨_, m v⟩, by convert l'; rw [← e, sub_eq_iff_eq_add', add_left_inj]; exact Matrix.ext fun u v => (congrFun (k v) u).symm⟩
  obtain ⟨y, l⟩ := skolem.1 this
  have oz := ((isOrdLat_cube (.pow_N δ)).over l).ordinary
  have oy := oY.sub oz
  have add := ordBlocks_add (K := K) R oz oy
  simp only [sub_sub_cancel, sub_add_cancel] at oy add
  refine ⟨fun b a i => of fun u w => (y i (b, w)).1 a u, x, fun b i w => (y i (b, w)).2,
    fun b a m => oy.submatrix (fun _ u => (⟨a, m⟩, u)) fun _ w => (b, w), n, sites, fun a m => ?_⟩
  rw [f ⟨a, m⟩, add, add_mulVec]
  refine (congrArg norm (add_sub_cancel_right ..)).trans_le ((Bop.norm_mulVec_le p.le zero_le_one (norm_ordBlocks_le R p.le ?_) n _).trans (by simp))
  exact l.mono fun i l u v => (columns_le_cube.1 l u v).2.trans (by grw [norm_pow, small])

theorem exists_eq [∀ i, DecidableEq (ι i)] (h : Spanned R Λ s) (A : Finset α) (𝕜 : Coef) (C : ℝ) :
    ∃ (y : A → A → ∀ i, Matrix (ι i) (ι i) Cl) (x : A → Bop K), (∀ a b, Ordinary (y a b)) ∧ (∀ b, ‖x b‖ ≤ 1) ∧
      (∀ a : A, (ordOp K R fun _ => 1) * s a = ∑ b, ordOp K R (y a b) * x b) ∧ ∀ᶠ i in σ.𝒰, ∀ q : A → ι i → Cl,
        (∀ a u, q a u ∈ 𝕜 ∧ ‖q a u‖ ≤ Real.exp (C * σ.N i)) → (∀ v ∈ Λ i, ‖∑ a, q a ⬝ᵥ v a‖ ≤ 1) → ∀ b w, ‖∑ a, (q a ᵥ* y a b i) w‖ ≤ 1 := by
  classical
  obtain ⟨r, -, z, big⟩ := 𝕜.exists_le_norm (max (Real.exp C) ‖fun a : A => s a‖)
  rw [max_le_iff] at big
  let T (i) := 𝕜.cube _ (r ^ σ.N i) ⊓ .span 𝕜.int {q : A × ι i → Cl | ∀ v ∈ Λ i, ‖q ⬝ᵥ fun p => v p.1 p.2‖ ≤ 1}
  have oT : IsOrdLat T := (isOrdLat_cube (.pow_N r)).inf _
  obtain ⟨a, b, -, ob, e⟩ := (oT.sup (isOrdLat_cube (.pow_N r⁻¹))).exists_basis ((isFull_pow (inv_ne_zero z)).mono (by simp))
  have := e.mono fun _ e => exists_add_of_columns_le e.1.le
  simp only [skolem, eventually_and] at this
  obtain ⟨t, w, lt, lw, sum⟩ := this
  obtain ⟨x, n, -, f⟩ := h.factor (𝕜 := 𝕜) (w := fun i => (w i)ᵀ) ob.transpose.ordinary (oT.over lt).transpose.ordinary big.2
    (sum.mp (e.mono fun i e sum => by rw [← transpose_add, ← transpose_mul, sum, e.2, transpose_one]))
    (lt.mono fun i l v m u => norm_le_of_span (Λ := {q : A × ι i → Cl | ∀ v ∈ Λ i, ‖q ⬝ᵥ fun p => v p.1 p.2‖ ≤ 1})
      (· ⬝ᵥ fun p : A × ι i => v p.1 p.2) ⟨by simp, by simp⟩ (fun _ h => h v m) (columns_le.1 l u).2)
    (lw.mono fun i l => columns_le_cube.2 fun u v => columns_le_cube.1 l v u)
  refine ⟨_, x, fun _ _ => ob.transpose.ordinary.submatrix .., n, f, e.mono fun i e q k t c w => ?_⟩
  have := (entries_inverse_mul (c := of fun (p : A × ι i) (_ : Unit) => q p.1 p.2) e.2 (columns_le.2 fun _ => e.1.ge <| Submodule.mem_sup_left <|
    Submodule.mem_inf.2 ⟨fun p => ⟨(k ..).1, (k ..).2.trans (by grw [mul_comm, Real.exp_nat_mul, norm_pow, big.1])⟩,
      Submodule.subset_span (by simpa [dotProduct, Fintype.sum_prod_type] using t)⟩)).norm_le (c, w) ()
  simpa [mul_apply, vecMul, dotProduct, Fintype.sum_prod_type, mul_comm, Blocks.equiv] using this

theorem tens (h : Spanned R Λ s) (R' : Chart U) (d : Disjoint R.sites R'.sites) (z : ∀ᶠ i in σ.𝒰, 0 ∈ Λ i := by simp) :
    Spanned (R.tens R' d) (fun i => {v | ∀ w, (fun a u => v a (u, w)) ∈ Λ i}) s := fun A q o t => by
  classical
  replace o (a : A) := o a a.2
  obtain ⟨𝕜, k⟩ := (eventually_all.2 fun a => (o a).eventually_coef).exists
  obtain ⟨C, c⟩ := (eventually_all.2 fun a => (o a).1.eventually).exists
  obtain ⟨y, x, oy, n, e, p⟩ := h.exists_eq A 𝕜 C
  have f (a : A) : ordOp K (R.tens R' d) (q a) * s a = ∑ b, (ordOp K (R.tens R' d) fun i => q a i * y a b i ⊗ₖ 1) * x b := by
    simpa [Finset.mul_sum, ← mul_assoc, ordOp_tens_mul_fst d (o a), oy] using congr(ordOp K (R.tens R' d) (q a) * $(e a))
  rw [← A.sum_coe_sort, Fintype.sum_congr _ _ f, Finset.sum_comm]
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => ?_
  grw [← Finset.sum_mul, norm_mul_le, n, mul_one, ← ordOp_sum _]
  refine norm_ordOp_le_one (C := 1) _ ?_
  filter_upwards [p, t, eventually_all.2 k, eventually_all.2 c, z] with i p t k c z u w
  have := p (fun a x => q a i u (x, w.2)) (fun _ _ => ⟨k .., c ..⟩) (fun v m => by
    have := (norm_le_pi_norm _ u).trans (t (fun a x => if x.2 = w.2 then v a x.1 else 0) fun x => by dsimp only; split_ifs <;> assumption)
    rw [← A.sum_coe_sort] at this
    simpa [mulVec, dotProduct, Fintype.sum_prod_type] using this) b w.1
  simpa [Matrix.sum_apply, mul_apply, vecMul, dotProduct, Fintype.sum_prod_type, one_apply] using this

theorem mul {Λ' : ∀ i, Set (β → U i → Cl)} {s' : β → Bop K} (h : Spanned R Λ s) (h' : Spanned R' Λ' s') (d : Disjoint R.sites R'.sites)
    (o : ∀ a, (s a).On (↑R'.sites)ᶜ) (k : ∀ b, ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ' i, ∀ u, v b u ∈ 𝕜) :
    Spanned (R.tens R' d) (fun i => .image2 (fun v w (p : α × β) u => v p.1 u.1 * w p.2 u.2) (Λ i) (Λ' i)) fun p => s p.1 * s' p.2 := fun F q oq t => by
  classical
  obtain ⟨𝕜, k⟩ := ((eventually_all_finset (F.image Prod.snd)).2 fun b _ => (k b).elim fun 𝕜 k =>
    (eventually_ge_atTop 𝕜).mono (q := fun 𝕜 => ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ' i, ∀ u, v b u ∈ 𝕜) fun _ l => k.mono fun _ k v m u => l (k v m u)).exists
  obtain ⟨C, p, b⟩ := ((eventually_gt_atTop 0).and ((eventually_all_finset F).2 fun p _ =>
    eventually_ge_atTop ‖ordOp K (R.tens R' d) (q p) * s p.1‖)).exists
  obtain ⟨y, x, m, oy, n, -, e⟩ := h'.exists_near (F.image Prod.snd) (((eventually_all_finset _).2 k).mono fun _ k v m a l => k a l v m) (inv_pos.2 p)
  simp only [Finset.forall_mem_image] at oy e
  have c (a y) := ((o a).commute_ordOp R' disjoint_compl_left y).left_comm
  have : ∑ p ∈ F, ordOp K (R.tens R' d) (q p) * (s p.1 * s' p.2) =
      ∑ p ∈ F, ordOp K (R.tens R' d) (q p) * s p.1 * ((ordOp K R' fun _ => 1) * s' p.2 - ∑ b, ordOp K R' (y b p.2) * x b) +
        ∑ b, (∑ p ∈ F, (ordOp K (R.tens R' d) fun i => q p i * 1 ⊗ₖ y b p.2 i) * s p.1) * x b := by
    simp only [Finset.sum_mul]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p m => ?_
    simp only [← ordOp_tens_mul_snd d (oq p m) (oy _ m), mul_sub, Finset.mul_sum, mul_assoc, c, sub_add_cancel]
    simp [← mul_assoc, ordOp_tens_mul_snd d (oq p m)]
  rw [this]
  refine (norm_add_le_max ..).trans (max_le ?_ ?_) <;> refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j l => ?_
  · exact (norm_mul_le_of_le (b j l) (e l)).trans mul_inv_le_one
  refine (norm_mul_le_of_le ?_ (n j)).trans (mul_one 1).le
  replace h := (h.mono (Λ' := fun i => insert 0 (Λ i)) (by simp)).tens R' d
  refine h.test F Prod.fst (fun p i => q p i * 1 ⊗ₖ y j p.2 i) (fun p l => (oq p l).mul (.kronecker .one (oy _ l)))
    (t.mono fun i t v k => ?_)
  have : ∑ p ∈ F, (q p i * 1 ⊗ₖ y j p.2 i) *ᵥ v p.1 = ∑ w, ∑ p ∈ F, q p i *ᵥ fun u => v p.1 (u.1, w) * y j p.2 i u.2 w := by
    rw [Finset.sum_comm]; simp only [← mulVec_sum, ← mulVec_mulVec]
    congr! 2; ext; simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, mul_comm]
  rw [this]; refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun w _ => ?_
  obtain z | k := k w
  · simp only [funext_iff] at z; simp [z, ← Pi.zero_def]
  exact norm_le_of_span (v := fun b u => y j b i u w) (fun y : β → U i → Cl => ∑ p ∈ F, q p i *ᵥ fun u => v p.1 (u.1, w) * y p.2 u.2)
    ⟨fun _ _ => by ext; simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib], fun c _ => by
      ext; simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm _ c]⟩ (fun y l => t _ (Set.mem_image2_of_mem k l)) (m j i w)

include σ in
theorem _root_.SteinbergRankThree.Bop.exists_mulVec_of_near [Fintype α] [Finite β] {y : Matrix β α (Bop K)} {s : β → Bop K}
    (h : ∀ ε > 0, ∃ x, (∀ a, ‖x a‖ ≤ 1) ∧ ∀ b, ‖s b - (y *ᵥ x) b‖ ≤ ε) : ∃ x, (∀ a, ‖x a‖ ≤ 1) ∧ s = y *ᵥ x := by
  let c (n : ℕ) := scalarOp K fun i => (ellPow n i)⁻¹
  have e (n b x) : ‖∑ a, -(c n * y b a) * x a + c n * s b‖ ≤ 1 ↔ ‖s b - (y *ᵥ x) b‖ ≤ (ℓ : ℝ)⁻¹ ^ n := by
    have : (0 : ℝ) < ℓ := mod_cast ell_pos
    simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, neg_add_eq_sub, ← mul_sub]
    rw [norm_scalarOp_mul, norm_scalarOp_ellPow_inv, ← le_div_iff₀' (by positivity)]; simp [mulVec, dotProduct]
  have one : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast one_lt_ell)
  have pos : 0 < (ℓ : ℝ)⁻¹ := inv_pos.2 (mod_cast ell_pos)
  obtain ⟨x, n, k⟩ := Bop.exists_solution (fun _ : ℕ × β => .univ) (fun p a => -(c p.1 * y p.2 a)) (fun p => c p.1 * s p.2) fun F =>
    (h _ (pow_pos pos (F.sup Prod.fst))).imp fun x h => ⟨h.1, fun p m => (e ..).2 ((h.2 _).trans (pow_le_pow_of_le_one pos.le one.le (F.le_sup m)))⟩
  exact ⟨x, n, funext fun b => sub_eq_zero.1 (norm_le_zero_iff.1
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le one) fun n => (e ..).1 (k (n, b))))⟩

theorem exists_generators [∀ i, DecidableEq (ι i)] [Finite α] [Finite β] (o : ordOp K R (fun _ => 1) = 1)
    (k : ∀ a, ∃ (𝕜 : Coef) (C : ℝ), ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ∀ u, v a u ∈ 𝕜 ∧ ‖v a u‖ ≤ Real.exp (C * σ.N i)) (e : β → α) :
    ∃ (n : ℕ) (y : Fin n → α → Bop K), (∀ j, Spanned R Λ (y j)) ∧ ∀ s : β → Bop K, Spanned R (fun i => (· ∘ e) '' Λ i) s →
      ∃ x : Fin n → Bop K, (∀ j, ‖x j‖ ≤ 1) ∧ ∀ b, s b = ∑ j, y j (e b) * x j := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  choose F C k using k
  obtain ⟨𝕜, l⟩ := Finite.exists_le F
  obtain ⟨D, l'⟩ := Finite.exists_le C
  obtain ⟨r, -, -, big⟩ := 𝕜.exists_le_norm (Real.exp D)
  rw [← eventually_all] at k
  let f (i) : (α → ι i → Cl) →ₗ[𝕜.int] α × ι i → Cl := ⟨⟨fun v p => v p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨g, og, gen⟩ := IsOrdLat.exists_columns (Y := fun i => (Submodule.span 𝕜.int (Λ i)).map (f i)) <| (isOrdLat_cube (.pow_N r)).mono <|
    k.mono fun i k => (Submodule.map_span_le ..).2 fun v m p => ⟨l _ (k p.1 v m p.2).1, (k p.1 v m p.2).2.trans (by
      grw [l', mul_comm, Real.exp_nat_mul, norm_pow, big])⟩
  let E := (Fintype.equivFin α).symm
  refine ⟨_, fun j a => ordBlocks K R g a (E j), fun j => of_span (𝕜 := 𝕜) (of_ordinary (fun _ => og.ordinary.submatrix ..) (gen.mono fun i gen w => ?_)),
    fun s h => ?_⟩
  · obtain ⟨v, m, e⟩ := gen.le (col_mem _ (E j, w))
    convert m with a u; exact (congrFun e (a, u)).symm
  obtain ⟨x, n, rfl⟩ := Bop.exists_mulVec_of_near (y := (ordBlocks K R g).submatrix e id) (s := s) fun ε p => by
    obtain ⟨y, x, m, -, n, -, near⟩ := h.exists_near (𝕜 := 𝕜) .univ (k.mono fun i k => Set.forall_mem_image.2 fun v m b _ u => l _ (k _ v m u).1) p
    let g' (i) := (g i).submatrix (fun p : (.univ : Finset β) × ι i => (e p.1, p.2)) id
    have : ∀ᶠ i in σ.𝒰, 𝕜.columns (of fun (u : (.univ : Finset β) × ι i) (v : _ × _) => y v.1 u.1 i u.2 v.2) ≤ 𝕜.columns (g' i) := by
      refine gen.mono fun i gen => columns_le.2 fun w => (Submodule.map_span_le (flat 𝕜 _ _) ..).2 (Set.forall_mem_image.2 fun v m => ?_) ⟨_, m w.1 i w.2, rfl⟩
      exact mem_columns.2 ((mem_columns.1 (gen.ge ⟨v, Submodule.subset_span m, rfl⟩)).imp fun x h => ⟨h.1, funext fun p => congrFun h.2 (e p.1, p.2)⟩)
    simp only [columns_le_columns, skolem, eventually_and] at this
    obtain ⟨c, int, eq⟩ := this
    replace eq := (ordBlocks_mul (K := K) R (og.ordinary.submatrix ..) (OrdOver.of_int int).ordinary).symm.trans (ordBlocks_congr R eq)
    refine ⟨ordBlocks K R c *ᵥ x, fun a => ?_, fun b => ?_⟩
    · simpa using Bop.norm_mulVec_le zero_le_one zero_le_one (norm_ordBlocks_le (a := c) R zero_le_one (int.mono fun _ h => by simpa using h.norm_le)) n a
    · have := near b (Finset.mem_univ b)
      rw [o, one_mul] at this; rw [mulVec_mulVec]
      exact (congrArg (‖s b - ·‖) congr(($eq *ᵥ x) ⟨b, Finset.mem_univ b⟩)).trans_le this
  exact ⟨x ∘ E, fun _ => n _, fun b => (E.sum_comp _).symm⟩

end Spanned
end SteinbergRankThree
