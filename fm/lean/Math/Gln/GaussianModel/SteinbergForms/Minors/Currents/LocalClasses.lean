import Gln.GaussianModel.SteinbergForms.Minors.Currents.VerticalDivisors

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergRankThree.Picard Finset Filter MvPolynomial Topology
open SteinbergRankThree.Bundles (IsUnitFn lg rpow_logNorm)
open scoped NNReal

variable [Datum] {ι α : Type} [Fintype ι] (M : Mesh (ι × Fin 2) (Fin (m + 1))) {k l : ℕ}

namespace Germ
variable (o : Germ ι)

def corner (j : ι × Fin 2) : Fin (m + 1) := o.v j.1 j.2

abbrev stab : Subgroup (ι → Γ) := fixes (Pos.corner o.corner).face

theorem exists_above {z} (s : z ∈ o.star) : ∃ (γ : o.stab) (p : _), Above (γ.1 • z) p := by
  obtain ⟨γ, p, a⟩ := exists_above_smul z
  refine ⟨⟨γ, inv_mem_iff.1 (mem_faceStabiliser.2 fun j k f => ?_)⟩, p, a⟩
  obtain rfl : o.corner j = k := by simpa [Pos.face_corner, hull] using f
  simpa using! a.mem_stab (δ := 1) (j := j) (by simpa using! SteinbergForms.Hs.mem_star.1 (s j.1 j.2))

def lin : AddSubgroup ((o.stab → Spot ι → ℝ) × o.R) where
  carrier := {x | (∀ γ, IsPiecewiseLinear₃ (coords _ _) (x.1 γ) ∧ x.1 γ ∈ M.linear) ∧ ∃ f : _ → ℝ, o.Has 0 (ℓ ^ f ·) x.2 ∧ ∀ (γ : o.stab) z p, Above (γ.1 • z) p → f z = x.1 γ p}
  zero_mem' := ⟨fun _ => ⟨.zero, zero_mem _⟩, 0, by simpa using Has.one, by simp⟩
  add_mem' := fun ⟨a, f, h, e⟩ ⟨b, g, k, d⟩ => ⟨fun γ => ⟨(a γ).1.add (b γ).1, add_mem (a γ).2 (b γ).2⟩, f + g,
    by simpa [NNReal.rpow_add ell_pos.ne'] using h.mul k, fun γ z p s => congr($(e γ z p s) + $(d γ z p s))⟩
  neg_mem' := fun ⟨a, f, h, e⟩ => ⟨fun γ => ⟨(a γ).1.neg, neg_mem (a γ).2⟩, -f,
    by simpa using Has.div (ρ := fun z => ℓ ^ (-f z)) (Has.one.congr fun _ _ => by simp [← NNReal.rpow_add ell_pos.ne']) h, fun γ z p s => congr(-$(e γ z p s))⟩

def deg (k : ℕ) : Submodule ℝ ((o.stab → Spot ι → ℝ) × o.R) := .span ℝ (o.lin M) ^ k

variable {M o} {x y : (o.stab → Spot ι → ℝ) × o.R}

theorem lin_le (h : x ∈ o.lin M) : x ∈ o.deg M 1 := by simpa [deg] using Submodule.subset_span h

theorem mul_mem_deg (a : x ∈ o.deg M k) (b : y ∈ o.deg M l) : x * y ∈ o.deg M (k + l) := by
  rw [deg, pow_add]; exact Submodule.mul_mem_mul a b

theorem one_mem_lin : (1, 0) ∈ o.lin M := by
  obtain ⟨c, h⟩ := exists_has_zero (o := o) (Ratio.of_isTrop .one) fun _ => NNReal.rpow_pos ell_pos
  exact ⟨fun _ => ⟨.one, M.one_mem⟩, 1, h.eq_of_unit Has.one IsUnitFn.ell.inv (by simp) ▸ h, by simp⟩

theorem lin_congr (h : x ∈ o.lin M) {γ δ : o.stab} {p : Spot ι} (f : δ.1 * γ.1⁻¹ ∈ fixes p.face) : x.1 δ p = x.1 γ p := by
  obtain ⟨-, _, -, e⟩ := h
  rw [← e γ (γ.1⁻¹ • p.pts) p (by simpa using above_pts p), e δ _ p (by simpa [mul_smul] using (above_pts p).smul f)]

theorem deg_congr (h : x ∈ o.deg M k) {γ δ : o.stab} {p : Spot ι} (f : δ.1 * γ.1⁻¹ ∈ fixes p.face) : x.1 δ p = x.1 γ p := by
  refine pow_induction h (fun y h => ?_) rfl (by simp +contextual) (by simp +contextual)
  simp only [Prod.fst_prod, Finset.prod_apply]
  exact prod_congr rfl fun i _ => Submodule.span_induction (fun _ h => lin_congr h f) rfl (by simp +contextual) (by simp +contextual) (h i)

theorem lin_eq_zero (h : x ∈ o.lin M) (e : x.1 = 0) : x.2 = 0 := by
  obtain ⟨-, f, h, k⟩ := h
  exact h.unique (Has.one.congr fun z s => let ⟨γ, p, a⟩ := o.exists_above s; by simp [k γ z p a, e])

theorem lin_eq_sum [Fintype α] (h : x ∈ o.lin M) {y : α → _} (k : ∀ a, y a ∈ o.lin M) {c : α → ℚ} (e : x.1 = ∑ a, (c a : ℝ) • (y a).1) :
    x.2 = ∑ a, (c a : ℝ) • (y a).2 := by
  obtain ⟨d, q⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  choose i q using q
  replace q (a) : (i a : ℝ) = d.1 * c a := by simpa using congrArg (Rat.cast (K := ℝ)) (q a)
  have := lin_eq_zero (sub_mem (zsmul_mem h d.1) (sum_mem (t := univ) fun a _ => zsmul_mem (k a) (i a)))
  simpa [← Int.cast_smul_eq_zsmul ℝ, -zsmul_eq_mul, q, mul_smul, ← smul_sum, ← smul_sub, Prod.fst_sum, Prod.snd_sum, sub_eq_zero, e] using this

theorem lin_prod [Fintype α] {y : α → _} (h : ∀ a, y a ∈ o.lin M) (pos : ∀ a, 0 ≤ (y a).1) (e : ∀ γ p, ∃ a, (y a).1 γ p = 0) : ∏ a, (y a).2 = 0 := by
  choose _ f h k using h
  simpa using prod_eq_zero h (fun _ => Has.one) (fun _ => IsUnitFn.one.1) (by simp) fun z s => by
    obtain ⟨γ, p, b⟩ := o.exists_above s
    simp only [k _ γ z p b, nnnorm_one, one_mul]
    exact ⟨fun a => NNReal.one_le_rpow one_lt_ell.le (pos a γ p), (e γ p).imp (by simp +contextual)⟩

end Germ

def families (k : ℕ) : Submodule ℝ (((ι → LeafGroup) → (ι × Fin 2 → Fin (m + 1)) → Spot ι → ℝ) × Poly ι) where
  carrier := {x | ∀ o : Germ ι, ∀ᶠ g in o.𝒰, (fun γ => x.1 (γ.1 • g) o.corner, o.res x.2) ∈ o.deg M k}
  zero_mem' o := .of_forall fun _ => by rw [Prod.snd_zero, map_zero]; exact zero_mem _
  add_mem' a b o := ((a o).and (b o)).mono fun _ h => by simpa using! add_mem h.1 h.2
  smul_mem' c _ a o := (a o).mono fun _ h => by simpa using! Submodule.smul_mem _ c h

variable (ι) in
def verticalIdeal : Ideal (Poly ι) := .span {x | (∃ μ ν : Lines ι, Line.Like μ.1 ν.1 ∧ X μ - X ν = x) ∨ ∀ o : Germ ι, o.res x = 0}

variable {M} {χ : Poly ι →ₗ[ℝ] ℝ}

theorem IsCycle.eq_zero_of_mem_verticalIdeal (h : IsCycle χ) {x} (v : x ∈ verticalIdeal ι) : χ x = 0 := by
  suffices ∀ y, χ (x * y) = 0 by simpa using this 1
  induction v using Submodule.span_induction with
  | mem _ k => obtain ⟨_, _, l, rfl⟩ | k := k; exacts [by simp [sub_mul, h.vertical l], fun _ => h.bounded.eq_zero (by simp [k])]
  | zero => simp
  | add _ _ _ _ a b => simp [add_mul, a, b]
  | smul c x _ a => simp [mul_comm c, mul_assoc, a]

theorem prod_mem_families {x : α → _} {s : Finset α} (h : ∀ a ∈ s, x a ∈ families M k) : ∏ a ∈ s, x a ∈ families M (#s * k) := fun o =>
  ((eventually_all_finset s).2 fun a i => h a i o).mono fun g h => by
    convert! prod_mem_pow h using 1; exacts [pow_mul' .., by ext <;> simp [Prod.fst_prod, Prod.snd_prod]]

theorem exists_hat (x : M.V) {Z} (h : MeasurableSet Z) : ∃ t ∈ verticalIdeal ι, ∀ o : Germ ι, ∀ᶠ g in o.𝒰,
    (fun (γ : o.stab) p => (sweep (M.pt x).face Z).indicator 1 (γ.1 • g) * (M.hat p x : ℝ), o.res t) ∈ o.lin M :=
  let ⟨μ, ν, l, k⟩ := exists_hat_lines (x := x) (measurableSet_sweep h (M.pt x).face) fun _ f _ => smul_mem_sweep f
  ⟨_, Ideal.subset_span (.inl ⟨μ, ν, l, rfl⟩), fun o => (k o).mono fun g ⟨f, h, e⟩ => ⟨fun γ => by
    by_cases c : γ.1 • g ∈ sweep (M.pt x).face Z <;> simp [c, M.isPiecewiseLinear₂, M.hat_mem, IsPiecewiseLinear₃.zero]; exact zero_mem _, f, by simpa using h, fun γ => e γ⟩⟩

theorem exists_expansion (M : Mesh (ι × Fin 2) (Fin (m + 1))) (k) : ∃ (X : Type) (_ : Fintype X) (t : X → Poly ι) (q : X → Fin (k + 1) → Spot ι),
    ∀ o : Germ ι, ∃ γ : X → o.stab, ∀ x ∈ o.deg M (k + 1), x.2 = ∑ y, ryserPolarForm (q y) (x.1 (γ y)) • o.res (t y) := by
  classical
  choose N Z tile cover using fun x : M.V => exists_tiles (M.pt x).face
  let X := Σ x, Fin (N x)
  choose t _ lin using fun y : X => exists_hat y.1 (tile _ y.2).1
  refine ⟨Fin (k + 1) → X, inferInstance, fun y => ∏ i, t (y i), fun y i => M.pt (y i).1, fun o => ?_⟩
  obtain ⟨g, lin⟩ := (eventually_all.2 (lin · o)).exists
  let In (γ : o.stab) (y : X) := γ.1 • g ∈ sweep (M.pt y.1).face (Z _ y.2)
  choose! σ mem using fun y => @id (∃ γ, In γ y)
  have one {x : (o.stab → Spot ι → ℝ) × o.R} (h : x ∈ Submodule.span ℝ (SetLike.coe (o.lin M))) : x.2 = ∑ y, x.1 (σ y) (M.pt y.1) • o.res (t y) := by
    induction h using Submodule.span_induction with
    | mem x h =>
      choose c _ e using fun γ => piecewiseLinear_iff_exists_conical.1 (h.1 γ).1
      simp only [e]
      refine o.lin_eq_sum h lin (funext₂ fun γ p => ((h.1 γ).2 p).trans ?_)
      simp only [← e, Finset.sum_apply, X, Fintype.sum_sigma]
      refine sum_congr rfl fun v _ => ?_
      obtain ⟨j, a, b⟩ := cover v (γ.1 • g)
      rw [Fintype.sum_eq_single j fun i n => by simp [mt (b i) n],
        o.lin_congr h ((tile v j).mem_fixes le_rfl (γ * (σ ⟨v, j⟩)⁻¹).2 (mem ⟨v, j⟩ ⟨γ, a⟩) a)]
      simp [a, mul_comm]
    | zero => simp
    | add _ _ _ _ a b => simp [add_smul, sum_add_distrib, ← a, ← b]
    | smul c _ _ a => simp [mul_smul, ← smul_sum, ← a]
  choose! τ meet using fun y : Fin (k + 1) → X => @id (∃ γ, ∃ p, ∀ i, In γ (y i) ∧ M.hat p (y i).1 ≠ 0)
  refine ⟨τ, fun x h => pow_induction h (fun f h => ?_) (by simp) (fun _ _ a b => by simp [add_smul, sum_add_distrib, a, b])
    fun c _ a => by simp [mul_smul, ← smul_sum, a]⟩
  have l (γ i) : (f i).1 γ ∈ M.linear := Submodule.span_induction (fun _ h => (h.1 γ).2) (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun c _ _ => Submodule.smul_mem _ c) (h i)
  simp only [Prod.snd_prod, Prod.fst_prod, one (h _), map_prod, Finset.prod_apply]
  refine (sum_symm _ _).symm.trans (sum_congr rfl fun y _ => ?_)
  by_cases! c : ∃ γ, ∃ p, ∀ i, In γ (y i) ∧ M.hat p (y i).1 ≠ 0
  · obtain ⟨p, n⟩ := meet y c
    rw [M.ryserPolarForm_prod (l _) fun i => M.near_pt (n i).2]
    simp only [fun i j => o.deg_congr (k := 1) ((pow_one (M := Submodule ℝ _) _).ge (h i))
      ((tile _ (y j).2).mem_fixes le_rfl (τ y * (σ (y j))⁻¹).2 (mem _ ⟨_, (n j).1⟩) (n j).1)]
  · rw [o.lin_prod (fun i => lin (y i)) (fun _ _ _ => mul_nonneg (Set.indicator_nonneg (by simp) _) (by simp)) (by simpa [In, or_iff_not_imp_left] using c)]
    simp

theorem Bounded.exists_le [Fintype α] (h : Bounded χ) (t : α → Poly ι) : ∃ C, ∀ x, ∀ ε > 0,
    (∀ o : Germ ι, ∃ c : α → ℝ, ∑ a, |c a| ≤ ε ∧ o.res x = ∑ a, c a • o.res (t a)) → |χ x| ≤ ε * C := by
  classical
  refine (h (univ.image t)).imp fun C h x ε p k => (inv_mul_le_iff₀ p).1 ?_
  simpa [abs_of_pos p] using h (ε⁻¹ • x) fun o => by
    obtain ⟨c, l, e⟩ := k o
    refine ⟨fun y => ε⁻¹ * ∑ a with t a = y, c a, fun y => ?_, ?_⟩
    · grw [abs_mul, abs_sum_le_sum_abs, sum_le_univ_sum_of_nonneg (by simp), l]; simp [abs_of_pos p, p.ne']
    · simp only [map_smul, mul_smul, ← smul_sum, e, sum_smul]
      rw [← sum_fiberwise_of_maps_to (g := t) (fun _ => mem_image_of_mem t) fun a => c a • o.res (t a)]
      exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl (by simp +contextual))

theorem Bounded.tendsto (h : Bounded χ) {L : Filter α} {x : α → _} (f : ∀ a, x a ∈ families M (k + 1))
    (t : ∀ v p, Tendsto (fun y : α × _ => (x y.1).1 y.2 v p) (L.comap Prod.fst) (𝓝 0)) : Tendsto (fun a => χ (x a).2) L (𝓝 0) := by
  obtain ⟨X, _, T, q, e⟩ := exists_expansion M k
  obtain ⟨C, le⟩ := h.exists_le T
  replace t (v) : Tendsto (fun y : α × (X → _) => ∑ i, |ryserPolarForm (q i) ((x y.1).1 (y.2 i) v)|) (L.comap Prod.fst) (𝓝 0) := by
    simp only [ryserPolarForm_apply]
    exact (tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun S _ => ((t v _).comp (f := fun y : α × (X → _) => (y.1, y.2 i))
      (tendsto_comap_iff.2 tendsto_comap)).const_smul _).abs).mono_right (by simp)
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt p C
  filter_upwards [eventually_comap.1 (eventually_all.2 fun v => (t v).eventually_le_const p)] with a small
  grw [Real.dist_0_eq_abs, le _ δ p fun o => ?_]; linarith
  obtain ⟨⟨g, d⟩, γ, e⟩ := And.intro (f a o).exists (e o)
  exact ⟨_, small (a, fun i => (γ i).1 • g) rfl o.corner, e _ d⟩

end SteinbergForms.Minors
