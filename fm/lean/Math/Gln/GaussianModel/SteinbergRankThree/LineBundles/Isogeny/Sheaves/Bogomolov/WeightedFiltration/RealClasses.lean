import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.WeightedInequality
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IntegerLineCone
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.MeanPreservingPlacing
open GaussianFoundations Lin.Sub MeasureTheory Matrix Filter Topology
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι α : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {V : ι → Twist τ ν}
  {M M' Z Z' : Cls ν} {T : ℝ} {F : α → Subsheaf K ν ι} {P : ℝ → Subsheaf K ν ι}

theorem add_deg : (M + M').deg Z = M.deg Z + M'.deg Z := (against Z).map_add ..

theorem sub_deg : (M - M').deg Z = M.deg Z - M'.deg Z := (against Z).map_sub ..

theorem smul_deg : (T • M).deg Z = T * M.deg Z := (against Z).map_smul ..

theorem zero_deg : Cls.deg 0 Z = 0 := (against Z).map_zero

theorem sum_deg {s : Finset α} {M : α → Cls ν} : (∑ a ∈ s, M a).deg Z = ∑ a ∈ s, (M a).deg Z := map_sum (against Z) ..

theorem deg_add : M.deg (Z + Z') = M.deg Z + M.deg Z' := by simp only [deg_swap M, add_deg]

theorem deg_line (f t) : M.deg (.line f t) = t ⬝ᵥ M f *ᵥ t := by
  simp only [deg_line_eq, dotProduct, mulVec, Finset.mul_sum]; congr! 2; ring

@[fun_prop] theorem continuous_deg {X : Type} [TopologicalSpace X] {M : X → Cls ν} (h : Continuous M) : Continuous fun x => (M x).deg Z :=
  (against Z).continuous_of_finiteDimensional.comp h

theorem dot_symm {A : Matrix ν ν ℝ} (h : A.IsSymm) (t x) : t ⬝ᵥ A *ᵥ x = (A *ᵥ t) ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

omit [Fintype ν] in
theorem le_of_even {φ : (ν → ℝ) → (α → ν → ℝ) → ℝ} (c : Continuous φ.uncurry) (s : ∀ (c : ℝ) t w, φ (c • t) (c • w) = c ^ 2 * φ t w)
    (h : ∀ (t : ν → ℤ) (w : α → ν → ℤ), (∀ j, Even (t j)) → φ (t ·) (w · ·) ≤ 0) (t w) : φ t w ≤ 0 := by
  have l (a : ℝ) : Tendsto (fun n : ℝ => n⁻¹ * (2 * ⌈n * a / 2⌉ : ℤ)) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using (tendsto_inv_atTop_zero.mul_const 2).const_add a) ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with n p <;> push_cast
    · rw [le_inv_mul_iff₀ p]; linarith [Int.le_ceil (n * a / 2)]
    · rw [inv_mul_le_iff₀ p, mul_add, mul_inv_cancel_left₀ p.ne']; linarith [Int.ceil_lt_add_one (n * a / 2)]
  refine le_of_tendsto' ((c.tendsto (t, w)).comp ((tendsto_pi_nhds.2 fun j => l (t j)).prodMk_nhds
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => l (w i j)))) fun n => ?_
  exact (s n⁻¹ _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h _ _ fun _ => even_two_mul _))

variable (V Z) in
def chernCls : Cls ν := ∑ j, ((V j).cls.deg Z • (V j).cls - (V j).cls * Z * (V j).cls)

variable (V Z) in
def tiltCls (g : Cls ν) (S : Subsheaf K ν ι) : Cls ν := g * Z * (rk S • g - (2 : ℝ) • cls V S)

theorem deg_chernCls (f t) : (chernCls V Z).deg (.line f t) = chern V Z f t := by
  refine sum_deg.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [sub_deg, smul_deg, ← dot_symm (A := (V j).cls f) (((V j).2 f).map _)]
  simp only [deg_line, Pi.mul_apply, ← mulVec_mulVec]

theorem deg_tiltCls {f} (h : (M f).IsSymm) (t) (S : Subsheaf K ν ι) : (tiltCls V Z M S).deg (.line f t) = tilt V Z f t (-(M f *ᵥ t)) S := by
  simp only [tiltCls, deg_line, Pi.mul_apply, ← mulVec_mulVec, dot_symm h t]
  simp [tilt, sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_neg]; ring

variable [Complete K] [Fintype α]

theorem exists_integral (h : IsWeightedMaximiser V Z T F P) (a b) : ∃ Q : Cls ν, ∀ Z',
    IntervalIntegrable (fun u => (cls V (P u)).deg Z') volume a b ∧ ∫ u in a..b, (cls V (P u)).deg Z' = Q.deg Z' := by
  refine ⟨fun f => .of fun i j => ∫ u in a..b, cls V (P u) f i j, fun Z' => ?_⟩
  have e (M : Cls ν) : M.deg Z' = ∑ p : Bool × ν × ν, M p.1 p.2.1 p.2.2 * Z' p.1 p.2.2 p.2.1 := by simp only [Fintype.sum_prod_type]; rfl
  have k (p : Bool × ν × ν) : IntervalIntegrable (fun u => cls V (P u) p.1 p.2.1 p.2.2 * Z' p.1 p.2.2 p.2.1) volume a b :=
    (((h.integrable _ _ a b).sub (h.integrable _ _ a b)).div_const 4).mul_const _
  simp only [e]
  exact ⟨by simpa only [Finset.sum_fn] using IntervalIntegrable.sum .univ fun p _ => k p, by rw [intervalIntegral.integral_finsetSum fun p _ => k p]; simp⟩

theorem bogomolov_cls (h : IsWeightedMaximiser V Z T F P) {r : ℕ} {u : ℕ → ℝ} (m : Monotone u) (top : P (u 0) = ⊤) (bot : P (u r) = ⊥)
    (z : Z'.Nonneg) {g : ℕ → Cls ν} (s : ∀ i f, (g i f).IsSymm) :
    (chernCls V Z - ∑ i ∈ .range r, (tiltCls V Z (g i) (P (u i)) - tiltCls V Z (g i) (P (u (i + 1))))).deg Z' ≤
      (∫ v in u 0..u r, (cls V (P v)).deg Z') + u 0 * (cls V (⊤ : Subsheaf K ν ι)).deg Z' - T * ∑ a, (cls V (F a)).deg Z' := by
  obtain ⟨Q, q⟩ : ∃ Q : Cls ν, ∀ Z', (∫ v in u 0..u r, (cls V (P v)).deg Z') + u 0 * (cls V (⊤ : Subsheaf K ν ι)).deg Z' -
      T * ∑ a, (cls V (F a)).deg Z' = Q.deg Z' := by
    obtain ⟨Q, q⟩ := exists_integral h (u 0) (u r)
    exact ⟨_, fun Z' => by rw [(q Z').2, ← sum_deg, ← smul_deg, ← smul_deg, ← add_deg, ← sub_deg]⟩
  rw [q]; refine deg_le_of_lines z fun f t => ?_
  simp only [sub_deg, sum_deg, deg_chernCls, deg_tiltCls (s _ f)]
  refine sub_nonpos.1 ?_; rw [Finset.sum_range]
  refine le_of_even (α := Fin r) (φ := fun t w => chern V Z f t - ∑ i : Fin r, (tilt V Z f t (w i) (P (u i)) - tilt V Z f t (w i) (P (u (i + 1)))) -
    Q.deg (.line f t)) ?_ (fun c t w => ?_) (fun t w e => ?_) _ _
  · simp only [chern, tilt, deg_line]; fun_prop
  · simp only [chern, tilt, deg_line, Pi.smul_apply, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1; congr! 2
    all_goals ring
  · have := h.bogomolov (u := fun i : Fin (r + 1) => u i) (fun _ _ l => m l) top bot f e w
    simp only [(h.algebraic _).degree_eq, (h.algebraic_weight _).degree_eq, algebraic_top.degree_eq] at this
    rw [← q]; exact sub_nonpos.2 this
