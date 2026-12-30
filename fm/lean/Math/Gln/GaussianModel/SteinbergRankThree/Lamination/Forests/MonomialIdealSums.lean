import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.NormalCrossings
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.BrianconSkoda
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Slabs

namespace SteinbergRankThree.Lam.Crossing

open GaussianFoundations Maass RankTwoForms Half Finset Filter Topology MeasureTheory Forests
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H ι I κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] [Fintype ι]

def Room (X : Crossing σ P Γ H ι I) (p : Polarisation P Γ) (μ : σ → H → P → ℝ≥0) (top : ι → ℝ) : Prop :=
  ∀ w > 0, ∃ (θ : P → ℝ≥0) (ρ : σ → H → P → ℝ≥0), IsWide p.ω ρ ∧ (∀ᶠ i in σ.𝒰, ∀ g z, μ i g z = ρ i g z * θ z ^ expo w i) ∧
    ∀ a : ι → ℕ, (∀ n, a n ≤ ⌊top n / w⌋₊) → IsNef fun (_ : σ) g z => θ z * ∏ n, X.r n g z ^ a n

variable [IsLamination P Γ H] [Fintype κ] [Nonempty κ] {X : Crossing σ P Γ H ι I} {p : Polarisation P Γ} {L : Label K P Γ H} {j : Cocycle σ P Γ}
  {μ : σ → H → P → ℝ≥0} {top : ι → ℝ} {c : κ → ι → ℝ} {s : L.Fun}

theorem Room.mem_hull (h : X.Room p μ top) (μm : IsMetric μ) (μk : j.Keeps μ) (c₀ : ∀ k, 0 ≤ c k) (c₁ : ∀ k, c k ≤ top) (m : s ∈ L.sections j)
    (l : X.Locally L c s) {F} (o : IsOpen F) (conv : Convex ℝ F) (cF : ∀ k, c k ∈ F) : s ∈ ⨆ a ∈ F, L.T j fun i g z => μ i g z * X.weight a i g z := by
  lamination_instances P Γ H
  have this (k) : Tendsto (fun w : ℝ => fun n => w * (1 - w) * ⌊c k n / w⌋₊) (𝓝[>] 0) (𝓝 (c k)) := tendsto_pi_nhds.2 fun n => by
    convert ((tendsto_nat_floor_mul_div_atTop (c₀ k n)).comp tendsto_inv_nhdsGT_zero).mul ((tendsto_id.const_sub 1).mono_left nhdsWithin_le_nhds) using 2
      <;> simp [div_eq_mul_inv]; ring
  obtain ⟨w, aF, w₀, w₁⟩ := ((eventually_all.2 fun k => (this k).eventually_mem (o.mem_nhds (cF k))).and (Ioo_mem_nhdsGT one_pos)).exists
  have t₀ := mul_pos w₀ (sub_pos.2 w₁)
  obtain ⟨u, u₀, u₁⟩ := exists_between (show w * (1 - w) < w by nlinarith)
  generalize w * (1 - w) = t at *
  obtain ⟨θ, ρ, wide, e, nef⟩ := h w w₀
  let r k g z := ∏ n, X.r n g z ^ ⌊c k n / w⌋₊
  have n (k) : IsNef fun (_ : σ) g z => θ z * r k g z := nef _ fun n => by gcongr; exact c₁ k n
  have n₀ : IsNef fun (_ : σ) (_ : H) => θ := by simpa using nef 0 (by simp)
  have one (k g z) : r k g z ≤ 1 := prod_le_one fun n _ => pow_le_one' (X.le_one n g z) _
  have inv (k) (γ : Γ) (g z) : r k (γ • g) (γ • z) = r k g z := by simp [r, X.invariant]
  have wt : IsWeight fun (_ : σ) g z => univ.sup (r · g z) := .finsetSup fun k _ => .prod fun n _ => (X.isWeight n).pow _
  obtain ⟨C, l⟩ := l.le c₀ m μm μk
  have : s ∈ L.T j fun i g z => μ i g z * univ.sup (r · g z) ^ expo u i := by
    refine (Label.mem_T (μm.1.mul (wt.power (.expo u)))).2 ⟨m, ⌈C⌉, ?_⟩
    simp only [← mul_assoc]
    refine le_of_approx (by simpa only [NNReal.mul_finset_sup] using isNef_sup n) n₀ (fun g z => Finset.sup_le fun k _ => one k g z)
      ((IsNef.size ⌈C⌉).mul (wide.isNef p.ample)) (e.mono fun i e g z => by rw [e, mul_assoc]) (t₀.trans u₀).le u₁ fun η q => ?_
    refine (l _ (((IsMetric.const q).sup_left wt).power (.expo w)) (.of_invariant (by simp [inv])) fun k => ?_).trans fun i g z => by
      dsimp only; grw [mul_assoc, ← Int.le_ceil]
    filter_upwards [X.weight_anti (a := fun n => ⌊c k n / w⌋₊ * w) (b := c k) fun n => (le_div_iff₀ w₀).1 (Nat.floor_le (div_nonneg (c₀ k n) w₀.le)),
      eventually_all.2 fun n => eventually_exponent_nat_mul ⌊c k n / w⌋₊ w] with i a b g z
    grw [a, ← le_max_left, ← le_sup (mem_univ k)]; simp only [weight, b, pow_mul, prod_pow, r, le_rfl]
  refine ((skoda n inv (wide.mul_right (n₀.power (.expo (w - u)))) one μk ?_ t₀.le u₀).trans (iSup₂_le fun a ⟨a₀, a₁⟩ => ?_)) this
  · filter_upwards [e, eventually_exponent_eq_add_sub (t₀.trans u₀).le u₁.le] with i e a g z; rw [e, a]; ring
  refine le_iSup₂_of_le (fun n => ∑ k, ⌊c k n / w⌋₊ * a k) ?_ (T_mono ?_)
  · convert conv.sum_mem (t := univ) (w := (a · / t)) (fun k _ => div_nonneg (a₀ k) t₀.le) (by rw [← sum_div, a₁, div_self t₀.ne']) fun k _ => aF k
    rw [Finset.sum_apply]; exact sum_congr rfl fun k _ => by simp; field
  filter_upwards [eventually_all.2 fun n => scaledExponent_sum (S := univ) fun k _ => mul_nonneg (Nat.cast_nonneg ⌊c k n / w⌋₊) (a₀ k),
    eventually_all.2 fun n => eventually_all.2 fun k => eventually_exponent_nat_mul ⌊c k n / w⌋₊ (a k)] with i a b g z
  simp only [weight, a, b, r, ← prod_pow, ← prod_pow_eq_pow_sum, pow_mul]; rw [Finset.prod_comm]

theorem Room.dim_le (h : X.Room p μ top) (μm : IsMetric μ) (μk : j.Keeps μ) (fin : dim (L.sections j) ≠ ⊤) (c₀ : ∀ k, 0 ≤ c k) (c₁ : ∀ k, c k ≤ top) {N}
    (m : N ≤ L.sections j) (l : ∀ s ∈ N, X.Locally L c s) {ε : ℝ} (o : 0 < ε) :
    dim N ≤ dim (⨆ k, L.T j fun i g z => μ i g z * X.weight (c k · - ε) i g z) := by
  let T a := L.T j fun i g z => μ i g z * X.weight a i g z
  have anti : Antitone T := fun a b l => T_mono ((X.weight_anti l).mono fun i l g z => by grw [l])
  have e : T 0 = L.sections j := by simpa [T, weight] using Label.T_eq_sections μm μk
  refine dim_le_of_slabs anti (fun _ => e ▸ inf_le_left) (e ▸ fin) (e ▸ m) (fun t B b s ⟨x, y⟩ => ?_) o
  obtain rfl | n := B.eq_empty_or_nonempty
  · simp [show s = 0 by simpa using y]
  have := n.to_subtype
  rw [iSup_subtype'] at y
  refine h.mem_hull μm μk (fun _ => le_sup_of_le_left (c₀ _)) (fun _ => sup_le (c₁ _) inf_le_right) (m x) ((l s x).inf (c' := fun b : B => b.1 ⊓ top)
    (.of_iSup y fun b s m => .of_mem μm.1 b (anti inf_le_left m))) (F := {a | deficit c a < t}) (isOpen_lt (by unfold deficit; fun_prop) (by fun_prop))
    (by simpa using (convexOn_deficit c).convex_lt t) fun k => (sum_le_sum fun x _ => ?_).trans_lt (b _ k.2.2 k.1)
  have := c₁ x.1 x.2; simp only [Pi.sup_apply, Pi.inf_apply]; grind

end SteinbergRankThree.Lam.Crossing
