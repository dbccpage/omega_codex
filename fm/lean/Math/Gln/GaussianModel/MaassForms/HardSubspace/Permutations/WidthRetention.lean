import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SortedFlagStacks
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.GaussianMeanWidth

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Galois Finset Function
open scoped BigOperators
variable {K : Lin} [Tensor K] {α β κ ι I : Type*} [Fintype α] [Fintype κ] [Fintype ι] [Fintype I] [DecidableEq I] {h : ℕ} [NeZero h]

def selected (ω : I → Fin h) : Finset I := {i | ω i = 0}

theorem expect_selected {φ d : Finset I → I → ℝ} (p : ∀ S i, 0 ≤ d S i) (l : ∀ S i, φ (S.erase i) i ≤ φ S i + d S i) :
    (𝔼 ω : I → Fin h, ∑ i, φ (selected ω) i) / h ≤ 𝔼 ω : I → Fin h, ∑ i ∈ selected ω, (φ (selected ω) i + d (selected ω) i) := by
  conv_rhs => enter [2, ω]; rw [selected, sum_filter, ← selected]
  rw [expect_sum_comm, expect_sum_comm, sum_div]; refine sum_le_sum fun i _ => ?_
  have e (g : (I → Fin h) → ℝ) : 𝔼 ω, g ω = 𝔼 ω, 𝔼 j, g (update ω i j) := by
    have : Involutive fun p : (I → Fin h) × Fin h => (update p.1 i p.2, p.1 i) := fun p => by simp
    have := Fintype.expect_bijective _ this.bijective _ (g ·.1) fun _ => rfl
    simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using this.symm
  rw [expect_div]; conv_rhs => rw [e]
  refine expect_le_expect fun ω _ => ?_
  simp only [update_self, Fintype.expect_eq_sum_div_card, sum_ite_eq', mem_univ, ite_true, Fintype.card_fin]; gcongr
  by_cases z : ω i = 0
  · rw [← z, update_eq_self]; linarith [p (selected ω) i]
  · convert l _ i; ext j; by_cases n : j = i <;> simp [selected, n, z]

theorem width_nonneg (Q : Partition K α) (f : α → Bool) (X) : 0 ≤ width (Q.map f) X := (abs_nonneg _).trans (abs_sum_grade_sub Q 0 X f)

theorem exists_retained [Complete K] [Nonempty I] [Nonempty κ] (two : Halves K) (packs : (⊤ : SubField K).HasPackings) {Q : Partition K α}
    {X : K.Sub Unit} {π : α → I → β} {y : β → κ → Bool} {u : α → Bool} {c γ d r : ℝ} {T : ℕ}
    (code : Pairwise fun a b => Fintype.card (I × κ) ≤ 16 * hammingDist (fun k : I × κ => y (π a k.1) k.2) fun k => y (π b k.1) k.2)
    (c0 : 0 < c) (d0 : 0 < d) (T0 : 0 < T) (wide : c ≤ width (Q.map u) X * meanPos / 19) (hγ : γ = c / (12 * h))
    (hr : r = √(Fintype.card (I × κ))) (hT : 4 * Fintype.card κ * T ≤ γ * r) {B : (I → Fin h) → K.Sub Unit}
    (splits : ∀ ω, ∀ i ∈ selected ω, SplitsBy Q (π · i) (B ω)) (near : 𝔼 ω, dist X (B ω) ≤ c ^ 2 / 32)
    {C : (I → Fin h) × ι → K.Sub Unit} (near' : 𝔼 k, dist X (C k) ≤ d) :
    ∃ (ω : I → Fin h) (s : Stack Q T) (C' : ι → K.Sub Unit), (∀ i ∈ selected ω, ∀ A, s.Lowers ((π · i) ⁻¹' A)) ∧
      𝔼 k, dist s.U (C' k) ≤ 2 * d / γ ∧ (∀ k A, proj Q A ∈ keeps (C (ω, k)) → proj Q A ∈ keeps (C' k)) ∧
      ∀ {Ω : Lin} [Tensor Ω] (e : Emb K Ω) Z, dist Z (e s.U) ≤ γ ^ 2 →
        γ * r ≤ ∑ i ∈ selected ω, ∑ k, width ((Q.image e).map fun a => y (π a i) k) Z := by
  have h0 : (0 : ℝ) < h := mod_cast NeZero.pos h
  have γ0 : 0 < γ := by rw [hγ]; positivity
  have r0 : 0 < r := by rw [hr]; positivity
  obtain ⟨τ, lip, t⟩ := exists_tilts Q _ code u X
  rw [← hr, show (Fintype.card (I × κ) : ℝ) = r ^ 2 by rw [hr, Real.sq_sqrt (by positivity)]] at t
  obtain ⟨s, k⟩ := exists_stacks two packs Q X (fun i a => π a i) (Sum.elim B C) T0
  choose low cost idle C' dC kC using k
  let φ S i := ∑ k, τ (s S).U (i, k)
  have full ω : r * (3 * c / 4) - r * (8 / c) * dist X (B ω) ≤ ∑ i, φ (selected ω) i := by
    have a := (t (r * (4 / c)) (by positivity)).1 (s (selected ω)).U
    have b : r * (4 / c) * dist X (s (selected ω)).U ≤ r * (4 / c) * (dist X (B ω) + dist X (B ω)) := by
      gcongr; exact (dist_triangle_right _ _ (B ω)).trans (add_le_add le_rfl (idle _ (.inl ω) (splits ω)))
    rw [Fintype.sum_prod_type, show r ^ 2 / (r * (4 / c)) = r * c / 4 by field_simp] at a
    linear_combination a + b + r * wide
  have part : 5 * (γ * r) ≤ 𝔼 ω : I → Fin h, ∑ i ∈ selected ω, φ (selected ω) i := by
    have a := expect_selected (h := h) (φ := φ) (d := fun S i => Fintype.card κ * (2 * dist (s S).U (s (S.erase i)).U))
      (fun _ _ => by positivity) fun S i => by
        rw [← sub_le_iff_le_add', ← sum_sub_distrib, ← nsmul_eq_mul, dist_comm]; exact sum_le_card_nsmul _ _ _ fun k _ => lip ..
    have b := expect_le_expect fun ω (_ : ω ∈ univ) => full ω
    have e := expect_le univ_nonempty fun (ω : I → Fin h) _ => cost (selected ω)
    simp only [sum_add_distrib, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_sum, ← mul_expect] at a b
    have : 6 * (γ * r) ≤ (𝔼 ω : I → Fin h, ∑ i, φ (selected ω) i) / h :=
      calc _ = (r * (3 * c / 4) - r * (8 / c) * (c ^ 2 / 32)) / h := by rw [hγ]; field_simp; ring
        _ ≤ _ := by gcongr; exact le_trans (by gcongr) b
    linarith [mul_le_mul_of_nonneg_left e (Fintype.card κ).cast_nonneg]
  have top S : ∑ i ∈ S, φ S i ≤ 2 * r := by
    have := (t r r0).2 (.id K) (s S).U ⊥ (S ×ˢ univ)
    simp only [width, bot_inf_eq, rk_bot, sum_const_zero, sub_self, dist_of_le bot_le, sum_product, Emb.id_apply] at this
    rw [sq, mul_self_div_self] at this; nlinarith [rk_le_one (s S).U]
  obtain ⟨ω, -, g⟩ : ∃ ω ∈ univ, 4 * (γ * r) ≤ ∑ i ∈ selected ω, φ (selected ω) i - γ * r / d * 𝔼 k, dist X (C (ω, k)) := by
    refine exists_le_of_le_expect univ_nonempty ?_
    rw [← univ_product_univ, expect_product] at near'
    have := mul_le_mul_of_nonneg_left near' (by positivity : 0 ≤ γ * r / d)
    rw [div_mul_cancel₀ _ d0.ne'] at this; rw [expect_sub_distrib, ← mul_expect]; linarith
  refine ⟨ω, s _, fun k => C' (selected ω) (.inr (ω, k)), low _, (expect_le_expect fun k _ => dC ..).trans ?_, fun k => kC _ (.inr (ω, k)),
    fun e Z l => ?_⟩
  · refine le_of_mul_le_mul_left (a := γ * r / d) ?_ (by positivity)
    rw [show γ * r / d * (2 * d / γ) = 2 * r by field_simp]; simp only [Sum.elim_inr]; linarith [top (selected ω), mul_pos γ0 r0]
  have a := (t (r / γ) (by positivity)).2 e (s (selected ω)).U Z (selected ω ×ˢ univ)
  have b : r / γ * dist Z (e (s (selected ω)).U) ≤ γ * r := (mul_le_mul_of_nonneg_left l (by positivity)).trans_eq (by field_simp)
  have : 0 ≤ γ * r / d * 𝔼 k, dist X (C (ω, k)) := mul_nonneg (by positivity) (expect_nonneg fun _ _ => dist_nonneg)
  rw [sum_product, sum_product, show r ^ 2 / (r / γ) = γ * r by field_simp] at a
  linarith

end Maass.HardSubspace₂.Permutations
