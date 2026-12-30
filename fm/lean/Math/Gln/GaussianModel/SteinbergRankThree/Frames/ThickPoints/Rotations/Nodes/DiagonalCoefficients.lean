import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.NodeCoefficientsCollision
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteGrid

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter Finset IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {ρ m : ℕ} {p : Hs}

theorem exists_coeff_monomialAt {P : Type} [Leaf P] (p : P) (β α : Var (P × P) →₀ ℕ) : ∃ (k : ℤ) (a : Var P →₀ ℕ),
    α.degree ≤ β.degree + a.degree ∧ ∀ w, (taylor (p, p) (monomialAt (p, w) α)).coeff β = k * monomialAt p a w := by
  have e (w) : (taylor (p, p) (monomialAt (p, w) α)).coeff β = (∏ j, (coord p j - coord p j) ^ _ * _) * ∏ j, (coord p j - coord w j) ^ _ * _ :=
    (Hermite.coeff_monomialAt ..).trans (Fintype.prod_sum_type _)
  by_cases! h : ∀ j, α (.inl j) ≤ β (.inl j)
  · refine ⟨(∏ j, ((α (.inl j)).choose (β (.inl j)) : ℤ)) * ∏ j, (-1) ^ (α (.inr j) - β (.inr j)) * ((α (.inr j)).choose (β (.inr j)) : ℤ),
      Finsupp.equivFunOnFinite.symm fun j => α (.inr j) - β (.inr j), ?_, fun w => ?_⟩
    · simp only [Finsupp.degree_eq_sum]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc, ← sum_add_distrib (f := fun j => β (.inr j))]
      gcongr; exacts [h _, le_add_tsub]
    · simp only [e, ← neg_sub (coord w _) (coord p _), neg_pow (_ - _), Nat.sub_eq_zero_of_le (h _)]
      simp [monomialAt, prod_mul_distrib]; ring
  · obtain ⟨j, h⟩ := h
    refine ⟨0, .single j α.degree, by simp, fun w => ?_⟩
    rw [e, prod_eq_zero (mem_univ j) (by simp [Nat.sub_ne_zero_of_lt h])]; simp

theorem exists_centre (hp : p ∈ region Hs ρ) (hm : 0 < m) {μ : Var Hs →₀ ℕ} {β : Var (Hs × Hs) →₀ ℕ} (h : β.degree ≤ μ.degree) (n : ℕ) :
    ∃ (S : Finset (Var (Hs × Hs) →₀ ℕ)) (k : _ → ℤ) (a : _ → Var Hs →₀ ℕ),
      (∀ α ∈ S, α.degree + μ.degree ≤ β.degree + (a α).degree ∧ (a α).degree < n) ∧
        ∀ 𝕜, ∀ F ∈ Sec 𝕜 (region (Hs × Hs) ρ) 1, ∀ w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 1 + m)),
          ‖monomialAt p μ w * (taylor (p, p) F).coeff β - ∑ α ∈ S, k α * (monomialAt p (a α) w * (taylor (p, w) F).coeff α)‖₊ ≤
            (ℓ : ℝ≥0)⁻¹ ^ (m * n) := by
  choose k a l e using exists_coeff_monomialAt p β
  have fin : {α | (μ + a α).degree < n}.Finite := (Finsupp.finite_of_degree_lt n).subset fun α => by
    have := l α; simp only [Set.mem_ofPred_eq, map_add]; omega
  refine ⟨fin.toFinset, k, (μ + a ·), fun α o => ⟨by have := l α; rw [map_add]; omega, fin.mem_toFinset.1 o⟩, fun 𝕜 F hF w d => ?_⟩
  have one := inv_le_one_of_one_le₀ one_lt_ell.le
  have o : (p, w) ∈ region _ ρ := mem_region_prod.2 ⟨hp, disc_subset_region hp (inv_pow_mul_height_lt hp (by omega)) d⟩
  have b (x) (h : x ∈ region _ ρ) : ‖F x‖ ≤ 1 := hF.2 x h
  have t : HasSum (fun α => k α * (monomialAt p (μ + a α) w * (taylor (p, w) F).coeff α)) (monomialAt p μ w * (taylor (p, p) F).coeff β) := by
    refine ((Hermite.hasSum_coeff hF.1 b o ?_ β).mul_left _).congr_fun fun α => ?_
    · rintro (j | j)
      exacts [mem_disc_self (z := p) j, (disc_symm d j).trans (pow_le_pow_of_le_one zero_le one (by omega))]
    · rw [e]; simp only [monomialAt, Finsupp.add_apply, pow_add, prod_mul_distrib]; ring
  refine nnnorm_le_of_hasSum (fin.toFinset.hasSum_iff_compl.1 t) fun ⟨α, u⟩ => ?_
  have c : ‖(taylor (p, w) F).coeff α‖₊ ≤ ℓ ^ ((ρ + 1) * α.degree) := by rw [← NNReal.coe_le_coe]; simpa using norm_coeff_le hF.1 b o α
  have le : α.degree ≤ (μ + a α).degree := by have := l α; rw [map_add]; omega
  have := one_lt_ell.le
  have := ell_pos
  grw [nnnorm_mul, nnnorm_intCast_le_one, one_mul, mul_comm, monomialAt, nnnorm_monomial_le d, c, le]
  rw [pow_mul, ← mul_pow, pow_add _ _ m, inv_pow _ (ρ + 1), mul_inv_cancel_left₀ (by positivity), ← pow_mul]
  exact pow_le_pow_of_le_one zero_le one (Nat.mul_le_mul_left _ (not_lt.1 fun l => u (fin.mem_toFinset.2 l)))

variable (σ) in
theorem exists_pointwise : ∃ C : ℕ, ∀ {s τ η : ℝ}, 0 < s → 3 * s ≤ τ → 0 < η → η ≤ τ → ∀ {ρ : ℕ}, ∀ p ∈ region Hs ρ, ∀ m > 0,
    ∃ (Δ : Finset Dˣ) (𝕜 : Coef) (c : σ → ℕ), Δ.card * η ^ 4 ≤ (τ / s) ^ C * τ ^ 4 ∧ IsCount c ∧ ∀ᶠ i in σ.𝒰,
      ∀ (μ : Var Hs →₀ ℕ) (α : Var (Hs × Hs) →₀ ℕ), α.degree + expo s i ≤ μ.degree →
        ∃ r : Dˣ → Jet (Hs × Hs) (expo η i) → Hs → Cl, (∀ δ β, Grows 𝕜 (c i) (r δ β)) ∧
          ∀ 𝕜', ∀ F ∈ Sec 𝕜' (region (Hs × Hs) ρ) 1, ∀ w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 1 + m)),
            ‖monomialAt p μ w * (taylor (p, p) F).coeff α - ∑ δ ∈ Δ, ∑ β, r δ β w * jetOf _ (unitMat δ • p, unitMat δ • w) F β‖₊ ≤
              (ℓ : ℝ≥0)⁻¹ ^ (m * expo (2 * τ) i) := by
  refine (exists_collision σ).imp fun C H s τ η hs hτ hη le ρ p hp m hm => ?_
  obtain ⟨M, hM⟩ := ((IsCount.expo (σ := σ) (2 * τ)).const_mul m).size_le_pow (inv_pos.2 ell_pos)
  obtain ⟨Δ, 𝕜, c, card, count, H⟩ := H hs hτ hη le p hp M
  refine ⟨Δ, 𝕜, c, card, count, ?_⟩
  filter_upwards [H, hM] with i H hM μ γ l
  obtain ⟨S, k, a, deg, near⟩ := exists_centre hp hm (le_self_add.trans l) (expo (2 * τ) i)
  choose! r g H using fun α (o : α ∈ S) => H (a α) α (by have := deg α o; omega) (deg α o).2
  refine ⟨fun δ β w => ∑ α ∈ S, r α δ β w * k α, fun δ β => .sum fun α o =>
    (g α o δ β).mul (.const (n := 0) (intCast_mem ..) (by simpa using nnnorm_intCast_le_one Cl _)), fun 𝕜' F hF w d => ?_⟩
  have d' := disc_mono (pow_le_pow_of_le_one zero_le (inv_le_one_of_one_le₀ one_lt_ell.le) (by omega : ρ + 2 ≤ _)) d
  refine le_of_eq_of_le (congrArg _ ?_) (nnnorm_add_le_of_le (near 𝕜' F hF w d) (nnnorm_sum_le_of_forall_le (s := S) fun α o =>
    (nnnorm_mul (k α : Cl) _).trans_le (mul_le_of_le_one_of_le (nnnorm_intCast_le_one ..) ((H α o 𝕜' F hF w d').trans hM))))
  simp only [mul_sub, sum_sub_distrib, sub_add_sub_cancel, mul_sum, sum_mul, sum_comm (s := S), mul_assoc, mul_left_comm (k _ : Cl)]

end SteinbergRankThree.Rotations
