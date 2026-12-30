import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.CombBarycentre
import Gln.Reciprocity.FontaineMazur.Fibres.Continuity

noncomputable section

open Finset Filter Real Discrete FontaineMazurTheory.Registers FontaineMazurTheory.Fibres
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Tate

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {G : Ground Λ} [Registers G] (ρ : K →* LocalPerm)
  (R : ℕ → LocalPerm) {y : RealFiltration G.Sub} {J k p C : ℕ} {A : Finset ℕ} {b M l x x' δ γ : ℝ}

omit [Fintype K] in
theorem hasSize_teethMarking (hb : 0 < b) (sub : A ⊆ range J) (hM : 3 ≤ M) (hJ : J + 1 ≤ M) (bounded : y.IsBounded M)
    (ht : HtLE y 0) : HasSize b M (teethMarking ρ y J A) where
  eq_zero u hu := by
    have : 1 ≤ log M := (le_log_iff_exp_le (by linarith)).2 (by linarith [exp_one_lt_three])
    exact funext fun κ => if_neg fun ⟨i, hi, h⟩ =>
      hu (Set.Icc_subset_Icc_left (by linarith) (tooth_subset (mem_range.1 (sub hi)) h))
  isBounded u κ := by
    unfold teethMarking
    split_ifs
    exacts [(G.perm _).isBounded_filt bounded, Pairing.isBounded_zero.mono (by linarith)]
  htLE u κ := by
    refine HtLE.mono (h := 0) ?_ (by positivity)
    unfold teethMarking
    split_ifs
    exacts [ht.filt (G.perm _), htLE_zero]
  jumps := ⟨(range (J + 1)).image fun i : ℕ => -((i : ℝ) / J), (Nat.cast_le.2 card_image_le).trans (by simpa),
    fun u v le h => by
      classical
      refine funext fun κ => if_congr (exists_congr fun i => and_congr_right fun hi => ?_) rfl rfl
      have lt := mem_range.1 (sub hi)
      have h₁ := h _ (mem_image_of_mem _ (mem_range.2 (show i < J + 1 by omega)))
      have h₂ := h _ (mem_image_of_mem _ (mem_range.2 (show i + 1 < J + 1 by omega)))
      push_cast at h₂
      unfold tooth
      generalize -((i : ℝ) / J) = a, -(((i : ℝ) + 1) / J) = c at *
      clear h
      grind⟩

omit [Registers G] in
theorem size_mul_norm_sub_sq_le {d : Λ} (hd : 0 ≤ d) (u v : RealFiltration G.Sub) :
    size d * (‖u‖ - ‖v‖) ^ 2 ≤ defect d u v + defect d v u := by
  unfold defect
  linarith [(abs_le.1 (abs_pairing_le hd u v)).2, (abs_le.1 (abs_pairing_le hd v u)).2]

def Single (k : ℕ) : Prop := ∀ p : ℕ, p.Prime → p.Coprime k → p ∉ bad ∧ ∃ g, ρ g = R p ∧ ∀ g' ≠ g, V p g' = 0

variable (P) in
def teethBarycentre (y : RealFiltration G.Sub) (J : ℕ) (A : Finset ℕ) (β x : ℝ) : RealFiltration G.Sub :=
  pool P (β + x) (teeth J A x) fun p => R p • y

namespace Single

variable {V ρ R} (h : Single V ρ R k) (bounds : Bounds k (exp l)) (sub : A ⊆ range J) (β : ℝ)

include h

theorem sum_eq (hp : p.Prime) (cop : p.Coprime k) (f : Λ → LocalPerm → ℝ) (zero : ∀ g, f 0 g = 0) :
    ∑ g, f (V p g) (ρ g) = f (P p) (R p) := by
  obtain ⟨good, g, e, other⟩ := h p hp cop
  rw [Fintype.sum_eq_single g fun g' ne => by rw [other g' ne, zero], e, ← V.sum_eq good,
    Fintype.sum_eq_single g other]

include bounds sub

theorem eta_eq (far : l < x) (κ : K) : eta V (exp β) (teethMarking ρ y J A) x κ = (ρ κ)⁻¹ • teethBarycentre P R y J A β x := by
  rw [Fibres.eta_eq V (exp_pos β).le (s := teeth J A x) ?_ prime_teeth, teethBarycentre, perm_pool, pool, ← exp_add]
  · refine congrArg _ (barycentre_eq_barycentre fun u => ?_)
    rw [sum_product]
    refine sum_congr rfl fun p hp => ?_
    simp only [teethMarking, if_pos ((mem_teeth sub).1 hp).2, map_mul, map_inv, mul_inv_rev, inv_inv, mul_smul]
    exact h.sum_eq (prime_teeth p hp) (bounds.coprime (prime_teeth p hp) (far.trans_le (of_mem_teeth hp).2.1))
      (fun d g => pairing ((exp (β + x) / p) • d) u ((ρ κ)⁻¹ • g • y)) (by simp)
  · exact fun p hp ne => (mem_teeth sub).2 ⟨hp, by_contra fun h => ne (funext fun κ => if_neg h)⟩

theorem mismatch_eq (far : l < x) (hp : p.Prime) (cop : p.Coprime k) (hδ : 0 ≤ δ) (κ : K) :
    mismatch V p δ (eta V (exp β) (teethMarking ρ y J A) x κ) (fun g => eta V (exp β) (teethMarking ρ y J A) (x + log p) (g * κ)) =
      defect (δ • P p) (teethBarycentre P R y J A β (x + log p)) (R p • teethBarycentre P R y J A β x) +
        defect (δ • P p) (R p • teethBarycentre P R y J A β x) (teethBarycentre P R y J A β (x + log p)) := by
  simp only [h.eta_eq bounds sub β far, h.eta_eq bounds sub β (lt_add_of_lt_of_nonneg far (log_natCast_nonneg p)),
    map_mul, mul_inv_rev, mul_smul]
  generalize teethBarycentre P R y J A β x = u, teethBarycentre P R y J A β (x + log p) = v
  rw [mismatch_perm V hδ, ← h.sum_eq hp cop (fun d g => defect (δ • d) v (g • u) + defect (δ • d) (g • u) v)
    (by simp [defect])]
  refine sum_congr rfl fun g _ => ?_
  have pos : 0 ≤ δ • V p g := smul_nonneg hδ (V.nonneg p g)
  rw [← defect_perm pos (ρ g) u, ← defect_perm pos (ρ g) _ u, smul_inv_smul, add_comm]

variable {β} (fibres : HasFibres V G.toBundle C γ) (le : γ ≤ M) (sized : HasSize (exp β) M (teethMarking ρ y J A))

include fibres le sized

theorem defect_le (far : l < x) (large : M ^ C ≤ exp x) (hp : p.Prime) (cop : p.Coprime k) (hδ : 0 ≤ δ)
    (depth : δ * (C * (γ + log M)) ≤ exp (β + x)) :
    defect (δ • P p) (teethBarycentre P R y J A β (x + log p)) (R p • teethBarycentre P R y J A β x) +
      defect (δ • P p) (R p • teethBarycentre P R y J A β x) (teethBarycentre P R y J A β (x + log p)) ≤ size (δ • P p) * M⁻¹ := by
  have := fibres.far (exp_pos β) le sized large hp (h p hp cop).1 le_rfl hδ (by rwa [← exp_add])
  simp only [Nat.cast_one, one_mul, pow_one, h.mismatch_eq bounds sub β far hp cop hδ, Fintype.expect_const] at this
  rwa [size_smul, P.size_eq hp]

theorem norm_le (hM : 1 ≤ M) {θ : ℝ} (pos : 0 < θ) (small : M⁻¹ ≤ θ ^ 2) (far : l < x) (large : M ^ C ≤ exp x)
    (far' : l < x') (large' : M ^ C ≤ exp x') : ‖teethBarycentre P R y J A β x‖ ≤ ‖teethBarycentre P R y J A β x'‖ + 3 * θ := by
  obtain ⟨r, r₀, r₁, r₂⟩ : ∃ r > 0, r ≤ 1 ∧ 14 * M ^ 2 * r ≤ θ :=
    ⟨min 1 (θ / (14 * M ^ 2)), by positivity, min_le_left .., (le_div_iff₀' (by positivity)).1 (min_le_right ..)⟩
  obtain ⟨x₀, spread, hx₀⟩ := ((eventually_spread (half_pos r₀)).and (eventually_gt_atTop l)).exists
  have jump {x : ℝ} (far : l < x) (large : M ^ C ≤ exp x) : ∀ᶠ X in atTop,
      ∃ X' ∈ Set.Icc X (X + r), |‖teethBarycentre P R y J A β X'‖ - ‖teethBarycentre P R y J A β x‖| ≤ θ := by
    filter_upwards [eventually_ge_atTop (x + x₀)] with X hX
    obtain ⟨p, hp, h₁, h₂⟩ : ∃ p : ℕ, p.Prime ∧ X - x < log p ∧ log p < X - x + r := by
      by_contra none
      have := spread.le_sum (s := ∅) (u := X - x) (v := X - x + r) (by linarith) (by linarith)
        fun p a b c => (none ⟨p, a, b, c⟩).elim
      rw [sum_empty] at this
      linarith
    obtain ⟨δ, hδ, depth⟩ := exists_pos_mul_lt (exp_pos (β + x)) (C * (γ + log M))
    have := (size_mul_norm_sub_sq_le (smul_nonneg hδ.le (P.nonneg p)) _ _).trans
      (h.defect_le bounds sub fibres le sized far large hp (bounds.coprime hp (by linarith)) hδ.le (by linarith))
    rw [size_smul, P.size_eq hp] at this
    have := (le_of_mul_le_mul_left this (mul_pos hδ (Primes.log_prime_pos hp))).trans small
    exact ⟨x + log p, ⟨by linarith, by linarith⟩, abs_le_of_sq_le_sq 
      (by rwa [EuclideanCone.norm_group_smul] at this) pos.le⟩
  obtain ⟨X, ⟨a, ⟨a₁, a₂⟩, ha⟩, ⟨c, ⟨c₁, c₂⟩, hc⟩, hX⟩ :=
    ((jump far large).and ((jump far' large').and (eventually_ge_atTop x₀))).exists
  have near := sized.dist_eta_le V G.dim_eq (exp_pos β) hM (spread.mono (half_le_self r₀.le) le_rfl) r₁
    (x := a) (x' := c) (by linarith) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) 1
  rw [h.eta_eq bounds sub β (by linarith), h.eta_eq bounds sub β (by linarith), dist_smul] at near
  linarith [abs_le.1 ha, abs_le.1 hc, norm_le_add_dist (teethBarycentre P R y J A β c) (teethBarycentre P R y J A β a)]

end Single

end FontaineMazurTheory.DeRham.Tate
