import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section
namespace FormsAsCovers.Summit.Transport
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite
open Submodule (span)
open scoped Pointwise

section
variable {K F E ι : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] [Fintype ι] {d : ℕ}

variable (K) in
def IsComb (N : Set F) (a : F) : Prop := ∃ c : K, ∃ b ∈ span Kᵐᵒᵖ N, emb K F c * b = a

theorem exists_swap [Serves K F] (g : 𝔖) {N : Set F} (f : N.Finite) : ∃ θ : Kˣ, ∀ a ∈ N, g • a = emb K F θ * a * emb K F ↑θ⁻¹ := by
  obtain ⟨x, e⟩ := Set.countable_iff_exists_subset_range.1 f.countable
  obtain ⟨_, ⟨θ, rfl⟩, -, h⟩ := Serves.out (K := K) g ∅ x Set.countable_empty (by simp)
  refine ⟨θ, fun a m => ?_⟩
  obtain ⟨n, rfl⟩ := e m
  rw [show emb K F θ * x n = g • x n * emb K F θ from h n, mul_assoc, ← map_mul]; simp

theorem exists_swap_span [Serves K F] (g : 𝔖) {N : Set F} (f : N.Finite) :
    ∃ θ : Kˣ, ∀ a ∈ span Kᵐᵒᵖ ((g • ·) '' N), emb K F θ * a ∈ span Kᵐᵒᵖ N := by
  obtain ⟨θ, h⟩ := exists_swap (K := K) g f
  refine ⟨θ⁻¹, fun a m => Submodule.mem_comap (f := lmul K _).1 (Submodule.span_le.2 ?_ m)⟩
  rintro _ ⟨b, m, rfl⟩
  change emb K F ↑θ⁻¹ * g • b ∈ span Kᵐᵒᵖ N
  rw [h b m, ← mul_assoc, ← mul_assoc, ← map_mul, θ.inv_mul, map_one, one_mul]
  exact Submodule.smul_mem _ (op (↑θ⁻¹ : K)) (Submodule.subset_span m)

theorem exists_left [Serves K F] {A B : Set F} (a : A.Finite) (b : B.Finite) {s : ι → F} {σ y : F} {g : 𝔖} (m : σ ∈ span Kᵐᵒᵖ A) (u : IsUnit σ)
    (h : ∀ α, ev (s α) * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' B) ⊔ ideal K y) :
    ∃ τ, IsComb K A τ ∧ IsUnit τ ∧ ∀ α, ∃ β ∈ span Kᵐᵒᵖ B, ‖τ * s α - β‖ ≤ ‖y‖ := by
  obtain ⟨γ, fix⟩ : ∃ γ : 𝔖, ∀ α, γ • ev (s α) = s α :=
    let ⟨_, c, l⟩ := exists_lies_all (Set.countable_range s)
    let ⟨γ, e⟩ := Site.exists_extend c TestsBoundedBy.even.injective.injOn
    ⟨γ⁻¹, fun α => inv_smul_eq_iff.2 (move_eq _ (l _ ⟨α, rfl⟩) e)⟩
  obtain ⟨δ, eσ : od σ = _⟩ := exists_move_eq TestsBoundedBy.odd σ
  obtain ⟨⟨θ, hθ⟩, η, hη⟩ := And.intro (exists_swap_span (K := K) (γ * g) b) (exists_swap_span (K := K) (γ * δ) a)
  refine ⟨emb K F θ * (γ * δ) • σ, ⟨θ * ↑η⁻¹, _, hη _ (copy_mem_span _ m), by rw [← mul_assoc, ← map_mul]; simp⟩,
    (θ.isUnit.map _).mul (by simpa [isUnit_iff_rank] using u), fun α => ?_⟩
  obtain ⟨β, k, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h α)
  refine ⟨_, hθ (γ • β) (by simpa only [Set.image_image, mul_smul] using copy_mem_span γ k), ?_⟩
  rw [mul_assoc, ← mul_sub, ← fix α, mul_smul, ← eσ, ← smul_mul', ← smul_sub, ← (commute_evenEmbedding_oddEmbedding ..).eq, ← e, add_sub_cancel_left]
  exact (rank_mul_le_right ..).trans ((rank_smul ..).trans_le (rank_mul_le_left ..))

variable (ι) in
theorem exists_defect {ε : ℝ} (p : 0 < ε) : ∃ δ > 0, ∀ {E : Type} [AddCommGroup E] [Module ℚ E] (X : Variety K E d) {R Q} (s : ι → ℕ → X.F), Powers.IsEven X.toPads →
    IsPolytope R → 0 < X.vol R → (∀ α, Rk ((X.Γ R).map (X.act (.mk late (s α)))) (X.Γ Q) < .ofReal (δ * min 1 (X.vol R))) → ∀ t > (0 : ℝ), ∀ᶠ k in late, ∀ᶠ i in late,
      ∃ τ, IsComb K (X.pad R i ∪ 1) τ ∧ IsUnit τ ∧ ∀ α, ∃ β ∈ span Kᵐᵒᵖ (X.pad (Q + t • X.H) i), ‖τ * s α k - β‖ ≤ ε := by
  obtain ⟨m, small⟩ := exists_nat_one_div_lt (div_pos p three_pos)
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt (div_pos p three_pos) (m + 1 + 1)
  obtain ⟨δ, δ0, few⟩ := exists_pos_mul_lt θ0 (Fintype.card ι)
  refine ⟨δ, δ0, fun X R Q s even r pos h t z => ?_⟩
  have u := lt_min one_pos pos
  have k α := X.axioms.eventually_excess (D := R) (D' := Q + t • X.H) (s := s α) <| lt_of_le_of_lt (by
    grw [X.space_le_Γ R, ← X.Γ_le_space (D := Q) (D' := Q + t • X.H) z fun _ => le_rfl]) (h α)
  filter_upwards [eventually_all.2 k] with n k
  filter_upwards [eventually_all.2 k, (even R r _ u).eventually_const_le (u := 1 - ε / 3) (by rw [min_eq_left ((one_le_div u).2 (by simp))]; simpa)] with i e big
  obtain ⟨σ, mem, unit, g, y, l, k⟩ := exists_unit_denominator (K := K) (Λ := X.κ i * min 1 (X.vol R)) (θ := θ) (Set.finite_range (s · n)) (X.finite_pad R i)
    (X.finite_pad (Q + t • X.H) i) (mul_pos (by simpa using X.κ_pos i) u) (by
      refine lt_of_le_of_lt ?_ few
      rw [show tens (.range (s · n)) (X.pad R i) = ⋃ α, tens {s α n} (X.pad R i) by simp only [tens, ← Set.iUnion_mul, ← Set.image_iUnion, Set.iUnion_singleton_eq_range]]
      refine (excess_iUnion ..).trans ((Finset.sum_le_card_nsmul _ _ δ fun α _ => ?_).trans (by simp))
      grw [excess_le_mul ((one_le_inv₀ u).2 (by simp)), mul_inv_cancel_right₀ u.ne', inv_mul_le_iff₀ u, e α, mul_comm]) m.succ_pos
  obtain ⟨τ, a, b, c⟩ := exists_left ((X.finite_pad R i).union (Set.finite_singleton 1)) (X.finite_pad _ i) mem unit fun α => k _ ⟨α, rfl⟩
  exact ⟨τ, a, b, fun α => (c α).imp fun _ c => ⟨c.1, by simp only [one_div, Nat.cast_succ] at l small; linarith [c.2]⟩⟩

end

variable {P ι : Type} [Divisors P] [Fintype ι] {d : ℕ} {X : Model P d} {Y : X.Over} {D U : P → ℝ} {ε : ℝ}

theorem eventually_left {Q N} (q : X.Near D Q) (u : X.Near U N) (big : 0 < X.vol U) {s : ι → ℕ → ℕ → Y.F}
    (m : ∀ α, (fun n => UltraPower.mk late (s α n)) ∈ Y.all.sec D) (p : 0 < ε) : ∀ᶠ n in late, ∀ t > (0 : ℝ), ∀ᶠ k in late, ∀ᶠ i in late,
    ∃ τ : Y.F, IsComb Y.K (F := Y.F) ((Y.variety n).pad (N n) i ∪ 1) τ ∧ IsUnit τ ∧
      ∀ α, ∃ β ∈ span Y.Kᵐᵒᵖ (M := Y.F) ((Y.variety n).pad (Q n + N n + t • (X.chart n).H) i), ‖τ * s α n k - β‖ ≤ ε := by
  obtain ⟨δ, z, h⟩ := exists_defect (K := Y.K) (d := d) ι p
  have l := lt_min one_pos (half_pos big)
  filter_upwards [(Y.tower.tendsto u).eventually_const_le (half_lt_self big), eventually_all.2 fun α =>
    Tendsto.eventually_lt_const (ENNReal.ofReal_pos.2 (mul_pos z l)) ((Tests.Tower.mem_sec (T := Y.tower) q).1 (m α) u)] with n v e
  exact h (Y.variety n) (s · n) ((X.chart n).map Y.change).even (u.2 n) ((half_pos big).trans_le v) fun α => (e α).trans_le (by gcongr)

end FormsAsCovers.Summit.Transport
