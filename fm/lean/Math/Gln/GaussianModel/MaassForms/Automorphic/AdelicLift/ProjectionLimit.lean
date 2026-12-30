import Gln.GaussianModel.MaassForms.Adelic.Defs

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {𝒜 : NonUnitalStarSubalgebra ℝ (E →L[ℝ] E)} {A B : E →L[ℝ] E}

def Near (𝒜 : NonUnitalStarSubalgebra ℝ (E →L[ℝ] E)) (X : E →L[ℝ] E) : Prop := ∀ ε > 0, ∃ A ∈ 𝒜, hs (A - X) ≤ ε

theorem near_limit (h : ∀ A ∈ 𝒜, IsHilbertSchmidt₃ A) (m : B ∈ 𝒜) {ι : Type} {l : Filter ι} [l.NeBot] {T : ι → E →L[ℝ] E} (b : ∀ i, ‖T i‖ ≤ 1)
    (t : ∀ v, Tendsto (T · v) l (𝓝 (A v))) (n : ∀ i, Near 𝒜 (T i * B)) : Near 𝒜 (A * B) := fun ε p => by
  obtain ⟨i, a⟩ := (((h B m).tendsto b t).eventually_le_const (half_pos p)).exists
  obtain ⟨X, k, c⟩ := n i _ (half_pos p)
  have s := hs_add_le ((h X k).sub ((h B m).mul_left (T i))) (((h B m).mul_left (T i)).sub ((h B m).mul_left A))
  rw [sub_add_sub_cancel] at s
  exact ⟨X, k, by linarith⟩

theorem inner_star_mul (A : E →L[ℝ] E) (v) : ⟪v, star A (A v)⟫ = ‖A v‖ ^ 2 := by
  simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem near_ker (h : ∀ A ∈ 𝒜, IsHilbertSchmidt₃ A) (m : B ∈ 𝒜) (a : A ∈ 𝒜) : Near 𝒜 (A.ker.starProjection * B) := by
  obtain ⟨t, p, l⟩ := exists_pos_mul_lt one_pos (‖A‖ ^ 2)
  let T := 1 - t • (star A * A)
  have e v : T v = v - t • star A (A v) := rfl
  have n : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun v => by
    have b : ‖star A (A v)‖ ^ 2 ≤ (‖A‖ * ‖A v‖) ^ 2 := by gcongr; exact norm_star A ▸ (star A).le_opNorm (A v)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e, norm_sub_sq_real, inner_smul_right, inner_star_mul, norm_smul, Real.norm_of_nonneg p.le]
    nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg t), mul_nonneg p.le (sq_nonneg ‖A v‖)]
  have k i : T ^ i * B ∈ 𝒜 ∧ ‖T ^ i‖ ≤ 1 := by
    induction i with
    | zero => exact ⟨by simpa, ContinuousLinearMap.norm_id_le⟩
    | succ i k =>
      rw [pow_succ']
      exact ⟨by rw [mul_assoc, sub_mul, one_mul]; exact sub_mem k.1 (mul_mem (SMulMemClass.smul_mem t (mul_mem (star_mem a) a)) k.1),
        by simpa using norm_mul_le_of_le n k.2⟩
  refine near_limit h m (l := atTop) (T := fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ .range n, T ^ i) (fun n => ?_) (fun v => ?_) fun n ε p => ⟨_, ?_, by rw [sub_self]; simp [hs, p.le]⟩
  · rw [norm_smul, norm_inv, Real.norm_natCast]
    exact inv_mul_le_one_of_le₀ (by simpa using norm_sum_le_of_le (.range n) fun i _ => (k i).2) n.cast_nonneg
  · have q : A.ker = T.eqLocus (1 : E →L[ℝ] E) := by
      ext v
      suffices A v = 0 ↔ star A (A v) = 0 by simpa [e, p.ne']
      exact ⟨fun z => by simp [z], fun z => by simpa [z] using (inner_star_mul A v).symm⟩
    simpa [q, birkhoffAverage, birkhoffSum] using! T.tendsto_birkhoffAverage_orthogonalProjection n v
  · rw [smul_mul_assoc, Finset.sum_mul]
    exact 𝒜.smul_mem _ (sum_mem fun i _ => (k i).1)

theorem near_rankOne (h : ∀ A ∈ 𝒜, IsHilbertSchmidt₃ A) (m : B ∈ 𝒜) (s : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) {e : E} (n : ‖e‖ = 1) (z : B e ≠ 0)
    (l : ∀ v, (∀ A ∈ 𝒜, A e = 0 → A v = 0) → ∃ t : ℝ, B v = t • e) (c : ℝ) : Near 𝒜 (c • rankOne ℝ e e) := by
  obtain ⟨b, k⟩ := l e fun _ _ => id
  let J := {W : Submodule ℝ E // ∃ A ∈ 𝒜, A e = 0 ∧ W = A.kerᗮ}
  have : Nonempty J := ⟨_, 0, zero_mem _, rfl, rfl⟩
  have (W : J) : W.1.HasOrthogonalProjection := by obtain ⟨_, A, _, _, rfl⟩ := W; infer_instance
  have : IsDirectedOrder J := ⟨by
    rintro ⟨_, A, a, x, rfl⟩ ⟨_, A', a', x', rfl⟩
    have q v (z : (star A * A + star A' * A') v = 0) : A v = 0 ∧ A' v = 0 := by
      simpa [inner_add_right, inner_star_mul, add_eq_zero_iff_of_nonneg] using congr(⟪v, $z⟫)
    exact ⟨⟨_, _, add_mem (mul_mem (star_mem a) a) (mul_mem (star_mem a') a'), by simp [x, x'], rfl⟩,
      Submodule.orthogonal_le fun v z => (q v z).1, Submodule.orthogonal_le fun v z => (q v z).2⟩⟩
  let V := (⨆ W : J, W.1).topologicalClosureᗮ
  have mem v : v ∈ V ↔ ∀ A ∈ 𝒜, A e = 0 → A v = 0 := by
    simp only [V, Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    exact ⟨fun k A a x => by simpa using k ⟨_, A, a, x, rfl⟩, by rintro k ⟨_, A, a, x, rfl⟩; simpa using k A a x⟩
  have q : Near 𝒜 (V.starProjection * (c / b) • B) := by
    refine near_limit h (𝒜.smul_mem _ m) (l := atTop) (T := fun W : J => W.1ᗮ.starProjection) (fun _ => Submodule.starProjection_norm_le _) (fun v => ?_) ?_
    · simp only [V, Submodule.starProjection_orthogonal_val]
      exact (Submodule.starProjection_tendsto_closure_iSup (fun W : J => W.1) (fun _ _ => id) v).const_sub v
    · rintro ⟨_, A, a, x, rfl⟩
      simpa only [Submodule.orthogonal_orthogonal] using near_ker h (𝒜.smul_mem (c / b) m) a
  convert q using 1
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  obtain ⟨t, r⟩ := l _ ((mem _).1 (V.starProjection_apply_mem w))
  have u := s e (V.starProjection w)
  rw [r, k, real_inner_smul_left, ← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.2 ((mem e).2 fun _ _ => id),
    real_inner_smul_right, real_inner_self_eq_norm_sq, n, one_pow, mul_one] at u
  have : b ≠ 0 := by rintro rfl; simp [k] at z
  simp [real_inner_smul_left, V.inner_starProjection_left_eq_right, s, r, ← u, real_inner_smul_right, real_inner_comm e v]
  field_simp

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} {φ ψ : G ℓ → ℝ}

theorem ofLevel_map (a : OfLevel M φ) (b : OfLevel M ψ) (f : ℝ → ℝ → ℝ) : OfLevel M fun g => f (φ g) (ψ g) :=
  ⟨fun u m g => by rw [a.1 u m, b.1 u m], fun u m g => by rw [a.2 u m, b.2 u m]⟩

variable (ℓ M) in
def smoothOps : NonUnitalStarSubalgebra ℝ (H ℓ →L[ℝ] H ℓ) where
  carrier := {A | ∃ φ, Smooth φ ∧ OfLevel M φ ∧ op φ = A}
  zero_mem' := ⟨0, .zero, ⟨by simp, by simp⟩, by simpa using op_smul (Smooth.zero (ℓ := ℓ)).integrable 0⟩
  add_mem' := by rintro _ _ ⟨φ, a, b, rfl⟩ ⟨ψ, c, d, rfl⟩; exact ⟨_, a.add c, ofLevel_map b d (· + ·), op_add a.integrable c.integrable⟩
  mul_mem' := by rintro _ _ ⟨φ, a, b, rfl⟩ ⟨ψ, c, d, rfl⟩; exact ⟨_, c.conv a.1 a.2, b.conv d, op_conv a.integrable c.integrable⟩
  smul_mem' := by rintro c _ ⟨φ, a, b, rfl⟩; exact ⟨_, a.smul c, ofLevel_map b b fun x _ => c * x, op_smul a.integrable c⟩
  star_mem' := by rintro _ ⟨φ, a, b, rfl⟩; exact ⟨_, a.inv, b.inv, op_inv a.integrable⟩

theorem Near.profile [Decay ℓ] [NullProfiles ℓ] {X} (n : Near (smoothOps ℓ M) X) (h : IsHilbertSchmidt₃ X) (s : X.adjoint = X) :
    ∀ ε > 0, ∃ ψ : Profile (𝔾 ℓ), Smooth ψ ∧ OfLevel M ψ ∧ ψ.star = ψ ∧ hs (op ψ - X) ≤ ε := fun ε p => by
  obtain ⟨_, ⟨φ, a, b, rfl⟩, l⟩ := n _ (half_pos p)
  let θ : G ℓ → ℝ := (2⁻¹ : ℝ) • (φ + fun g => φ g⁻¹)
  have t : Smooth θ := (a.add a.inv).smul _
  have mk (f : G ℓ → ℝ) (n : ∀ g, 0 ≤ f g) (c : Continuous f) (k : HasCompactSupport f) : ∃ ψ : Profile (𝔾 ℓ), ⇑ψ = f :=
    ⟨⟨f, n, fun x => c.comp (continuous_mul_const x), by
      rw [far_self (G := 𝔾 ℓ)]; exact mem_of_superset k.isCompact.compl_mem_cocompact fun _ => image_eq_zero_of_notMem_tsupport⟩, rfl⟩
  obtain ⟨ρ, r⟩ := mk (|θ ·|) (fun _ => abs_nonneg _) t.1.abs t.2.abs
  obtain ⟨χ, g, c, d, e, z⟩ := NullProfiles.null ρ _ (half_pos p)
  obtain ⟨ψ, q⟩ := mk (θ + χ) (fun x => by have : ρ x ≤ χ x := g x; simp only [r, abs_le, Pi.add_apply] at this ⊢; linarith) (t.add c).1 (t.add c).2
  refine ⟨ψ, q ▸ t.add c, q ▸ ofLevel_map (ofLevel_map b b.inv fun x y => 2⁻¹ * (x + y)) (d.of_dvd (one_dvd _)) (· + ·), ?_, ?_⟩
  · ext x
    have : χ x⁻¹ = χ x := congr($e x)
    simp [q, θ, this]; ring
  · have k := (Decay.isHilbertSchmidt a).sub h
    rw [show op ψ - X = (2⁻¹ : ℝ) • (op φ - X + (op φ - X).adjoint) + op χ by
      rw [q, op_add t.integrable c.integrable, op_smul (a.add a.inv).integrable, op_add a.integrable a.inv.integrable, op_inv a.integrable, map_sub, s]
      module]
    grw [hs_add_le ((k.add k.adjoint).smul _) (Decay.isHilbertSchmidt c), hs_smul, hs_add_le k k.adjoint, hs_adjoint, l, z]
    norm_num; linarith

end Maass.Automorphic.Lift
