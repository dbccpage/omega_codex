import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.MovingFamily

noncomputable section

open Finset Real Filter FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.DeRham.Moving

open Integral

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {M : Model} {σ : ∀ p, M.Place p → Equiv.Perm Ω}
  {η η' : ℝ → M.Point Ω} {e e' ν c b : ℝ} {h h' y : M.Point Ω}

theorem exists_prime_of_eventually {f : ℕ → Prop} (h : ∀ᶠ p in atTop, f p) : ∃ p, p.Prime ∧ f p :=
  ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOf_prime).and_eventually h).exists

theorem fibre_error_nonneg (f : M.IsFibre σ η e ν h) : 0 ≤ e := by
  obtain ⟨δ, -, near⟩ := f.near
  obtain ⟨p, hp, le⟩ := exists_prime_of_eventually near
  exact (expect_nonneg fun v _ => Points.Pairing.inducedDist_nonneg ..).trans (le hp)

theorem dist_fibres_le (f : M.IsFibre σ η e ν h) (f' : M.IsFibre σ η' e' ν h')
    (near : ∀ X > 0, dist (η X) (η' X) ≤ c) : dist h h' ≤ e + c + e' := by
  have nonneg : 0 ≤ e + c + e' := by
    linarith [fibre_error_nonneg f, fibre_error_nonneg f', dist_nonneg.trans (near 1 one_pos)]
  suffices dist h h' ^ 2 ≤ dist h h' * (e + c + e') by
    by_contra! lt
    nlinarith
  obtain ⟨δ, pos, ev⟩ := f.near
  obtain ⟨δ', pos', ev'⟩ := f'.near
  obtain ⟨_, ht⟩ := f.height
  obtain ⟨_, ht'⟩ := f'.height
  have hm := lt_min pos pos'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, hp, h₁, h₂, h₃, h₄⟩ := exists_prime_of_eventually (ev.and (ev'.and
    ((M.eventually_pair_le hm ht ht' (half_pos hε)).and (M.eventually_pair_le hm ht' ht (half_pos hε)))))
  have d : 0 ≤ dist h h' := dist_nonneg
  have each (v : M.Place p) : ‖h‖ ^ 2 + ‖h'‖ ^ 2 ≤ (M.atDepth v (min δ δ')).pair h h' +
      (M.atDepth v (min δ δ')).pair h' h + dist h h' * ((M.atDepth v δ).dis (η (p * ν)) (M.relabel (σ p v) h) +
        c + (M.atDepth v δ').dis (η' (p * ν)) (M.relabel (σ p v) h')) := by
    grw [← M.atDepth_dis_mono v hm (min_le_left δ δ'), ← M.atDepth_dis_mono v hm (min_le_right δ δ'),
      ← near (p * ν) (mul_pos (mod_cast hp.pos) f.pos)]
    generalize M.atDepth v (min δ δ') = β
    have a₁ := β.four_points (M.relabel (σ p v) h') (M.relabel (σ p v) h) (η (p * ν)) (M.relabel (σ p v) h)
    have a₂ := β.four_points_dist (M.relabel (σ p v) h) (M.relabel (σ p v) h') (η (p * ν)) (η' (p * ν))
    have a₃ := β.four_points (M.relabel (σ p v) h) (M.relabel (σ p v) h') (η' (p * ν)) (M.relabel (σ p v) h')
    simp only [β.pair_relabel, M.dist_relabel, dist_comm h' h] at a₁ a₂ a₃
    linarith [β.pair_self h, β.pair_self h']
  have mean := le_expect univ_nonempty fun v _ => each v
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const] at mean
  grw [h₁ hp, h₂ hp, h₃, h₄] at mean
  have := M.innerPairing.dis_sq_eq_norm_sq_add_sub_pair h h'
  simp only [Points.innerPairing_dis_eq_dist, Points.innerPairing_pair] at this
  linarith [EuclideanCone.inner_comm h h']

theorem relabel_comm {P : Points} {τ τ' : Equiv.Perm Ω} (comm : Commute τ τ') (y : P.Point Ω) :
    P.relabel τ (P.relabel τ' y) = P.relabel τ' (P.relabel τ y) := by
  rw [P.relabel_relabel, P.relabel_relabel]
  exact congrArg (P.relabel · y) comm.eq

theorem move_fibre_le (f : M.IsFibre σ (M.eta σ y 1 b) e ν h) (hb : 0 < b) {τ : Equiv.Perm Ω}
    (comm : ∀ p v, Commute (σ p v) τ) : M.move τ h ≤ e + 4 * M.move τ y + e := by
  refine dist_fibres_le (η := fun X => M.relabel τ (M.eta σ y 1 b X))
    ⟨f.pos, f.height.imp fun _ ht => M.height_relabel ht τ, ?_⟩ f fun X hX => ?_
  · simpa only [relabel_comm (comm _ _), Points.Pairing.dis_relabel_relabel] using f.near
  · have bar := M.isBarycentre_eta σ y 1 hb hX
    refine ((bar.relabel τ).dist_le bar).trans ?_
    simp only [← relabel_comm (comm _ _), M.dist_relabel, M.integral_const]
    exact mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl hX) dist_nonneg

theorem isFibre_sum_self (f : M.IsFibre σ (M.eta σ y 1 b) e ν h) :
    M.IsFibre (fun p v => (σ p v).prodCongr (σ p v))
      (M.eta (fun p v => (σ p v).prodCongr (σ p v)) (M.sum y y) 1 b) (2 * e) ν (M.sum h h) := by
  obtain ⟨δ, pos, near⟩ := f.near
  obtain ⟨_, ht⟩ := f.height
  refine ⟨f.pos, ⟨_, M.height_sum ht ht⟩, δ, pos, near.mono fun p le hp => ?_⟩
  grw [← le hp, mul_expect]
  refine expect_le_expect fun v _ => ?_
  simp only [Model.eta, M.relabel_prodCongr, M.barycentre_sum]
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (Points.Pairing.inducedDist_nonneg ..))
  rw [Points.Pairing.dis_sum_sum_sq]
  generalize Points.Pairing.dis (Ω := Ω) _ _ _ = t
  nlinarith

theorem shear_fibre_le [AddCommGroup Ω] (f : M.IsFibre σ (M.eta σ y 1 b) e ν h) (hb : 0 < b)
    (additive : ∀ p v a a', σ p v (a + a') = σ p v a + σ p v a') :
    M.move (shear id) (M.sum h h) ≤ 4 * M.move (shear id) (M.sum y y) + 4 * e := by
  have := move_fibre_le (isFibre_sum_self f) hb (τ := shear id) fun p v => by
    refine Equiv.ext fun a => ?_
    simp [additive]
  linarith

theorem move_smul {P : Points} (τ : Equiv.Perm Ω) (a : ℝ≥0) (y : P.Point Ω) :
    P.move τ (a • y) = a * P.move τ y := by
  simp only [Points.move, P.relabel_smul, EuclideanCone.dist_smul_smul]

theorem isFibre_smul {a : ℝ≥0} (f : M.IsFibre σ (M.eta σ y 1 (a * b)) e ν h) (ha : 0 < a) (hb : 0 < b)
    (le : a * e ≤ e') : M.IsFibre σ (M.eta σ (a • y) 1 b) e' ν (a • h) := by
  obtain ⟨δ, pos, near⟩ := f.near
  obtain ⟨_, ht⟩ := f.height
  refine ⟨f.pos, ⟨_, M.height_smul ht a⟩, δ / a, by positivity, near.mono fun p small hp => ?_⟩
  simp only [M.eta_smul σ y ha 1 hb (mul_pos (Nat.cast_pos.2 hp.pos) f.pos), M.relabel_smul, M.atDepth_dis_smul,
    mul_div_cancel₀ δ (NNReal.coe_pos.2 ha).ne', ← mul_expect]
  grw [small hp, le]

theorem isMoving_smul [AddCommGroup Ω] {C θ θ' d x B D A : ℝ} {Θ : ℝ → M.Point Ω} {a : ℝ≥0}
    (m : IsMoving M σ C θ d x (B ^ 2) Θ) (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 ≤ D) (hx : 0 ≤ x) (hθ : 0 ≤ θ)
    (eq : a * B = A * √D) (hA : 1 ≤ A) (le : A ^ 2 * θ ≤ θ') :
    IsMoving M σ (A * C) θ' (d / a) x D fun μ => a • Θ μ := by
  have pos := m.pos
  have le' : A * θ ≤ θ' := le_trans (by gcongr; nlinarith) le
  refine ⟨by positivity, fun μ hμ => ?_, fun μ hμ => M.height_mono (M.height_smul (m.height μ hμ) a) ?_,
    fun μ hμ => ?_, fun X hX => ?_⟩
  · grw [EuclideanCone.norm_smul, m.norm_le μ hμ, sqrt_sq hB]
    linear_combination C * eq
  · have : 0 < μ := one_pos.trans_le hμ.1
    calc _ = θ * x * (a * B) ^ 2 * (d / a * μ) := by field_simp
      _ = A ^ 2 * θ * x * D * (d / a * μ) := by rw [eq, mul_pow, sq_sqrt hD]; ring
      _ ≤ _ := by gcongr
  · grw [← M.smul_sum, move_smul, m.shear μ hμ, sqrt_sq hB, ← le']
    linear_combination θ * eq
  · have depth (q : ℕ) : a * (d / a * X / q) = d * X / q := by field_simp
    simp only [M.relabel_smul, M.atDepth_dis_smul, depth, M.integral_const_mul]
    grw [m.congruent X hX, sqrt_sq hB, ← le']
    linear_combination θ * x * eq

theorem integral_le_of_sq {s : Finset ℕ} {f : ∀ p, M.Place p → ℝ} (pos : 0 < c)
    (le : (M.integral s fun p v => f p v ^ 2) ≤ weight s * c ^ 2) : M.integral s f ≤ weight s * c := by
  have := M.integral_mono (s := s) (f := fun p v => 2 * c * f p v) (g := fun p v => c ^ 2 + f p v ^ 2)
    fun _ _ _ => two_mul_le_add_sq ..
  rw [M.integral_const_mul, M.integral_add, M.integral_const] at this
  nlinarith

end FontaineMazurTheory.DeRham.Moving
