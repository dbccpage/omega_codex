import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.AbelianFibreTheorem

noncomputable section

open Finset Filter Real Discrete FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.Fibres
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Tate

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {G : Ground Λ} [Registers G] {J k ℓ C : ℕ} {A : Finset ℕ} {l : ℝ}
  {Ω : Type} [AddCommGroup Ω] [Finite Ω] {u : Point G Ω}

structure IsCyclotomic (V : PlaceDepths P bad law) (χ : K →* (ZMod k)ˣ) (ℓ C : ℕ)
    (loss : (K → RealFiltration G.Sub) → ℝ) : Prop where
  single : ∀ p : ℕ, p.Prime → p.Coprime k → p ∉ bad ∧ ∃ g, (χ g)⁻¹.1 = p ∧ ∀ g' ≠ g, V p g' = 0
  fibres : ∀ {γ}, Bounds k γ → HasFibres V G.toBundle C γ
  loses : ℓ ∣ k → ∀ {γ}, Bounds k γ → LosesNothing V loss C γ
  lipschitz : ℓ ∣ k → ∀ {γ}, Bounds k γ → ∀ {y y' : K → RealFiltration G.Sub} {a ε : ℝ}, 0 ≤ a →
    (∀ κ, (y κ).IsBounded a) → (∀ κ, dist (y' κ) (y κ) ≤ ε) → loss y' ≤ loss y + C * γ * (a + ε) * ε

def act [NeZero k] (killed : ∀ v : Ω, k • v = 0) (w : ℕ) : (ZMod k)ˣ →* Equiv.Perm Ω :=
  .mk' (fun κ => scale Ω (κ⁻¹.1.val ^ w)) fun a b => by
    rw [← scale_mul killed ((ZMod.val_coe_unit_coprime _).pow_left _) ((ZMod.val_coe_unit_coprime _).pow_left _)]
    exact scale_congr killed (by simp [mul_pow, mul_comm])

theorem four_mul_dist_truncate_le (mark : G.points.IsMark u) {L : ℝ} (le : ‖u‖ ≤ L) (large : 2 ^ 18 ≤ L) :
    4 * dist u.filt (u.filt.truncate (L ^ 3).toNNReal) ≤ exp (-L) := by
  obtain ⟨z, e⟩ := exists_eq_point_of_isMark mark
  have h := RealFiltration.dist_truncate_sq_le _ (tail_le (G := G) z) (L ^ 3).toNNReal
  rw [← e, norm_filt, Real.coe_toNNReal _ (by positivity)] at h
  have sq := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) le 2
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  calc _ ≤ 64 * exp (2 ^ 17 * ‖u‖ ^ 2 + 2 - L ^ 3) := by linarith
    _ ≤ exp 63 * exp (2 ^ 17 * ‖u‖ ^ 2 + 2 - L ^ 3) := by gcongr; linarith [add_one_le_exp 63]
    _ ≤ _ := by
      rw [← exp_add, ← exp_nat_mul, exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left large (sq_nonneg L)]

theorem IsCyclotomic.isComb {V : PlaceDepths P bad law} {χ : K →* (ZMod k)ˣ} {loss : (K → RealFiltration G.Sub) → ℝ}
    (h : IsCyclotomic V χ ℓ C loss) (fits : Fits k l u J A) {C' : ℝ} (hC : 3 * C + 6 ≤ C') (hl : 0 < l)
    (large : 2 ^ 18 + 24 * C ≤ exp l) (fast : C' * l ≤ exp l) (w : ℕ) (β : ℝ) :
    IsComb P ℓ k w (fun y => loss (y ∘ χ)) C' l β (comb P w u J A β) := by
  obtain ⟨bounds, killed, mark, norm, hJ, sub⟩ := fits
  have : NeZero k := ⟨bounds.pos.ne'⟩
  have C₀ : (0 : ℝ) ≤ C := C.cast_nonneg
  have Cl := mul_nonneg C₀ hl.le
  have Cl' := mul_le_mul_of_nonneg_right hC hl.le
  let R (q : ℕ) := (Placement.std Ω 0).perm (scale Ω q)
  let ρ := onRegister ((act killed w).comp χ)
  have single : Single V ρ (fun p => R (p ^ w)) k := fun p hp cop =>
    (h.single p hp cop).imp_right fun ⟨g, e, other⟩ =>
      ⟨g, congrArg (Placement.std Ω 0).perm (scale_congr killed (by simp [e])), other⟩
  have far {x} (hx : C' * l ≤ x) : l < x := by linarith
  have high {x} (hx : C' * l ≤ x) : (exp l ^ 3) ^ C ≤ exp x := by
    rw [← pow_mul, ← exp_nat_mul, exp_le_exp]; push_cast; linarith
  have tiny : exp (-(C' * l)) * exp l ^ 6 * (exp l ^ 3) ^ C ≤ 1 := by
    simp only [← exp_nat_mul, ← exp_add, exp_le_one_iff]; push_cast; linarith
  have trunc := (four_mul_dist_truncate_le mark norm (by linarith)).trans (exp_le_exp.2 (neg_le_neg fast))
  have logM : log (exp l ^ 3) = 3 * l := by simp
  have inv := exp_neg l
  have ε₀ := exp_pos (-(C' * l))
  have L₀ := exp_pos l
  set ε := exp (-(C' * l))
  set L := exp l
  have L₁ : 1 ≤ L := by linarith
  have L₂ : 200 * L ≤ L ^ 2 := by nlinarith
  have L₃ : 200 * L ^ 2 ≤ L ^ 3 := by nlinarith
  have L₆ : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ L₁ (by norm_num)
  have small : ε * L ^ 6 ≤ 1 := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))).trans tiny
  have εL : 200 * ε ≤ L⁻¹ := by
    rw [← one_div, le_div_iff₀ L₀]; linarith [mul_le_mul_of_nonneg_left (L₂.trans L₆) ε₀.le]
  have ε₁ : ε ≤ 1 := by linarith [inv_le_one_of_one_le₀ L₁]
  set y := u.filt.truncate (L ^ 3).toNNReal
  have bounded : y.IsBounded (L ^ 3) :=
    (RealFiltration.isBounded_truncate _ _).mono (Real.coe_toNNReal _ (by positivity)).le
  have ht : HtLE y 0 := (htLE_of_isMark mark).truncate _
  have sized := hasSize_teethMarking ρ (exp_pos β) sub (by linarith) (by linarith) bounded ht
  let η := teethBarycentre P (fun p => R (p ^ w)) y J A β
  have filt (q : ℕ) (v : Point G Ω) : (times q v).filt = R q • v.filt := filt_relabel_perm ..
  have near (x : ℝ) : dist (comb P w u J A β x).filt (η x) ≤ ε :=
    (dist_pool_le P _ prime_teeth fun p _ => by rw [filt, dist_smul]).trans
      ((mul_le_mul_of_nonneg_right weight_teeth_le dist_nonneg).trans trunc)
  have near' (q : ℕ) (x : ℝ) : dist (times q (comb P w u J A β x)).filt (R q • η x) ≤ ε := by
    rw [filt, dist_smul]; exact near x
  have norms (x : ℝ) : ‖η x‖ ≤ ‖comb P w u J A β x‖ + ε :=
    (norm_le_add_dist (comb P w u J A β x).filt _).trans (add_le_add le_rfl (near x))
  refine ⟨fun {x γ δ p} b le hx hp cop hδ depth => ?_, fun {x x'} hx hx' => ?_, fun dvd x δ v hx low up close d => ?_⟩
  · refine ⟨_, _, (near _).trans (by linarith), (near' _ _).trans (by linarith),
      (single.defect_le bounds sub (h.fibres b) (by linarith) sized (far hx) (high hx) hp cop hδ ?_).trans ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hδ) depth
      rw [logM]
      linarith [mul_le_mul_of_nonneg_right (show (C : ℝ) ≤ C' by linarith) (zero_le_two.trans b.two_le)]
    · exact mul_le_mul_of_nonneg_left (inv ▸ inv_anti₀ L₀ (by linarith)) (size_nonneg (smul_nonneg hδ (P.nonneg p)))
  · have : ‖η x‖ ≤ ‖η x'‖ + 3 * (L⁻¹ / 4) := single.norm_le bounds sub (h.fibres bounds) (by linarith) sized (by linarith)
      (by positivity) (by field_simp; linarith) (far hx) (high hx) (far hx') (high hx')
    have back := norm_le_add_dist (η x) (comb P w u J A β x).filt
    rw [dist_comm, norm_filt] at back
    linarith [near x, norms x']
  have δ₀ := (exp_pos _).trans_le low
  have five (x : ℝ) : ‖η x‖ ≤ 5 * L := by linarith [norms x, norm_comb_le_four P (J := J) (A := A) (x := x) w u β]
  have loses := h.loses dvd bounds ρ (δ := δ) (by linarith) (by linarith) (by linarith) sub bounded ht (exp_pos β) (high hx)
    (le_trans (by rw [exp_sub, exp_add]; gcongr; linarith) low) (by rwa [← exp_add]) fun p hp _ h₁ h₂ => by
      have cop := bounds.coprime hp ((far hx).trans_le h₁)
      have pos := smul_nonneg δ₀.le (P.nonneg p)
      have eq := single.mismatch_eq (y := y) bounds sub β (far hx) hp cop δ₀.le 1
      simp only [mul_one] at eq
      have c := (close p hp cop (h₂.trans (by gcongr <;> linarith))).perturb pos
        ((dist_comm ..).trans_le (near _)) ((dist_comm ..).trans_le (near' _ _))
      refine eq.trans_le ((c.defect_le pos (by linarith) (by linarith) (five _)
        ((EuclideanCone.norm_group_smul ..).trans_le (five _))).trans ?_)
      rw [size_smul, P.size_eq hp, div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ ((le_div_iff₀ (by positivity)).2 tiny)) (by positivity)
      linarith [mul_le_mul_of_nonneg_left (L₂.trans L₆) ε₀.le, mul_pos ε₀ L₀]
  have sheet (κ : K) : eta V (exp β) (teethMarking ρ y J A) x κ = R ((χ κ).1.val ^ w) • η x := by
    rw [single.eta_eq bounds sub β (far hx), ← map_inv]
    change R ((χ κ⁻¹)⁻¹.1.val ^ w) • _ = _
    rw [map_inv, inv_inv]
  refine (h.lipschitz dvd bounds (y := δ.toNNReal • eta V (exp β) (teethMarking ρ y J A) x) (a := δ * (4 * L ^ 3))
    (ε := δ * (2 * ε)) (by positivity) (fun κ => ?_) fun κ => ?_).trans ?_
  · rw [Pi.smul_apply, sheet]
    refine (((G.perm _).isBounded_filt (isBounded_pool P _ prime_teeth fun p _ =>
      (G.perm _).isBounded_filt bounded)).smul _).mono ?_
    rw [Real.coe_toNNReal _ δ₀.le]
    gcongr
    exact weight_teeth_le
  · rw [Function.comp_apply, Pi.smul_apply, Pi.smul_apply, sheet, EuclideanCone.dist_smul_smul, filt, dist_smul,
      Real.coe_toNNReal _ δ₀.le]
    gcongr
    rw [← dist_filt] at d
    linarith [near x, dist_triangle v.filt (comb P w u J A β x).filt (η x)]
  · have h₁ : δ ^ 2 / L ^ 3 ≤ δ ^ 2 * L⁻¹ / 2 := by field_simp; linarith
    have h₂ : C * L * (δ * (4 * L ^ 3) + δ * (2 * ε)) * (δ * (2 * ε)) ≤ δ ^ 2 * L⁻¹ / 2 :=
      calc _ ≤ L / 24 * L * (δ * (4 * L ^ 3) + δ * (2 * L ^ 3)) * (δ * (2 * ε)) := by gcongr <;> linarith
        _ ≤ _ := by field_simp; linarith
    rw [inv]
    linarith

end FontaineMazurTheory.DeRham.Tate
