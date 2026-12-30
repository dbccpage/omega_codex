import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.Defs

namespace FormsAsCovers.Graph.Base
open Grand Grand.𝔸 Real GraphBandOrders Matrix Grand.Scalar
open FormsAsCovers.Tube (ι)
open scoped SchwartzMap
noncomputable section

variable {n : ℕ}

theorem exists_represent (a b c : ℤ) (h : a ^ 2 + b * c = -1) : ∃ x y, (c * x ^ 2 - 2 * a * x * y - b * y ^ 2) ^ 2 = 1 := by
  by_cases! one : |c| = 1
  · exact ⟨1, 0, by simp [← sq_abs c, one]⟩
  have z : c ≠ 0 := by rintro rfl; nlinarith
  obtain ⟨q, r, e, r₀, r₁⟩ : ∃ q r, r + c * q = a ∧ 0 ≤ r ∧ r < |c| := ⟨_, _, Int.emod_add_mul_ediv a c, Int.emod_nonneg a z, Int.emod_lt_abs a z⟩
  have k : c * (b + 2 * r * q + c * q ^ 2) = -(r ^ 2 + 1) := by rw [← e] at h; linarith
  have : (b + 2 * r * q + c * q ^ 2).natAbs < c.natAbs := by
    have m := congrArg abs k; rw [abs_mul, abs_neg, abs_of_pos (a := r ^ 2 + 1) (by positivity)] at m
    have : 2 ≤ |c| := by omega
    zify; nlinarith
  obtain ⟨x, y, u⟩ := exists_represent (-r) c (b + 2 * r * q + c * q ^ 2) (by linarith)
  exact ⟨y + q * x, x, by rw [← u, ← e]; ring⟩
termination_by c.natAbs

theorem exists_square_basis {M : Matrix (Fin 2) (Fin 2) ℤ} (s : M * M = -1) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (o : ∀ x y, (A *ᵥ M.map (↑) *ᵥ x) ⬝ᵥ (A *ᵥ M.map (↑) *ᵥ y) = (A *ᵥ x) ⬝ᵥ (A *ᵥ y)) : ∃ u : Fin 2 → ℤ,
    Function.Bijective (fun v : Fin 2 → ℤ => v 0 • u + v 1 • M *ᵥ u) ∧
      ∀ v : Fin 2 → ℤ, ‖WithLp.toLp 2 (A *ᵥ fun i => ((v 0 • u + v 1 • M *ᵥ u) i : ℝ))‖ ^ 2 = |A.det| * ‖ι v‖ ^ 2 := by
  have e i j := congrFun₂ s i j
  simp [Fin.forall_fin_two, mul_apply] at e
  have d : M 1 1 = -M 0 0 := mul_left_cancel₀ (a := M 1 0) (fun z => by nlinarith [z ▸ e.1.1]) (by linarith)
  obtain ⟨x, y, one⟩ := exists_represent (M 0 0) (M 0 1) (M 1 0) (by linarith)
  replace one : (![x, y] 0 * (M *ᵥ ![x, y]) 1 - ![x, y] 1 * (M *ᵥ ![x, y]) 0) ^ 2 = 1 := by
    refine .trans ?_ one; simp [mulVec, dotProduct, d]; ring
  generalize ![x, y] = u at one
  have cast (v : Fin 2 → ℤ) : M.map (↑) *ᵥ (fun i => (v i : ℝ)) = fun i => ((M *ᵥ v) i : ℝ) := by ext; simp [mulVec, dotProduct]
  have k₁ := o (u ·) (u ·); have k₂ := o (u ·) ((M *ᵥ u) ·)
  simp only [cast] at k₁ k₂; rw [mulVec_mulVec, s, neg_mulVec, one_mulVec] at k₂
  refine ⟨u, ?_⟩; generalize M *ᵥ u = w at *
  constructor
  · have m : IsUnit !![u 0, w 0; u 1, w 1] := (isUnit_iff_isUnit_det _).2 (.of_pow_eq_one (n := 2) (by rw [det_fin_two_of]; linarith) two_ne_zero)
    have b : Function.Bijective (!![u 0, w 0; u 1, w 1]).mulVec := ⟨mulVec_injective_of_isUnit m, mulVec_surjective_iff_isUnit.2 m⟩
    convert b using 1
    ext v i; fin_cases i <;> simp [mulVec, dotProduct] <;> ring
  intro v
  have l : A *ᵥ (fun i => ((v 0 • u + v 1 • w) i : ℝ)) = (v 0 : ℝ) • A *ᵥ (u ·) + (v 1 : ℝ) • A *ᵥ (w ·) := by
    rw [← mulVec_smul, ← mulVec_smul, ← mulVec_add]; congr 1; ext; simp
  have det : A.det ^ 2 = ((A *ᵥ (u ·)) 0 * (A *ᵥ (w ·)) 1 - (A *ᵥ (u ·)) 1 * (A *ᵥ (w ·)) 0) ^ 2 := by
    rify at one; simp only [mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]; linear_combination -(A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 * one
  rw [show A *ᵥ (fun i => ((-u) i : ℝ)) = -(A *ᵥ (u ·)) by rw [← mulVec_neg]; congr 1; ext; simp] at k₂
  rw [l]; generalize A *ᵥ (u ·) = a, A *ᵥ (w ·) = b at k₁ k₂ det
  simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply] at k₁ k₂
  replace k₂ : a 0 * b 0 + a 1 * b 1 = 0 := by linarith
  rw [show |A.det| = a 0 ^ 2 + a 1 ^ 2 from (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 (by
    rw [sq_abs, det]; linear_combination (a 0 ^ 2 + a 1 ^ 2) * k₁ - (a 0 * b 0 + a 1 * b 1) * k₂)]
  simp [EuclideanSpace.norm_sq_eq, ι]; linear_combination v 1 ^ 2 * k₁ + 2 * v 0 * v 1 * k₂

theorem rat_mem_lattice_one_iff (t : Fin n → ℚ) : ratToFinite t ∈ lattice (Fin n) 1 ↔ ∀ i, ∃ m : ℤ, m = t i := by simp [𝔸.lattice, AddSubgroup.mem_pi, ratToFinite, algebraMap_mem_Zhat]

def bar (v : Fin n → ℤ) (i : Fin n) : ℤ := if i.1 = 0 then v i else -v i

@[simp] theorem bar_bar (v : Fin n → ℤ) : bar (bar v) = v := by ext; grind [bar]

variable [HasField n] {h g : GL (Fin n) 𝔸} {φ : Exponent n} {θ : ℝ → ℝ}

theorem gauss_cases (n) [HasField n] [IsGauss (Fld n)] : fdeg n = 1 ∨ fdeg n = 2 ∧ ∃ i : (Fld n)ˣ, i * i = -1 := by
  obtain d | c := IsGauss.out (Fld n); exact .inl d
  have z := IsCyclotomicExtension.zeta_spec 4 ℚ (Fld n)
  exact .inr ⟨(IsCyclotomicExtension.Rat.finrank 4 (Fld n)).trans (by decide), .mk0 _ (z.ne_zero (by simp)),
    Units.ext (by simpa [sq] using (z.pow (a := 2) (b := 2) (by simp) rfl).eq_neg_one_of_two_right)⟩

theorem field_degree_eq (n) [HasField n] [RankOne n] : fdeg n = n := by simpa [RankOne.out n, Module.finrank_pi_fintype] using (restrictionCoordinates n).finrank_eq

namespace IsSquareFrame
variable (s : IsSquareFrame h)
include s

theorem mul (m : g ∈ linearGL n) : IsSquareFrame (g * h) := fun i e => by
  rw [show (g * h)⁻¹ * multGL n i * (g * h) = h⁻¹ * (g⁻¹ * (multGL n i * g)) * h by group, ← mem_linearGL.1 m, inv_mul_cancel_left]; exact s i e

theorem dual : IsSquareFrame (twist n * dualGL h) := fun i e => by
  have k : multGL n i = twist n * dualGL (multGL n i⁻¹) * (twist n)⁻¹ := by
    simpa [inverseTransposeOverField, -inverseTransposeOverField_multGL] using (inverseTransposeOverField_multGL (n := n) i⁻¹).symm
  obtain ⟨a, b⟩ := s i⁻¹ (by rw [← _root_.mul_inv_rev, e]; simp)
  rw [k, show (twist n * dualGL h)⁻¹ * _ * _ = dualGL (h⁻¹ * multGL n i⁻¹ * h) by simp only [map_mul, map_inv]; group]
  generalize h⁻¹ * multGL n i⁻¹ * h = J at a b
  refine ⟨?_, Mirror.integral_dual b⟩
  rwa [show (realGL (dualGL J)).1 = (realGL J)⁻¹.1ᵀ from rfl, Units.inv_eq_of_mul_eq_one_right ((mem_orthogonalGroup_iff _ _).1 a), transpose_transpose]

theorem exists_basis [RankOne n] [IsGauss (Fld n)] {A γ k} (m : k ∈ integralGL (Fin n)) (e : h⁻¹ = joinGL A k * ratGL γ) :
    ∃ (U : (Fin n → ℤ) → Fin n → ℤ) (z : _ → Fld n) (t : _), Function.Bijective U ∧ ∀ v, γ.1 *ᵥ mult n (z v) *ᵥ t = (fun i => (U v i : ℚ)) ∧
      z v * z (bar v) = ∑ i, (v i : Fld n) ^ 2 ∧ ‖WithLp.toLp 2 (A.1 *ᵥ fun i => (U v i : ℝ))‖ ^ n = |A.1.det| * ‖ι v‖ ^ n := by
  obtain d | ⟨d, i, sq⟩ := gauss_cases n <;> rw [field_degree_eq] at d <;> subst d
  · refine ⟨id, (· 0), γ⁻¹.1 *ᵥ 1, Function.bijective_id, fun v => ⟨?_, by simp [bar, _root_.sq], by
      simp [EuclideanSpace.norm_eq, ι, mulVec, dotProduct, sqrt_sq_eq_abs]⟩⟩
    rw [map_intCast, intCast_mulVec, mulVec_smul, mulVec_mulVec, γ.mul_inv]; ext j; simp [Subsingleton.elim j 0]
  obtain ⟨a, b⟩ := s i sq
  rw [show h⁻¹ * multGL 2 i * h = joinGL A k * ratGL (γ * unitsMulGL 2 i * γ⁻¹) * (joinGL A k)⁻¹ by
    rw [e, ← inv_inv h, e]; simp only [map_mul, map_inv, multGL, MonoidHom.comp_apply]; group] at a b
  obtain ⟨Q, q⟩ : ∃ Q, γ * unitsMulGL 2 i * γ⁻¹ = Q := ⟨_, rfl⟩
  rw [q] at a b; simp only [map_mul, map_inv, realGL_joinGL, finiteGL_joinGL, mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m] at a b
  choose M int using fun i j => show ∃ z : ℤ, (z : ℚ) = Q.1 i j from algebraMap_mem_Zhat.1 ((mem_integralGL.1 b).1 i j)
  replace int : (of M).map (↑) = Q.1 := Matrix.ext int
  replace q : γ.1 * mult 2 i.1 * γ⁻¹.1 = Q.1 := by rw [← q]; simp [unitsMulGL, -coe_units_inv]
  replace sq : i.1 * i.1 = -1 := congrArg Units.val sq
  have two : of M * of M = -1 := map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
    have : Q.1 * Q.1 = -1 := by rw [← q]; simp only [mul_assoc, Units.inv_mul_cancel_left]; rw [← mul_assoc (mult 2 _), ← map_mul, sq]; simp [-coe_units_inv]
    simp only [Matrix.map_mul]; simp [int, this, Matrix.map_neg])
  obtain ⟨u, bij, norm⟩ := exists_square_basis two (A := A.1) fun x y => by
    have k x : A.1 *ᵥ (of M).map (↑) *ᵥ x = (A * realGL (ratGL Q) * A⁻¹).1 *ᵥ A.1 *ᵥ x := by
      rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
      congr 2; ext i j; exact .trans (by simp) (congrArg (fun B => (B i j : ℝ)) int)
    rw [k, k, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec _ _ᵀ, (mem_orthogonalGroup_iff' _ _).1 a, one_mulVec]
  refine ⟨_, fun v => v 0 + v 1 • i.1, γ⁻¹.1 *ᵥ (u ·), bij, fun v => ⟨?_, by simp [bar]; linear_combination -(v 1 : Fld 2) ^ 2 * sq, norm v⟩⟩
  rw [map_add, map_intCast, map_zsmul, add_mulVec, intCast_mulVec, smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul]
  simp only [mulVec_mulVec, ← mul_assoc, γ.mul_inv, q, ← int, one_mulVec]
  ext j; fin_cases j <;> simp [mulVec, dotProduct] <;> ring

theorem exists_lattice [NeZero n] [RankOne n] [IsGauss (Fld n)] : ∃ (z : (Fin n → ℤ) → Fld n) (t : Fin n → ℚ), Function.Injective (fun v => mult n (z v) *ᵥ t) ∧
    (∀ v, z v * z (bar v) = ∑ i, (v i : Fld n) ^ 2) ∧ ∀ F : 𝓢(Euc (Fin n), ℝ), IsRadial F → ∀ X > 0,
      (∀ u, (h • Test.cell F 0 1) (addr X u) ≠ 0 → ∃ v, mult n (z v) *ᵥ t = u) ∧
      ∀ v, (h • Test.cell F 0 1) (addr X (mult n (z v) *ᵥ t)) = F (node (log (X ^ n) + log (absDet h)) (.refl ℝ _) v) := by
  classical
  obtain ⟨A, γ, k, m, e⟩ := exists_joinGL_mul h⁻¹
  obtain ⟨U, z, t, bij, b⟩ := s.exists_basis m e
  refine ⟨z, t, fun u v e => bij.1 ?_, (b · |>.2.1), fun F r X pos => ?_⟩
  · simpa [(b _).1, funext_iff, -mulVec_mulVec] using congrArg (γ.1 *ᵥ ·) e
  have val u : (h • Test.cell F 0 1) (addr X u) =
      if ratToFinite (γ.1 *ᵥ u) ∈ lattice (Fin n) 1 then F (X⁻¹ • WithLp.toLp 2 (A.1 *ᵥ fun i => ((γ.1 *ᵥ u) i : ℝ))) else 0 := by
    have : (ratGL γ).1 *ᵥ addr X u = addr X (γ.1 *ᵥ u) := by
      ext i <;> simp [addr_apply, mulVec, dotProduct, ratGL, Prod.fst_sum, Prod.snd_sum, Finset.sum_div, mul_div]
    rw [Test.act_apply, e, Units.val_mul, ← mulVec_mulVec, this, joinGL_mulVec, Test.cell_apply _ _ one_ne_zero]
    refine if_congr (by rw [finite_vec, sub_zero, finite_addr]; exact integralGL_mem_iff m) (congrArg F ?_) rfl
    generalize γ.1 *ᵥ u = w; ext i; simp [mulVec, dotProduct, addr_apply, Finset.mul_sum]; congr! 1; ring
  refine ⟨fun u ne => ?_, fun v => ?_⟩
  · rw [val] at ne
    choose w int using fun i => (rat_mem_lattice_one_iff _).1 (ite_ne_right_iff.1 ne).1 i
    obtain ⟨v, rfl⟩ := bij.2 w
    exact ⟨v, mulVec_injective_of_isUnit γ.isUnit ((b v).1.trans (funext int))⟩
  rw [val, (b v).1, ite_eq_left ((rat_mem_lattice_one_iff _).2 fun _ => ⟨_, rfl⟩)]
  have d : |A.1.det| = (absDet h)⁻¹ := by rw [← map_inv, e, map_mul, absDet_rationalGL, mul_one, absDet_joinGL _ m]
  refine r _ _ ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne n)).1 ?_)
  simp only [node, norm_smul, mul_pow, Rat.cast_intCast, (b v).2.2, d, LinearIsometryEquiv.norm_map, norm_eq_abs, abs_exp, ← exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne (n : ℝ))]
  rw [Real.exp_neg, Real.exp_add, exp_log (pow_pos pos n), exp_log (absDet_pos h), abs_of_pos (inv_pos.2 pos)]; ring

end IsSquareFrame

omit [HasField n] in
theorem IsBalanced.smul {F G : 𝓢(Euc (Fin n), ℝ)} (h : IsBalanced F G) (c : ℝ) : IsBalanced (c • F) (c • G) :=
  ⟨h.pair.mul c, fun x y e => by simp [h.radial x y e], fun x y e => by simp [h.radial' x y e], by simp [h.zero], by simp [h.zero']⟩

omit [HasField n] in
theorem smul_cell (c : ℝ) (h : GL (Fin n) 𝔸) (F : 𝓢(Euc (Fin n), ℝ)) : c • h • Test.cell F 0 1 = h • Test.cell (c • F) 0 1 := by
  ext; simp [Test.cell_apply]

namespace HasProfile

theorem smul : HasProfile φ θ → ∀ c : ℝ, HasProfile (c • φ) fun σ => c * θ σ
  | ⟨h, _, _, s, b, e, t⟩, c => ⟨h, _, _, s, b.smul c, by rw [← smul_cell, ← e]; rfl, by simp [t, theta, tsum_mul_left]⟩

theorem act : HasProfile φ θ → g ∈ linearGL n → HasProfile (g • φ) fun σ => θ (σ + log (absDet g))
  | ⟨h, _, _, s, b, e, t⟩, m => ⟨_, _, _, s.mul m, b, by rw [mul_smul, ← e]; rfl, by simp [t, log_mul, (absDet_pos _).ne', add_assoc]⟩

theorem hasProfile_fmirror [NeZero n] : HasProfile φ θ → HasProfile φ.exponentFieldMirror fun σ => exp σ * θ (-σ) := by
  rintro ⟨h, F, G, s, b, e, t⟩
  refine ⟨_, _, _, s.dual, (IsBalanced.mk b.pair.symm b.radial' b.radial b.zero' b.zero).smul (absDet h), ?_, fun σ => ?_⟩
  · rw [show φ.exponentFieldMirror.val = Test.realPartFourierTransform φ.val by simp, Test.fmirror_eq, e, Test.mirror_act, b.pair.mirror, smul_cell, mul_smul]
  have k s O : theta ⇑(absDet h • G) s O = absDet h * theta G s O := by simp [theta, tsum_mul_left]
  simp only [t, b.pair.theta_eq, k]
  simp [← mul_assoc, ← Real.exp_add, exp_log (absDet_pos h), add_comm]

end HasProfile
end
end FormsAsCovers.Graph.Base
