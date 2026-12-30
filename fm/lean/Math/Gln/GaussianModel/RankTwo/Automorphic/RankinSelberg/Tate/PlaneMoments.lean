import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.IntegralNotation

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped SchwartzMap Classical Matrix
variable {F : Type} [Field F] [NumberField F] {Φ Ψ : (Fin 2 → Adele F) → ℂ} {y : Fin 2 → Adele F} {r r' M M' : ℝ} {A B : ℕ} {a b : Idele F} {x z : Adele F}

theorem mul_mem_unitCube (p : x ∈ cube F 1) (q : z ∈ cube F r) : x * z ∈ cube F r := by
  simpa using mul_mem_small (N := 1) (r := 1) (by simpa using p) q

theorem one_mem_unitCube : (1 : Adele F) ∈ cube F 1 := ⟨norm_le_iff_normAtPlace.2 (by simp), one_mem _⟩

theorem inorm_le_of_unitCube (m : a.1 ∈ cube F 1) : inorm a ≤ 1 := by simpa using inorm_le m ∅

def RowLe (y : Fin 2 → Adele F) (r : ℝ) : Prop := ∃ t : Idele F, t.1 ∈ cube F 1 ∧ (∀ i, t.1 * y i ∈ cube F 1) ∧ 1 ≤ r * inorm t

theorem RowLe.one_le : RowLe y r → 1 ≤ r := fun ⟨t, m, _, l⟩ => by
  have := inorm_le_of_unitCube m; have := inorm_pos t
  by_contra! h; nlinarith

theorem rowLe_of_cube (l : 1 ≤ r') (m : a.1 ∈ cube F 1) (n : ∀ i, a.1 * y i ∈ cube F r') (o : 1 ≤ r * inorm a) : RowLe y (r' ^ Module.finrank ℚ F * r) := by
  have p : 0 < r' := by linarith
  have d : (Module.finrank ℚ F : ℝ) ≠ 0 := mod_cast Module.finrank_pos.ne'
  have k {x} (h : x ∈ cube F r') : (realIdele F (Module.finrank ℚ F * Real.log r')).1 * x ∈ cube F 1 := by
    refine ⟨?_, fun v => by simpa using h.2 v⟩
    rw [map_mul, arch_realIdele, ← Algebra.smul_def, norm_smul, neg_div, mul_div_cancel_left₀ _ d, Real.exp_neg, Real.exp_log p,
      Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ p]
    exact h.1
  refine ⟨realIdele F _ * a, k (cube_mono l m), fun i => by simpa only [Units.val_mul, mul_assoc] using k (n i), o.trans_eq ?_⟩
  rw [map_mul, inorm_realIdele, Real.exp_neg, Real.exp_nat_mul, Real.exp_log p]; field_simp

theorem exists_rowLe {N : ℕ} (n : N ≠ 0) : ∃ r : ℝ, ∀ y : Fin 2 → Adele F, (∀ i, N * y i ∈ integral F) →
    RowLe y ((1 + ‖fun i => arch (y i)‖) ^ Module.finrank ℚ F * r) := by
  let u : Idele F := diag (.mk0 (N : F) (mod_cast n))
  obtain ⟨t, p, q⟩ := exists_idele (fun v => ev v u.1) (fun v => (fin v u).ne_zero) (eventually_unit u)
  rw [show u.1 = N from map_natCast (algebraMap F (Adele F)) N] at q
  refine ⟨(inorm t)⁻¹, fun y h => rowLe_of_cube (a := t) (by simp) ⟨by simpa [p] using (one_mem_unitCube (F := F)).1,
    fun v => q v ▸ natCast_mem (integral F) N v⟩ (fun i => ⟨?_, fun v => by simpa only [map_mul, q] using h i v⟩) (by simp [(inorm_pos t).ne'])⟩
  rw [map_mul, p, one_mul]; linarith [norm_le_pi_norm (fun i => arch (y i)) i]

theorem eventually_rowLe (y : Fin 2 → Adele F) : ∃ r, ∀ᶠ z in 𝓝 y, RowLe z r := by
  obtain ⟨N, n, h⟩ := exists_nat_mul_le y (𝔫 := ⊤) top_ne_bot
  obtain ⟨r, w⟩ := exists_rowLe (F := F) n
  have a : ∀ᶠ z : Fin 2 → Adele F in 𝓝 y, ∀ i, N * z i ∈ integral F := eventually_all.2 fun i =>
    (isOpen_integral.preimage (f := fun z : Fin 2 → Adele F => N * z i) (by fun_prop)).mem_nhds fun v => by simpa using h i v
  have b : ∀ᶠ z in 𝓝 y, ‖fun i => arch (z i)‖ < ‖fun i => arch (y i)‖ + 1 :=
    ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) continuousAt_const (by simp)
  refine ⟨(1 + (‖fun i => arch (y i)‖ + 1)) ^ Module.finrank ℚ F * |r|, (a.and b).mono fun z h => ?_⟩
  obtain ⟨t, p, q, l⟩ := w z h.1
  exact ⟨t, p, q, l.trans (by have := inorm_pos t; grw [← h.2]; gcongr; exact le_abs_self r)⟩

def Spread (Φ : (Fin 2 → Adele F) → ℂ) (A : ℕ) (M : ℝ) : Prop :=
  ∃ w : (Fin 2 → Adele F) → ℝ, Integrable w ∧ ∫ y, w y ≤ M ∧ ∀ y, ∃ r, RowLe y r ∧ ‖Φ y‖ * r ^ (2 * A) ≤ w y

theorem Spread.mono (s : Spread Φ A M) (l : B ≤ A) (m : M ≤ M') : Spread Φ B M' := by
  obtain ⟨w, i, j, h⟩ := s
  exact ⟨w, i, j.trans m, fun y => (h y).imp fun r h => ⟨h.1, by grw [← h.2, l]; exact h.1.one_le⟩⟩

theorem Spread.nonneg : Spread Φ A M → 0 ≤ M := fun ⟨w, _, j, h⟩ => (integral_nonneg fun y => by
  obtain ⟨r, p, l⟩ := h y
  exact le_trans (by have := p.one_le; change (0 : ℝ) ≤ _; positivity) l).trans j

theorem exists_spread (h : Tate.Rapid Φ) (A : ℕ) : ∃ M, Spread Φ A M := by
  obtain ⟨N, n, s⟩ := h.support
  obtain ⟨r, w⟩ := exists_rowLe (F := F) n
  let k := Module.finrank ℚ F * (2 * A)
  have e (y : Fin 2 → Adele F) : ‖(1 + ‖fun i => arch (y i)‖) ^ k • Φ y‖ = (1 + ‖fun i => arch (y i)‖) ^ k * ‖Φ y‖ := norm_smul_of_nonneg (by positivity) _
  have : Tate.Rapid fun y => (1 + ‖fun i => arch (y i)‖) ^ k • Φ y := ⟨by have := h.continuous; fun_prop, ⟨N, n, fun y h => s y (right_ne_zero_of_smul h)⟩,
    fun j => by simpa only [e, pow_add, mul_assoc] using h.decay (j + k)⟩
  refine ⟨_, _, this.integrable.norm.mul_const (r ^ (2 * A)), le_rfl, fun y => ?_⟩
  by_cases z : Φ y = 0
  · exact (eventually_rowLe y).imp fun r h => ⟨h.self_of_nhds, by simp [z]⟩
  exact ⟨_, w y (s y z), le_of_eq (by rw [e, mul_pow, ← pow_mul]; ring)⟩

theorem Spread.affine (s : Spread Φ A M) (g : GA F) (e : Fin 2 → Adele F) {c ρ : ℝ} (p : 0 ≤ c) (l : ∀ y, ‖Ψ (y ᵥ* g.1 + e)‖ = c * ‖Φ y‖)
    (m : ∀ y r, RowLe y r → RowLe (y ᵥ* g.1 + e) (ρ * r)) : Spread Ψ A (c * ρ ^ (2 * A) * (inorm g.det * M)) := by
  obtain ⟨w, i, j, h⟩ := s
  have P := preserving_vecMul g⁻¹
  simp only [map_inv, inv_inv] at P
  have i' := i.smul_measure (c := .ofReal (inorm g.det)) ENNReal.ofReal_ne_top
  have q : 0 ≤ ρ ^ (2 * A) := by rw [pow_mul]; positivity
  refine ⟨fun y => c * ρ ^ (2 * A) * w ((y - e) ᵥ* g⁻¹.1), ((P.integrable_comp_of_integrable i').comp_sub_right e).const_mul _, ?_, fun y => ?_⟩
  · rw [integral_const_mul, integral_sub_right_eq_self (fun y => w (y ᵥ* g⁻¹.1)), ← integral_map P.aemeasurable (P.map_eq ▸ i'.1), P.map_eq,
      integral_smul_measure, ENNReal.toReal_ofReal (inorm_pos _).le, smul_eq_mul]
    have := inorm_pos g.det; gcongr
  obtain ⟨r, a, b⟩ := h ((y - e) ᵥ* g⁻¹.1)
  have k : (y - e) ᵥ* g⁻¹.1 ᵥ* g.1 + e = y := by rw [Matrix.vecMul_vecMul, Units.inv_mul]; simp
  refine ⟨_, k ▸ m _ _ a, ?_⟩
  have := l ((y - e) ᵥ* g⁻¹.1)
  rw [k] at this; dsimp only; grw [this, ← b]; exact le_of_eq (by ring)

theorem vecMul_diagonalGL (y : Fin 2 → Adele F) (a b : Idele F) : y ᵥ* (diagonalGL a b).1 = ![a.1 * y 0, b.1 * y 1] := by
  ext1 i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, mul_comm]

variable (h k : mixedSpace F → ℂ)

def seed (y : Fin 2 → Adele F) : ℂ := Tate.basic h (y 0) * Tate.basic k (y 1)

theorem test_eq_seed (a b : Idele F) : test h k a b = fun y => (inorm a * inorm b : ℂ) * seed h k ((y + ![0, -1]) ᵥ* (diagonalGL a b).1) := by
  ext y; rw [vecMul_diagonalGL]; simp only [Pi.add_apply]; simp [test, seed, sub_eq_add_neg]; ring

theorem bruhat_seed (h k : 𝓢(mixedSpace F, ℂ)) : Tate.Bruhat (seed h k) := by
  simpa [seed] using! Tate.Bruhat.prod fun i => Tate.bruhat_basic (![h, k] i)

theorem bruhat_test (h k : 𝓢(mixedSpace F, ℂ)) (a b : Idele F) : Tate.Bruhat (test h k a b) :=
  test_eq_seed h k a b ▸ (((bruhat_seed h k).vecMul _).translate _).const_mul _

theorem symplectic_test (a b : Idele F) (y) :
    Tate.symplectic (test h k a b) y = Tate.symplectic (seed h k) ![b⁻¹.1 * y 0, a⁻¹.1 * y 1] * Tate.psi (-y 0) := by
  have c (c : ℂ) (Φ) : Tate.symplectic (fun x => c * Φ x) y = c * Tate.symplectic Φ y := by simp only [Tate.symplectic, mul_assoc, integral_const_mul]
  have e : (a * b)⁻¹.1 • ![a.1 * y 0, b.1 * y 1] = ![b⁻¹.1 * y 0, a⁻¹.1 * y 1] := by
    ext1 i; fin_cases i
    · simp [mul_assoc]
    · rw [mul_comm a b]; simp [mul_assoc]
  rw [test_eq_seed, c, Tate.symplectic_translate fun y => seed h k (y ᵥ* (diagonalGL a b).1), Tate.symplectic_vecMul, det_diagonalGL, vecMul_diagonalGL, e,
    ← mul_assoc, ← mul_assoc, map_mul, Complex.ofReal_mul, mul_inv_cancel₀ (by simp [(inorm_pos _).ne'])]
  simp

variable {h k}

theorem Spread.test (s : Spread (seed h k) A M) (p : a⁻¹.1 ∈ cube F 1) (q : b⁻¹.1 ∈ cube F 1) :
    Spread (test h k a b) A ((2 ^ Module.finrank ℚ F) ^ (2 * A) * M) := by
  have := inorm_pos a; have := inorm_pos b
  refine (s.affine (diagonalGL a⁻¹ b⁻¹) ![0, 1] (c := inorm a * inorm b) (ρ := 2 ^ Module.finrank ℚ F) (by positivity) (fun y => ?_) fun y r ⟨t, m, n, l⟩ => ?_).mono le_rfl (le_of_eq ?_)
  · rw [vecMul_diagonalGL]; simp [Rankin.test, seed, abs_of_pos, *]; ring
  · rw [vecMul_diagonalGL]
    refine rowLe_of_cube one_le_two m (Fin.forall_fin_two.2 ⟨?_, ?_⟩) l
    · simpa [mul_left_comm] using cube_mono one_le_two (mul_mem_unitCube p (n 0))
    · simpa [mul_left_comm, mul_add, one_add_one_eq_two] using add_mem_small (small_one.ge (mul_mem_unitCube q (n 1))) (small_one.ge m)
  simp only [det_diagonalGL, map_mul, map_inv]; field_simp

theorem Spread.dual (s : Spread (Tate.symplectic (seed h k)) A M) (p : a⁻¹.1 ∈ cube F 1) (q : (a⁻¹ * b).1 ∈ cube F 1) :
    Spread (Tate.symplectic (Rankin.test h k a b)) A (M * inorm a ^ (2 * A + 2)) := by
  have := inorm_pos a; have := s.nonneg
  refine (s.affine (diagonalGL b a) 0 (ρ := inorm a) zero_le_one (fun y => ?_) fun y r ⟨t, m, n, l⟩ => ?_).mono le_rfl ?_
  · rw [vecMul_diagonalGL, symplectic_test]; simp [show ![y 0, y 1] = y from FinVec.etaExpand_eq y]
  · rw [vecMul_diagonalGL, add_zero]
    refine ⟨t * a⁻¹, mul_mem_unitCube m p, Fin.forall_fin_two.2 ⟨?_, by simpa [mul_assoc] using n 1⟩, l.trans_eq (by rw [map_mul, map_inv]; field_simp)⟩
    convert mul_mem_unitCube q (n 0) using 1; simp; ring
  have l := inorm_le_of_unitCube q
  rw [map_mul, map_inv, inv_mul_le_one₀ ‹_›] at l
  grw [det_diagonalGL, map_mul, l]; exact le_of_eq (by ring)

end Automorphic.Rankin
