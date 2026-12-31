import Gln.PadicHodgeTheory.DeRham.PeriodRings.GaloisDescentLattices

noncomputable section

namespace DeRhamLocal.DescentAux

open Polynomial

variable {B d : Type*} [CommRing B] [Fintype d] [DecidableEq d]

theorem exists_period_matrix {G : Type*} [Group G] [Nontrivial B] (φ : G → B →+* B)
    (φ_mul : ∀ g h x, φ (g * h) x = φ g (φ h x)) (c : G →* B) (hc : ∀ g h, φ g (c h) = c h)
    (R : G →* Matrix d d B) (hR : ∀ g h i j, φ g (R h i j) = R h i j) {t : B} (ht : t ∈ nonZeroDivisors B)
    (fac : ∀ x : B, x ≠ 0 → ∃ n : ℕ, Associated (t ^ n) x) (φt : ∀ g, φ g t = c g * t)
    (U : Subgroup G) [Finite (G ⧸ U)] (ζ : B) (fix : ∀ u ∈ U, φ u ζ = ζ) (unit : ∀ g ∉ U, IsUnit (ζ - φ g ζ))
    (w : ℕ) (z : ℕ → Matrix d d B) (eig : ∀ u ∈ U, ∀ k, (z k).map (φ u) * R u⁻¹ = c u ^ k • z k)
    (hz : IsUnit (∑ k ∈ Finset.range (w + 1), z k).det) :
    ∃ M N : Matrix d d B, M * N = t ^ w • 1 ∧ ∀ g, R g * M.map (φ g) = M := by
  let a : G → (d → B) →+ (d → B) := fun g =>
    { toFun := fun v => c g⁻¹ ^ w • Matrix.vecMul (φ g ∘ v) (R g⁻¹)
      map_zero' := by
        ext j; simp
      map_add' := fun v v' => by
        ext j; simp [Matrix.vecMul, dotProduct, add_mul, mul_add, Finset.sum_add_distrib] }
  have a_def : ∀ g v, a g v = c g⁻¹ ^ w • Matrix.vecMul (φ g ∘ v) (R g⁻¹) := fun _ _ => rfl
  have a_smul : ∀ g (b : B) v, a g (b • v) = φ g b • a g v := by
    intro g b v
    have : φ g ∘ (b • v) = φ g b • (φ g ∘ v) := by ext j; simp
    rw [a_def, a_def, this, Matrix.smul_vecMul, smul_comm]
  have a_mul : ∀ g h v, a (g * h) v = a g (a h v) := by
    intro g h v
    have : φ g ∘ Matrix.vecMul (φ h ∘ v) (R h⁻¹) = Matrix.vecMul (φ (g * h) ∘ v) (R h⁻¹) := by
      ext j; simp [Matrix.vecMul, dotProduct, hR, φ_mul]
    rw [a_def h, a_smul, map_pow, hc, a_def, a_def, this, Matrix.vecMul_vecMul, smul_smul, mul_inv_rev,
      map_mul, map_mul, mul_pow]
  have a_row : ∀ g (Y : Matrix d d B) i, a g (Y i) = c g⁻¹ ^ w • (Y.map (φ g) * R g⁻¹) i := fun _ _ _ => rfl
  have cc : ∀ g, c g * c g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have h1 : ∀ k ∈ Finset.range (w + 1), ∀ i, t ^ w • z k i ∈ Submodule.span B {s | ∀ g, a g s = s} := by
    intro k hk i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [pow_add, mul_smul]
    refine Submodule.smul_mem _ _ (mem_span_fixed φ a a_mul a_smul U ζ fix unit fun u hu => ?_)
    rw [a_smul, a_row, eig u hu, map_pow, φt]
    change _ • _ • c u ^ k • z k i = _
    rw [smul_smul, smul_smul]
    congr 1
    calc _ = t ^ m * (c u * c u⁻¹) ^ (k + m) := by ring
      _ = _ := by rw [cc, one_pow, mul_one]
  have h2 : ∀ i, (t ^ w • ∑ k ∈ Finset.range (w + 1), z k) i ∈ Submodule.span B {s | ∀ g, a g s = s} := by
    intro i
    have e : (t ^ w • ∑ k ∈ Finset.range (w + 1), z k) i = ∑ k ∈ Finset.range (w + 1), t ^ w • z k i := by
      ext j; simp [Matrix.sum_apply, Finset.mul_sum]
    rw [e]
    exact sum_mem fun k hk => h1 k hk i
  have h3 : (t ^ w • ∑ k ∈ Finset.range (w + 1), z k).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact nonZeroDivisors.ne_zero (mul_mem (pow_mem (pow_mem ht _) _) hz.mem_nonZeroDivisors)
  obtain ⟨M, N, nz, hN, hM⟩ := exists_rows_span ht fac _ h3 h2
  have hMN : (∑ k ∈ Finset.range (w + 1), z k)⁻¹ * M * N = t ^ w • 1 := by
    rw [Matrix.mul_assoc, hM, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hz]
  generalize (∑ k ∈ Finset.range (w + 1), z k)⁻¹ * M = M' at hMN
  refine ⟨M', N, hMN, fun g => cancel_right nz ?_⟩
  have e1 : c g⁻¹ ^ w • (N.map (φ g) * R g⁻¹) = N := funext fun i => hN i g
  have e2 : M'.map (φ g) * N.map (φ g) = (c g * t) ^ w • 1 := by
    rw [← Matrix.map_mul, hMN, ← φt, ← map_pow]
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [hMN, ← e1, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (M'.map _), e2, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, ← map_mul, mul_inv_cancel, map_one, smul_smul, ← mul_pow, ← mul_assoc,
    mul_comm (c g⁻¹), cc, one_mul]

theorem exists_root_lift {F : Type*} [Field F] [CharZero F] (θ : B →+* F) [IsAdicComplete (RingHom.ker θ) B]
    (unit : ∀ x, θ x ≠ 0 → IsUnit x) {n : ℕ} (hn : n ≠ 0) {x : B} (hx : θ x ^ n = 1) :
    ∃ ζ : B, ζ ^ n = 1 ∧ θ ζ = θ x := by
  have x0 : θ x ≠ 0 := fun h => by simp [h, hn] at hx
  obtain ⟨ζ, h1, h2⟩ := HenselianRing.is_henselian (I := RingHom.ker θ) (X ^ n - C 1)
    (monic_X_pow_sub_C 1 hn) x (by simp [RingHom.mem_ker, hx])
    (IsUnit.map _ (unit _ (by simp [derivative_X_pow, hn, x0])))
  exact ⟨ζ, by simpa [sub_eq_zero] using h1, by simpa [RingHom.mem_ker, sub_eq_zero] using h2⟩

theorem root_lift_unique {F : Type*} [Field F] [CharZero F] (θ : B →+* F)
    (unit : ∀ x, θ x ≠ 0 → IsUnit x) {n : ℕ} (hn : n ≠ 0) {x y : B} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (h : θ x = θ y) : x = y := by
  have y0 : θ y ≠ 0 := fun h0 => by
    have := congrArg θ hy
    simp [h0, hn] at this
  have e := (Commute.all x y).geom_sum₂_mul n
  rw [hx, hy, sub_self] at e
  have u : IsUnit (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) := by
    refine unit _ ?_
    simp only [map_sum, map_mul, map_pow, h]
    rw [geom_sum₂_self]
    simp [hn, y0]
  exact sub_eq_zero.1 (u.mul_right_eq_zero.1 e)

end DeRhamLocal.DescentAux
