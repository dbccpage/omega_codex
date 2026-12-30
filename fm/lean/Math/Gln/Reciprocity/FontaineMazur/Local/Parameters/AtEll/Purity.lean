import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Basis
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.EigenvalueBound
import Gln.Reciprocity.FontaineMazur.Local.Periods.Purity

noncomputable section

open PeriodRingTheory Filter Topology Matrix FontaineMazurTheory.Character
open scoped Kronecker

namespace FontaineMazurTheory.Local.Parameters.AtEll.PeriodBasis

variable {ℓ j w : ℕ} [hℓ : Fact ℓ.Prime] {n : Type} [Fintype n] {g : GalK ℚ_[ℓ]}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

private theorem leibniz (U V : Matrix n n 𝔹) : (U * V).map (der ℓ) = U.map (der ℓ) * V + U * V.map (der ℓ) := by
  ext; simp [mul_apply, der_mul, Finset.sum_add_distrib]

private def stack (Y : Matrix n n 𝔹) : Matrix (n × n) Unit 𝔹 := .of fun p _ => Y p.1 p.2

private theorem kronecker_stack (R : Matrix n n 𝕜) (Y : Matrix n n 𝔹) (f : 𝔹 → 𝔹) :
    up (R ⊗ₖ R) * (stack Y).map f = stack (up R * (Y.map f * (up R)ᵀ)) := by
  ext
  simp only [up_kronecker, stack, mul_apply, kroneckerMap_apply, map_apply, of_apply, transpose_apply, Fintype.sum_prod_type, Finset.mul_sum]
  congr! 2; ring

variable [DecidableEq n]

section

variable {ρ ρ' : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)} (B : PeriodBasis ρ)

theorem eq_of_smul_up {X Y : Matrix n n 𝕜} (h : B.ε • up X = B.ε • up Y) : X = Y :=
  B.cancel (by rw [← B.smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, h, Matrix.mul_smul])

theorem shifts_inv (hg : IsWeil j g) : Monodromy.Shifts (B.mat j g) B.N ((ℓ ^ j : ℕ) : 𝕜)⁻¹ := by
  rw [Monodromy.Shifts, B.shifts hg, Nat.cast_pow, inv_smul_smul₀ (pow_ne_zero _ (NeZero.ne _))]

variable (eq : ∀ g, ρ' g = (cyc g ^ w)⁻¹ • (ρ g⁻¹)ᵀ)
include eq

theorem exists_dual_basis : ∃ D : PeriodBasis ρ', B.Aᵀ * D.A = (tt ℓ ^ w * B.ε) • 1 := by
  obtain ⟨u, inv⟩ := ((isUnit_tt (ℓ := ℓ)).pow w).exists_left_inv
  have ne (g : GalK ℚ_[ℓ]) := pow_ne_zero w (cyc_ne_zero g)
  have ht g : act g (tt ℓ ^ w) = cyc g ^ w • tt ℓ ^ w := by rw [map_pow, act_tt, smul_pow]
  have hu g : act g u = (cyc g ^ w)⁻¹ • u := left_inv_eq_right_inv (a := act g (tt ℓ ^ w)) (by rw [← map_mul, inv, map_one])
    (by rw [ht, smul_mul_smul_comm, mul_inv_cancel₀ (ne g), one_smul, mul_comm, inv])
  have pair (a b : 𝔹) {X Y : Matrix n n 𝔹} (h : Y * X = B.ε • 1) : a • Xᵀ * b • Yᵀ = (a * b * B.ε) • 1 := by
    rw [smul_mul_smul_comm, ← transpose_mul, h, transpose_smul, transpose_one, smul_smul]
  refine ⟨⟨B.H, B.ε, B.mem, B.value_eq, B.scalar, tt ℓ ^ w • B.A'ᵀ, u • B.Aᵀ, fun g m => ?_, fun g m => ?_,
    by rw [smul_comm, ← transpose_smul, B.smul'], by rw [smul_comm, ← transpose_smul, B.smul],
    by rw [pair _ _ B.mul, mul_comm _ u, inv, one_mul], by rw [pair _ _ B.mul', inv, one_mul]⟩, ?_⟩
  · rw [Fixes, eq, map_smul, map_smul_alg, ht, smul_assoc, smul_mul_smul_comm, inv_mul_cancel₀ (ne g), one_smul, Matrix.mul_smul,
      transpose_map, B.right g m, up_transpose, ← transpose_mul, Matrix.mul_assoc, ← up_mul, ← map_mul ρ, mul_inv_cancel, map_one,
      up_one, Matrix.mul_one]
  · have back : B.A.map (act g) = up (ρ g⁻¹) * B.A := by
      conv_rhs => rw [← B.left g m, ← Matrix.mul_assoc, ← up_mul, ← map_mul ρ, inv_mul_cancel, map_one, up_one, Matrix.one_mul]
    rw [FixesRows, eq, map_smul, map_smul_alg, hu, smul_assoc, transpose_map, back, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, up_transpose]
  · simpa only [one_smul, one_mul] using pair 1 (tt ℓ ^ w) B.mul'

theorem exists_dual (hg : IsWeil j g) : ∃ D : PeriodBasis ρ', (B.mat j g)ᵀ * D.mat j g = ((ℓ ^ j : ℕ) : 𝕜) ^ w • 1 ∧ D.N = -B.Nᵀ := by
  obtain ⟨D, pair⟩ := B.exists_dual_basis eq
  have cancel {X Y : Matrix n n 𝕜} (h : (tt ℓ ^ w * B.ε) • up X = (tt ℓ ^ w * B.ε) • up Y) : X = Y :=
    B.eq_of_smul_up (((isUnit_tt (ℓ := ℓ)).pow w).smul_left_cancel.1 (by simpa only [mul_smul] using h))
  have both (X Y : Matrix n n 𝕜) : (B.A * up X)ᵀ * (D.A * up Y) = (tt ℓ ^ w * B.ε) • up (Xᵀ * Y) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.Aᵀ, pair, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, up_mul, up_transpose]
  refine ⟨D, cancel ?_, eq_neg_of_add_eq_zero_right (cancel ?_)⟩
  · have middle : (up (ρ g))ᵀ * up (ρ' g) = (cyc g ^ w)⁻¹ • 1 := by
      rw [← up_transpose, ← up_mul, eq, Matrix.mul_smul, ← transpose_mul, ← map_mul ρ, inv_mul_cancel, map_one, transpose_one, map_smul, up_one]
    rw [← both, B.mat_eq hg, D.mat_eq hg, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (up (ρ g))ᵀ, middle, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, ← transpose_map, ← map_mul_alg, pair, ← up_one, map_smul_alg, map_up, map_mul, map_pow, weil_tt,
      hg.constant B.constant, smul_pow, smul_mul_assoc, smul_assoc, smul_smul, mul_pow, mul_comm _ (cyc g ^ w),
      inv_mul_cancel_left₀ (pow_ne_zero w (cyc_ne_zero g)), map_smul, Nat.cast_pow, smul_comm]
  · have a := both B.N 1
    have b := both 1 D.N
    simp only [up_one, Matrix.mul_one, transpose_one, Matrix.one_mul, N_eq] at a b
    rw [map_add, smul_add, ← a, ← b, ← transpose_map, ← leibniz, pair]
    ext x y
    by_cases e : x = y <;> simp [e, der_tt_mul, der_constant B.constant]

end

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ρ : Gal(Ω/ℚ) →* Matrix n n (PadicAlgCl ℓ)}
  {bad : Finset ℕ} {e : Ω →+* PadicAlgCl ℓ} {α : PadicAlgCl ℓ} {v : n → PadicAlgCl ℓ}
  (B : PeriodBasis (ρ.comp (Periods.restrict e))) (h : IsAdmissible ρ) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace)
  (pos : 0 < j) (hg : IsWeil j g)
include h ar pos hg

theorem isBounded_kernel (ne : v ≠ 0) (eigen : B.mat j g *ᵥ v = α • v) (zero : B.N *ᵥ v = 0) :
    Periods.IsBounded (((ℓ ^ j : ℕ) : ℝ) ^ w) α := by
  refine h.isBounded (e := e) (g := g) ar (Z := B.A * up (replicateCol Unit v)) (fun k => ne ?_)
    (B.eventually_left.mono fun _ k => by rw [Fixes, map_mul_alg, map_up, ← Matrix.mul_assoc, k]) ?_ pos ((B.weil_mul_up hg _).trans ?_)
  · exact (replicateCol_eq_zero (ι := Unit) v).1 (B.cancel (by rw [k, map_zero, Matrix.mul_zero]))
  · rw [B.der_mul_up, ← replicateCol_mulVec, zero, replicateCol_zero, map_zero, Matrix.mul_zero]
  · rw [← replicateCol_mulVec, eigen, replicateCol_smul, map_smul, Matrix.mul_smul]

theorem isBounded_square {X : Matrix n n 𝕜} (ne : X ≠ 0) (zero : X * B.Nᵀ = -B.N * X) (eigen : B.mat j g * X * (B.mat j g)ᵀ = α • X) :
    Periods.IsBounded (((ℓ ^ j : ℕ) : ℝ) ^ (w + w)) α := by
  have moves (R : Matrix n n 𝕜) (f : 𝔹 →ₐ[𝕜] 𝔹) {A} (k : up R * B.A.map f = A) :
      up (R ⊗ₖ R) * (stack (B.A * up X * B.Aᵀ)).map f = stack (A * up X * Aᵀ) := by
    simp only [kronecker_stack, ← k, map_mul_alg, map_up, transpose_mul, transpose_map, Matrix.mul_assoc]
  refine (h.kron h).isBounded (e := e) (g := g) (bad := bad) (by simp only [kron_apply, trace_kronecker]; exact ar.mul ar)
    (Z := stack (B.A * up X * B.Aᵀ)) (fun k => ne (B.cancel ?_)) (B.eventually_left.mono fun _ k => moves _ _ k) ?_ pos
    ((moves _ _ (B.mat_eq hg).symm).trans ?_)
  · have := congrArg (· * B.A'ᵀ) (show B.A * up X * B.Aᵀ = 0 from Matrix.ext fun a b => congrFun₂ k (a, b) ())
    rw [Matrix.mul_assoc, ← transpose_mul, B.mul', transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one, ← Matrix.smul_mul, B.smul] at this
    simpa using this
  · refine congrArg stack (?_ : (B.A * up X * B.Aᵀ).map (der ℓ) = 0)
    rw [leibniz, B.der_mul_up, transpose_map, ← B.N_eq, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B.A (up X), ← up_transpose, ← up_mul, zero]
    simp
  · refine congrArg stack (?_ : _ = α • (B.A * up X * B.Aᵀ))
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← map_smul, ← eigen]
    simp only [up_mul, up_transpose, transpose_mul, Matrix.mul_assoc]

theorem norm_sq_le {i : ℕ} (ne : v ≠ 0) (eigen : B.mat j g *ᵥ v = α • v) (zero : B.N ^ i *ᵥ v = 0) (σ : 𝕜 →+* ℂ) :
    ‖σ α‖ ^ 2 ≤ ((ℓ ^ j : ℕ) : ℝ) ^ (w + i - 1 : ℤ) := by
  have one : (1 : ℝ) ≤ (ℓ ^ j : ℕ) := Nat.one_le_cast.2 (pow_pos hℓ.out.pos j)
  induction i with
  | zero => exact (ne (by simpa using zero)).elim
  | succ i ih =>
    by_cases last : B.N ^ i *ᵥ v = 0
    · exact (ih last).trans (zpow_le_zpow_right₀ one (by omega))
    obtain ⟨X, a, b, c⟩ := (B.shifts_inv hg).exists_square eigen zero last
    have le := (B.isBounded_square h ar pos hg a b c).2 σ
    generalize ℓ ^ j = Q at one le
    rw [pow_add _ w, ← sq] at le
    replace le := le_of_sq_le_sq le (by positivity)
    rw [show (w + (i + 1 : ℕ) - 1 : ℤ) = (i + w : ℕ) by omega, zpow_natCast, pow_add _ i, ← inv_mul_le_iff₀ (by positivity)]
    simpa using le

theorem exists_integral_twist : ∃ M : ℕ, ∀ {α : 𝕜} {v}, v ≠ 0 → B.mat j g *ᵥ v = α • v → B.N *ᵥ v = 0 →
    IsIntegral ℤ (((ℓ ^ j : ℕ) : 𝕜) ^ M * α) := by
  have finite : {α : 𝕜 | ∃ v ≠ 0, B.mat j g *ᵥ v = α • v ∧ B.N *ᵥ v = 0}.Finite :=
    (Polynomial.finite_setOf_isRoot (B.mat j g).charpoly_monic.ne_zero).subset fun _ ⟨v, ne, k, _⟩ => Monodromy.isRoot_iff.2 ⟨v, ne, k⟩
  refine ((finite.eventually_all (l := atTop) (p := fun α (M : ℕ) => IsIntegral ℤ (((ℓ ^ j : ℕ) : 𝕜) ^ M * α))).2 ?_).exists.imp
    fun M k α v ne a b => k α ⟨v, ne, a, b⟩
  rintro α ⟨v, ne, a, b⟩
  obtain ⟨k, int⟩ := (B.isBounded_kernel h ar pos hg ne a b).1
  filter_upwards [eventually_ge_atTop k] with M le
  rw [Nat.cast_pow, ← pow_mul, ← pow_sub_mul_pow _ (le.trans (Nat.le_mul_of_pos_left M pos)), mul_assoc]
  exact (IsIntegral.pow (natCast_mem (integralClosure ℤ 𝕜) ℓ) _).mul int

theorem exists_hasBounds : ∃ M : ℕ, Monodromy.HasBounds (((ℓ ^ j : ℕ) : 𝕜) ^ M • B.mat j g) B.N (ℓ ^ j) (w + 2 * M) := by
  obtain ⟨M, int⟩ := B.exists_integral_twist h ar pos hg
  obtain ⟨D, pair, neg⟩ := B.exists_dual (w := w) (ρ' := (twist (dual ρ) w).comp (Periods.restrict e))
    (fun g => by simp [← Periods.algebraMap_tate, Periods.tate_restrict, cyc_apply]) hg
  have ar' : IsArithmetic bad ⊤ w fun g => (twist (dual ρ) w g).trace := by
    simpa using ar.dual (isTate_inverseCyclotomic (Ω := Ω) (ℓ := ℓ))
  have Q0 := pow_pos hℓ.out.pos j
  obtain ⟨unit, lower⟩ := Periods.lower_of_dual (Φ := ((ℓ ^ j : ℕ) : 𝕜) ^ M • B.mat j g) (N := B.N) (Φ' := D.mat j g) (N' := D.N) (G := 1)
    (u := w + 2 * M) (u' := w) (s := M + w) Q0 (by ring) isUnit_one
    (by rw [Matrix.mul_one, transpose_smul, Matrix.smul_mul, pair, smul_smul, pow_add]) (by simpa using neg)
    fun ne a b => D.norm_sq_le (h.dual.twist w) ar' pos hg ne a b
  have untwist {α : 𝕜} {v} (k : (((ℓ ^ j : ℕ) : 𝕜) ^ M • B.mat j g) *ᵥ v = α • v) :
      ∃ β, ((ℓ ^ j : ℕ) : 𝕜) ^ M * β = α ∧ B.mat j g *ᵥ v = β • v :=
    have ne : ((ℓ ^ j : ℕ) : 𝕜) ^ M ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 Q0.ne')
    ⟨_, mul_inv_cancel_left₀ ne α, by rw [mul_smul, ← k, smul_mulVec, inv_smul_smul₀ ne]⟩
  refine ⟨M, Nat.one_lt_pow pos.ne' hℓ.out.one_lt, unit, ?_, fun ne k zero => ?_, fun {α v i} ne k zero σ => ?_, lower⟩
  · rw [Monodromy.Shifts, Matrix.smul_mul, B.shifts_inv hg, Matrix.mul_smul, smul_comm]
  · obtain ⟨β, rfl, eigen⟩ := untwist k
    exact int ne eigen zero
  · obtain ⟨β, rfl, eigen⟩ := untwist k
    rw [← zpow_natCast _ M, Monodromy.norm_zpow_mul Q0.ne', show ((w + 2 * M : ℕ) + i - 1 : ℤ) = 2 * M + (w + i - 1) by omega,
      zpow_add₀ (Nat.cast_ne_zero.2 Q0.ne')]
    exact mul_le_mul_of_nonneg_left (B.norm_sq_le h ar pos hg ne eigen zero σ) (by positivity)

end FontaineMazurTheory.Local.Parameters.AtEll.PeriodBasis
