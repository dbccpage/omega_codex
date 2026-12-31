import Gln.Results.Clauses.LFunctions.LanglandsLifts.BrauerNesbittUnitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Classical ComplexOrder

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer.Desc
open WeilDeligneTheory (Mat Irred trc IrreducibleCharacters)
open MainClauses.ArithmeticGeometry.Lift.UnitaryBrauerNesbitt
variable {G N : Type} [Group G] [Group N] {n m : ℕ}

theorem normalise {R : N →* Mat m ℂ} {ρ : N →* Mat n ℂ} (u : IsUnitaryMatrixRep R) (u' : IsUnitaryMatrixRep ρ) (h : Irred ρ) {A : Matrix (Fin m) (Fin n) ℂ} (a0 : A ≠ 0)
    (i : ∀ g, R g * A = A * ρ g) : ∃ r : ℂ, (r • A)ᴴ * (r • A) = 1 := by
  obtain ⟨c, hc⟩ := h.scalar (Aᴴ * A) fun g => by
    rw [← Matrix.mul_assoc, ← adj u u' i, Matrix.mul_assoc, i, Matrix.mul_assoc]
  let j : Fin n := ⟨0, h.1⟩
  have c0 : 0 ≤ c := by
    have := (posSemidef_conjTranspose_mul_self A).diag_nonneg (i := j)
    rw [hc] at this
    simpa using this
  have c1 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, conjTranspose_mul_self_eq_zero] at hc
    exact a0 hc
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, c = r := ⟨c.re, Complex.ext rfl (by simpa using (Complex.le_def.1 c0).2.symm)⟩
  have r0 : 0 ≤ r := by exact_mod_cast c0
  have q : ((√r : ℝ) : ℂ) * (√r : ℝ) = r := by exact_mod_cast Real.mul_self_sqrt r0
  refine ⟨((√r : ℝ) : ℂ)⁻¹, ?_⟩
  rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    ← mul_inv, q, inv_mul_cancel₀ c1, one_smul]

def stab {R : G →* Mat m ℂ} (u : IsUnitaryMatrixRep R) {X : Matrix (Fin m) (Fin n) ℂ} (x : Xᴴ * X = 1) : Subgroup G where
  carrier := {g | ∃ Y : Mat n ℂ, R g * X = X * Y}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨Y, y⟩ ⟨Z, z⟩
    exact ⟨Y * Z, by rw [map_mul, Matrix.mul_assoc, z, ← Matrix.mul_assoc, y, Matrix.mul_assoc]⟩
  inv_mem' := by
    rintro a ⟨Y, y⟩
    have e : R a⁻¹ * (X * Y) = X := by rw [← y, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
    have f : Yᴴ * Y = 1 := by
      have : (X * Y)ᴴ * (X * Y) = 1 := by
        nth_rw 1 [← y]
        rw [conjTranspose_mul, u, Matrix.mul_assoc, e, x]
      rwa [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, x, Matrix.one_mul] at this
    refine ⟨Yᴴ, ?_⟩
    nth_rw 2 [← e]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 f, Matrix.mul_one]

theorem frame (i : N →* G) (z : G) (c : N →* N) (hc : ∀ h, i (c h) = z⁻¹ * i h * z) (gen : ∀ g, ∃ (j : ℤ) (h : N), g = z ^ j * i h)
    {R : G →* Mat m ℂ} {ρ : N →* Mat n ℂ} (u : IsUnitaryMatrixRep R) (u' : IsUnitaryMatrixRep ρ) (ir : Irred ρ) (d : ℕ) (e : ∀ h, trc R (i h) = (d + 1 : ℕ) * trc ρ h) :
    ∃ X : Matrix (Fin m) (Fin n) ℂ, Xᴴ * X = 1 ∧ (∀ h, R (i h) * X = X * ρ h) ∧ ∀ g, X * (Xᴴ * (R g * X)) = R g * X := by
  have ui : IsUnitaryMatrixRep (R.comp i) := fun g => by simpa only [MonoidHom.comp_apply, map_inv i] using u (i g)
  have uc : IsUnitaryMatrixRep (ρ.comp c) := fun g => by simpa only [MonoidHom.comp_apply, map_inv c] using u' (c g)
  obtain ⟨M, m1, m2⟩ := dec m _ ui
  let θ : IrreducibleCharacters ℂ N := ⟨trc ρ, n, ρ, ir, rfl⟩
  obtain rfl : M = Multiset.replicate (d + 1) θ := WeilDeligneTheory.multiset_map_sum_injective (WeilDeligneTheory.linearIndependent_irreducibleCharacters (E := ℂ) (H := N)) (m1.trans (by
    beta_reduce
    rw [Multiset.map_replicate, Multiset.sum_replicate]
    funext h
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact e h))
  obtain ⟨a, σ, X₀, i₀, u₀, e₀, x₀, j₀⟩ := m2 θ (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)
  obtain ⟨B, b1, b2⟩ := irr i₀ ir u₀ u' e₀.symm
  obtain ⟨A, a1, a2⟩ := main n _ _ uc u' (funext fun h => mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero d) : ((d + 1 : ℕ) : ℂ) ≠ 0) (by
    refine (e (c h)).symm.trans (.trans ?_ (e h))
    show (R (i (c h))).trace = (R (i h)).trace
    rw [hc, map_mul R _ z, trace_mul_comm, ← map_mul, mul_inv_cancel_left]))
  let S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ) :=
    { carrier := {X | ∀ h, R (i h) * X = X * ρ h}
      zero_mem' := fun h => by simp
      add_mem' := fun {X Y} x y h => by rw [Matrix.mul_add, Matrix.add_mul, x h, y h]
      smul_mem' := fun r X x h => by rw [Matrix.mul_smul, Matrix.smul_mul, x h] }
  let T : Module.End ℂ S :=
    { toFun := fun X => ⟨R z * X.1 * A, fun h => by
        have k : R (i h) * R z = R z * R (i (c h)) := by rw [hc, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
        have a3 : ρ (c h) * A = A * ρ h := a2 h
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k, Matrix.mul_assoc (R z), X.2 (c h), Matrix.mul_assoc, Matrix.mul_assoc, a3]
        simp only [Matrix.mul_assoc]⟩
      map_add' := fun X Y => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r X => Subtype.ext (by simp) }
  have : Nontrivial S := ⟨⟨X₀ * B, fun h => by
      have j₁ : R (i h) * X₀ = X₀ * σ h := j₀ h
      rw [← Matrix.mul_assoc, j₁, Matrix.mul_assoc, b2, Matrix.mul_assoc]⟩, 0, fun k => by
    have k' : X₀ * B = 0 := congrArg Subtype.val k
    have : (X₀ * B)ᴴ * (X₀ * B) = 1 := by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X₀ᴴ, x₀, Matrix.one_mul, b1]
    rw [k', Matrix.mul_zero] at this
    simpa using congrFun (congrFun this ⟨0, ir.1⟩) ⟨0, ir.1⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
  have ev : R z * X.1 * A = μ • X.1 := congrArg Subtype.val hX.apply_eq_smul
  obtain ⟨r, x⟩ := normalise ui u' ir (fun k => hX.2 (Subtype.ext k)) X.2
  have j1 : ∀ h, R (i h) * (r • X.1) = r • X.1 * ρ h := (r • X).2
  refine ⟨r • X.1, x, j1, fun g => ?_⟩
  have hz : z ∈ stab u x := ⟨μ • Aᴴ, by
    have : R z * X.1 = μ • X.1 * Aᴴ := by rw [← ev, Matrix.mul_assoc _ A, a1, Matrix.mul_one]
    rw [Matrix.mul_smul, this, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_comm]⟩
  obtain ⟨j, h, rfl⟩ := gen g
  obtain ⟨Y, y⟩ := mul_mem (zpow_mem hz j) (show i h ∈ stab u x from ⟨_, j1 h⟩)
  rw [y, ← Matrix.mul_assoc _ _ Y, x, Matrix.one_mul]

end MainClauses.ArithmeticGeometry.Transfer.Desc
