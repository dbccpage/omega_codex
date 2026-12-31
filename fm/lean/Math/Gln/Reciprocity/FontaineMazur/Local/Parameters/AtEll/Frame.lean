import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Constants

noncomputable section

open PeriodRingTheory Filter Topology Matrix
open scoped Kronecker

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable {ℓ j : ℕ} [Fact ℓ.Prime] {g : GalK ℚ_[ℓ]} {n m l : Type}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

def up : Matrix n m 𝕜 →ₗ[𝕜] Matrix n m 𝔹 := (Algebra.linearMap 𝕜 𝔹).mapMatrix

theorem up_apply (A : Matrix n m 𝕜) (a b) : up A a b = algebraMap _ _ (A a b) := rfl

theorem up_mul [Fintype m] (A : Matrix n m 𝕜) (B : Matrix m l 𝕜) : up (A * B) = up A * up B := Matrix.map_mul (f := algebraMap 𝕜 𝔹)

@[simp] theorem up_one [DecidableEq n] : up (1 : Matrix n n 𝕜) = 1 := Matrix.map_one (algebraMap 𝕜 𝔹) (map_zero _) (map_one _)

theorem up_transpose (A : Matrix n m 𝕜) : up Aᵀ = (up A)ᵀ := rfl

theorem up_kronecker (A : Matrix n n 𝕜) (B : Matrix m m 𝕜) : up (A ⊗ₖ B) = up A ⊗ₖ up B := by ext; simp [up_apply]

@[simp] theorem map_up (A : Matrix n m 𝕜) (f : 𝔹 →ₐ[𝕜] 𝔹) : (up A).map f = up A := by ext; simp [up_apply]

theorem map_mul_alg [Fintype m] (f : 𝔹 →ₐ[𝕜] 𝔹) (A : Matrix n m 𝔹) (B : Matrix m l 𝔹) : (A * B).map f = A.map f * B.map f :=
  Matrix.map_mul (f := f.toRingHom)

theorem map_smul_alg (f : 𝔹 →ₐ[𝕜] 𝔹) (c : 𝔹) (A : Matrix n m 𝔹) : (c • A).map f = f c • A.map f := by ext; simp

theorem map_kronecker {n' m'} (f : 𝔹 →ₐ[𝕜] 𝔹) (A : Matrix n m 𝔹) (B : Matrix n' m' 𝔹) : (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by ext; simp

variable [Fintype n] {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)}

variable (ρ) in
def Fixes (g : GalK ℚ_[ℓ]) (U : Matrix n m 𝔹) : Prop := up (ρ g) * U.map (act g) = U

variable (ρ) in
def FixesRows (g : GalK ℚ_[ℓ]) (V : Matrix m n 𝔹) : Prop := V.map (act g) = V * up (ρ g)

theorem FixesRows.act_mul {V : Matrix l n 𝔹} {U : Matrix n m 𝔹} (h : FixesRows ρ g V) (k : Fixes ρ g U) (a b) :
    act g ((V * U) a b) = (V * U) a b :=
  congrFun₂ (show (V * U).map (act g) = V * U by rw [map_mul_alg, h, Matrix.mul_assoc, k]) a b

theorem Fixes.mul_left [Fintype l] {ρ' : GalK ℚ_[ℓ] → Matrix l l 𝕜} {U : Matrix n m 𝔹} (h : Fixes ρ g U) {p : Matrix l n 𝕜}
    (e : p * ρ g = ρ' g * p) : Fixes ρ' g (up p * U) := by
  rw [Fixes, map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul, ← e, up_mul, Matrix.mul_assoc, h]

variable [DecidableEq n] [Fintype m] [DecidableEq m] {ρ' : GalK ℚ_[ℓ] → Matrix m m (PadicAlgCl ℓ)}

variable (ρ) in
structure Frame where
  ι : Type
  [fintype : Fintype ι]
  U : Matrix n ι 𝔹
  V : Matrix ι n 𝔹
  mul_eq : U * V = 1
  left : ∀ᶠ g in 𝓝 1, Fixes ρ g U
  right : ∀ᶠ g in 𝓝 1, FixesRows ρ g V

namespace Frame

attribute [instance] fintype

@[reducible] def ofUnit (U : Matrix n n 𝔹) (unit : IsUnit U.det) (h : ∀ᶠ g in 𝓝 1, Fixes ρ g U) : Frame ρ :=
  ⟨n, U, U⁻¹, mul_nonsing_inv _ unit, h, h.mono fun g e => left_inv_eq_right_inv (a := U.map (act g))
    (by rw [← map_mul_alg, nonsing_inv_mul _ unit]; simp) (mul_eq_one_comm.1 (by rw [Matrix.mul_assoc, e, nonsing_inv_mul _ unit]))⟩

variable (F : Frame ρ) (F' : Frame ρ')

def retract (p : Matrix m n 𝕜) (s : Matrix n m 𝕜) (one : p * s = 1) (hp : ∀ g, p * ρ g = ρ' g * p) (hs : ∀ g, ρ g * s = s * ρ' g) : Frame ρ' :=
  ⟨F.ι, up p * F.U, F.V * up s, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc F.U, F.mul_eq, Matrix.one_mul, ← up_mul, one, up_one],
    F.left.mono fun g h => h.mul_left (hp g), F.right.mono fun g h => by
      rw [FixesRows, map_mul_alg, map_up, h]; simp only [Matrix.mul_assoc, ← up_mul, hs]⟩

@[reducible] def tensor : Frame fun g => ρ g ⊗ₖ ρ' g :=
  ⟨F.ι × F'.ι, F.U ⊗ₖ F'.U, F.V ⊗ₖ F'.V, by rw [← mul_kronecker_mul, F.mul_eq, F'.mul_eq, one_kronecker_one],
    (F.left.and F'.left).mono fun g h => by rw [Fixes, up_kronecker, map_kronecker, ← mul_kronecker_mul, h.1, h.2],
    (F.right.and F'.right).mono fun g h => by rw [FixesRows, up_kronecker, map_kronecker, ← mul_kronecker_mul, h.1, h.2]⟩

def theta (j : ℕ) (g : GalK ℚ_[ℓ]) : Matrix n n 𝔹 := F.U.map (weil j g) * F.V

theorem mul_mem {Z : Matrix n l 𝔹} (h : ∀ᶠ g in 𝓝 1, Fixes ρ g Z) (a b) : (F.V * Z) a b ∈ constants ℓ :=
  (F.right.and h).mono fun _ k => k.1.act_mul k.2 a b

theorem theta_mul (w : IsWeil j g) {Z : Matrix n l 𝔹} (h : ∀ᶠ g in 𝓝 1, Fixes ρ g Z) : F.theta j g * Z = Z.map (weil j g) := by
  have : (F.V * Z).map (weil j g) = F.V * Z := Matrix.ext fun a b => w.constant (F.mul_mem h a b)
  rw [theta, Matrix.mul_assoc, ← this, ← map_mul_alg, ← Matrix.mul_assoc, F.mul_eq, Matrix.one_mul]

theorem natural (w : IsWeil j g) {p : Matrix m n 𝕜} (h : ∀ g, p * ρ g = ρ' g * p) : F'.theta j g * up p = up p * F.theta j g := by
  have := congrArg (· * F.V) (F'.theta_mul w (F.left.mono fun g k => k.mul_left (h g)))
  simpa only [map_mul_alg, map_up, Matrix.mul_assoc, F.mul_eq, Matrix.mul_one, theta] using this

theorem theta_eq (F' : Frame ρ) (w : IsWeil j g) : F'.theta j g = F.theta j g := by simpa using F.natural F' w (p := 1) (by simp)

def trace (j : ℕ) (g : GalK ℚ_[ℓ]) : 𝔹 := (up (ρ g) * F.theta j g).trace

theorem trace_tensor (T : Frame fun g => ρ g ⊗ₖ ρ' g) (w : IsWeil j g) : T.trace j g = F.trace j g * F'.trace j g := by
  rw [trace, (F.tensor F').theta_eq T w]
  simp only [trace, theta, up_kronecker, map_kronecker, ← mul_kronecker_mul, trace_kronecker]

end Frame

theorem act_weil (h g : GalK ℚ_[ℓ]) (j x) : act h (weil j g x) = weil j g (act (g⁻¹ * h * g) x) := by
  simp only [← weil_zero, ← AlgHom.mul_apply, ← weil_mul, mul_assoc, mul_inv_cancel_left, zero_add, add_zero]

theorem Fixes.weil {ρ : GalK ℚ_[ℓ] →* Matrix n n 𝕜} {h} {U : Matrix n l 𝔹} (k : Fixes ρ (g⁻¹ * h * g) U) (j) :
    Fixes ρ h (up (ρ g) * U.map (weil j g)) := by
  rw [Fixes]
  conv_rhs => rw [← k]
  simp only [map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul, ← map_mul ρ, Matrix.map_map, Function.comp_def, act_weil]
  simp only [mul_assoc, mul_inv_cancel_left]

theorem Frame.trace_mem {ρ : GalK ℚ_[ℓ] →* Matrix n n 𝕜} (F : Frame ρ) (j g) : F.trace j g ∈ constants ℓ := by
  rw [Frame.trace, Frame.theta, ← Matrix.mul_assoc, trace_mul_comm]
  exact sum_mem fun a _ => F.mul_mem (((tendsto_conj g).eventually F.left).mono fun _ h => h.weil j) a a

end FontaineMazurTheory.Local.Parameters.AtEll
