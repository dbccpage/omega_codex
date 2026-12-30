import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Matrices
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.MonicRoot

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Polynomial Finset
open scoped Kronecker
open Fintype (card)

variable {α β γ μ A : Type}

def blow (φ : A → Matrix μ μ Fld) (a : Matrix α β A) : Matrix (α × μ) (β × μ) Fld := Matrix.comp _ _ _ _ Fld (a.map φ)

@[simp] theorem blow_apply (φ : A → Matrix μ μ Fld) (a : Matrix α β A) (u v) : blow φ a u v = φ (a u.1 v.1) u.2 v.2 := rfl

theorem mul_blow_mul [Fintype μ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (φ : A → Matrix μ μ Fld) (a : Matrix α β A) (S T : Matrix μ μ Fld) :
    (1 : Matrix α α Fld) ⊗ₖ S * blow φ a * (1 : Matrix β β Fld) ⊗ₖ T = blow (S * φ · * T) a := by
  ext; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

section
variable [Fintype μ] [Ring A] [Algebra Fld A] (φ : A →ₙₐ[Fld] Matrix μ μ Fld)

theorem blow_mul [Fintype β] (a : Matrix α β A) (b : Matrix β γ A) : blow φ (a * b) = blow φ a * blow φ b := by
  ext; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

variable (α) in
def blowHom [Fintype α] : Matrix α α A →ₙₐ[Fld] Matrix (α × μ) (α × μ) Fld where
  toFun := blow φ
  map_smul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' := blow_mul φ

@[simp] theorem blowHom_apply [Fintype α] (a) : blowHom α φ a = blow φ a := rfl

theorem blow_scalar [DecidableEq α] (x : A) : blow φ (.diagonal fun _ : α => x) = (1 : Matrix α α Fld) ⊗ₖ φ x := by
  ext u v; by_cases u.1 = v.1 <;> simp [Matrix.one_apply, *]

end

abbrev Two (d : ℕ) := Fin d × Fin d

structure Room (c d : ℕ) where
  k : ℕ
  b : Fld
  f : Fld[X]
  le : k * c ≤ d
  monic : f.Monic
  degree : f.natDegree ≤ d

variable {c d k q s K K' : ℕ}

def spread (k : ℕ) (a : Matrix (Fin c × Fin d) (Fin c × Fin d) Fld) : Matrix (Two d) (Two d) Fld :=
  ∑ w ∈ range k, into d c w ⊗ₖ (1 : Matrix (Fin d) (Fin d) Fld) * a * outOf d c w ⊗ₖ (1 : Matrix (Fin d) (Fin d) Fld)

theorem spread_mul (l : k * c ≤ d) (a b : Matrix (Fin c × Fin d) (Fin c × Fin d) Fld) : spread k a * spread k b = spread k (a * b) := by
  rw [spread, spread, sum_mul_sum]
  refine sum_congr rfl fun w m => (sum_congr rfl fun w' n => ?_).trans (sum_ite_eq_of_mem _ w (fun _ => _) m)
  rw [Matrix.mul_assoc _ b, Matrix.mul_assoc (_ * a), ← Matrix.mul_assoc (outOf d c w ⊗ₖ (1 : Matrix (Fin d) (Fin d) Fld)), ← Matrix.mul_kronecker_mul,
    outOf_into ((Nat.mul_le_mul_right _ (mem_range.1 n)).trans l)]
  split_ifs with e <;> simp [e, Matrix.mul_assoc]

theorem mul_spread_mul (a : Matrix (Fin c × Fin d) (Fin c × Fin d) Fld) (S T : Matrix (Fin d) (Fin d) Fld) :
    (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ S * spread k a * (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ T =
      spread k ((1 : Matrix (Fin c) (Fin c) Fld) ⊗ₖ S * a * (1 : Matrix (Fin c) (Fin c) Fld) ⊗ₖ T) := by
  simp only [spread, mul_sum, sum_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
  simp [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

theorem Integral.spread [Above q] {a : Matrix (Fin c × Fin d) (Fin c × Fin d) Fld} (h : Integral q a) : Integral q (spread k a) :=
  .sum fun _ _ => ((proj.kronecker (one (α := Fin d))).mul h).mul (outOf.kronecker (one (α := Fin d)))

namespace Room
variable (R : Room c d)

def line (g : Fld[X]) := mulMod d R.f (taylor (-R.b) g)

def hom : Matrix (Fin c) (Fin c) Fld[X] →ₙₐ[Fld] Matrix (Two d) (Two d) Fld :=
  .comp ⟨⟨⟨spread R.k, by simp [spread, smul_sum]⟩, by simp [spread], by simp [spread, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]⟩,
      fun _ _ => (spread_mul R.le ..).symm⟩ (φ := .id Fld) (ψ := .id Fld) <| blowHom _
    ⟨⟨⟨R.line, (mulModLin d R.f ∘ₗ taylor _).map_smul⟩, by simp [line], (mulModLin d R.f ∘ₗ taylor _).map_add⟩, by simp [line, mulMod_mul R.monic R.degree]⟩

theorem hom_apply (a) : R.hom a = spread R.k (blow R.line a) := rfl

theorem hom_scalar (g) : R.hom (.diagonal fun _ => g) = cut d (R.k * c) ⊗ₖ R.line g := by
  have : blow R.line (.diagonal fun _ : Fin c => g) = (1 : Matrix (Fin c) (Fin c) Fld) ⊗ₖ R.line g := by ext u v; by_cases u.1 = v.1 <;> simp [*, line, Matrix.one_apply]
  simp only [hom_apply, this, spread, ← Matrix.mul_kronecker_mul, ← sum_into_outOf]
  ext; simp [Matrix.sum_apply, sum_mul]

theorem hom_congr {R' : Room c d} (e : R.k = R'.k) {a : Matrix (Fin c) (Fin c) Fld[X]} {S T S' T'} (h : ∀ u v, S * R.line (a u v) * T = S' * R'.line (a u v) * T') :
    (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ S * R.hom a * (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ T =
      (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ S' * R'.hom a * (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ T' := by
  simp only [hom_apply, mul_spread_mul, mul_blow_mul, e]; congr 1; ext; simp only [blow_apply, h]

structure Good (q : ℕ) [Above q] : Prop where
  b : R.b ∈ integralSubring₃ q
  f : R.f ∈ intPolys q

variable {R} in
theorem Good.hom [Above q] (g : R.Good q) {a : Matrix (Fin c) (Fin c) Fld[X]} (h : ∀ u v, a u v ∈ intPolys q) : Integral q (R.hom a) := by
  refine Integral.spread (a := blow R.line a) fun u v => Integral.mulMod R.monic g.f ?_ _ _
  obtain ⟨p, e⟩ := h u.1 v.1
  exact ⟨p.comp (X + C (-⟨_, g.b⟩)), by simp [← e, taylor_apply, map_comp]⟩

end Room

variable (q) in
def zeta (t : Fld) : Fld[X][X] := t⁻¹ • (X - C (X ^ q))

def Between (a b : ℝ) (g : Fld[X]) : Prop := ∀ u : ℕ, u < a ∨ b < u → g.coeff u = 0

theorem Between.mul {a b a' b' g g'} (h : Between a b g) (k : Between a' b' g') : Between (a + a') (b + b') (g * g') := fun u l =>
  (coeff_mul ..).trans <| sum_eq_zero fun p m => mul_eq_zero.2 <| Or.imp (h _) (k _) <| by
    rw [← mem_antidiagonal.1 m, Nat.cast_add] at l; grind

namespace Band
variable (B : Band)

abbrev Block (q : ℕ) := Matrix (Fin B.e) (Fin B.e) (B.Coef q Fld[X])

def eqn (q I : ℕ) : B.Block q := (mapRingHom (Int.castRingHom Fld)).mapMatrix.mapMatrix (B.tail q I)

@[simp] theorem eqn_apply (I j' j l' l) : B.eqn q I j' j l' l = (B.tail q I j' j l' l).map (Int.castRingHom Fld) := rfl

abbrev res (q i : ℕ) : Fld[X][X] →ₗ[Fld[X]] B.Block q := Frobenius.res B.n (B.eqn q) i

theorem between {κ : ℝ} (z : 0 ≤ κ) (gap : 2 * B.e ≤ κ * B.γ) (i s v : ℕ) : ∀ j' j l' l,
    Between (q * (1 - κ) * (s + v - i)) (q * (1 + κ) * (s + v - i)) (B.res q i ((X - C (X ^ q)) ^ s * X ^ v) j' j l' l) := by
  have pos := q.cast_nonneg (α := ℝ)
  induction s generalizing v with
  | zero =>
    simp only [pow_zero, one_mul, res_X_pow, Nat.cast_zero, zero_add]
    refine rem_graded (P := fun d (b : B.Block q) => ∀ j' j l' l, Between (q * (1 - κ) * d) (q * (1 + κ) * d) (b j' j l' l)) _ _ _ (by simp [Between])
      (fun _ _ _ a b _ _ _ _ u h => by simp [a _ _ _ _ u h, b _ _ _ _ u h]) (fun j' j l' l u h => ?_) (fun d b I _ h j' j l' l u o => ?_) v
    · have : u ≠ 0 := by rintro rfl; simp at h
      by_cases a : j' = j <;> by_cases b : l' = l <;> simp [Matrix.one_apply, a, b, coeff_one, this]
    obtain a | a := le_or_gt (B.L + B.e) I; · simp [eqn, B.tail_eq_zero a]
    simp only [Matrix.mul_apply, Matrix.sum_apply, finsetSum_coeff]
    rw [mul_add _ d, mul_add _ d] at o
    refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => (h _ _ _ _).mul (fun u o => ?_) u o
    have : B.γ + I ≤ (B.n : ℝ) := by norm_cast; rw [n_eq]; omega
    have : q * (2 * B.e) ≤ q * (κ * (B.n - I)) := by grw [gap]; gcongr; linarith
    rw [eqn_apply, coeff_map, B.coeff_tail (o.symm.imp (fun _ => by rify; linarith) fun _ => by rify; linarith), map_zero]
  | succ s ih =>
    intro j' j l' l u o
    have y : Between (q * (1 - κ)) (q * (1 + κ)) (X ^ q) := fun u o => by
      rw [coeff_X_pow, ite_eq_right]; rintro rfl; obtain _ | _ := o <;> nlinarith
    rw [show (X - C (X ^ q) : Fld[X][X]) ^ (s + 1) * X ^ v = (X - C (X ^ q)) ^ s * X ^ (v + 1) - (X ^ q : Fld[X]) • ((X - C (X ^ q)) ^ s * X ^ v) by
      rw [smul_eq_C_mul]; ring, map_sub, map_smul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, coeff_sub]
    rw [ih _ _ _ _ _ u (by convert o using 3 <;> push_cast <;> ring), y.mul (ih v _ _ _ _) u (by convert o using 2 <;> push_cast <;> ring), sub_self]

variable (q) in
def mat (F : Matrix α β Fld[X][X]) : Matrix ((α × Fin B.n) × Fin B.e) (β × Fin B.e) (B.Coef q Fld[X]) := .of fun u v => B.res q u.1.2 (F u.1.1 v.1) u.2 v.2

variable (R : Room (q * B.e) d) [Fintype α] [DecidableEq α]

def lift : Matrix α α Fld[X][X] →ₙₐ[Fld] Matrix (((α × Fin B.n) × Fin B.e) × Two d) (((α × Fin B.n) × Fin B.e) × Two d) Fld :=
  (blowHom _ R.hom).comp ((Matrix.compAlgEquiv _ _ _ Fld).toAlgHom.comp ((Matrix.compAlgEquiv _ _ _ Fld).toAlgHom.comp
    ((root (A := Fld[X]) B.n (B.eqn q)).restrictScalars Fld).mapMatrix)).toNonUnitalAlgHom

theorem lift_eq (F : Matrix α α Fld[X][X]) : B.lift R F = blow R.hom (B.mat q (.of fun u (v : α × Fin B.n) => F u v.1 * X ^ v.2.1)) := rfl

theorem lift_apply (F : Matrix α α Fld[X][X]) (u v) :
    B.lift R F u v = R.hom (root B.n (B.eqn q) (F u.1.1.1 v.1.1.1) u.1.1.2 v.1.1.2 u.1.2 v.1.2) u.2 v.2 := rfl

theorem lift_C (G : Matrix α α Fld[X]) (u v) : B.lift R (G.map C) u v =
    if u.1.1.2 = v.1.1.2 ∧ u.1.2 = v.1.2 then cut d (R.k * (q * B.e)) u.2.1 v.2.1 * R.line (G u.1.1.1 v.1.1.1) u.2.2 v.2.2 else 0 := by
  rw [lift_apply, Matrix.map_apply, ← algebraMap_eq, AlgHom.commutes, ite_and, Matrix.algebraMap_matrix_apply]
  split; swap; · simp
  rw [Matrix.algebraMap_matrix_apply]; split; swap; · simp
  exact congrFun₂ (R.hom_scalar _) ..

def col (F : Fld[X][X]) : Matrix (Fin B.n × Fin B.e × Two d) (Fin B.e × Two d) Fld := .of fun u v => blowHom _ R.hom (B.res q u.1 F) u.2 v

end Band
end RankTwoForms.Integers.Frobenius
