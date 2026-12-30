import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Basis

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local.Parameters.AtEll

namespace FontaineMazurTheory.Automorphy.CMFields.Above

variable {ℓ j : ℕ} [Fact ℓ.Prime] {g : GalK ℚ_[ℓ]} {n m l : Type} [Fintype n] [DecidableEq n]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

theorem trace_idempotent_mul {k : Type} [Field k] [CharZero k] [Fintype m] [DecidableEq m] {P A : Matrix n n k} {X : Matrix n m k} {T : Matrix m m k}
    (idem : P * P = P) (rank : P.trace = Fintype.card m) (fix : P * X = X) (inj : Function.Injective X.mulVec) (eq : A * X = X * T) :
    (P * A).trace = T.trace := by
  obtain ⟨U, V, rfl, -⟩ := exists_factor idem rank
  rw [Matrix.mul_assoc] at fix
  obtain ⟨W, right, left⟩ := isUnit_iff_exists.1 (mulVec_injective_iff_isUnit (A := V * X).1 fun y z e =>
    inj (by simpa only [mulVec_mulVec, fix] using congrArg (U *ᵥ ·) e))
  have : U = X * W := by rw [← fix, Matrix.mul_assoc, right, Matrix.mul_one]
  rw [this, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, eq, ← Matrix.mul_assoc V, ← Matrix.mul_assoc, left, one_mul]

theorem eventually_der_iterate (x : 𝔹) : ∀ᶠ k in atTop, (der ℓ)^[k] x = 0 := by
  induction x using Local.Parameters.AtEll.induction with
  | pure a y =>
    have semi : Function.Semiconj (fun y : Bst ℓ => a • ofSt y) Polynomial.derivative (der ℓ) := fun y => by rw [map_smul, der_ofSt]; rfl
    exact (eventually_gt_atTop y.natDegree).mono fun k lt => (semi.iterate_right k y).symm.trans (by simp [Polynomial.iterate_derivative_eq_zero lt])
  | add x z h k => exact (h.and k).mono fun _ e => by rw [iterate_map_add, e.1, e.2, add_zero]

def IsSmooth (ρ : GalK ℚ_[ℓ] → Matrix n n 𝕜) (Z : Matrix n m 𝔹) : Prop := ∀ᶠ g in 𝓝 1, Fixes ρ g Z

variable {ρ : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)} {Z : Matrix n m (PeriodRing ℓ)} {P : Matrix n n (PadicAlgCl ℓ)}

theorem coords_smul (B : PeriodBasis ρ) (Z : Matrix n m 𝔹) : B.coords (B.ε • Z) = B.coords Z := by
  rw [PeriodBasis.coords, Matrix.mul_smul, ← Matrix.smul_mul, B.smul']; rfl

theorem smul_eq_mul_dual (B : PeriodBasis ρ) (Z : Matrix n m 𝔹) : B.ε • Z = B.A * (B.A' * Z) := by
  rw [← Matrix.mul_assoc, B.mul, Matrix.smul_mul, Matrix.one_mul]

theorem coords_mul_up [Fintype m] (B : PeriodBasis ρ) (Z : Matrix n m 𝔹) (X : Matrix m l 𝕜) : B.coords (Z * up X) = B.coords Z * X := by
  rw [PeriodBasis.coords, PeriodBasis.coords, ← Matrix.mul_assoc]
  generalize B.A' * Z = C
  ext; simp [mul_apply, up_apply, ← Algebra.commutes, ← Algebra.smul_def, mul_comm (X _ _)]

theorem trace_coords (B : PeriodBasis ρ) {W : Matrix n n 𝔹} (mem : W.trace ∈ constants ℓ) : (B.coords (W * B.A)).trace = value ℓ W.trace := by
  rw [PeriodBasis.coords, ← AddMonoidHom.map_trace, trace_mul_comm, Matrix.mul_assoc, B.mul, Matrix.mul_smul, Matrix.mul_one, trace_smul]
  exact (value_mul B.constant mem).trans (by rw [B.value_eq, one_mul])

theorem eventually_pow_eq_zero (B : PeriodBasis ρ) : ∀ᶠ k in atTop, B.N ^ k = 0 := by
  have power (k : ℕ) : B.A * up (B.N ^ k) = B.A.map (der ℓ)^[k] := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← B.der_mul_up, ih, Matrix.map_map, Function.iterate_succ']
  exact (eventually_all.2 fun a => eventually_all.2 fun b => eventually_der_iterate (B.A a b)).mono fun k e =>
    B.cancel (by rw [power, map_zero, Matrix.mul_zero]; exact Matrix.ext e)

namespace IsSmooth

variable (h : IsSmooth ρ Z)
include h

protected theorem weil (j g) : IsSmooth ρ (up (ρ g) * Z.map (weil j g)) := ((tendsto_conj g).eventually h).mono fun _ k => Fixes.weil k j

theorem up_mul (comm : ∀ᶠ g in 𝓝 1, P * ρ g = ρ g * P) : IsSmooth ρ (up P * Z) := (Eventually.and h comm).mono fun _ k => k.1.mul_left k.2

theorem mul_up [Fintype m] (X : Matrix m l 𝕜) : IsSmooth ρ (Z * up X) :=
  Eventually.mono h fun g k => by rw [Fixes, map_mul_alg, map_up, ← Matrix.mul_assoc, k]

variable (B : PeriodBasis ρ)

theorem eventually_fixed : ∀ᶠ g in 𝓝 1, ∀ a b, act g ((B.A' * Z) a b) = (B.A' * Z) a b :=
  ((eventually_of_mem B.H.mem_nhds_one B.right).and h).mono fun _ k => k.1.act_mul k.2

theorem constant (a b) : (B.A' * Z) a b ∈ constants ℓ := (h.eventually_fixed B).mono fun _ k => k a b

theorem coords_eq_mul {W : Matrix n n 𝔹} {Z' : Matrix n m 𝔹} (hW : IsSmooth ρ W) (eq : B.ε • Z' = W * (B.A' * Z)) :
    B.coords Z' = B.coords W * B.coords Z := by
  rw [← coords_smul, eq, PeriodBasis.coords, ← Matrix.mul_assoc]
  exact Matrix.ext fun a b => (map_sum ..).trans (Finset.sum_congr rfl fun c _ => value_mul (hW.constant B a c) (h.constant B c b))

theorem coords_weil (w : IsWeil j g) : B.coords (up (ρ g) * Z.map (weil j g)) = B.mat j g * B.coords Z :=
  h.coords_eq_mul B (IsSmooth.weil B.eventually_left j g) <| by
    rw [← Matrix.mul_smul, ← w.constant B.constant, ← map_smul_alg, smul_eq_mul_dual, map_mul_alg, ← Matrix.mul_assoc]
    exact congrArg _ (Matrix.ext fun a b => w.constant (h.constant B a b))

theorem coords_der : B.coords (Z.map (der ℓ)) = B.N * B.coords Z := by
  refine h.coords_eq_mul B (W := B.A.map (der ℓ)) (B.N_eq ▸ mul_up B.eventually_left _) (Matrix.ext fun a b => ?_)
  simpa [mul_apply (N := B.A' * Z), der_mul, der_constant B.constant, der_constant (h.constant B _ _)] using
    congrArg (der ℓ) (congrFun₂ (smul_eq_mul_dual B Z) a b)

theorem coords_up_mul (comm : ∀ᶠ g in 𝓝 1, P * ρ g = ρ g * P) : B.coords (up P * Z) = B.coords (up P * B.A) * B.coords Z :=
  h.coords_eq_mul B (up_mul B.eventually_left comm) (by rw [← Matrix.mul_smul, smul_eq_mul_dual, Matrix.mul_assoc])

theorem exists_smul_eq_zero (zero : B.coords Z = 0) : ∃ η ∈ constants ℓ, value ℓ η = 1 ∧ η • Z = 0 := by
  obtain ⟨ε, mem, val, scalar⟩ := exists_idempotent (ℓ := ℓ) (h.eventually_fixed B)
  replace mem := fixed_le (h.eventually_fixed B) mem
  have kills : ε • (B.A' * Z) = 0 := Matrix.ext fun a b =>
    (mul_comm ..).trans ((scalar _ fun _ k => k a b).trans (smul_eq_zero_of_left (congrFun₂ zero a b) _))
  exact ⟨ε * B.ε, mul_mem mem B.constant, by rw [value_mul mem B.constant, val, B.value_eq, one_mul],
    by rw [mul_smul, smul_eq_mul_dual, ← Matrix.mul_smul, kills, Matrix.mul_zero]⟩

end IsSmooth

variable (F : Frame ρ)

def partialTrace (P : Matrix n n 𝕜) (j : ℕ) (g : GalK ℚ_[ℓ]) : 𝕜 := value ℓ (up P * (up (ρ g) * F.theta j g)).trace

theorem continuous_partialTrace (P : Matrix n n 𝕜) (j : ℕ) : Continuous (partialTrace F P j) := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_).continuous
  rw [← map_mul_left_nhds_one, eventually_map]
  filter_upwards [F.left] with h fixes
  have : up (ρ (g * h)) * F.U.map (weil j (g * h)) = up (ρ g) * F.U.map (weil j g) := by
    conv_rhs => rw [← fixes, map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul, ← map_mul ρ]
    rw [show weil j (g * h) = _ from weil_mul g h j 0, weil_zero]; rfl
  simp only [partialTrace, Frame.theta, ← Matrix.mul_assoc (up (ρ _)), this]

theorem theta_comm (comm : ∀ᶠ g in 𝓝 1, P * ρ g = ρ g * P) (w : IsWeil j g) : F.theta j g * up P = up P * F.theta j g := by
  have := congrArg (· * F.V) (F.theta_mul w (IsSmooth.up_mul F.left comm))
  simpa only [Matrix.mul_assoc, F.mul_eq, Matrix.mul_one, map_mul_alg, map_up, Frame.theta] using this

theorem IsSmooth.partialTrace_eq [Fintype m] [DecidableEq m] (h : IsSmooth ρ Z) (B : PeriodBasis ρ) (inj : Function.Injective (B.coords Z).mulVec)
    (idem : P * P = P) (rank : P.trace = Fintype.card m) (comm : ∀ᶠ g in 𝓝 1, P * ρ g = ρ g * P) (fix : up P * Z = Z) (w : IsWeil j g)
    {T : Matrix m m 𝕜} (eq : B.mat j g * B.coords Z = B.coords Z * T) : partialTrace F P j g = T.trace := by
  have smooth : IsSmooth ρ B.A := B.eventually_left
  have trace : (up P).trace = algebraMap 𝕜 𝔹 P.trace := (AddMonoidHom.map_trace (algebraMap 𝕜 𝔹) P).symm
  rw [← trace_idempotent_mul (P := B.coords (up P * B.A)) ?_ ?_ (by rw [← h.coords_up_mul B comm, fix]) inj eq]
  · rw [PeriodBasis.mat, ← (smooth.weil j g).coords_up_mul B comm, ← F.theta_mul w smooth, ← Matrix.mul_assoc (up (ρ g)), ← Matrix.mul_assoc]
    refine (trace_coords B ?_).symm
    rw [Frame.theta, ← Matrix.mul_assoc (up (ρ g)), ← Matrix.mul_assoc, trace_mul_comm]
    exact sum_mem fun a _ => F.mul_mem ((IsSmooth.weil F.left j g).up_mul comm) a a
  · rw [← (smooth.up_mul comm).coords_up_mul B comm, ← Matrix.mul_assoc, ← Local.Parameters.AtEll.up_mul, idem]
  · rw [trace_coords B (trace ▸ Subalgebra.algebraMap_mem ..), trace, value_algebraMap, rank]

end FontaineMazurTheory.Automorphy.CMFields.Above
