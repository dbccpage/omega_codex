import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurityDefs

open Matrix Module.End

namespace ReciprocityAllWeights.WeightMonodromy₂

variable {k n m : Type} [Field k] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {Q : ℕ} {w : ℤ}

theorem pow_comm {A : Matrix n n k} {B : Matrix m m k} {X : Matrix n m k} (h : A * X = X * B) (i : ℕ) : A ^ i * X = X * B ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]

theorem mem_iff {A : Matrix n n k} {α : k} {v : n → k} : v ∈ maxGenEigenspace A.mulVecLin α ↔ ∃ j : ℕ, (A - α • 1) ^ j *ᵥ v = 0 := by
  rw [mem_maxGenEigenspace]
  refine exists_congr fun j => ?_
  have : (A.mulVecLin - α • 1 : Module.End k (n → k)) = Matrix.toLinAlgEquiv' (A - α • 1) := by
    rw [map_sub, map_smul, map_one]; rfl
  rw [this, ← map_pow]; rfl

theorem mulVec_mem {A : Matrix n n k} {B : Matrix m m k} {X : Matrix n m k} (h : A * X = X * B) {v : m → k} (hv : v ∈ weightPart B Q w) :
    X *ᵥ v ∈ weightPart A Q w := by
  refine (show weightPart B Q w ≤ (weightPart A Q w).comap X.mulVecLin from iSup₂_le fun α hα v hv => ?_) hv
  refine Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα (mem_iff.2 ((mem_iff.1 hv).imp fun j hj => ?_)))
  have : (A - α • 1) * X = X * (B - α • 1) := by simp [Matrix.sub_mul, Matrix.mul_sub, h]
  rw [mulVecLin_apply, mulVec_mulVec, pow_comm this, ← mulVec_mulVec, hj, mulVec_zero]

theorem IsPure.of_retract {Φ N : Matrix n n k} {T M : Matrix m m k} {X : Matrix n m k} {Y : Matrix m n k} (h : IsPure Φ N Q w)
    (one : Y * X = 1) (a : Φ * X = X * T) (b : T * Y = Y * Φ) (c : N * X = X * M) (d : M * Y = Y * N) : IsPure T M Q w := by
  have back (v : m → k) : Y *ᵥ X *ᵥ v = v := by rw [mulVec_mulVec, one, one_mulVec]
  have into (i : ℕ) (v : m → k) : N ^ i *ᵥ X *ᵥ v = X *ᵥ M ^ i *ᵥ v := by rw [mulVec_mulVec, pow_comm c, mulVec_mulVec]
  refine ⟨top_unique fun v _ => ?_, fun i => ⟨fun v hv => ?_, fun u hu v hv e => ?_, fun v hv => ?_⟩⟩
  · have le : ⨆ i : ℤ, weightPart Φ Q (w + i) ≤ (⨆ i : ℤ, weightPart T Q (w + i)).comap Y.mulVecLin :=
      iSup_le fun i u hu => Submodule.mem_iSup_of_mem i (mulVec_mem b hu)
    exact back v ▸ le (x := X *ᵥ v) (h.1 ▸ trivial)
  · have := mulVec_mem b ((h.2 i).mapsTo (mulVec_mem a hv))
    rwa [into, back] at this
  · rw [← back u, ← back v, (h.2 i).injOn (mulVec_mem a hu) (mulVec_mem a hv) (by rw [into, into, e])]
  · obtain ⟨u, hu, e⟩ := (h.2 i).surjOn (mulVec_mem a hv)
    exact ⟨Y *ᵥ u, mulVec_mem b hu, by rw [mulVec_mulVec, pow_comm d, ← mulVec_mulVec, e, back]⟩

theorem IsPure.of_projector {Φ N : Matrix n n k} {T M : Matrix m m k} {X U : Matrix n m k} {V : Matrix m n k} (h : IsPure Φ N Q w)
    (fix : U * V * X = X) (inj : Function.Injective X.mulVec) (a : Φ * X = X * T) (c : N * X = X * M)
    (b : U * V * Φ = Φ * (U * V)) (d : U * V * N = N * (U * V)) : IsPure T M Q w := by
  rw [Matrix.mul_assoc] at fix
  obtain ⟨W, right, left⟩ := isUnit_iff_exists.1 (mulVec_injective_iff_isUnit (A := V * X).1 fun y z e =>
    inj (by simpa only [mulVec_mulVec, fix] using congrArg (U *ᵥ ·) e))
  obtain rfl : U = X * W := by rw [← fix, Matrix.mul_assoc, right, Matrix.mul_one]
  have one : W * V * X = 1 := by rw [Matrix.mul_assoc, left]
  have key {A : Matrix n n k} {B : Matrix m m k} (a : A * X = X * B) (b : X * W * V * A = A * (X * W * V)) : B * (W * V) = W * V * A := by
    have := congrArg (W * V * ·) b
    simp only [← Matrix.mul_assoc, one, Matrix.one_mul] at this
    rw [this, Matrix.mul_assoc _ A, a]
    simp only [← Matrix.mul_assoc, one, Matrix.one_mul]
  exact h.of_retract one a (key a b) c (key c d)

theorem maxGenEigenspace_smul {A : Matrix n n k} {c : k} (hc : c ≠ 0) (α : k) :
    maxGenEigenspace (c • A).mulVecLin (c * α) = maxGenEigenspace A.mulVecLin α := by
  ext v
  rw [mem_iff, mem_iff, mul_smul, ← smul_sub]
  simp [smul_pow, smul_mulVec, hc]

variable [CharZero k]

theorem weightPart_smul (A : Matrix n n k) (hQ : Q ≠ 0) (M : ℕ) (w : ℤ) : weightPart ((Q : k) ^ M • A) Q (w + 2 * M) = weightPart A Q w := by
  have hc : (Q : k) ^ M ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ)
  have Q0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hQ
  refine ((Equiv.mulLeft₀ _ hc).iSup_congr fun α => ?_).symm
  rw [Equiv.mulLeft₀_apply, maxGenEigenspace_smul hc]
  refine iSup_congr_Prop (forall_congr' fun e => ?_) fun _ => rfl
  rw [map_mul, norm_mul, mul_pow, map_pow, map_natCast, norm_pow, Complex.norm_natCast, zpow_add₀ Q0, mul_comm ((Q : ℝ) ^ w), ← pow_mul,
    show (2 * M : ℤ) = (M * 2 : ℕ) by push_cast; ring, zpow_natCast, mul_right_inj' (pow_ne_zero _ Q0)]

theorem IsPure.of_smul {Φ N : Matrix n n k} {M : ℕ} (hQ : Q ≠ 0) (h : IsPure ((Q : k) ^ M • Φ) N Q (w + 2 * M)) : IsPure Φ N Q w := by
  simpa only [IsPure, add_right_comm w (2 * M : ℤ), add_sub_right_comm w (2 * M : ℤ), weightPart_smul Φ hQ] using h

theorem exp_mul {A N N' : Matrix n n k} (nil : IsNilpotent N) (nil' : IsNilpotent N') (h : N * A = A * N') :
    IsNilpotent.exp N * A = A * IsNilpotent.exp N' := by
  obtain ⟨a, ha⟩ := nil
  obtain ⟨b, hb⟩ := nil'
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left a b) ha), IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right a b) hb),
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, pow_comm h]

theorem exp_smul_comm {N : Matrix n n k} (nil : IsNilpotent N) (c : k) : IsNilpotent.exp (c • N) * N = N * IsNilpotent.exp (c • N) :=
  exp_mul (nil.smul c) (nil.smul c) (by simp)

theorem mul_exp_rel {A N : Matrix n n k} {q : k} (nil : IsNilpotent N) (h : A * N = q • (N * A)) (c : k) :
    A * IsNilpotent.exp (c • N) * N = q • (N * (A * IsNilpotent.exp (c • N))) := by
  rw [mul_assoc, exp_smul_comm nil, ← mul_assoc, h, smul_mul_assoc, mul_assoc]

theorem IsPure.of_mul_exp {Φ N : Matrix n n k} {c : k} (nil : IsNilpotent N) (hQ : 1 < Q) (rel : Φ * N = (Q : k)⁻¹ • (N * Φ))
    (h : IsPure (Φ * IsNilpotent.exp (c • N)) N Q w) : IsPure Φ N Q w := by
  have Q0 : (Q : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have Q1 : (Q : k) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast hQ.ne')
  have add (x y : k) : IsNilpotent.exp (x • N) * IsNilpotent.exp (y • N) = IsNilpotent.exp ((x + y) • N) := by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl N).smul_left x).smul_right y) (nil.smul x) (nil.smul y)]
  have move (x : k) : IsNilpotent.exp (x • N) * Φ = Φ * IsNilpotent.exp ((x * Q) • N) :=
    exp_mul (nil.smul _) (nil.smul _) (by rw [mul_smul_comm, rel, smul_smul, mul_inv_cancel_right₀ Q0, smul_mul_assoc])
  refine h.of_retract (X := IsNilpotent.exp ((c / (Q - 1)) • N)) (Y := IsNilpotent.exp ((-(c / (Q - 1))) • N)) (by simp only [add]; simp) ?_ ?_
    (exp_smul_comm nil _).symm (exp_smul_comm nil _).symm
  · rw [mul_assoc, add, move]
    congr 3; field_simp; ring
  · rw [← mul_assoc, move, mul_assoc, add]
    congr 3; field_simp; ring

omit [CharZero k] in
theorem exists_root_of_smul {A : Matrix n n k} {c α : k} (hc : c ≠ 0) (h : (c • A).charpoly.IsRoot α) : ∃ β, A.charpoly.IsRoot β ∧ α = c * β := by
  refine ⟨c⁻¹ * α, ?_, (mul_inv_cancel_left₀ hc α).symm⟩
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly] at h ⊢
  refine (spectrum.smul_mem_smul_iff (r := Units.mk0 c hc)).1 ?_
  simpa [Units.smul_def, hc] using h

theorem not_isPure_of_zero : ¬IsPure (diagonal ![(Q : k), 1]) 0 Q 1 := fun h => by
  have mem : Pi.single 0 1 ∈ weightPart (diagonal ![(Q : k), 1]) Q (1 + (1 : ℕ)) :=
    Submodule.mem_iSup_of_mem (Q : k) (Submodule.mem_iSup_of_mem (fun e => by simp [zpow_ofNat, one_add_one_eq_two])
      (mem_iff.2 ⟨1, by ext i; fin_cases i <;> simp⟩))
  simpa using (h.2 1).injOn mem (zero_mem _) (by rw [pow_one, zero_mulVec, zero_mulVec])

end ReciprocityAllWeights.WeightMonodromy₂
