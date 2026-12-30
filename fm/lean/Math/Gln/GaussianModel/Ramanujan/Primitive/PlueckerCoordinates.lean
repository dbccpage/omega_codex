import Gln.GaussianModel.Ramanujan.Primitive.FramesIrreducible

noncomputable section

namespace RamanujanBound.Tube

open Submodule Module Matrix

variable {k : Type} [Field k] {m r r' : ℕ} {I J : Finset (Fin (m + 1))} {E E' M T : Matrix (Fin (m + 1)) (Fin (m + 1)) k}

def pluecker (J : Finset (Fin (m + 1))) (E M : Matrix (Fin (m + 1)) (Fin (m + 1)) k) : k := (of fun i j => if j ∈ J then M i j else E i j).det

theorem pluecker_mul (h : Keeps J T) : pluecker J E (M * T) = pluecker J E M * pluecker J 1 T := by
  rw [pluecker, pluecker, pluecker, ← det_mul]
  congr 1; ext i j
  by_cases l : j ∈ J
  · simp only [of_apply, Matrix.mul_apply, l, ite_true]
    exact Finset.sum_congr rfl fun t _ => by by_cases n : t ∈ J <;> simp [n, h t _ j l]
  · simp [Matrix.mul_apply, l, one_apply]

theorem pluecker_map (σ : k →+* k) : pluecker J 1 (T.map σ) = σ (pluecker J 1 T) := by
  rw [pluecker, pluecker, σ.map_det]; congr 1; ext; simp [apply_ite σ, one_apply]

theorem pluecker_ne_zero {T : GL (Fin (m + 1)) k} (h : Keeps J T.1) : pluecker J 1 T.1 ≠ 0 :=
  right_ne_zero_of_mul_eq_one <| (pluecker_mul (E := 1) (M := T⁻¹.1) h).symm.trans <| by
    simp only [T.inv_mul, pluecker, ite_self]; exact det_one

theorem pluecker_insert (zero : 0 ∉ I) (h : Keeps I T) : pluecker (insert 0 I) 1 T = T 0 0 * pluecker I 1 T := by
  have : ((1 : Matrix _ _ k).updateCol 0 (T.col 0)).det = T 0 0 := by rw [← cramer_apply, cramer_one]; rfl
  rw [← this, pluecker, pluecker, ← det_mul]
  congr 1; ext i j
  by_cases l : j ∈ I
  · rw [Matrix.mul_apply, Finset.sum_congr rfl (g := fun t => (1 : Matrix _ _ k) i t * T t j) fun t _ => ?_]
    · simp [l, one_apply]
    · by_cases e : t = 0 <;> simp [l, e, h 0 zero j l]
  · by_cases e : j = 0 <;> simp [Matrix.mul_apply, l, e, zero, one_apply]

theorem pluecker_eq_zero : pluecker J E M = 0 ↔ colSpan M J ⊔ colSpan E Jᶜ ≠ ⊤ := by
  have : colSpan M J ⊔ colSpan E Jᶜ = span k (.range (of fun i j => if j ∈ J then M i j else E i j).col) :=
    eq_of_forall_ge_iff fun Q => by
      simp only [sup_le_iff, span_le, Set.image_subset_iff, Set.range_subset_iff]
      simp only [Set.subset_def, ← forall_and]
      exact forall_congr' fun j => by by_cases l : j ∈ J <;> simp [l, col_apply']
  rw [this, ← range_mulVecLin, Ne, LinearMap.range_eq_top, coe_mulVecLin, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det]
  simp [pluecker]

theorem pluecker_mem {Φ : Type} {R : Subalgebra k (Φ → k)} {M : Φ → Matrix (Fin (m + 1)) (Fin (m + 1)) k} (h : ∀ i j, (M · i j) ∈ R) :
    (fun w => pluecker J E (M w)) ∈ R := by
  convert (of fun i j => if j ∈ J then ⟨_, h i j⟩ else algebraMap k R (E i j)).det.2 with w
  refine .trans ?_ (((Pi.evalAlgHom k _ w).comp R.val).map_det _).symm
  rw [pluecker]; congr 1; ext i j
  by_cases l : j ∈ J <;> simp [l]

theorem exists_colSpan {κ : Type} [Field κ] [Algebra κ k] {W : Submodule κ (Fin (m + 1) → κ)} (h : finrank κ W = J.card) :
    ∃ E, colSpan E J = span k ((algebraMap κ k ∘ ·) '' (W : Set (Fin (m + 1) → κ))) := by
  let b := (finBasisOfFinrankEq κ W h).reindex J.equivFin.symm
  let E : Matrix _ _ k := of fun i j => if l : j ∈ J then algebraMap κ k ((b ⟨j, l⟩).1 i) else 0
  have col (j : J) : E.col j = algebraMap κ k ∘ (b j).1 := by ext; simp [E]
  refine ⟨E, le_antisymm (span_mono (Set.image_subset_iff.2 fun j l => ⟨_, (b ⟨j, l⟩).2, (col ⟨j, l⟩).symm⟩)) (span_le.2 ?_)⟩
  rintro _ ⟨v, l, rfl⟩
  have : span κ (.range b) ≤ ((colSpan E J).restrictScalars κ).comap ((Algebra.linearMap κ k).compLeft (Fin (m + 1)) ∘ₗ W.subtype) := by
    rw [span_le]
    rintro _ ⟨j, rfl⟩
    exact (subset_span ⟨j.1, j.2, col j⟩ : algebraMap κ k ∘ (b j).1 ∈ colSpan E J)
  exact this (b.mem_span ⟨v, l⟩)

namespace Frame

theorem mem_funs (i j) : (fun w => w.A.1 i j) ∈ funs k r r' I ∧ (fun w => w.B.1 i j) ∈ funs k r r' I ∧
    (fun w => w.A⁻¹.1 i j) ∈ funs k r r' I ∧ (fun w => w.B⁻¹.1 i j) ∈ funs k r r' I := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Algebra.subset_adjoin (Set.mem_iUnion₂.2 ⟨i, j, by simp⟩)

variable (F : Local) [IsAlgClosed k] [Algebra F.𝔽 k]

variable (k) in
theorem exists_unit (hq : r * r' = F.q) (zero : 0 ∉ I) : ∃ a b : ℕ, a + r = F.q ∧ b + 1 = r ∧ ∃ u ∈ funs k r r' I, (∀ w, u w ≠ 0) ∧
    ∀ (E E') (w w' : Frame k r r' I), w.Same w' → u w' * pluecker I E w'.A.1 ^ a * pluecker (insert 0 I) E' (w'.A.1.map (· ^ F.q)) ^ b =
      w.factor w' ^ F.q * (u w * pluecker I E w.A.1 ^ a * pluecker (insert 0 I) E' (w.A.1.map (· ^ F.q)) ^ b) := by
  obtain ⟨σ, hσ, -⟩ := exists_ringHom (k := k) F (Dvd.intro _ hq)
  obtain ⟨τ, hτ, -⟩ := exists_ringHom (k := k) F (Dvd.intro_left _ hq)
  obtain ⟨φ, hφ, -⟩ := exists_ringHom (k := k) F dvd_rfl
  have unit {σ : k →+* k} {e : ℕ} (hσ : ⇑σ = (· ^ e)) {J} (A B : Frame k r r' I → GL (Fin (m + 1)) k)
      (keeps : ∀ w, Keeps J ((B w)⁻¹.1 * (A w).1.map (· ^ e))) (a : ∀ i j, (fun w => (A w)⁻¹.1 i j) ∈ funs k r r' I)
      (b : ∀ i j, (fun w => (B w).1 i j) ∈ funs k r r' I) : ∃ u ∈ funs k r r' I, (∀ w, u w ≠ 0) ∧ ∀ w w',
        Keeps J ((B w)⁻¹ * B w').1 → pluecker J 1 ((A w)⁻¹ * A w').1 ^ e * u w' = u w * pluecker J 1 ((B w)⁻¹ * B w').1 := by
    have keeps (w) : Keeps J ((A w)⁻¹.map σ * B w).1 := by
      simpa only [_root_.mul_inv_rev, inv_inv, map_inv] using Keeps.inv (A := (B w)⁻¹ * (A w).map σ) (by have := keeps w; rwa [← hσ] at this)
    refine ⟨fun w => pluecker J 1 ((A w)⁻¹.map σ * B w).1, pluecker_mem fun i j => ?_, fun w => pluecker_ne_zero (keeps w), fun w w' h => ?_⟩
    · convert sum_mem (t := .univ) fun t _ => mul_mem (pow_mem (a i t) e) (b t j) with w
      rw [Finset.sum_apply, Units.val_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun t _ => congrArg (· * (B w).1 t j) (congrFun hσ ((A w)⁻¹.1 i t))
    rw [← congrFun hσ, ← pluecker_map, ← pluecker_mul (keeps w'), ← pluecker_mul h]
    exact congr(pluecker J 1 (Units.val $(show ((A w)⁻¹ * A w').map σ * ((A w')⁻¹.map σ * B w') = (A w)⁻¹.map σ * B w * ((B w)⁻¹ * B w') by
      simp only [map_mul, map_inv]; group)))
  obtain ⟨u, mu, u0, hu⟩ := unit hσ A B upper (fun i j => (mem_funs i j).2.2.1) fun i j => (mem_funs i j).2.1
  obtain ⟨v, mv, v0, hv⟩ := unit hτ B A lower (fun i j => (mem_funs i j).2.2.2) fun i j => (mem_funs i j).1
  have q := hq.trans_ne (Nat.ne_zero_of_lt F.one_lt_q)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (left_ne_zero_of_mul q)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (right_ne_zero_of_mul q)
  refine ⟨(s + 1) * t, s, hq, rfl, u ^ F.q * v ^ (s + 1), mul_mem (pow_mem mu _) (pow_mem mv _), by simp [u0, v0], fun E E' w w' h => ?_⟩
  have e : w'.A.1 = w.A.1 * (w.A⁻¹ * w'.A).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have x0 := pluecker_ne_zero h.A'
  have b0 := pluecker_ne_zero h.B
  have hu := eq_div_of_mul_eq (pow_ne_zero _ x0) ((mul_comm ..).trans (hu w w' h.B'))
  have hv := eq_div_of_mul_eq (pow_ne_zero _ b0) ((mul_comm ..).trans (hv w w' h.A))
  rw [pluecker_insert zero h.A, mul_ne_zero_iff] at x0
  obtain ⟨x0, a0⟩ := x0
  rw [e, ← hφ, Matrix.map_mul, pluecker_mul h.A, pluecker_mul (h.A'.map φ.map_zero), pluecker_map]
  simp only [Pi.mul_apply, Pi.pow_apply, hu, hv, factor, pluecker_insert zero h.A, pluecker_insert zero h.B, congrFun hφ, ← hq, div_pow]
  field_simp
  ring

end Frame

end RamanujanBound.Tube
