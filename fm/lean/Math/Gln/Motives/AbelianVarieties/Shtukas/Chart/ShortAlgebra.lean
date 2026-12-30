import Gln.Motives.AbelianVarieties.Shtukas.Chart.ShortRamp
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic

noncomputable section
namespace ShtukaTheory.Short
open TensorProduct Adic

variable {R O M : Type} [CommRing R] [Adic R] [AddCommGroup O] [Module R O] [AddCommGroup M] [Module R M]

theorem exists_dual [Module.Free R O] [Module.Finite R O] {e : ℕ} {g : Fin (Module.finrank R O) → O}
    (h : mults R O e ≤ .span R (.range g)) :
    ∃ l : _ → O →ₗ[R] R, ∀ j k, l j (g k) = if j = k then (L R : R) ^ e else 0 := by
  let b := Module.finBasis R O
  choose c hc using fun k => (Submodule.mem_span_range_iff_exists_fun R).1 (h ⟨b k, rfl⟩)
  let G := b.toMatrix g
  let H : Matrix _ _ R := .of fun j k => c k j
  have gh : G * H = (L R : R) ^ e • 1 := by
    ext i k
    have := congrArg (b.coord i) (hc k)
    simpa [Matrix.mul_apply, G, H, Module.Basis.toMatrix_apply, mul_comm, Matrix.one_apply, Finsupp.single_apply, eq_comm] using this
  have reg : IsLeftRegular G.det := by
    have : IsLeftRegular (H.det * G.det) := by
      rw [mul_comm, ← Matrix.det_mul, gh, Matrix.det_smul, Matrix.det_one, mul_one]
      exact ((isRegular_pow R e).pow _).left
    exact this.of_mul
  have hg : H * G = (L R : R) ^ e • 1 := (Matrix.isRegular_of_isLeftRegular_det reg).left <| by
    simp [← Matrix.mul_assoc, gh]
  refine ⟨fun j => ∑ i, c i j • b.coord i, fun j k => ?_⟩
  simpa [Matrix.mul_apply, G, H, Module.Basis.toMatrix_apply, Matrix.one_apply] using congrFun₂ hg j k

theorem class_unique [Module.Free R O] [Module.Finite R O] {e : ℕ} {g : Fin (Module.finrank R O) → O}
    (h : mults R O e ≤ .span R (.range g)) {z : O} {j k} (a : z - g j ∈ mults R O (e + 1))
    (b : z - g k ∈ mults R O (e + 1)) : j = k := by
  by_contra ne
  obtain ⟨l, hl⟩ := exists_dual h
  have := mem_mults_self.1 (map_mem_mults (l j) (sub_mem b a))
  simp only [sub_sub_sub_cancel_left, map_sub, hl, ne, ite_true, ite_false, sub_zero] at this
  rw [← Nat.cast_pow _ e, dvd_natCast, Nat.pow_dvd_pow_iff_le_right one_lt] at this
  omega

variable (R M) in
abbrev times (n : ℕ) (z : O) : Res R M n →+ Res R (O ⊗[R] M) n := Res.map n (TensorProduct.mk R O M z)

variable {J : Type} [Fintype J] {e n t : ℕ} {g : J → O}

theorem times_mk (z : O) (x : M) : times R M n z (Submodule.Quotient.mk x) = (mults R _ n).mkQ (z ⊗ₜ x) := rfl

theorem tmul_mem_span (h : mults R O e ≤ .span R (.range g)) (z : O) (x : M) (i : ℕ) :
    (mults R _ n).mkQ ((L R : R) ^ (e + i) • z ⊗ₜ[R] x) ∈ span (fun j => times R M n (g j)) (mul _ (L R ^ i)) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (h (smul_mem_mults z))
  refine mem_span.2 ⟨fun j => L R ^ i • Submodule.Quotient.mk (c j • x), fun j => ⟨_, rfl⟩, ?_⟩
  simp only [map_nsmul, times_mk]
  rw [← Finset.smul_sum, ← map_sum, ← map_nsmul, add_comm, pow_add, mul_smul, smul_tmul' _ z, ← hc, sum_tmul,
    ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  simp only [smul_tmul]

theorem cover (h : mults R O e ≤ .span R (.range g)) :
    mul (Res R (O ⊗[R] M) n) (L R ^ e) ≤ span (fun j => times R M n (g j)) ⊤ := by
  intro y hy
  obtain ⟨x, rfl⟩ := mem_mul.1 hy
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  clear hy
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  induction x with
  | tmul z x => exact span_mono _ le_top (tmul_mem_span h z x 0)
  | add x y a b => rw [smul_add, map_add]; exact add_mem a b

theorem near (h : mults R O e ≤ .span R (.range g)) {z : O} {j : J} (a : z - g j ∈ mults R O (e + 1)) :
    Near (fun j => times R M n (g j)) (fun i => mul _ (L R ^ i)) (times R M n z) j := by
  intro i y hy
  obtain ⟨x, rfl⟩ := mem_mul.1 hy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u, hu⟩ := (mem_mults R O).1 a
  convert tmul_mem_span (n := n) h u x (i + 1) using 1
  rw [map_nsmul, map_nsmul, times_mk, times_mk, ← smul_sub, ← map_sub, ← sub_tmul, ← hu, ← map_nsmul, ← smul_tmul',
    ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, smul_smul, ← pow_add, add_left_comm]

variable (M) in
def con (l : O →ₗ[R] R) : O ⊗[R] M →ₗ[R] M := (TensorProduct.lid R M).toLinearMap ∘ₗ l.rTensor M

omit [Adic R] in
@[simp] theorem con_tmul (l : O →ₗ[R] R) (z : O) (y : M) : con M l (z ⊗ₜ y) = l z • y := rfl

theorem free [Module.Free R O] [Module.Finite R O] [Module.Free R M] {g : Fin (Module.finrank R O) → O}
    (h : mults R O e ≤ .span R (.range g)) (le : t ≤ n) : Free (fun j => times R M n (g j)) (mul _ (L R ^ (t - e))) := by
  rcases le_total t e with te | te
  · exact fun x _ j => ⟨x j, by simp [Nat.sub_eq_zero_of_le te]⟩
  refine Free.mono (fun x zero j => ?_) (mul_anti (L R) (Nat.sub_le_sub_right le e))
  obtain ⟨x, rfl⟩ := (Submodule.Quotient.mk_surjective (mults R M n)).comp_left x
  obtain ⟨l, hl⟩ := exists_dual h
  simp only [Function.comp_apply, times_mk] at zero
  rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at zero
  obtain ⟨u, hu⟩ := (mem_mults R M).1 (map_mem_mults (con M (l j)) zero)
  have : (L R : R) ^ (n - e) • u = x j := (isRegular_pow R e).isSMulRegular <| by
    simpa [hl, smul_smul, ← pow_add, Nat.add_sub_cancel' (te.trans le)] using hu
  refine mem_mul.2 ⟨Submodule.Quotient.mk u, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  exact congrArg Submodule.Quotient.mk this

theorem exists_retraction {O : Type} [Ring O] [Algebra R O] [Module.Free R O] [Nontrivial O] {z : O} (h : IsUnit z) :
    ∃ r : Res R (O ⊗[R] M) n →+ Res R M n, ∀ x, r (times R M n z x) = x := by
  obtain ⟨z, rfl⟩ := h
  let b := Module.Free.chooseBasis R O
  obtain ⟨k⟩ := b.index_nonempty
  refine ⟨Res.map n (con M (b.coord k ∘ₗ .mulLeft R (b k * ↑z⁻¹))), ?_⟩
  rintro ⟨x⟩
  exact congrArg Submodule.Quotient.mk (by simp)

end ShtukaTheory.Short
