import Gln.GaussianModel.SteinbergForms.Deformation.Shells.QuasiLogarithms

noncomputable section

namespace SteinbergForms.Deform.Shell

open MvPowerSeries Abelian SteinbergRankThree.Half Filter IsUltrametricDist
open scoped NNReal

theorem exists_ringHom {A B : Type*} [Ring A] [Ring B] [Algebra ℚ B] (G : Subsemiring (A × B)) (u : ∀ {a b c}, (a, b) ∈ G → (a, c) ∈ G → b = c)
    (e : ∀ a, ∃ N : ℕ, N ≠ 0 ∧ ∃ b, (N • a, b) ∈ G) : ∃ ρ : A →+* B, ∀ {a b}, (a, b) ∈ G → ρ a = b := by
  replace e (a : A) : ∃ (b : B) (N : ℕ), N ≠ 0 ∧ N • (a, b) ∈ G := by
    obtain ⟨N, z, b, m⟩ := e a
    exact ⟨(N : ℚ)⁻¹ • b, N, z, by rwa [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℚ N (_ • b), smul_inv_smul₀ (mod_cast z)]⟩
  choose ρ N z m using e
  have := IsAddTorsionFree.of_module_rat B
  have k {a b} (M : ℕ) (p : M ≠ 0) (h : M • (a, b) ∈ G) : ρ a = b := nsmul_right_injective (mul_ne_zero p (z a)) <|
    u (a := (M * N a) • a) (by rw [← Prod.smul_mk, mul_smul]; exact nsmul_mem (m a) M) (by rw [← Prod.smul_mk, mul_nsmul]; exact nsmul_mem h _)
  refine ⟨⟨⟨⟨ρ, k 1 one_ne_zero (nsmul_mem G.one_mem _)⟩, fun a b => k _ (mul_ne_zero (z a) (z b)) ?_⟩, k 1 one_ne_zero (nsmul_mem G.zero_mem _),
    fun a b => k _ (mul_ne_zero (z a) (z b)) ?_⟩, fun h => k 1 one_ne_zero (nsmul_mem h _)⟩
  · rw [← Prod.mk_mul_mk, ← smul_mul_smul_comm]; exact mul_mem (m a) (m b)
  · rw [← Prod.mk_add_mk, smul_add, mul_nsmul, mul_smul]; exact add_mem (nsmul_mem (m a) _) (nsmul_mem (m b) _)

variable [Datum] {ι κ : Type} [Fintype ι] [Fintype κ] {r B : ℝ≥0} {f g f' g' : MvPowerSeries ι Cl}

structure Close (r : ℝ≥0) (f g : MvPowerSeries ι Cl) : Prop where
  left : GaussLe 1 1 f
  right : GaussLe 1 1 g
  sub : GaussLe 1 r (f - g)

theorem gaussLe_one {ι : Type} {f : MvPowerSeries ι Cl} : GaussLe 1 B f ↔ ∀ d, ‖coeff d f‖₊ ≤ B := by simp [GaussLe]

namespace Close

omit [Fintype ι]

theorem refl (h : GaussLe 1 1 f) : Close r f f := ⟨h, h, (sub_self f).symm ▸ .zero⟩

theorem one : Close r (1 : MvPowerSeries ι Cl) 1 := .refl (by simpa using GaussLe.const (ι := ι) (r := 1) 1)

theorem mono (h : Close r f g) (l : r ≤ B) : Close B f g := ⟨h.1, h.2, h.3.mono le_rfl l⟩

theorem mul (a : Close r f g) (b : Close r f' g') : Close r (f * f') (g * g') := ⟨by simpa using a.1.mul b.1, by simpa using a.2.mul b.2,
  by convert (one_mul r ▸ a.1.mul b.3).add (mul_one r ▸ a.3.mul b.2) using 1; ring⟩

theorem pow (a : Close r f g) (k : ℕ) : Close r (f ^ k) (g ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k h => simpa [pow_succ] using h.mul a

theorem frob (a : Close r f g) (x : r ≤ B) (y : (ℓ : ℝ≥0)⁻¹ ≤ B) : Close (B * r) (f ^ ℓ) (g ^ ℓ) := by
  refine ⟨(a.pow _).1, (a.pow _).2, geom_sum₂_mul f g ℓ ▸ .mul ?_ a.3⟩
  convert (GaussLe.sum (t := .range ℓ) fun i _ => (((a.mono x).pow i).mul (.refl (a.pow (ℓ - 1 - i)).2)).3).add
    (((a.pow (ℓ - 1)).2.smul ℓ).mono le_rfl (by simpa)) using 1
  simp [geom_sum₂_self, Nat.cast_smul_eq_nsmul]

theorem exists_frob (l : r < 1) : ∃ C, ∀ f g : MvPowerSeries ι Cl, Close r f g → ∀ i, Close (C / ℓ ^ i) (f ^ ℓ ^ i) (g ^ ℓ ^ i) := by
  have k {r B} {f g : MvPowerSeries ι Cl} (a : Close r f g) (x : r ≤ B) (y : (ℓ : ℝ≥0)⁻¹ ≤ B) (o : B ≤ 1) (i : ℕ) : Close (B ^ i * r) (f ^ ℓ ^ i) (g ^ ℓ ^ i) := by
    induction i with
    | zero => simpa
    | succ i h => rw [pow_succ', mul_assoc, pow_succ, pow_mul, pow_mul]; exact h.frob (mul_le_of_le_one_of_le (pow_le_one' o _) x) y
  have o := inv_lt_one_of_one_lt₀ one_lt_ell
  obtain ⟨N, h⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 ell_pos) (max_lt l o)
  refine ⟨ℓ ^ N, fun f g a i => ?_⟩
  obtain x | x := le_total i N
  · exact (a.pow _).mono (l.le.trans ((one_le_div (pow_pos ell_pos _)).2 (pow_le_pow_right₀ one_lt_ell.le x)))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le x
  simp only [pow_add, pow_mul, div_mul_cancel_left₀ (pow_pos ell_pos N).ne', ← inv_pow]
  exact (k ((k a le_sup_left le_sup_right (max_lt l o).le N).mono (mul_le_of_le_of_le_one h.le l.le)) le_rfl le_rfl o.le j).mono (mul_le_of_le_one_right' o.le)

omit [Fintype κ] in
theorem monomial {ψ χ : Germ ι κ Cl} (h : ∀ b, Close r (ψ b) (χ b)) (d) : Close r (ψ.mono d) (χ.mono d) := by
  induction d using exponent_induction with
  | zero => simpa using one
  | step d i a => simpa using a.mul (h i)

end Close

omit [Fintype ι] in
theorem pull_sub_le {ψ χ : Germ ι κ Cl} {f} (h : ∀ d, GaussLe 1 B (coeff d f • (ψ.mono d - χ.mono d))) : GaussLe 1 B (ψ.pull f - χ.pull f) := fun e => by
  rw [map_sub, Germ.coeff_pull, Germ.coeff_pull, ← Finset.sum_sub_distrib]; exact nnnorm_sum_mul_le fun d _ => by simpa [← mul_sub] using h d e

omit [Fintype ι] in
theorem pull_le {ψ : Germ ι κ Cl} (h : ∀ b, GaussLe 1 1 (ψ b)) {f} (a : GaussLe 1 B f) : GaussLe 1 B (ψ.pull f) := gaussLe_one.2 fun e => by
  rw [Germ.coeff_pull]; exact nnnorm_sum_le_of_forall_le fun d _ => (nnnorm_mul ..).trans_le
    (mul_le_of_le_of_le_one (gaussLe_one.1 a d) (gaussLe_one.1 (Close.monomial (r := 0) (fun b => .refl (h b)) d).1 e))

theorem Close.comp {ψ χ : Germ ι ι Cl} (h : ∀ b, Close r (ψ b) (χ b)) (a : Close r f g) : Close r (ψ.pull f) (χ.pull g) :=
  ⟨pull_le (fun b => (h b).1) a.1, pull_le (fun b => (h b).2) a.2, by
    simpa using (pull_le (fun b => (h b).1) a.3).add (pull_sub_le (f := g) fun d =>
      ((Close.monomial h d).3.smul _).mono le_rfl (mul_le_of_le_one_left' (gaussLe_one.1 a.2 d)))⟩

variable (ι) in
def bounded : Submodule Cl (MvPowerSeries ι Cl) where
  carrier := {f | ∃ B, GaussLe 1 B f}
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, (a.mono le_rfl le_sup_left).add (b.mono le_rfl le_sup_right)⟩
  zero_mem' := ⟨0, .zero⟩
  smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, a.smul c⟩

omit [Fintype ι] in
theorem pull_bounded {ψ : Germ ι κ Cl} (h : ∀ b, GaussLe 1 1 (ψ b)) {f} (a : f ∈ bounded κ) : ψ.pull f ∈ bounded ι := a.imp fun _ => pull_le h

namespace Formal

variable (S : Formal ι)

abbrev Index := (S.Pr × Fin n) × Fin n

def basis (t : S.Index) : MvPowerSeries ι Cl := S.L t.1.1 (t.1.2 + t.2) t.2

theorem katz (l : r < 1) : ∃ C, ∀ ψ χ : Germ ι ι Cl, (∀ b, Close r (ψ b) (χ b)) → ∀ t, GaussLe 1 C (ψ.pull (S.basis t) - χ.pull (S.basis t)) := by
  refine (Close.exists_frob (ι := ι) l).imp fun C h ψ χ a t => ?_
  simp only [basis, L, map_sum, ← Finset.sum_sub_distrib]
  refine .sum fun b _ => pull_sub_le (typical_induction (P := fun d c => GaussLe 1 C (c • (ψ.mono d - χ.mono d))) (by simp [GaussLe.zero]) fun i => ?_)
  simp only [Germ.mono_single]
  exact ((h _ _ (a b) i).3.smul _).mono le_rfl (by grw [S.coef_le, mul_div_cancel₀ _ (pow_pos ell_pos i).ne'])

def Has (ψ : Germ ι ι Cl) (A : Matrix S.Index S.Index Cl) : Prop := ∀ t, ψ.pull (S.basis t) - ∑ s, A s t • S.basis s ∈ bounded ι

variable {S} {ψ χ : Germ ι ι Cl} {A A' : Matrix S.Index S.Index Cl}

theorem Has.unique (a : S.Has ψ A) (b : S.Has ψ A') : A = A' := by
  ext s t
  obtain ⟨C, h⟩ := sub_mem (b t) (a t)
  simp only [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ← sub_smul] at h
  simpa [sub_eq_zero] using S.eq_zero_of_bounded (B := C) (a := fun s => (A - A') ((s.1, s.2.1 - s.2.2), s.2.2) t) (by
    convert h using 1
    exact Fintype.sum_equiv ⟨fun s => ((s.1, s.2.1 - s.2.2), s.2.2), fun s => (s.1.1, s.1.2 + s.2, s.2), fun _ => by simp, fun _ => by simp⟩ _ _ (by simp [basis]))
    (s.1.1, s.1.2 + s.2, s.2)

theorem Has.comp (a : S.Has ψ A) (b : S.Has χ A') (h : ∀ b, GaussLe 1 1 (ψ b)) : S.Has (χ.comp ψ) (A * A') := fun t => by
  convert add_mem (pull_bounded h (b t)) (sum_mem (t := .univ) fun s _ => Submodule.smul_mem _ (A' s t) (a s)) using 1
  simp only [map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel, Germ.comp_pull, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    smul_smul, mul_comm]
  rw [Finset.sum_comm]

end Formal

end SteinbergForms.Deform.Shell
