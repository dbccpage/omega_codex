import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Basic

namespace SteinbergForms.Split

open NumberField IsDedekindDomain GaussianFoundations.Ideles
open scoped MatrixGroups

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)}

section
variable {K L : Type} [CommRing K] [TopologicalSpace K] [CommRing L] [TopologicalSpace L] (s : Split B (Away S) K) (t : Split B (Away S) L)

theorem single_injective : Function.Injective s.single := Function.LeftInverse.injective s.mat_single
theorem single_one : s.single 1 = algebraMap _ _ s.idem := by rw [← map_one s.mat, single_mat, Algebra.algebraMap_eq_smul_one]
theorem mat_eq_zero {x} : s.mat x = 0 ↔ s.idem • x = 0 := by rw [← single_mat, map_eq_zero_iff _ s.single_injective]
theorem smul_single (r : (Away S)) (m) : r • s.single m = s.single (s.val r • m) := by rw [Algebra.smul_def, mul_single, mat_algebraMap, Algebra.smul_def]

theorem val_eq_zero {r} : s.val r = 0 ↔ s.idem * r = 0 :=
  ⟨fun e => (s.idem_mul_eq (e.trans s.val.map_zero.symm)).trans (mul_zero _), fun e => by simpa using congrArg s.val e⟩

theorem commute_gl {h : (Alg B (Away S))ˣ} {m} (e : Commute (s.glAt h) m) : Commute h (s.gl m) := mul_inv_eq_iff_eq_mul.1 (by rw [conj_gl, e.mul_inv_cancel])

def Apart : Prop := s.val t.idem = 0

namespace Apart

variable {s t} (a : s.Apart t)
include a

theorem symm : t.Apart s := t.val_eq_zero.2 ((mul_comm ..).trans (s.val_eq_zero.1 a))
theorem mat_single (m) : s.mat (t.single m) = 0 := by rw [← t.mat_single m, single_mat, mat_smul, a, zero_smul]
theorem single_mul (m n) : s.single m * t.single n = 0 := by rw [s.single_mul, a.mat_single]; simp
theorem mat_gl (m) : s.mat (t.gl m) = 1 := by rw [val_gl, map_add, a.mat_single]; simp
theorem glAt_gl (m) : s.glAt (t.gl m) = 1 := Units.ext (a.mat_gl m)
theorem slAt_sl (m) : s.slAt (t.sl m) = 1 := Subtype.ext (a.mat_gl m)
theorem commute_gl (m n) : Commute (s.gl m) (t.gl n) := t.commute_gl (by simp [a.symm.glAt_gl])
theorem commute_sl (m n) : Commute (s.sl m) (t.sl n) := Subtype.ext (a.commute_gl m n)

end Apart

end

variable {K L : Type} [NormedField K] [NormedField L] {s : Split B (Away S) K} {t : Split B (Away S) L} {v w : Place F} {N : ℕ}

namespace IsAt

variable (a : s.IsAt v)
include a

theorem notMem : v ∉ S := fun h => by simpa [Away.ev_adele h] using a 1
theorem val_eq_zero {r} : s.val r = 0 ↔ Away.fin v a.notMem r = 0 := by rw [← norm_eq_zero, a, norm_eq_zero]; rfl
theorem val_eq_iff {r r'} : s.val r = s.val r' ↔ Away.fin v a.notMem r = Away.fin v a.notMem r' := by simpa [sub_eq_zero] using a.val_eq_zero (r := r - r')
theorem val_realUnit : s.val (Adelic.realUnit S) = 0 := a.val_eq_zero.2 (by simp)

theorem idem_eq : s.idem = Scal.single S v 1 := by
  have p := s.val_eq_zero.1 (a.val_eq_zero (r := 1 - Scal.single S v 1) |>.2 (by simp))
  have q : Scal.single S v (Away.fin v a.notMem s.idem) = Scal.single S v 1 * s.idem := (Scal.factor v a.notMem).single_val s.idem
  rw [a.val_eq_iff (r' := 1) |>.1 (by simp), map_one] at q
  linear_combination p - q

theorem mat_eq_iff {x y} : s.mat x = s.mat y ↔ Addr.fin v a.notMem x = Addr.fin v a.notMem y := by
  rw [← s.single_injective.eq_iff, ← (Function.LeftInverse.injective (Addr.fin_single (B := B) a.notMem)).eq_iff]
  simp only [single_mat, Addr.single_fin, a.idem_eq]

theorem apart (b : t.IsAt w) (n : v ≠ w) : s.Apart t := a.val_eq_zero.2 (b.idem_eq ▸ Scal.fin_single_ne _ n 1)
theorem single_mem_finite (m) : s.single m ∈ Adelic.finite B S := by simp [Addr.mem_finite, smul_single, a.val_realUnit]

theorem fin_single (h : w ∉ S) (n : w ≠ v) (m) : Addr.fin w h (s.single m) = 0 := by
  rw [← s.mat_single m, single_mat, Addr.fin_smul, a.idem_eq, Scal.fin_single_ne h n, zero_smul]

theorem fin_gl (h : w ∉ S) (n : w ≠ v) (m) : Addr.fin w h (s.gl m).1 = 1 := by rw [val_gl, map_add, a.fin_single h n]; simp

end IsAt

theorem det_le [IsUltrametricDist K] {m : Mat K} (h : ∀ i j, ‖m i j‖ ≤ 1) : ‖m.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => by
    rw [norm_units_zsmul, norm_prod]; exact Finset.prod_le_one₀ (by simp) fun _ _ => h ..

namespace Integral

variable (a : s.Integral)
include a

theorem single_mem_finite (m) : s.single m ∈ Adelic.finite B S := by
  have := ((a 1 1).2 fun i j => by simp [Matrix.one_apply, apply_ite norm, ite_le_one]).1
  rw [Addr.mem_finite, ← one_mul m, map_mul, ← smul_mul_assoc, Addr.mem_finite.1 this, zero_mul]

theorem norm_mat_le {x} (h : x ∈ Adelic.multiples B S N) : ∀ i j, ‖s.mat x i j‖ ≤ ‖(N : K)‖ := (a N _).1 ⟨a.single_mem_finite _, by
  simpa [single_mul] using Addr.mul_mem_multiples ((a 1 1).2 fun i j => by simp [Matrix.one_apply, apply_ite norm, ite_le_one]).2 h⟩

theorem gl_mem_level_iff {m} : s.gl m ∈ Adelic.level B S N ↔ (∀ i j, ‖(m.1 - 1) i j‖ ≤ ‖(N : K)‖) ∧ ∀ i j, ‖(m⁻¹.1 - 1) i j‖ ≤ ‖(N : K)‖ := by
  show _ ∧ _ ↔ _
  rw [← map_inv, val_gl, val_gl, add_sub_cancel_left, add_sub_cancel_left, a, a]

theorem norm_sub_one_le {h} (l : h ∈ Adelic.level B S N) : ∀ i j, ‖(s.mat h.1 - 1) i j‖ ≤ ‖(N : K)‖ := by simpa using a.norm_mat_le l.1.2

theorem gl_glAt_mem_level {h} (l : h ∈ Adelic.level B S N) : s.gl (s.glAt h) ∈ Adelic.level B S N :=
  a.gl_mem_level_iff.2 ⟨a.norm_sub_one_le l, a.norm_sub_one_le (inv_mem l)⟩

variable [IsUltrametricDist K]

omit a in
private theorem sub_one {m : Mat K} {i j} : ‖(m - 1) i j‖ ≤ 1 ↔ ‖m i j‖ ≤ 1 := by
  have o : ‖(1 : Mat K) i j‖ ≤ 1 := by simp [Matrix.one_apply, apply_ite norm, ite_le_one]
  exact ⟨fun h => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h o),
    fun h => by simpa [sub_eq_add_neg] using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ((norm_neg _).trans_le o))⟩

theorem norm_le_one {h} (l : h ∈ Adelic.level B S N) (i j) : ‖s.mat h.1 i j‖ ≤ 1 :=
  sub_one.1 ((a.norm_sub_one_le l i j).trans (IsUltrametricDist.norm_natCast_le_one K N))

theorem norm_det {h} (l : h ∈ Adelic.level B S N) : ‖(s.mat h.1).det‖ = 1 := (det_le (a.norm_le_one l)).antisymm <| by
  have := mul_le_of_le_one_right (norm_nonneg (s.mat h.1).det) (det_le (a.norm_le_one (inv_mem l)))
  rwa [← norm_mul, ← Matrix.det_mul, ← map_mul, h.mul_inv, map_one, Matrix.det_one, norm_one] at this

theorem gl_mem_level {m : GL (Fin n) K} (h : ∀ i j, ‖m.1 i j‖ ≤ 1) (d : ‖m.1.det‖ = 1) (n : ‖(N : K)‖ = 1) : s.gl m ∈ Adelic.level B S N := by
  simp only [a.gl_mem_level_iff, n, sub_one]
  refine ⟨h, fun i j => ?_⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, norm_smul, Ring.inverse_eq_inv, norm_inv, d, inv_one, one_mul, Matrix.adjugate_apply]
  refine det_le fun p q => ?_
  rw [Matrix.updateRow_apply, Pi.single_apply]; split_ifs <;> simp [h]

theorem sl_mem_level {m : SL(n, K)} (h : ∀ i j, ‖m.1 i j‖ ≤ 1) (n : ‖(N : K)‖ = 1) : s.sl m ∈ NormOneGroup.level B S N :=
  a.gl_mem_level (m := m) h (by simp) n

end Integral

end SteinbergForms.Split
