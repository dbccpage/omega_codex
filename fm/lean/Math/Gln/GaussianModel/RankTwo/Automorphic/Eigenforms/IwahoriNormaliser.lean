import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Group

noncomputable section
namespace Automorphic.Forms
open NumberField RankTwoForms.Statement GaussianFoundations.Ideles
open Matrix.GeneralLinearGroup (map upperRightHom)
variable {F : Type} [Field F] [NumberField F] {v : Place F} {c d : ℤ} {A B : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)} {k l : GAt v}

def Lowers (c : ℤ) (A : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) : Prop := ∀ i j : Fin 2, ‖A i j‖ ≤ (pnorm v : ℝ) ^ (((j : ℕ) - (i : ℕ) - c) / 2)

theorem Lowers.mul (a : Lowers c A) (b : Lowers d B) : Lowers (c + d) (A * B) := fun i j =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun k _ => (norm_mul_le_of_le (a i k) (b k j)).trans <| by
    rw [← zpow_add₀ (pnorm_pos v).ne']; exact zpow_le_zpow_right₀ (one_lt_pnorm' v).le (by omega)

def Shift (c : ℤ) (k : GAt v) : Prop := Lowers c k.1 ∧ ‖k.1.det‖ = (pnorm v : ℝ) ^ (-c)

theorem Shift.mul (a : Shift c k) (b : Shift d l) : Shift (c + d) (k * l) :=
  ⟨a.1.mul b.1, by rw [Units.val_mul, Matrix.det_mul, norm_mul, a.2, b.2, neg_add, zpow_add₀ (pnorm_pos v).ne']⟩

theorem norm_inv_entry (k : GAt v) (i j) : ‖k⁻¹.1 i j‖ = ‖k.1 j.rev i.rev‖ / ‖k.1.det‖ := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.inv_def, Matrix.adjugate_fin_two, inv_mul_eq_div]

theorem mem_localLevel_of_det (a : ∀ i j, ‖k.1 i j‖ ≤ 1) (d : ‖k.1.det‖ = 1) : k ∈ localLevel v ⊤ :=
  mem_localLevel_top.2 ⟨a, fun i j => by rw [norm_inv_entry, d, div_one]; exact a ..⟩

theorem Shift.inv (a : Shift c k) : Shift (-c) k⁻¹ := by
  refine ⟨fun i j => ?_, by simp [a.2]⟩
  grw [norm_inv_entry, a.1 j.rev i.rev, a.2, ← zpow_sub₀ (pnorm_pos v).ne']
  exact zpow_le_zpow_right₀ (one_lt_pnorm' v).le (by simp only [Fin.val_rev]; omega)

theorem Shift.mem (a : Shift 0 k) : k ∈ localLevel v ⊤ :=
  mem_localLevel_of_det (fun i j => (a.1 i j).trans (zpow_le_one_of_nonpos₀ (one_lt_pnorm' v).le (by omega))) (by simpa using a.2)

theorem shift_upper {x : v.adicCompletion F} (h : ‖x‖ ≤ 1) : Shift 0 (upperRightHom x) := by
  simpa [Shift, Lowers, -Valued.toNormedField.norm_le_one_iff]

theorem shift_one : Shift 0 (1 : GAt v) := by simpa only [AddChar.map_zero_eq_one] using shift_upper (v := v) (x := 0) (by simp)

theorem exists_shift (v : Place F) : ∃ w : GAt v, Shift 1 w ∧ localGL v (w * w) = diagonalGL (primeIdele v) (primeIdele v) ∧
    ∀ x, ‖x‖ ≤ pnorm v → ∃ k ∈ localLevel v ⊤, upperRightHom x * w = w * k := by
  obtain ⟨ϖ, e, n⟩ : ∃ ϖ, primeIdele v = atFin v ϖ ∧ ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹ := ⟨_, rfl, norm_uniformiser v⟩
  refine ⟨.mkOfDetNeZero !![0, 1; ϖ.1, 0] (by simp), by simp [Shift, Lowers, n], ?_, fun x l =>
    ⟨.mkOfDetNeZero !![1, 0; x * ϖ, 1] (by simp), mem_localLevel_of_det ?_ (by simp), by simp [Units.ext_iff]⟩⟩
  · rw [e, ← localGL_diagonal]; congr 1; simp [Units.ext_iff]
  · simpa [-Valued.toNormedField.norm_le_one_iff, n] using mul_inv_le_one_of_le₀ l (pnorm_pos v).le

end Automorphic.Forms
