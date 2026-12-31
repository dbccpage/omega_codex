import Gln.GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace GaussianFoundations.Motives
open Polynomial Matrix
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

namespace Arithmetic

theorem exists_pow_mul (x : ℚ_[ℓ]) : ∃ n : ℕ, ‖ℓ ^ n * x‖ ≤ 1 := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).mul_const x).norm
  exact (this.eventually_le_const (by simp)).exists

variable (ℓ) in
theorem exists_frac : ∃ φ : ℚ_[ℓ] →+ UnitAddCircle, (∀ x, ‖x‖ ≤ 1 → φ x = 0) ∧ ∀ n : ℕ, φ (ℓ ^ n)⁻¹ = ((ℓ ^ n)⁻¹ : ℝ) := by
  have l := hℓ.out.ne_zero
  let A : AddSubgroup ℚ :=
    { carrier := {q | ∃ (n : ℕ) (a : ℤ), ℓ ^ n * q = a}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := fun ⟨n, a, h⟩ ⟨m, b, k⟩ => ⟨n + m, ℓ ^ m * a + ℓ ^ n * b, by push_cast [← h, ← k]; ring⟩
      neg_mem' := fun ⟨n, a, h⟩ => ⟨n, -a, by simp [h]⟩ }
  let π : ℤ_[ℓ] × A →+ ℚ_[ℓ] := PadicInt.Coe.ringHom.toAddMonoidHom.coprod ((Rat.castHom _).toAddMonoidHom.comp A.subtype)
  let ψ : ℤ_[ℓ] × A →+ UnitAddCircle := .mk' (fun x => (x.2.1 : ℝ)) (by simp)
  have hπ (x) : π x = x.1 + x.2.1 := rfl
  have s : Function.Surjective π := fun x => by
    obtain ⟨n, h⟩ := exists_pow_mul x
    obtain ⟨y, e⟩ : ∃ y : ℤ_[ℓ], y = ℓ ^ n * x := ⟨⟨_, h⟩, rfl⟩
    obtain ⟨z, k⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n y)
    refine ⟨(z, ⟨y.appr n / ℓ ^ n, n, y.appr n, by push_cast; field_simp⟩), ?_⟩
    have := congrArg ((↑) : _ → ℚ_[ℓ]) k
    rw [hπ]; push_cast [e] at this ⊢; field_simp; linear_combination -this
  have k : π.ker ≤ ψ.ker := by
    rintro ⟨z, q, n, a, e⟩ (h : (z : ℚ_[ℓ]) + q = 0)
    have e' : (ℓ : ℚ_[ℓ]) ^ n * q = a := by exact_mod_cast e
    obtain ⟨b, rfl⟩ := (PadicInt.pow_p_dvd_int_iff (p := ℓ) n a).1 ⟨-z, PadicInt.ext (by push_cast; linear_combination ℓ ^ n * h - e')⟩
    obtain rfl : q = b := by simpa [l] using e
    exact (AddCircle.coe_eq_zero_iff _).2 ⟨b, by simp⟩
  have e (x) : π.liftOfSurjective s ⟨ψ, k⟩ (π x) = ψ x := π.liftOfRightInverse_comp_apply ..
  generalize π.liftOfSurjective s ⟨ψ, k⟩ = φ at e
  exact ⟨φ, fun x h => by simpa [hπ, ψ] using e (⟨x, h⟩, 0), fun n => by simpa [hπ, ψ] using e (0, ⟨(ℓ ^ n)⁻¹, n, 1, by simp [l]⟩)⟩

end Arithmetic

namespace System
variable (S : System ℓ r)

theorem norm_padic_root {σ : GalQ} {z : PadicAlgCl ℓ} (h : z ∈ (S.ρ σ).charpoly.aroots _) : ‖z‖ = 1 := by
  let ρ : GalQ →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) := (algebraMap ℚ_[ℓ] _).mapMatrix.toMonoidHom.comp S.ρ
  have c : Continuous ρ := S.ρ.continuous.matrix_map (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  obtain ⟨v, e⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ σ).toLin' z).2 (by
    simpa [ρ, charpoly_map] using isRoot_of_mem_roots h)).exists_hasEigenvector
  obtain ⟨i, n⟩ := Function.ne_iff.1 e.2
  obtain ⟨C, b⟩ := (isCompact_range ((continuous_apply i).comp (c.matrix_mulVec (continuous_const (y := v)))).norm).bddAbove
  have k (σ) (z : PadicAlgCl ℓ) (e : ρ σ *ᵥ v = z • v) : ‖z‖ ≤ 1 := not_lt.1 fun l => by
    obtain ⟨k, l⟩ := pow_unbounded_of_one_lt (C / ‖v i‖) l
    have (k : ℕ) : ρ σ ^ k *ᵥ v = z ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
    exact ((div_lt_iff₀ (norm_pos_iff.2 n)).1 l).not_ge (by simpa [this] using b ⟨σ ^ k, rfl⟩)
  have e : ρ σ *ᵥ v = z • v := e.apply_eq_smul
  have e' : z • ρ σ⁻¹ *ᵥ v = v := by rw [← mulVec_smul, ← e, mulVec_mulVec, ← map_mul]; simp
  have z0 : z ≠ 0 := by rintro rfl; simp [← show 0 = v by simpa using e'] at n
  exact (k σ z e).antisymm ((inv_le_one₀ (norm_pos_iff.2 z0)).1 (norm_inv z ▸ k σ⁻¹ z⁻¹ ((eq_inv_smul_iff₀ z0).2 e')))

theorem norm_padic_trace (σ : GalQ) : ‖(S.ρ σ).trace‖ ≤ 1 := by
  rw [← norm_algebraMap' (PadicAlgCl ℓ), AddMonoidHom.map_trace, trace_eq_sum_roots_charpoly, charpoly_map]
  exact Multiset.sum_induction (‖·‖ ≤ 1) _ (fun a b h k => (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)) (by simp)
    fun z h => (S.norm_padic_root h).le

end System
end GaussianFoundations.Motives
