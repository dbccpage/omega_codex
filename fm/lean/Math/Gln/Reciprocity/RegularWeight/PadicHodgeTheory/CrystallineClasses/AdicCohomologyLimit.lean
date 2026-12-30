import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.EtalePropertiesLemmas
open CategoryTheory TensorProduct
noncomputable section
namespace EichlerShimuraIwahori.EllAdicTensorLimit
variable {l : ℕ} [Fact l.Prime]

theorem tens_ker {M : Type*} [AddCommGroup M] [Module ℤ_[l] M] (x : M)
    (h : (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x = 0) : ∃ k : ℕ, (l : ℤ_[l]) ^ k • x = 0 := by
  have hb : IsLocalizedModule (nonZeroDivisors ℤ_[l]) (TensorProduct.mk ℤ_[l] ℚ_[l] M 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ_[l]) ℚ_[l] _).2 (TensorProduct.isBaseChange ℤ_[l] M ℚ_[l])
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[l]) (TensorProduct.mk ℤ_[l] ℚ_[l] M 1)).1 h
  have c0 : (c : ℤ_[l]) ≠ 0 := nonZeroDivisors.ne_zero c.2
  refine ⟨(c : ℤ_[l]).valuation, ?_⟩
  have e := PadicInt.unitCoeff_spec c0
  have hc' : (c : ℤ_[l]) • x = 0 := hc
  rw [e, mul_smul] at hc'
  have := congrArg (fun y => ((PadicInt.unitCoeff c0)⁻¹ : ℤ_[l]ˣ) • y) hc'
  simpa [Units.smul_def, smul_smul] using this

end EichlerShimuraIwahori.EllAdicTensorLimit
namespace EichlerShimuraIwahori.EllAdicTensorLimit
variable {l : ℕ} [Fact l.Prime]
theorem adicCohomology_eq_tensor_limit (l : ℕ) [Fact l.Prime] : EtT (EtaleCohomologyTheory.W l) := by
  refine ⟨EtaleCohomologyTheory.adicLimitToWeil, EtaleCohomologyTheory.span_range_adicLimitToWeil, fun X i x hx => ?_, EtaleCohomologyTheory.exists_limit_pb_adicLimitToWeil_eq_pull⟩
  obtain ⟨k, hk⟩ := tens_ker (l := l) (⟨x.1, fun n m h => x.2 n m h⟩ : EtaleCohomologyTheory.IntegralAdicCohomology l X i) hx
  refine ⟨k, Subtype.ext (funext fun n => ?_)⟩
  exact congrFun (congrArg Subtype.val hk) n
end EichlerShimuraIwahori.EllAdicTensorLimit
end
