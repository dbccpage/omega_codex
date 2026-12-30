import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.PolarisedAbelianSchemes.ThetaModuliQuasiProjective

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem univ (hL : LLocus) (hC : LCover) : VersalFamilyExists := by
  intro g d hd
  have hN : d ^ g - 1 + 1 = d ^ g := Nat.sub_add_cancel (pow_pos hd g)
  obtain ⟨H, π, pt, fine, -, qc, lfp, -, n, em, him, -⟩ :=
    FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective g (d ^ g - 1) 1 ℤ (by simp)
  obtain ⟨V, hV⟩ := hL g _ d H π pt hN hd fine lfp
  obtain ⟨r, m, f, e, I, q, hq, hc⟩ := hC H n em V him
  obtain ⟨X, hX⟩ := fine.pt_surjective _ (sp (Int.castRingHom _)) ⟨q, specZIsTerminal.hom_ext _ _⟩
  obtain rfl : PtMap.cl pt X = q := congrArg Subtype.val hX
  exact ⟨⟨_, hN, m, I, X, (hV _ X).1 hq⟩, ⟨⟨H, π, pt, fine, qc, lfp, n, em, him, V, hV, r, f, e, hc⟩⟩⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
