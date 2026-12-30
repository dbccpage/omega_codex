import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionStatement

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

theorem reduce (tow : TowerLimitLaws) (rel : St_Rels) (aff : St_Aff) (emb : St_Embed) (shift : St_Shift) (conf : St_Config) (exc : ExcisionOverField) : St_Reduce := by
  intro k X f U hf
  obtain ⟨M, m, _, _, hm⟩ := aff k f hf
  have := hf.2.1
  obtain ⟨A, a, N, t, W, ha, hW, he⟩ := emb k (m ≫ f) (m ⁻¹ᵁ U)
  obtain ⟨Y, O, g, Q, j, _, W', π, hQ, c₁, c₂, e₁, e₂, mod⟩ := conf k a N t W ha hW
  refine ⟨Y, O, g, Q, j, inferInstance, W', hQ, c₁, c₂, fun ℓ _ i => ?_⟩
  rw [e₁, e₂]
  obtain ⟨v, hv, bv⟩ := shift k ℓ (m ≫ f) (m ⁻¹ᵁ U) a N t W ha he i
  have sm := ha.smooth
  have := ha.isAffineHom
  have : Smooth a := SmoothOfRelativeDimension.smooth N a
  have h₁ := (rel k ℓ).pull m rfl U (m ⁻¹ᵁ U) i le_rfl (f := f)
  have h₃ := (rel k ℓ).pull π rfl W (π ⁻¹ᵁ W) (i + 1) le_rfl (f := a)
  have i₃ := exc k ℓ a π W ⟨inferInstance, inferInstance, inferInstance⟩ mod.1 mod.2.1 (i + 1)
  exact ⟨_, ((tow _ ℓ).comp ((tow _ ℓ).comp h₁ hv).1 h₃).1, fun n => (i₃ n).1.comp ((bv n).1.comp (hm ℓ U i n).1)⟩

theorem all (tow : TowerLimitLaws) (cls : St_Class) (red : St_Reduce) (master : St_Master) : St_All := by
  intro k ℓ _ X f U hf i
  obtain ⟨Y, O, g, Q, j, _, W, hQ, c₁, c₂, h⟩ := red k f U hf
  obtain ⟨u, hu, iu⟩ := h ℓ i
  obtain ⟨b, hb⟩ := master k ℓ g Q j W hQ c₁ c₂ (i + 1)
  exact ⟨b, (tow _ ℓ).mixed_inj (cls k ℓ).1 hu iu hb⟩

end MainClauses.ArithmeticGeometry.Mixed
