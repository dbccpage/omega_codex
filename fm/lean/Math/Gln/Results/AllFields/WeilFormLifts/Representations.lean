import Gln.Results.AllFields.WeilFormLifts.UnitarianTrick
import Gln.Results.AllFields.WeilFormLifts.IrreducibleExponent
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Qb)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass)
open FunctorialOperations.Trick (IsHolomorphicInEntries IsHolomorphicAlongEntireCurves incl)
open SemidirectProduct (inl inr)
open WeilForm (IsContinuous)

theorem a_representations (H : St_chart) (A : St_alg) (_ : A_places) : A_representations := fun a ε rec L 𝒲 W F _ _ J s E _ _ _ n m => by
  refine ⟨fun r h => ?_, fun r h => ⟨(A a ε rec L 𝒲 W F J s E n m r h).2 m _ fun p q => SatoTateMaximalCompact.ZariskiClosure.entry_inv_mem q p, fun irr => ?_, fun ξ => ?_⟩, trick⟩
  · obtain ⟨T, u⟩ := ((FunctorialLifts.a_representations st_chart a ε rec L F s E n).algebraic m r).2 h |>.1
    refine ⟨⟨h.1.comp (continuous_id.prodMap (continuous_fst.comp continuous_subtype_val)), h.2, semisimple_of_compact h.2 T fun b k => similitude one_ne_zero ?_⟩,
      ⟨T, fun b k => ?_⟩, fun θ μ i => ⟨0, 0, fun w z e => ?_⟩⟩
    · rw [one_smul]
      exact u _ k
    · rw [ofReal_zero, zero_mul, neg_zero, exp_zero, one_smul]
      exact u _ k
    · have o : gal (μ w) = 1 := AlgEquiv.ext fun y => θ.injective (Quaternion.ofComplex.toRingHom.injective (w.1.mul_left_inj.1 ((i.galois w y).trans (by
        rw [e, ← Quaternion.coeComplex_mul, mul_comm, Quaternion.coeComplex_mul]
        rfl))))
      refine (congrArg (fun g => (r ⟨1, g⟩).val.trace) o).trans ((congrArg (fun g : GL (Fin m) ℂ => g.val.trace) (map_one r)).trans ?_)
      simp
  · obtain ⟨⟨k, _, σ, l⟩, c⟩ := H a ε rec L 𝒲 W F J s E n
    obtain ⟨N, K, _, le, τ, comm, Φ, right, left, -⟩ := c k σ l
    exact exponent ⟨k, σ, J, l, K, le, τ, comm, Φ, right, left⟩ (WeilForm.s_pieces WeilForm.inputs (WeilForm.s_norm WeilForm.inputs)) W N h.1 irr
  · obtain ⟨α, c, e⟩ := exists_artin (J := J) W
    simp only [← e]
    exact exists_twist h (ξ.toMonoidHom.comp α) (ξ.continuous.comp c)

end SectionsAndComplements.Close.Gr
