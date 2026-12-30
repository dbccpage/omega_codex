import Gln.Results.Clauses.NumberFields.ReciprocityModels.GlobalFactors
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.BoundedTempered
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.CuspForms
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.StrongMultiplicityOne

set_option autoImplicit false

open NumberField Filter Complex

namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentationsGL LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob cf)
open AutomorphicRepresentation (Rep Fam)

theorem Forms.unitary_sum {rec : LocalCorrespondence.Rec} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} (f : Forms rec σ) {n r : ℕ} {m : Fin r → ℕ}
    {ρ : ∀ i, Rep F (m i)} {ψ : Fam F n} (hr : 0 < r) (i : ψ.IsIsobaricSum rec ρ 0) : 0 < n ∧ ∃ A, Has σ ψ A ∧ AutomorphicTensorProduct.Unit A := by
  refine ⟨?_, (f.isobaric n ψ).2.2.1 (((f.isobaric n ψ).1 {0}).1.2 ⟨r, m, ρ, 0, i, fun _ => rfl⟩)⟩
  have c (j) : (ρ j).Cuspidal := i.1.elim fun _ h => (h.1 j).1
  choose π hπ using fun j => ((f.bijection (m j)).2 (ρ j) (c j)).exists
  rw [← (f.unique n ψ _ ((f.sums r m (fun j => (c j).1) π ρ n ψ hπ).1 i.1)).1]
  refine (c ⟨0, hr⟩).1.trans_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map.2 ⟨cf (π ⟨0, hr⟩) (c _).1, ?_, rfl⟩))
  exact (Multiset.mem_sum).2 ⟨_, Finset.mem_univ _, Multiset.mem_singleton_self _⟩

theorem s_grand : GrandRiemannInModel := by
  intro H forms loc glob a ε rec L F _ _
  obtain ⟨k, _, ⟨σ⟩⟩ := H.models.1 F
  have f := forms a ε rec L k F σ
  refine ⟨fun n ρ c u => ?_, fun n r m ρ ψ hr i => ?_⟩
  · obtain ⟨π, l⟩ := (AutomorphicRepComparison.tLc H.auxiliaryHypotheses₂ a ε rec L k F σ n).1 ρ c
    have t : AutomorphicRepComparison.IsTemperedFamily (AutomorphicRepComparison.famC π) := H.consequences.ramanujan k ⟨⟨n, π⟩, c.1, l.uni.1 u⟩
    have R := AutomorphicRepComparison.ramL H.auxiliaryHypotheses₂ a ε rec L k F σ n ρ π l (l.uni.1 u) t
    refine ⟨R.1, fun φ h => R.2 φ ((l.rc φ).1 h), fun v b h => ?_⟩
    obtain ⟨sph, rfl⟩ := (l.sat v b).1 h
    have S := H.words.2.2.2.2.1.satake k (cf π c.1) (plE σ v)
    obtain ⟨α, hα⟩ := S.1.1 sph
    have e : RamanujanSelberg.satR π (plE σ v) = _ := (S.2 α hα).1.trans (S.2 α hα).2.symm
    rw [e]
    exact (AutomorphicRepComparison.Lt.tempered_iff_satake_norm_eq_one _ _ (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP H.auxiliaryHypotheses₂.sch) (x := WeilDeligneTheory.ptV k (plE σ v)) (LocalCoefficients.locF_holds _ _ π _).1.1 hα).1).1 (t.1 _)
  obtain ⟨hn, A, h, u⟩ := f.unitary_sum hr i
  have S := (H.xh.1 a ε rec L F).2.1 n r m ρ ψ hr i
  refine ⟨?_, fun n' r' m' ρ' ψ' χ hr' i' ten => ?_⟩
  · obtain ⟨T, N, c⟩ := S.1
    have g := glob a ε rec L k F σ n ψ A h
    exact ⟨T, ((g.1 u).2.2 hn T).1 N ▸ g.2 u hn, c⟩
  obtain ⟨hn', B, h', u'⟩ := f.unitary_sum hr' i'
  obtain ⟨Y, uY, rk, p1, p2, p3, -⟩ := H.pairs.1 k A B u u'
  rw [(f.unique n ψ A h).1, (f.unique n' ψ' B h').1] at rk
  obtain ⟨χ', hχ⟩ : ∃ χ' : Fam F (n * n'), Has σ χ' Y := rk ▸ f.exist Y
  have hY : Has σ χ Y := ((f.unique _ χ' Y hχ).2.1 χ).2 ((H.relations F).1 n n' ψ ψ ψ' ψ' χ' χ (((f.unique n ψ A h).2.1 ψ).1 h)
    (((f.unique n' ψ' B h').2.1 ψ').1 h') (((loc a ε rec L k F σ n ψ A h).tensor n' ψ' B χ' Y h' hχ).2 ⟨p1, p2, p3⟩) ten)
  have R := (glob a ε rec L k F σ _ χ Y hY).2 uY (Nat.mul_pos hn hn')
  obtain ⟨T, ⟨weak, -⟩, c⟩ := S.2 n' r' m' ρ' ψ' χ hr' i' ten
  refine ⟨(f.isobaric _ χ).2.2.2 ⟨Y, hY, uY⟩, T, ?_, c⟩
  obtain ⟨X, -⟩ := (H.xh.2.2.1 F).1 1
  obtain ⟨χd, d⟩ := (H.xh.2.2.1 F).2.1 _ χ
  obtain ⟨q, hq, E, _, dE, -, -, -, p, -, -, z⟩ := (weak X χd d).1
  obtain ⟨E', _, dE', -, -, -, p', -, -, z'⟩ := R.1 X χd d
  obtain rfl : T = MainClauses.ArithmeticGeometry.poles Y := by
    refine edge_unique dE dE' (fun x hx => (hq x hx).2.1) (fun s hs => ?_) (fun s hs => z s (.inr hs.ge)) fun s hs => z' s (.inr hs.ge)
    obtain ⟨x, -, b, -, e, -⟩ := p s hs
    obtain ⟨x', -, b', -, e', -⟩ := p' s hs
    exact ⟨x, e, HasProd.unique b' b ▸ e'⟩
  exact R

end MainClauses.ArithmeticGeometry.Model
