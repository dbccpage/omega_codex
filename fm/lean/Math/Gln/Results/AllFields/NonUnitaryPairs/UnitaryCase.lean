import Gln.Results.AllFields.NonUnitaryPairs.IsobaricLFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.NonUnitaryPairs
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults (Aux globalConductorNorm pol)

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {ψ : Fam F n} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem pol_neg (P : Multiset ℂ) (s : ℂ) : pol (edge (P.map Neg.neg)) s = pol (edge P) (1 - s) := by
  rw [pol_edge, pol_edge, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; ring)

theorem Riemann.unitary {T : Multiset ℝ} (N : CompletedLFunctionResults.CompletedLDataExist) (R : Riemann ε ψ {0} (T.map fun t : ℝ => t * I) 1) : MainClauses.ArithmeticGeometry.Model.Riemann ε ψ T := by
  have e : edge (T.map fun t : ℝ => t * I) = CompletedLFunctionResults.edge T := Multiset.bind_map ..
  refine ⟨fun X ψ' d => ?_, ⟨R.unramified.2, R.root⟩, fun X E dE p => ?_⟩
  · obtain ⟨E, E', b, b', fe, zero⟩ := R.equation X ψ' d
    refine ⟨E, E', b.1, b'.1, b.2.2.1, b'.2.2.1, fun s hs => ?_, R.unramified.1 X, fe, fun s hs z => ?_⟩
    · obtain ⟨y, p, q⟩ := b.2.2.2 s (by simpa using hs)
      obtain ⟨y', p', q'⟩ := b'.2.2.2 s (by simpa using hs)
      exact ⟨y, y', p, p', e ▸ q, by rw [q', pol_neg, e]⟩
    · obtain ⟨_, rfl, h⟩ := zero s z
      rcases hs with hs | hs <;> linarith
  · obtain ⟨ψ', d⟩ := (N F).2.1 n ψ
    obtain ⟨E', -, b, -, -, zero⟩ := R.equation X ψ' d
    obtain rfl : E = E' := LocalLanglandsTheory.Two.half dE b.1 1 fun s hs => by
      obtain ⟨y, l, q⟩ := p s hs
      obtain ⟨y', l', q'⟩ := b.2.2.2 s (by simpa using hs)
      rw [q, q', e, HasProd.unique l l']
    exact ⟨b.2.1, fun s z => by simpa using zero s z⟩

theorem Mixed.unitary {ι : Type} [Fintype ι] [Nonempty ι] {m : ι → ℕ} {φ : ∀ i, Fam F (m i)} {x : ι → ℝ} {P : ι → Multiset ℂ} {p : ι → ℂ → Prop} (N : CompletedLFunctionResults.CompletedLDataExist)
    (M : Mixed ε ψ φ x P) (zero : ∀ i, x i = 0) (c : ∀ i z, (P i).count z = if p i z then 1 else 0) :
    ∃ T, MainClauses.ArithmeticGeometry.Model.Riemann ε ψ T ∧ ∀ t, T.count t = {i | p i (t * I)}.ncard := by
  obtain rfl : x = fun _ => 0 := funext zero
  have R := M.whole
  simp only [Set.range_const, neg_zero, Real.rpow_zero, Finset.prod_const_one] at R
  have e : ((∑ i, P i).map im).map (fun t : ℝ => t * I) = ∑ i, P i := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun z m => ?_).trans (Multiset.map_id _)
    have : z.re = 0 := neg_eq_zero.1 (R.poles z m)
    exact Complex.ext (by simp [this]) (by simp)
  refine ⟨_, Riemann.unitary N (e.symm ▸ R), fun t => ?_⟩
  rw [← Multiset.count_map_eq_count' (fun t : ℝ => t * I) _ (fun a b e => by simpa using e) t, e, Multiset.count_sum']
  simp only [c]
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  simp

theorem GrandRiemann.unitary (N : CompletedLFunctionResults.CompletedLDataExist) (G : GrandRiemann ε rec F) : MainClauses.ArithmeticGeometry.Model.GrandRiemann ε rec F := fun n r m π ψ hr s => by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨φ, p, -⟩ := id s.1
  obtain ⟨-, ⟨P, M, c⟩, pairs⟩ := G n r m π ψ 0 φ s fun i => (p i).2
  refine ⟨M.unitary N (fun _ => rfl) c, fun n' r' m' π' ψ' χ hr' s' t => ?_⟩
  have : Nonempty (Fin r') := ⟨⟨0, hr'⟩⟩
  obtain ⟨φ', p', -⟩ := id s'.1
  choose τ t' using fun q : Fin r × Fin r' => (N F).2.2 _ _ (φ q.1) (φ' q.2)
  obtain ⟨i, -, P, M, c⟩ := pairs n' r' m' π' ψ' 0 φ' χ τ s' (fun j => (p' j).2) t t'
  rw [Set.range_zero, Set.range_zero, Set.singleton_add_singleton, add_zero] at i
  exact ⟨(i _).2 subset_rfl, M.unitary N (fun _ => add_zero 0) c⟩

end SectionsAndComplements.Close.NonUnitaryPairs
