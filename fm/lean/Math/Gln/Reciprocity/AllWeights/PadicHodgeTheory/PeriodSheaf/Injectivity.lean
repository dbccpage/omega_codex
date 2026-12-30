import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.DualGysinClasses
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.GysinRelation
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.TopClass
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.PeriodSheaf

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem IsModel.allFin {d N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} (h : IsModel d N f) : EtaleCohomologyTheory.AllFin p (UnitarySimilitudeShimura.bc f (φp p)) :=
  cohomology_finite_of_smooth_proper (h.sp (algebraMap ℚ_[p] (Qp p)) (IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (Qp p)).symm)

theorem alpha_inj_of {X P : Scheme.{0}} {π : P ⟶ Spec (.of ℤ_[p])} {f : X ⟶ Spec (.of ℤ_[p])} {e : X ⟶ P} [IsClosedImmersion e]
    (he : e ≫ π = f) {N c k : ℕ} (hk : 0 < k) (sp : UnitarySimilitudeShimura.SP N π) [ConnectedSpace (EtaleSheafToFunctor.GeometricFibre₂ π (φp p))] (fin : EtaleCohomologyTheory.AllFin p (UnitarySimilitudeShimura.bc f (φp p)))
    (top : ∀ n, ∃ h : PerfectRingCohomology.EtaleCohomologyModPower p (EtaleSheafToFunctor.GeometricFibre₂ π (φp p)) (N + N) n, ∀ j : ℕ,
      (p : ℤ_[p]) ^ j • EtaleSheafToFunctor.αf (f := π) (AlgClosureEmbCompletion p) (N + N) n h = 0 → n ≤ j + c)
    {i r : ℕ} (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p (UnitarySimilitudeShimura.bc f (φp p)) i) (li : LinearIndependent ℤ_[p] x) :
    ∃ e : ℕ, ∀ (n : ℕ) (b : Fin r → Ainf p), ∑ l, b l • alpha f k i n ((x l).1 n) = 0 → ∀ l, (p : Ainf p) ^ e * b l ∈ (AinfSetting p).J k n := by
  have := isClosedImmersion_baseChange_embedding he
  obtain ⟨m, hm⟩ := exists_dual (EtaleCohomologyTheory.sp_pullback_snd_spm sp (φp p)) (eb he) fin x li
  obtain ⟨s, hs⟩ := mem_J_of_smul sp k (N + N) c
  refine ⟨s + m, fun n b hb a => ?_⟩
  obtain ⟨h, hh⟩ := top n
  obtain ⟨j, hij, y, v, hy, hv⟩ := hm n h a
  have z := sum_gysin hk he hij y v b ((Finset.sum_congr rfl fun l _ => congrArg (fun t => b l • alpha f k i n t) (hy l)).trans hb)
  have e1 (l) : b l • alpha π k (N + N) n ((y l).comp v hij) =
      (b l * algebraMap ℤ_[p] (Ainf p) (if l = a then (p : ℤ_[p]) ^ m else 0)) • alpha π k (N + N) n h :=
    (congrArg (fun t => b l • alpha π k (N + N) n t) (hv l)).trans
      ((congrArg (b l • ·) (alpha_smul π k (N + N) n _ h)).trans (mul_smul _ _ _).symm)
  rw [Finset.sum_congr rfl fun l _ => e1 l, ← Finset.sum_smul, Finset.sum_eq_single a (fun l _ ne => by rw [if_neg ne, map_zero, mul_zero])
    (fun h => (h (Finset.mem_univ a)).elim), if_pos rfl, map_pow, map_natCast] at z
  rw [pow_add, mul_assoc, mul_comm _ (b a)]
  exact hs n h hh _ z

theorem IsModel.alpha_inj {d N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} (h : IsModel d N f) (k i : ℕ) {r : ℕ}
    (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p (UnitarySimilitudeShimura.bc f (φp p)) i) (li : LinearIndependent ℤ_[p] x) :
    ∃ e : ℕ, ∀ (n : ℕ) (b : Fin r → Ainf p), ∑ l, b l • alpha f k i n ((x l).1 n) = 0 → ∀ l, (p : Ainf p) ^ e * b l ∈ (AinfSetting p).J k n := by
  obtain rfl | hk := k.eq_zero_or_pos
  · exact ⟨0, fun n b _ l => Ideal.mem_sup_left (by rw [pow_zero, Ideal.one_eq_top]; trivial)⟩
  obtain ⟨e, _, he⟩ := h.closed
  obtain ⟨c, hc⟩ := exists_top_class (p := p) N
  have := connectedSpace_projectiveSpace_baseChange (p := p) N
  exact alpha_inj_of he hk (smooth_proper_projectiveSpace ℤ_[p] N) h.allFin hc x li

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
