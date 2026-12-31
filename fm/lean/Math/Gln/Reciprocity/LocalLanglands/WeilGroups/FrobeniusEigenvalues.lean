import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.WeilGroups.SatakeParameters

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf oneI)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Dict
variable {k : Fld} [NumberField k] {D : Datum}

theorem unr_inj (W : WeilFacts D) {n : ℕ} {ρ : D.Z → Mat n} {v : AutomorphicTensorProduct.Pl k} {a b : Multiset ℂ}
    (h : D.Unr (inc k) ρ v a) (h' : D.Unr (inc k) ρ v b) : a = b := AutomorphicRepresentationsGL.psum_inj fun m => by
  obtain ⟨p, x, σ, w⟩ := W.ex k (inc k) v (-m)
  exact (h p x σ m 1 w).symm.trans (h' p x σ m 1 w)

theorem unr_card (W : WeilFacts D) {n : ℕ} {ρ : D.Z → Mat n} {v : AutomorphicTensorProduct.Pl k} {a : Multiset ℂ} (r : D.IsRep (inc k) ρ)
    (h : D.Unr (inc k) ρ v a) : n = a.card := by
  obtain ⟨p, x, σ, w⟩ := W.ex k (inc k) v 0
  have := h p x 1 0 1 ⟨w.1, fun _ => rfl, 0, 0, by simp, fun y => by simp⟩
  rw [W.one, r.one] at this
  simpa using this

theorem attached (K : CompatibilityPrerequisites) {n : ℕ} {ρ : D.Z → Mat n} {A : Isob k} {Y : RamanujanSelberg.RealIsobaricSum k} (h : IsAttachedParameter A D ρ) (u : Y.Unitary)
    (s : ∀ v, SphI A v → Y.HasIsobaricSatakeParameters v (satI A v)) : D.Attached (inc k) ρ Y :=
  ⟨u, h.2.1, (h.2.2.and (sph_ae K.inn.glob A)).mono fun v hv => ⟨_, s v hv.2, hv.1⟩⟩

theorem dim (K : CompatibilityPrerequisites) (W : WeilFacts D) {n : ℕ} {ρ : D.Z → Mat n} {A : Isob k} (h : IsAttachedParameter A D ρ) : n = AutomorphicTensorProduct.rank A := by
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, h1, h2⟩ := (h.2.2.and (sph_ae K.inn.glob A)).exists
  rw [unr_card W h.2.1 h1, card_satake_eq_rank₄ K.inn.glob h2]
end Dict
open Dict

theorem lawsTranslation_holds : LawsTranslation := by
  intro K D W k _ L
  have H : ∀ {v p x σ m} (c), D.Weil (inc k) v p x σ m → D.H (inc k) (D.loc p x σ c) := fun c w => (W.inW k _ _ _ _ _ _ w).2 c
  refine ⟨fun A u => ?_, fun n ρ r => ?_, fun n ρ A h => Dict.dim K W h, fun n ρ A h v s => ?_, fun n n' ρ ρ' A A' h h' => ⟨?_, fun e => ?_⟩,
    fun n n' m ρ ρ' r A A' h h' hr e => ?_, fun n n' m ρ ρ' r A A' B h h' hr e u => ?_, fun n ρ r A h hr e => ?_,
    fun n ρ A h => ?_, fun n ρ π h e => ?_, ?_⟩
  · obtain ⟨Y, y1, -, y3, y4, -⟩ := Dict.up K.up A u
    obtain ⟨ρ, h⟩ := L.par Y y1 ((sph_ae K.inn.glob A).mono fun v s => ⟨_, y4 v s⟩)
    rw [← y3]
    exact ⟨ρ, u, h.2.1, (sph_ae K.inn.glob A).mono fun v s => L.good _ ρ Y h v _ (y4 v s)⟩
  · obtain ⟨Y, h⟩ := L.aut n ρ r
    obtain ⟨A, u, s⟩ := Dict.down K.dn Y h.1
    exact ⟨A, u, r, h.2.2.mono fun v ⟨a, a1, a2⟩ => (s v a a1).symm ▸ a2⟩
  · obtain ⟨Y, y1, -, -, y4, -⟩ := Dict.up K.up A h.1
    exact L.good n ρ Y (attached K h y1 y4) v _ (y4 v s)
  · rintro rfl
    exact L.unique n n' ρ ρ' h.2.1 h'.2.1 ((h.2.2.and h'.2.2).mono fun v hv => ⟨_, hv⟩)
  · refine K.inn.smo k A A' h.1 h'.1 ((h.2.2.and h'.2.2).mono fun v hv => unr_inj W hv.1 fun p x σ m c w => ?_)
    rw [e _ (H c w)]; exact hv.2 p x σ m c w
  · refine ⟨fun π hπ => (Multiset.mem_add.1 hπ).elim (h.1 π) (h'.1 π), hr, (h.2.2.and h'.2.2).mono fun v hv p x σ m c w => ?_⟩
    rw [e _ (H c w), hv.1 p x σ m c w, hv.2 p x σ m c w, satI, satI, satI, Multiset.add_bind, Multiset.map_add, Multiset.sum_add]
  · have t : ∀ᶠ v in cofinite, D.Unr (inc k) r v (AutomorphicTensorProduct.tens (satI A v) (satI A' v)) := (h.2.2.and h'.2.2).mono fun v hv p x σ m c w => by
      rw [e _ (H c w), hv.1 p x σ m c w, hv.2 p x σ m c w, Dict.tens_psum]
    exact ⟨fun b => (t.and b.2.2).mono fun v hv => unr_inj W hv.2 hv.1, fun b => ⟨u, hr, (t.and b).mono fun v hv => hv.2.symm ▸ hv.1⟩⟩
  · refine ⟨unit_dual h.1, hr, (h.2.2.and (sph_ae K.inn.glob A)).mono fun v hv p x σ m c w => ?_⟩
    rw [e _ (H c w), hv.1 p x σ m c w, Dict.satake_dual_eq_map_conj K.inn.glob K.inn.exp h.1 hv.2, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, map_pow]
  · obtain ⟨Y, y1, -, -, y4, y5⟩ := Dict.up K.up A h.1
    exact L.inf n ρ Y (isobaricInfinityType₂ A) (attached K h y1 y4) y5
  · obtain ⟨Y, y1, y2, -, y4, y5⟩ := Dict.up K.up {π} h.1
    have d : n = π.rk := by simpa [AutomorphicTensorProduct.rank] using Dict.dim K W h
    obtain ⟨S, hS⟩ := L.artin n ρ Y (attached K h y1 y4) (by simpa using y2) fun τ => by
      have := y5 τ
      rwa [Multiset.singleton_bind, e, ← d] at this
    refine ⟨IntermediateField.adjoin ℚ (S : Set Qb), IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a,
      fun g hg hN => hS g hg fun a ha => CharactersWithLocalConditions.mem_Gal.1 hN a (IntermediateField.subset_adjoin ℚ _ ha)⟩
  · obtain ⟨f, z, f1, -, f3, f4⟩ := L.sep
    obtain ⟨⟨⟨m, π⟩, p0, pu⟩, p1, -, p3, -⟩ := K.dn k f
    obtain rfl : m = 1 := p1.trans f1
    obtain ⟨χ, c1, rfl⟩ := rank_one π pu
    exact ⟨χ, z, c1, f3, fun τ => p3 τ _ (f4 τ)⟩

end LocalLanglandsTheory
