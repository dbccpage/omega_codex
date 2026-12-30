import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial
open scoped TensorProduct

variable {R R' S T : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing T] {n : ℕ} {M : Pre R n} {ι : R →+* R'}

theorem smooth_quotient_map {σ : Type} (ι : R →+* R') (I : Ideal (MvPolynomial σ R))
    (h : Algebra.Smooth R (MvPolynomial σ R ⧸ I)) :
    Algebra.Smooth R' (MvPolynomial σ R' ⧸ I.map (MvPolynomial.map ι)) := by
  let := ι.toAlgebra
  refine Algebra.Smooth.of_equiv (A := R' ⊗[R] (MvPolynomial σ R ⧸ I))
    ((Algebra.TensorProduct.tensorQuotientEquiv (R := R) R' (MvPolynomial σ R) R' I).trans
      (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv R R') ?_))
  rw [← Ideal.map_coe Algebra.TensorProduct.includeRight, Ideal.map_map]
  congr 1
  refine RingHom.ext fun x => ?_
  change _ = algebraTensorAlgEquiv R R' (1 ⊗ₜ x)
  rw [algebraTensorAlgEquiv_tmul, one_smul]
  rfl

theorem Pre.baseChange_maps {α : S →+* T} {φ : R' →+* S} {χ : R' →+* T} {P : M.Pt (φ.comp ι)} {P' : M.Pt (χ.comp ι)} :
    (M.bc ι).Maps α (φ := φ) (χ := χ) P P' ↔ α.comp φ = χ ∧ M.Maps α P P' :=
  ⟨fun ⟨h, e⟩ => ⟨h, _, e⟩, fun ⟨h, _, e⟩ => ⟨h, e⟩⟩

theorem Pre.baseChange_on_iff {φ : R' →+* S} {p : V n S} : (M.bc ι).IsOnCone φ p ↔ M.IsOnCone (φ.comp ι) p :=
  forall_congr' fun a => by
    change eval₂ φ p (MvPolynomial.map ι (M.G a)) = 0 ↔ _
    rw [eval₂_map]

theorem Pre.baseChange_tangent {φ : R' →+* S} {p : V n S} : (M.bc ι).tangent φ p = M.tangent (φ.comp ι) p := by
  ext v
  rw [Pre.mem_tangent, Pre.mem_tangent]
  refine forall_congr' fun a => ?_
  change ∑ i, eval₂ φ p (pderiv i (MvPolynomial.map ι (M.G a))) * v i = 0 ↔ _
  simp only [pderiv_map, eval₂_map]

theorem lBase_of : ModelBaseChange₂ := by
  intro R _ n g M hM R' _ ι
  refine ⟨hM.pos, fun a => (hM.homog a).imp fun e he => he.map ι, fun h => ?_, fun φ p h1 h2 => ?_, fun h h' => hM.has_iff h h',
    fun h h' => hM.has_map (Pre.baseChange_maps.1 h).2 h', fun P 𝔭 hp => ?_, fun i => ?_, fun φ p h0 h => ?_, fun P N hN => ?_,
    fun φ B _ j Q h1 h2 => ?_⟩
  · exact ⟨(hM.has_on h).1, Pre.baseChange_on_iff.2 (hM.has_on h).2⟩
  · exact hM.exists_has (φ.comp ι) h1 (Pre.baseChange_on_iff.1 h2)
  · obtain ⟨h, hh, H⟩ := hM.cover P 𝔭 hp
    exact ⟨h, hh, fun T _ α χ P' hu hm => H T α (χ.comp ι) P' hu (Pre.baseChange_maps.1 hm).2⟩
  · have e : (Ideal.span (insert (X i - 1) (Set.range M.G))).map (MvPolynomial.map ι) =
        Ideal.span (insert (X i - 1) (Set.range (M.bc ι).G)) := by
      rw [Ideal.map_span, Set.image_insert_eq, ← Set.range_comp, map_sub, map_X, map_one]
      rfl
    exact e ▸ smooth_quotient_map ι _ (hM.smooth i)
  · rw [Pre.baseChange_tangent]
    exact hM.dim _ h0 (Pre.baseChange_on_iff.1 h)
  · obtain ⟨B, _, _, Q, h1, h2, h3, h4, h5⟩ := hM.div P N hN
    refine ⟨B, _, _, Q, h1, h2, h3, Pre.baseChange_maps.2 ⟨rfl, h4⟩, fun T _ ψ χ Q' h => ?_⟩
    obtain ⟨e, h⟩ := Pre.baseChange_maps.1 h
    obtain ⟨α, ⟨a1, a2⟩, a3⟩ := h5 T ψ (χ.comp ι) Q' h
    exact ⟨α, ⟨a1, Pre.baseChange_maps.2 ⟨by rw [← e, ← a1]; rfl, a2⟩⟩, fun β hβ => a3 β ⟨hβ.1, (Pre.baseChange_maps.1 hβ.2).2⟩⟩
  · refine hM.integral (φ.comp ι) j Q (fun T _ α β χ P e a b => ?_) fun T F _ _ _ ψ ρ _ P β χ P' e a b => ?_
    · obtain rfl := a.1
      exact h1 T α β (α.comp (j.comp φ)) P e (Pre.baseChange_maps.2 ⟨rfl, a⟩)
        (Pre.baseChange_maps.2 ⟨by rw [← RingHom.comp_assoc, ← e]; rfl, b⟩)
    · obtain rfl := a.1
      obtain ⟨α, a1, a2⟩ := h2 T F ψ ρ P β (β.comp (j.comp φ)) P' e (Pre.baseChange_maps.2 ⟨rfl, a⟩)
        (Pre.baseChange_maps.2 ⟨by rw [← RingHom.comp_assoc, ← e]; rfl, b⟩)
      exact ⟨α, a1, (Pre.baseChange_maps.1 a2).2⟩

end AbelianMotives.ClassicalResults₂.Cv
