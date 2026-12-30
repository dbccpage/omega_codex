import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Specialisation
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.SpecialDimensionCount

set_option autoImplicit false
noncomputable section
namespace SiegelEffective
open SiegelZilberPink Matrix Complex MvPolynomial SpecialDimensionCount
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exists_cut {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.Noeth X (F.fm θ)) {V : Set A}
    (hV : F.Closed X (F.fm θ) V) : ∃ δ D K, IsFiniteOverPurelyTranscendental D K ∧ IsCutOutByForms X θ K δ V := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨_, ⟨s, hs, rfl⟩, hmin⟩ := hN.wf {Y | ∃ s : Finset (A → ℂ), ↑s ⊆ T ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, by simp, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  choose k P h1 _ h3 using fun f : s => hT (hs f.2)
  obtain ⟨r, e, b, hb, H⟩ := BoundedDegreeSpecialisation.exists_transcendenceBasis_bound (Finset.univ.biUnion fun f => (P f).coeffs)
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  refine ⟨Finset.univ.sup k, _, _, ⟨r, b, _, hb, a1, a2, rfl⟩, Set.range P, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨⟨k f, Finset.le_sup (Finset.mem_univ f), h1 f⟩, fun m => ?_⟩
    by_cases h0 : (P f).coeff m = 0
    · rw [h0]
      exact IntermediateField.zero_mem _
    · exact IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, coeff_mem_coeffs m h0⟩)
  · ext τ
    refine and_congr_right fun hτ => ⟨?_, fun h f hf => ?_⟩
    · rintro h _ ⟨f, rfl⟩
      exact (congrFun (h3 f) τ).symm.trans (h f (hs f.2))
    · exact (hmin ⟨insert f s, by simpa [Set.insert_subset_iff, hf] using hs, rfl⟩
        (fun x hx => ⟨hx.1, fun f' hf' => hx.2 f' (Finset.mem_insert_of_mem hf')⟩)
        ⟨hτ, fun f' hf' => (congrFun (h3 ⟨f', hf'⟩) τ).trans (h _ ⟨_, rfl⟩)⟩).2 f (Finset.mem_insert_self f s)

theorem cplx_of (f : SiegelBackgroundResults) {M N : ℕ} {𝒯} {c C ω : ℝ} (hl : Lvl g M 𝒯) {Γ : Subgroup (Sp g)} (hΓ : Over Γ M)
    (hred : ∀ τ ∈ siegel g, ∃ γ : Sp g, Reduced c (act γ.1 τ)) (hS : LemSat g c C) {S : Set (Pt g)} (h : SpecialOrbitOfComplexity M S N)
    (hω : C * N ^ 2 ≤ ω) : HasComplexityLE Γ ω (orb Γ S) := by
  obtain ⟨𝔥, τ, hA, hD, rfl⟩ := h
  obtain ⟨γ, hγ⟩ := hred τ hA.1
  obtain ⟨hcj, -, hrest⟩ := f.lieTransportOfStructure₂ g _ ((f.fL2 g).2.1 γ).1
  obtain ⟨𝔥', h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := hrest 𝔥 𝔥' h'
  obtain ⟨-, -, hadm, hws, -⟩ := hτ τ hA.1
  rw [← funext ((f.fL2 g).1 γ.1)] at hadm hws
  obtain ⟨hnor, hdom, -⟩ := (f.specialDomainsAdmissible₂ g _).2.1 𝔥' (hadm hA)
  have hD' := hden γ rfl N hD
  obtain ⟨v, hb, hv⟩ := hS 𝔥' _ N hγ hnor hD'
  have hs : ∀ (q : SymplecticIndex g × SymplecticIndex g) i j, app v (single q.1 q.2 1) i j = v (i, j) q := fun q i j => by
    rw [app, Matrix.of_apply, Finset.sum_eq_single q (fun q' _ h => by
      rw [single_apply_of_ne _ _ _ _ _ fun h' => h (Prod.ext h'.1.symm h'.2.symm), mul_zero]) (by simp)]
    simp
  refine ⟨γ⁻¹, 𝔥', ?_, fun A hA' => ?_⟩
  · rw [orb_orb_stab f.fL2 hl hΓ fun _ h => h.1, hdom, ← hws, ← ((f.specialDomainsAdmissible₂ g τ).2.1 𝔥 hA).2.1, Set.image_image,
      Set.image_congr fun x hx => act_inv_act f.fL2 γ hx.1, Set.image_id']
  · have h1 := ((f.fL5 g 𝔥' _ hnor).2.2.2.2.2 N v ⟨hD'.1, hv⟩).2.1 (toR A) (Submodule.subset_span ⟨A, hA', rfl⟩)
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hD'.1.ne'
    have e : A = ∑ q : SymplecticIndex g × SymplecticIndex g, (A q.1 q.2 / N) • toQ (app v (single q.1 q.2 1)) := by
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [app, toR, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h2
      have h3 : ∑ q : SymplecticIndex g × SymplecticIndex g, (v (i, j) q : ℚ) * A q.1 q.2 = N * A i j := by exact_mod_cast h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, toQ, Matrix.map_apply, hs, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div,
        mul_comm (A _ _), h3]
      rw [mul_div_cancel_left₀ _ hN]
    rw [e]
    refine sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(hv _).1, _, rfl, fun i j => ?_⟩)
    rw [hs]
    exact (hb _ _).trans hω

end SiegelEffective
