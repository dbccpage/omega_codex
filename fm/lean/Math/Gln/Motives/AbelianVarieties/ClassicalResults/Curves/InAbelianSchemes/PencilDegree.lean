import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.ChartChange

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial ShtukaTheory.Abelian

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n}

theorem curveRank_of (hM : M.IsModel g) (hN : LNakayama) (hB : RepBasic M) (hF : PencilFinite M g) (hE : PencilEtale M g) :
    CurveRank M g := by
  intro s φ d hd
  have hu : IsUnit ((1 : ℕ) : Qbar) := by simp
  obtain ⟨B'⟩ := hB.nonempty φ s.τ s.υ 1 hu
  obtain ⟨-, h, hh, he⟩ := (hE _ _ _ s.pencil.symm Qbar φ 1 hu).2 B'
  obtain ⟨hfin, H⟩ := hN Qbar B'.B Unit (fun _ => B'.fn s.σ) h ((hF _ _ _ s.pencil.symm Qbar φ 1 hu).2 B').2 hh he
  have hb : ∀ χ : B'.B →ₐ[Qbar] Qbar, χ.toRingHom.comp ((algebraMap Qbar _).comp φ) = φ :=
    fun χ => RingHom.ext fun r => χ.commutes _
  have hf : ∀ χ : B'.B →ₐ[Qbar] Qbar, M.Fits s.τ s.υ (1 • M.map χ.toRingHom (hb χ) B'.Q) (χ.toRingHom ∘ B'.p) :=
    fun χ => hM.fits_map ((Pre.maps_map (hb χ) B'.Q).nsmul 1) B'.fits
  let F : {χ : B'.B →ₐ[Qbar] Qbar // ∀ _ : Unit, χ (B'.fn s.σ) = 0} → M.poles φ s.σ s.τ s.υ := fun χ =>
    ⟨χ.1.toRingHom ∘ B'.p, (hM.has_on (hf χ.1).1).2, (hf χ.1).2.1, (map_lin (hb χ.1) _ _).symm.trans (χ.2 ()), (hf χ.1).2.2⟩
  have hF' : Function.Bijective F := by
    refine ⟨fun χ χ' hχ => ?_, ?_⟩
    · have h1 : χ.1.toRingHom ∘ B'.p = χ'.1.toRingHom ∘ B'.p := congrArg Subtype.val hχ
      have h2 := hM.eq_of_has (hf χ.1).1 (h1 ▸ (hf χ'.1).1)
      rw [one_smul, one_smul] at h2
      have h3 := hM.rep_ext B' (RingHom.ext fun c => (χ.1.commutes c).trans (χ'.1.commutes c).symm)
        (Pre.maps_map (hb χ.1) B'.Q) (h2 ▸ Pre.maps_map (hb χ'.1) B'.Q)
      exact Subtype.ext (AlgHom.ext fun a => RingHom.congr_fun h3 a)
    · rintro ⟨p, h1, h2, h3, h4⟩
      obtain ⟨P, hP⟩ := hM.exists_fits h1 h2 h4
      rw [← one_nsmul P] at hP
      obtain ⟨α, ⟨h5, h6⟩, -⟩ := B'.univ Qbar (RingHom.id _) φ P p rfl hP
      exact ⟨⟨{ α with commutes' := fun c => RingHom.congr_fun h5 c }, fun _ => (hM.rep_fn B' h6 hP.1 h2 _).trans h3⟩,
        Subtype.ext (hM.rep_p B' h6 hP.1 h2)⟩
  have hc := (Nat.card_eq_of_bijective F hF').trans hd
  subst hc
  refine ⟨Finite.of_surjective F hF'.2, fun B u => ?_⟩
  obtain ⟨e, -, -, -, -, hov⟩ := hB.overlap B B'
  obtain ⟨P, hP, hs⟩ := rank_chart_change () (fun _ => B.fn s.τ) (fun _ => B'.fn s.σ) e
    ((hov s.τ).trans (by rw [B'.fn_self, map_one])) (fun _ hk => (hk rfl).elim) H u
  refine ⟨fun i => uniqueAlgEquiv Qbar Unit (P i), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hP
    exact Function.ne_iff.2 ⟨i, (map_ne_zero_iff _ (uniqueAlgEquiv Qbar Unit).injective).2 hi⟩
  · rw [← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, aeval_def]

end AbelianMotives.ClassicalResults₂.Cv
