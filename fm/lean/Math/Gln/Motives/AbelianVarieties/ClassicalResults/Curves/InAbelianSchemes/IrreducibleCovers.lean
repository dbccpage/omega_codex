import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.ChartChange

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial ShtukaTheory.Abelian

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n}

theorem curveDomain_of (hM : M.IsModel g) (hC : LinePreimageConnected) (hD : LSmoothDomain) (hB : RepBasic M) (hS : RepSmooth M)
    (hF : PencilFinite M g) (hE : PencilEtale M g) (hX : HasExpansions M g) : CurveDomain M g := by
  intro s K _ _ φ N hu B
  obtain ⟨A⟩ := hB.nonempty φ s.σ (Empty.elim : Empty → V n R) N hu
  obtain ⟨α, ⟨h1, h2⟩, -⟩ := A.univ B.B (algebraMap K _) _ B.Q B.p rfl ⟨B.fits.1, B.fits.2.1, fun k => k.elim⟩
  obtain ⟨h3, h4⟩ := hB.quot A B { α with commutes' := fun c => RingHom.congr_fun h1 c } h2
  have h5 : ∀ a, a ∈ Ideal.span (Set.range (A.tu s.τ s.υ ∘ some)) ↔ α a = 0 := fun a => (SetLike.ext_iff.1 h4 a).symm
  obtain ⟨χ, -⟩ := hM.exists_origin s id (fun _ => rfl) B
  have := χ.domain_nontrivial
  have := α.domain_nontrivial
  have := hS.domain A
  have : IsDomain A.B := NoZeroDivisors.to_isDomain _
  have := ((hE _ _ _ s.pencil K φ N hu).2 B).1
  obtain ⟨D, b, hD0, hb⟩ := hX s K φ N hu A
  refine hD K B.B fun e he => ?_
  obtain ⟨a, ha⟩ := h3 e
  have ha : α a = e := ha
  refine (hC K A.B _ _ D b ((hF _ _ _ s.pencil K φ N hu).1 A) hD0 hb a
    ((h5 _).2 (by rw [map_sub, map_mul, ha, he, sub_self]))).imp (fun h => ?_) fun h => ?_
  · rwa [h5, ha] at h
  · rwa [h5, map_sub, map_one, ha, sub_eq_zero] at h

end AbelianMotives.ClassicalResults₂.Cv
