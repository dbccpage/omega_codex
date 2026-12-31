import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.RankTwoDeterminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.Decompositions
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace SummandStabiliserField
open RegularReciprocity RegularReciprocity.St DworkFamily.St TraceFixingBlocks

variable {p n : ℕ} [Fact p.Prime]

section grp
variable {F L : Fld} {r : ℕ} {d : Fin r → ℕ} {σ : ∀ i, Rep p (d i)}

def summandTraceStabilizer (F L : Fld) (σ : ∀ i, Rep p (d i)) (hmv : ∀ s, Moves s L L) : Subgroup AbsGaloisRat where
  carrier := {s | s ∈ Gal F ∧ FixTr L σ s}
  one_mem' := ⟨one_mem _, fun a h _ => by simp⟩
  mul_mem' := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    refine ⟨mul_mem hs ht, fun a h hh => ?_⟩
    have e1 : (s * t)⁻¹ * h * (s * t) = t⁻¹ * (s⁻¹ * h * s) * t := by group
    rw [e1, ht' a _ ((hmv s h).1 hh), hs' a h hh]
  inv_mem' := by
    rintro s ⟨hs, hs'⟩
    refine ⟨inv_mem hs, fun a h hh => ?_⟩
    have e1 : s⁻¹ * (s * h * s⁻¹) * s = h := by group
    have hh' : s * h * s⁻¹ ∈ Gal L := (hmv s _).2 (by rw [e1]; exact hh)
    have := hs' a _ hh'
    rw [e1] at this
    rw [inv_inv]
    exact this.symm

theorem gal_le_summandTraceStabilizer (hle : Gal L ≤ Gal F) (hmv : ∀ s, Moves s L L) (hσ : ∀ i, IsRep L (σ i)) :
    Gal L ≤ summandTraceStabilizer F L σ hmv := by
  intro s hs
  refine ⟨hle hs, fun a h hh => ?_⟩
  have h1 : trc (σ a) (s⁻¹ * h * s) = ((σ a (s⁻¹ * h)).val * (σ a s).val).trace := by
    rw [trc, (hσ a).1 _ (mul_mem (inv_mem hs) hh) _ hs, Units.val_mul]
  rw [h1, Matrix.trace_mul_comm, ← Units.val_mul, ← (hσ a).1 _ hs _ (mul_mem (inv_mem hs) hh), mul_inv_cancel_left]
  rfl

theorem cc_fix (B : Basic) (hF : Nice F) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter F η)
    (hle : Gal L ≤ Gal F) (hmv : ∀ s, Moves s L L) (polarization_condition : ∀ a, PolTr L ι w η (σ a)) {c c' : AbsGaloisRat} (hc : IsComplexConjugationElement c)
    (hc' : IsComplexConjugationElement c') : c * c' ∈ summandTraceStabilizer F L σ hmv := by
  have hFd := AlmostEverywhereUntwisting.nice_fin hF
  refine ⟨((B.cm.2.2.2.2 F hFd).1.1 hF) c c' hc hc', fun a h hh => ?_⟩
  have hci := AlmostEverywhereUntwisting.cc_inv B hc
  have hci' := AlmostEverywhereUntwisting.cc_inv B hc'
  have hchc : c * h * c ∈ Gal L := SummandTraceInjectivity.cc_mem' B (fun c _ => hmv c) hc hh
  have e1 : (c * c')⁻¹ * h * (c * c') = c' * (c * h * c) * c' := by
    rw [mul_inv_rev, hci, hci']; group
  have e2 : (c * h * c)⁻¹ = c * h⁻¹ * c := by
    rw [mul_inv_rev, mul_inv_rev, hci]; group
  rw [e1, polarization_condition a c' hc' _ hchc, e2, polarization_condition a c hc _ (inv_mem hh), inv_inv, ← mul_assoc]
  have hE : (eps p (c * h * c) ^ (-w) * ι.symm (η (c * h * c))) * (eps p h⁻¹ ^ (-w) * ι.symm (η h⁻¹)) = 1 := by
    rw [← PolarisationCharacter.polarisationChar_val B, PolarisedSummands.polarisationChar_cc B ι w hη hc (hle hh), PolarisationCharacter.polarisationChar_val B, AlmostEverywhereUntwisting.eps_inv B,
      AlmostEverywhereUntwisting.sgn_inv hη (AlmostEverywhereUntwisting.gal_le F (hle hh))]
    have h1 : eps p h ≠ 0 := AlmostEverywhereUntwisting.eps_ne B h
    have h2 : ι.symm (η h : ℂ) ≠ 0 := (map_ne_zero ι.symm).2 (η h).ne_zero
    rw [inv_zpow', neg_neg, Units.val_inv_eq_inv_val, map_inv₀, mul_mul_mul_comm, ← zpow_add₀ h1, neg_add_cancel,
      zpow_zero, one_mul, mul_inv_cancel₀ h2]
  rw [hE, one_mul]

end grp

theorem exK (B : Basic) {F L : Fld} (hF : IsCMNumberField₂ F) (hL : IsFiniteOverRat L) (hFL : F ≤ L) (hmv : ∀ s, Moves s L L)
    {ρ : Rep p n} (hρ : IsRep F ρ) {r : ℕ} {d : Fin r → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal L) ρ σ)
    (hσ : ∀ i, IsRep L (σ i) ∧ StrIrr L (σ i))
    (hinj : ∀ a b, d a = d b → (∀ g ∈ Gal L, trc (σ a) g = trc (σ b) g) → a = b)
    {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter F η) (polarization_condition : ∀ a, PolTr L ι w η (σ a)) :
    ∃ K : Fld, IsCMNumberField₂ K ∧ F ≤ K ∧ K ≤ L ∧ IsFiniteOverRat K ∧ ∃ σ' : ∀ i, Rep p (d i), IsSum (Gal K) ρ σ' ∧
      ∀ i, IsRep K (σ' i) ∧ StrIrr K (σ' i) := by
  obtain ⟨hnf, hcm⟩ := hF
  have hN : Nice F := ⟨hnf, Or.inr hcm⟩
  have hFd := AlmostEverywhereUntwisting.nice_fin hN
  have hle : Gal L ≤ Gal F := (B.gal.1 F L).1.2 hFL
  obtain ⟨e, he⟩ := hsum
  have hLU := gal_le_summandTraceStabilizer hle hmv (fun i => (hσ i).1)
  have hopen : IsOpen ((summandTraceStabilizer F L σ hmv : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := Subgroup.isOpen_mono hLU (B.gal.2.1 L hL).1
  obtain ⟨K, hK, hKU⟩ := B.gal.2.2.1 _ hopen
  have hKF : Gal K ≤ Gal F := hKU ▸ fun s hs => hs.1
  have hFK : F ≤ K := (B.gal.1 F K).1.1 hKF
  have hKL : K ≤ L := (B.gal.1 K L).1.1 (hKU ▸ hLU)
  have hirr : ∀ i, Irr L (σ i) := fun i => (hσ i).2 L le_rfl hL
  have h0 : ∀ g ∈ Gal K, ∀ a b, a ≠ b → blockM e ρ g a b = 0 := fun g hg a b hab => by
    rw [hKU] at hg
    exact offDiag e hρ hle hmv he hirr hinj hg.1 hg.2 hab
  have hsum' : ∀ g ∈ Gal K, ∀ v b, e ((ρ g).val *ᵥ v) b = (diagonalBlockRep e ρ b g).val *ᵥ e v b :=
    fun g hg v b => sig_sum e hρ (hKF hg) (h0 g hg) v b
  have hρK := SummandTraceInjectivity.rep_mono hρ hKF
  have hCK : IsCMNumberField₂ K := (B.cm.2.2.2.2 K hK).2.2.1.2
    ⟨(B.cm.2.2.2.2 K hK).1.2 (fun c c' hc hc' => hKU ▸ cc_fix B hN hη hle hmv polarization_condition hc hc'),
      fun c hc hcK => ((B.cm.2.2.2.2 F hFd).2.2.1.1 ⟨hnf, hcm⟩).2 c hc (hKF hcK)⟩
  refine ⟨K, hCK, hFK, hKL, hK, diagonalBlockRep e ρ, ⟨e, hsum'⟩, fun i => ⟨DirectSumDecomposition₂.sum_rep e hsum' hρK i, ?_⟩⟩
  intro L' hKL' hL' V hV
  have hst : Stab (L' ⊔ L) (σ i) V := by
    intro g hg v hv
    have hg' : g ∈ Gal L' ⊓ Gal L := by rw [← (B.gal.1 L' L).2.1]; exact hg
    obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg'
    have hgK : g ∈ Gal K := (B.gal.1 K L).1.2 hKL hg2
    rw [← sig_eq e he hρ (hKF hgK) hg2 (h0 g hgK) i]
    exact hV g hg1 v hv
  exact (hσ i).2 (L' ⊔ L) le_sup_right ((B.gal.1 L' L).2.2.1 hL' hL) V hst

end SummandStabiliserField
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
open RegularReciprocity RegularReciprocity.St DworkFamily.St
namespace NonPolarizableAndCovers
namespace SummandWeightSum

variable {p n : ℕ} [Fact p.Prime]

theorem wtSum (H : Hodge) {k : Fld} (hk : IsFiniteOverRat k) {μ : HTw p} {ρ : Rep p n} (hg : Geo .dR k μ ρ) {r : ℕ}
    {d : Fin r → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ) :
    ∃ ν : Fin r → HTw p, (∀ i, Geo .dR k (ν i) (σ i)) ∧ ∀ j, ∑ i, ν i j = μ j := by
  obtain ⟨ν, hν⟩ := H.subD p n k (Fin r) d μ ρ σ hk hsum hg
  have e := (H.uniq p n .dR .dR k _ _ ρ hk (H.sum p n .dR k (Fin r) d ν ρ σ hk hsum hν) hg).1
  exact ⟨ν, hν, fun j => congrFun e j⟩

end SummandWeightSum

theorem exactWeightsAuxiliary_holds : ExactWeightsAuxiliary := by
  intro B H hP2 p _ n F ι w η μ ρ hF hs hgeo hsep hη polarization_condition hpur
  obtain ⟨hnf, hcm⟩ := hF
  have hN : Nice F := ⟨hnf, Or.inr hcm⟩
  have hFd := AlmostEverywhereUntwisting.nice_fin hN
  have hρ := hgeo.rep
  obtain ⟨L, r, d, σ, hL, hFL, hmv, hsum, hσ⟩ := MaximalDecomposition.exMax B hFd hρ hs
  have hσL : ∀ i, 0 < d i ∧ IsRep L (σ i) ∧ Irr L (σ i) := fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2 L le_rfl hL⟩
  obtain ⟨ν, hν, hsu⟩ := SummandWeightSum.wtSum H hL (H.res p n .dR F L μ ρ hL hFL hgeo) hsum
  have hpurL := PureSummands.frobenius_purity_of_finite_extension B hFd hL hFL hρ hgeo.unr hpur
  have hpolL : ∀ a, PolTr L ι w η (σ a) := fun a =>
    SummandTraceInjectivity.summand_polarised B H hP2 hN hL hFL (fun c _ => hmv c) hη hρ polarization_condition hsep hpurL hsum hσL hν hsu a
  have hinj : ∀ a b, d a = d b → (∀ g ∈ Gal L, trc (σ a) g = trc (σ b) g) → a = b := fun a b hd htr =>
    SummandTraceInjectivity.eq_of_summand_trace_eq B H hL (fun j => (hsep j).1) hσL hν hsu hd htr
  obtain ⟨K, hCK, hFK, -, hK, σ', hsum', hσ'⟩ :=
    SummandStabiliserField.exK B ⟨hnf, hcm⟩ hL hFL hmv hρ hsum (fun i => ⟨(hσ i).2.1, (hσ i).2.2⟩) hinj hη hpolL
  refine ⟨K, r, d, σ', hCK, hFK, hsum', fun i => ⟨(hσ i).1, (hσ' i).1, (hσ' i).2, ?_⟩⟩
  obtain ⟨hnfK, hcmK⟩ := hCK
  have hNK : Nice K := ⟨hnfK, Or.inr hcmK⟩
  obtain ⟨ν', hν', hsu'⟩ := SummandWeightSum.wtSum H hK (H.res p n .dR F K μ ρ hK hFK hgeo) hsum'
  have hσK : ∀ i, 0 < d i ∧ IsRep K (σ' i) ∧ Irr K (σ' i) := fun i =>
    ⟨(hσ i).1, (hσ' i).1, (hσ' i).2 K le_rfl hK⟩
  exact SummandTraceInjectivity.summand_polarised B H hP2 hN hK hFK (fun c hc => AlmostEverywhereUntwisting.cc_moves B hNK hc) hη hρ polarization_condition hsep
    (PureSummands.frobenius_purity_of_finite_extension B hFd hK hFK hρ hgeo.unr hpur) hsum' hσK hν' hsu' i

end NonPolarizableAndCovers
end
end
