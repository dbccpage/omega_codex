import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianKernelClosedSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianTorsionFiniteEtaleSubscheme

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace GoodLocusOpen

theorem exists_opens {P S Z W : Scheme.{0}} (p : P ⟶ S) [IsFinite p] (q : P ⟶ Z) (j : W ⟶ Z) [IsOpenImmersion j] :
    ∃ V : S.Opens, ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : Spec (.of k) ⟶ S),
      ⊤ ≤ φ ⁻¹ᵁ V ↔ ∀ t : Spec (.of k) ⟶ P, t ≫ p = φ → ∃ s, s ≫ j = t ≫ q := by
  have hC : IsClosed (q ⁻¹' Set.range j)ᶜ := (j.isOpenEmbedding.isOpen_range.preimage q.continuous).isClosed_compl
  refine ⟨⟨(p '' (q ⁻¹' Set.range j)ᶜ)ᶜ, (p.isClosedMap _ hC).isOpen_compl⟩, fun k _ _ φ => ⟨fun h t ht => ?_, fun h x _ => ?_⟩⟩
  · have hr : Set.range (t ≫ q) ⊆ Set.range j := by
      rintro _ ⟨x, rfl⟩
      by_contra hx
      refine h (Set.mem_univ x) ⟨t x, ?_, ?_⟩
      · simpa using hx
      · rw [← ht, Scheme.Hom.comp_apply]
    exact ⟨IsOpenImmersion.lift j (t ≫ q) hr, IsOpenImmersion.lift_fac _ _ _⟩
  · rintro ⟨c, hc, hx⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := φ) c x hx
    have : IsAffine (pullback p φ) := isAffine_of_isAffineHom (pullback.snd p φ)
    obtain ⟨z', hz', hcl⟩ := (hC.preimage (pullback.fst p φ).continuous).exists_closed_singleton ⟨z, by rwa [Set.mem_preimage, hz]⟩
    obtain ⟨s, hs⟩ := h (pointOfClosedPoint (pullback.snd p φ) z' hcl ≫ pullback.fst p φ)
      (by rw [Category.assoc, pullback.condition, pointOfClosedPoint_comp_assoc])
    refine hz' ⟨s x, ?_⟩
    rw [← Scheme.Hom.comp_apply, hs, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, pointOfClosedPoint_apply]

theorem nsmul_eq_one_of_dvd {S : Type} [CommRing S] {A T : Scheme.{0}} {f : A ⟶ Spec (.of S)} (L : RelativeGroupLaw S f)
    (t : T ⟶ Spec (.of S)) (y : SchemeHomOver t f) {m n : ℕ} (hmn : m ∣ n) (h : L.nsmul t m y = L.one t) :
    L.nsmul t n y = L.one t := by
  let := L.pointGroup t
  have key : ∀ r : ℕ, L.nsmul t r y = y ^ r := fun r => by
    induction r with
    | zero => rw [L.nsmul_zero, pow_zero]; rfl
    | succ r ih => rw [L.nsmul_succ, ih, pow_succ]; rfl
  obtain ⟨c, rfl⟩ := hmn
  rw [key] at h ⊢
  rw [pow_mul, h]
  exact one_pow c

end GoodLocusOpen

open GoodLocusOpen in
theorem opn (hT : LType) : GoodLocusOpen₂ := by
  intro g N d S _ _ X hN hu hd
  obtain ⟨K, κ, hκ, hK⟩ :=
    X.bundle.exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing X.L X.pol X.pol_isInvertible
  obtain ⟨B, _, _, _, _, z, hz, _, hB⟩ :=
    AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit X.L X.comm X.bundle g X.dim_fibre
      (d ^ (2 * g) * d) (by positivity) (by rw [← pow_succ, Nat.cast_pow]; exact hu.pow _)
  obtain ⟨C, _, _, _, _, w, hw, _, hC⟩ :=
    AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit X.L X.comm X.bundle g X.dim_fibre d hd hu
  obtain ⟨j, hj⟩ : ∃ j, j ≫ z = w := (hB _ _ ⟨w, rfl⟩).1
    (nsmul_eq_one_of_dvd X.L _ _ (dvd_mul_left _ _) ((hC _ _ ⟨w, rfl⟩).2 ⟨𝟙 _, Category.id_comp _⟩))
  have : Etale (z ≫ X.f) := by
    rw [hz, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 inferInstance
  have : Etale (j ≫ z ≫ X.f) := by
    rw [← Category.assoc, hj, hw, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 inferInstance
  have : Etale j := Etale.of_comp j (z ≫ X.f)
  have : Mono j := mono_of_mono_fac hj
  have : IsOpenImmersion j := IsOpenImmersion.of_flat_of_mono j
  have : IsFinite (z ≫ X.f) := by
    rw [hz, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  obtain ⟨V, hV⟩ := exists_opens (pullback.snd κ z ≫ z ≫ X.f) (pullback.snd κ z) j
  refine ⟨V, fun k _ _ φ => (hV k (sp φ)).trans ⟨fun h y hy => ?_, fun h t ht => ?_⟩⟩
  · have hk : (d : k) ≠ 0 := by simpa using (hu.map φ).ne_zero
    obtain ⟨a, ha⟩ := (hK k _ y).2 hy
    obtain ⟨b, hb⟩ := (hB _ _ y).1 (nsmul_eq_one_of_dvd X.L _ _ (dvd_mul_right _ _) ((hT g N d S k X φ hN hk).1 y hy))
    obtain ⟨s, hs⟩ := h (pullback.lift a b (ha.trans hb.symm)) (by rw [pullback.lift_snd_assoc, ← Category.assoc, hb, y.2])
    exact (hC _ _ y).2 ⟨s, by rw [← hj, ← Category.assoc, hs, pullback.lift_snd, hb]⟩
  · let y : SchemeHomOver (sp φ) X.f := ⟨t ≫ pullback.snd κ z ≫ z, by simpa only [Category.assoc] using ht⟩
    obtain ⟨s, hs⟩ := (hC _ _ y).1 (h y ((hK k _ y).1 ⟨t ≫ pullback.fst κ z, by rw [Category.assoc, pullback.condition]⟩))
    exact ⟨s, by rw [← cancel_mono z, Category.assoc, hj, hs, Category.assoc]⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
