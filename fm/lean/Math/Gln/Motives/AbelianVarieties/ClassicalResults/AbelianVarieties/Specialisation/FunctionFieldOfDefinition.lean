import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.SpreadingOutLemmas

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange)
open VersalFamily (AV sp)
open Spread

namespace Spread

theorem in_sp_comp_iff {X : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ X) (V : X.Opens) : AppellHumbert₂.In (sp σ ≫ x) V ↔ AppellHumbert₂.In x V := by
  refine ⟨fun h p hp => ?_, fun h p _ => h (Set.mem_univ (sp σ p))⟩
  have : (sp σ) p ∈ x ⁻¹ᵁ V := h hp
  rwa [Subsingleton.elim ((sp σ) p) p] at this

theorem val_ι {X : Scheme.{0}} (U : X.Opens) (s : Γ(X, U)) (x : Spec (.of ℂ) ⟶ U.toScheme) :
    AppellHumbert₂.val (x ≫ U.ι) U s = (Scheme.ΓSpecIso (.of ℂ)).hom (x.appTop (U.ι.appLE U ⊤ U.ι_preimage_self.ge s)) := by
  have h : AppellHumbert₂.In (x ≫ U.ι) U := fun p _ => (x p).2
  refine (dif_pos h).trans (congrArg _ ?_)
  rw [← Scheme.Hom.appLE_comp_appLE x U.ι U ⊤ ⊤ U.ι_preimage_self.ge le_top, CommRingCat.comp_apply]
  exact congrArg (fun k : Γ(U.toScheme, ⊤) ⟶ _ => k _) (Scheme.Hom.appLE_eq_app x (U := ⊤))

theorem exists_lift {X : Scheme.{0}} {U : X.Opens} {x : Spec (.of ℂ) ⟶ X} (h : AppellHumbert₂.In x U) :
    ∃ x' : Spec (.of ℂ) ⟶ U.toScheme, x' ≫ U.ι = x :=
  ⟨IsOpenImmersion.lift U.ι x (by rw [Scheme.Opens.range_ι]; rintro _ ⟨p, rfl⟩; exact h (Set.mem_univ p)), IsOpenImmersion.lift_fac _ _ _⟩

theorem exists_val {S : Type} [CommRing S] {f : S →+* ℂ} (hf : Gen f) {X Y : Scheme.{0}} {x : X ⟶ Spec (.of S)} [QuasiSeparated x]
    {b : Y ⟶ Spec (.of ℂ)} {pr : Y ⟶ X} (h : IsPullback pr b x (sp f)) (U : Y.Opens) (hU : IsCompact (U : Set Y)) (s : Γ(Y, U)) :
    ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ), ∀ y z : Spec (.of ℂ) ⟶ Y, y ≫ b = 𝟙 _ → z ≫ b = 𝟙 _ → z ≫ pr = sp (σ : ℂ →+* ℂ) ≫ y ≫ pr →
      (AppellHumbert₂.In z U ↔ AppellHumbert₂.In y U) ∧ AppellHumbert₂.val z U s = σ (AppellHumbert₂.val y U s) := by
  let _ := f.toAlgebra
  obtain ⟨T, q, V, hT, q1, q2, hV, rfl⟩ := exists_open (S := S) h U hU
  have hq := isPullback_stage (f := f) (RingHom.ext fun _ => rfl) h q1 q2
  have hp : IsPullback (q ∣_ V) ((q ⁻¹ᵁ V).ι ≫ b) (V.ι ≫ pullback.snd _ _) (sp (algebraMap T ℂ)) :=
    (isPullback_morphismRestrict q V).paste_vert hq
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.1 hV
  obtain ⟨T', r, t, hT', r1, r2, ht⟩ := exists_section hp ((q ⁻¹ᵁ V).ι.appLE _ ⊤ (q ⁻¹ᵁ V).ι_preimage_self.ge s)
  obtain ⟨d, hd⟩ := Gen.fg (S := T) (Gen.fg (S := S) hf T hT) T' hT'
  refine ⟨d, fun σ hσ y z hy hz e => ?_⟩
  have h1 := conj_stage q1 q2 (σ := (σ : ℂ →+* ℂ)) (fun t => hd σ hσ (algebraMap T T' t)) hy hz e
  have hi : AppellHumbert₂.In z (q ⁻¹ᵁ V) ↔ AppellHumbert₂.In y (q ⁻¹ᵁ V) := by
    change AppellHumbert₂.In (z ≫ q) V ↔ AppellHumbert₂.In (y ≫ q) V
    rw [h1, in_sp_comp_iff]
  refine ⟨hi, ?_⟩
  by_cases hy' : AppellHumbert₂.In y (q ⁻¹ᵁ V)
  · obtain ⟨z, rfl⟩ := exists_lift (hi.2 hy')
    obtain ⟨y, rfl⟩ := exists_lift hy'
    rw [Category.assoc] at hy hz
    have h2 : z ≫ q ∣_ V = sp (σ : ℂ →+* ℂ) ≫ y ≫ q ∣_ V := by
      rw [← cancel_mono V.ι]
      simpa only [Category.assoc, morphismRestrict_ι] using h1
    have h3 := conj_stage r1 r2 (σ := (σ : ℂ →+* ℂ)) (hd σ hσ) hy hz h2
    rw [val_ι, val_ι, ht]
    have h4 : r.appTop ≫ z.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom =
        r.appTop ≫ y.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom ≫ CommRingCat.ofHom (σ : ℂ →+* ℂ) := by
      rw [← Scheme.ΓSpecIso_naturality, ← Scheme.Hom.comp_appTop_assoc, h3, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      simp only [Category.assoc]
    exact congrArg (fun k => k t) h4
  · rw [show AppellHumbert₂.val y _ s = 0 from dif_neg hy', show AppellHumbert₂.val z _ s = 0 from dif_neg (mt hi.1 hy'), map_zero]

end Spread

theorem stVal : StVal := by
  intro Y M U s
  have : IsLocallyNoetherian Y.X.left := LocallyOfFiniteType.isLocallyNoetherian Y.X.hom
  have : CompactSpace Y.X.left := QuasiCompact.compactSpace_of_compactSpace Y.X.hom
  have : IsNoetherian Y.X.left := {}
  obtain ⟨c, hc⟩ := exists_val M.gen M.base.isPullback U (TopologicalSpace.NoetherianSpace.isCompact _) s
  exact ⟨c, fun σ hσ x y h => hc σ hσ _ _ (pt_w x) (pt_w y) h⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
