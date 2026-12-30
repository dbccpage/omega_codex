import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Mathlib
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.AlgebraicGeometry.Restrict
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IdealCutOutCondition
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Md
theorem ideal_eq {T : Type} [CommRing T] {I J : Ideal T}
    (h : ∀ (A : Type) [CommRing A] (σ : T →+* A), I ≤ RingHom.ker σ ↔ J ≤ RingHom.ker σ) : I = J := by
  have h1 := (h (T ⧸ J) (Ideal.Quotient.mk J)).2 (by rw [Ideal.mk_ker])
  have h2 := (h (T ⧸ I) (Ideal.Quotient.mk I)).1 (by rw [Ideal.mk_ker])
  rw [Ideal.mk_ker] at h1 h2
  exact le_antisymm h1 h2
theorem fr_eq {Z : SmallScheme₄} (U : Z.affineOpens) : fr U = U.2.fromSpec := IsAffineOpen.isoSpec_inv_ι _
theorem ex_chart {Z : SmallScheme₄} (I : Z.IdealSheafData) (U : Z.affineOpens) :
    ∃ f : Sp (Γ(Z, U) ⧸ I.ideal U) ⟶ I.subscheme, IsOpenImmersion f ∧
      (∀ q, I.subschemeι.base q ∈ U.1 → q ∈ Set.range f.base) ∧
      f ≫ I.subschemeι = spm (Ideal.Quotient.mk (I.ideal U)) ≫ fr U := by
  have hop : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.map_prop U
  refine ⟨I.subschemeCover.f U, hop, fun q hq => ?_, (I.subschemeCover_map_subschemeι U).trans ?_⟩
  · have e := I.opensRange_subschemeCover_map U
    have : q ∈ (I.subschemeCover.f U).opensRange := by rw [e]; exact hq
    exact this
  · rw [I.glueDataObjι_ι, fr_eq]
theorem lift_iff {Z : SmallScheme₄} (I : Z.IdealSheafData) (U : Z.affineOpens) {C : Type} [CommRing C] (ρ : AffineOpenSections U →+* C) :
    (∃ y : Sp C ⟶ I.subscheme, y ≫ I.subschemeι = spm ρ ≫ fr U) ↔ I.ideal U ≤ RingHom.ker ρ := by
  obtain ⟨f, hop, he, hc⟩ := ex_chart I U
  constructor
  · rintro ⟨y, hy⟩
    have hr : Set.range y.base ⊆ Set.range f.base := by
      rintro _ ⟨q, rfl⟩
      refine he _ ?_
      show (y ≫ I.subschemeι).base q ∈ U.1
      rw [hy, fr_eq, Scheme.Hom.comp_apply]
      have h := Set.mem_range_self (f := U.2.fromSpec.base) ((spm ρ).base q)
      rw [U.2.range_fromSpec] at h
      exact h
    obtain ⟨ρ', hρ'⟩ := exists_specMap_eq (IsOpenImmersion.lift f y hr)
    have h1 : spm ρ' ≫ f = y := by rw [hρ']; exact IsOpenImmersion.lift_fac _ _ _
    have h2 : spm ρ ≫ fr U = spm (ρ'.comp (Ideal.Quotient.mk (I.ideal U))) ≫ fr U := by
      rw [← hy, ← h1, Category.assoc, hc, specMap_ringHom_comp₂, Category.assoc]
    have h3 : ρ = ρ'.comp (Ideal.Quotient.mk (I.ideal U)) := eq_of_specMap_eq₄ ((cancel_mono (fr U)).1 h2)
    intro a ha
    have h4 : ρ a = ρ' (Ideal.Quotient.mk (I.ideal U) a) := by rw [h3]; rfl
    show ρ a = 0
    rw [h4, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  · intro h
    refine ⟨spm (Ideal.Quotient.lift (I.ideal U) ρ fun a ha => h ha) ≫ f, ?_⟩
    rw [Category.assoc, hc, ← Category.assoc, ← specMap_ringHom_comp₂]
    congr 2
variable {Z : SmallScheme₄} [IsLocallyNoetherian Z] (Q : ∀ {T : Type} [CommRing T], (Sp T ⟶ Z) → Prop)
  (hQ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z), ∃ J : Ideal T,
    ∀ (A : Type) [CommRing A] (σ : T →+* A), Q (spm σ ≫ z) ↔ J ≤ RingHom.ker σ)
include hQ
def ptIdeal {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) : Ideal T := (hQ z).choose
theorem iff_ptIdeal_le_ker {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) (A : Type) [CommRing A] (σ : T →+* A) :
    Q (spm σ ≫ z) ↔ ptIdeal Q hQ z ≤ RingHom.ker σ := (hQ z).choose_spec A σ
theorem ptIdeal_comp_eq_map {T T' : Type} [CommRing T] [IsNoetherianRing T] [CommRing T'] [IsNoetherianRing T'] (ψ : T →+* T')
    (z : Sp T ⟶ Z) : ptIdeal Q hQ (spm ψ ≫ z) = (ptIdeal Q hQ z).map ψ := ideal_eq fun A _ σ => by
  rw [← iff_ptIdeal_le_ker Q hQ (spm ψ ≫ z) A σ, ← Category.assoc, ← specMap_ringHom_comp₂, iff_ptIdeal_le_ker Q hQ z A, Ideal.map_le_iff_le_comap,
    RingHom.comap_ker]
theorem q_iff {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) : Q z ↔ ptIdeal Q hQ z = ⊥ := by
  have := iff_ptIdeal_le_ker Q hQ z T (RingHom.id T)
  rw [specMap_ringHom_id₆, Category.id_comp] at this
  rw [this, (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id, le_bot_iff]
theorem cutOut : ∃ (H : SmallScheme₄) (ι : H ⟶ Z), IsClosedImmersion ι ∧ ∀ {T : Type} [CommRing T] [IsNoetherianRing T]
    (z : Sp T ⟶ Z), (∃ y, y ≫ ι = z) ↔ Q z := by
  haveI hN : ∀ U : Z.affineOpens, IsNoetherianRing (AffineOpenSections U) := fun U => IsLocallyNoetherian.component_noetherian U
  have hmap : ∀ (U D : Z.affineOpens) (ρ : AffineOpenSections U →+* AffineOpenSections D), fr D = spm ρ ≫ fr U →
      (ptIdeal Q hQ (fr U)).map ρ = ptIdeal Q hQ (fr D) := fun U D ρ e => by rw [e, ptIdeal_comp_eq_map Q hQ ρ (fr U)]
  have he : ∀ (U : Z.affineOpens) (f : Γ(Z, U)), fr (Z.affineBasicOpen f) =
      spm (Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op).hom ≫ fr U := fun U f => by
    rw [fr_eq, fr_eq]
    exact (IsAffineOpen.map_fromSpec U.2 (Z.affineBasicOpen f).2 (homOfLE (Z.basicOpen_le f)).op).symm
  let I : Z.IdealSheafData := { ideal := fun U => ptIdeal Q hQ (T := AffineOpenSections U) (fr U),
                                map_ideal_basicOpen := fun U f => hmap U (Z.affineBasicOpen f) _ (he U f) }
  have hI : ∀ U : Z.affineOpens, (I.ideal U : Ideal (AffineOpenSections U)) = ptIdeal Q hQ (fr U) := fun _ => rfl
  refine ⟨I.subscheme, I.subschemeι, inferInstance, fun {T _ _} z => ?_⟩
  have hN' : IsLocallyNoetherian (Sp T) := inferInstance
  have ch : ∀ (p : Sp T) (c : Ch z p ⊤) (ρ : AffineOpenSections c.U →+* c.C), spm ρ = c.s →
      (ptIdeal Q hQ (fr c.U)).map ρ = (ptIdeal Q hQ z).map c.φ ∧ IsNoetherianRing c.C := fun p c ρ hρ => by
    haveI : IsNoetherianRing c.C := UnitaryShimuraModels.Hf.noeth_of (spm c.φ)
    refine ⟨?_, inferInstance⟩
    rw [← ptIdeal_comp_eq_map, ← ptIdeal_comp_eq_map, hρ, c.w]
  constructor
  · rintro ⟨y, rfl⟩
    rw [q_iff Q hQ]
    refine (Submodule.eq_bot_iff _).2 fun t ht => ?_
    have h0 := affineChart_hom_ext (y ≫ I.subschemeι) ⊤ (fun _ => trivial)
      (m := spm (Polynomial.eval₂RingHom (Int.castRingHom T) t))
      (m' := spm (Polynomial.eval₂RingHom (Int.castRingHom T) 0)) fun p c => by
      obtain ⟨ρ, hρ⟩ := exists_specMap_eq c.s
      obtain ⟨e, -⟩ := ch p c ρ hρ
      have h1 : I.ideal c.U ≤ RingHom.ker ρ := (lift_iff I c.U ρ).1 ⟨spm c.φ ≫ y, by
        rw [Category.assoc, hρ, c.w]⟩
      have h2 : (ptIdeal Q hQ (y ≫ I.subschemeι)).map c.φ = ⊥ := by
        rw [← e, ← hI]; exact (Ideal.map_eq_bot_iff_le_ker _).2 h1
      have h3 : c.φ t = 0 := by
        have : c.φ t ∈ (ptIdeal Q hQ (y ≫ I.subschemeι)).map c.φ := Ideal.mem_map_of_mem _ ht
        rwa [h2] at this
      have h4 : c.φ.comp (Polynomial.eval₂RingHom (Int.castRingHom T) t) =
          c.φ.comp (Polynomial.eval₂RingHom (Int.castRingHom T) 0) :=
        Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [h3])
      rw [← specMap_ringHom_comp₂, ← specMap_ringHom_comp₂, h4]
    have h1 := congrArg (fun f : Polynomial ℤ →+* T => f Polynomial.X) (eq_of_specMap_eq₄ h0)
    simpa using h1
  · intro hz
    have hb := (q_iff Q hQ z).1 hz
    let c : ∀ p, Ch z p ⊤ := fun p => (Ch.ex z p ⊤ trivial).some
    have hm : ∀ p, ∃ m : Sp (c p).C ⟶ I.subscheme, m ≫ I.subschemeι = spm (c p).φ ≫ z := fun p => by
      obtain ⟨ρ, hρ⟩ := exists_specMap_eq (c p).s
      obtain ⟨e, -⟩ := ch p (c p) ρ hρ
      have h5 : ptIdeal Q hQ (fr (c p).U) ≤ RingHom.ker ρ :=
        (Ideal.map_eq_bot_iff_le_ker ρ).1 (e.trans (by rw [hb, Ideal.map_bot]))
      obtain ⟨y, hy⟩ := (lift_iff I (c p).U ρ).2 h5
      exact ⟨y, by rw [hy, hρ, (c p).w]⟩
    choose m hm using hm
    obtain ⟨n, hn⟩ := affineChart_exists_glue c m fun p q C _ α β h => by
      rw [← cancel_mono I.subschemeι, Category.assoc, Category.assoc, hm, hm, ← Category.assoc, h, Category.assoc]
    refine ⟨n, (cov c).hom_ext _ _ fun p => ?_⟩
    show spm (c p).φ ≫ n ≫ I.subschemeι = spm (c p).φ ≫ z
    rw [← Category.assoc, hn, hm]
end IwahoriModel.IdealCutOutCondition
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.NoetherianPointIdeal
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Md _root_.IwahoriModel.IdealCutOutCondition
theorem ideal_ext_noetherian_ker {T : Type} [CommRing T] [IsNoetherianRing T] {I J : Ideal T}
    (h : ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (σ : T →+* A), I ≤ RingHom.ker σ ↔ J ≤ RingHom.ker σ) : I = J := by
  have h1 := (h (T ⧸ J) (Ideal.Quotient.mk J)).2 (by rw [Ideal.mk_ker])
  have h2 := (h (T ⧸ I) (Ideal.Quotient.mk I)).1 (by rw [Ideal.mk_ker])
  rw [Ideal.mk_ker] at h1 h2
  exact le_antisymm h1 h2
variable {Z : SmallScheme₄} [IsLocallyNoetherian Z] (Q : ∀ {T : Type} [CommRing T], (Sp T ⟶ Z) → Prop)
  (hQ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z), ∃ J : Ideal T,
    ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (σ : T →+* A), Q (spm σ ≫ z) ↔ J ≤ RingHom.ker σ)
include hQ
def pointCutOutIdeal {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) : Ideal T := (hQ z).choose
theorem iff_pointCutOutIdeal_le_ker {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) (A : Type) [CommRing A] [IsNoetherianRing A]
    (σ : T →+* A) :
    Q (spm σ ≫ z) ↔ pointCutOutIdeal Q hQ z ≤ RingHom.ker σ := (hQ z).choose_spec A σ
theorem pointCutOutIdeal_comp_eq_map {T T' : Type} [CommRing T] [IsNoetherianRing T] [CommRing T'] [IsNoetherianRing T'] (ψ : T →+* T')
    (z : Sp T ⟶ Z) : pointCutOutIdeal Q hQ (spm ψ ≫ z) = (pointCutOutIdeal Q hQ z).map ψ := ideal_ext_noetherian_ker fun A _ _ σ => by
  rw [← iff_pointCutOutIdeal_le_ker Q hQ (spm ψ ≫ z) A σ, ← Category.assoc, ← specMap_ringHom_comp₂, iff_pointCutOutIdeal_le_ker Q hQ z A, Ideal.map_le_iff_le_comap,
    RingHom.comap_ker]
theorem q_iff {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) : Q z ↔ pointCutOutIdeal Q hQ z = ⊥ := by
  have := iff_pointCutOutIdeal_le_ker Q hQ z T (RingHom.id T)
  rw [specMap_ringHom_id₆, Category.id_comp] at this
  rw [this, (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id, le_bot_iff]
theorem cutOutN : ∃ (H : SmallScheme₄) (ι : H ⟶ Z), IsClosedImmersion ι ∧ ∀ {T : Type} [CommRing T] [IsNoetherianRing T]
    (z : Sp T ⟶ Z), (∃ y, y ≫ ι = z) ↔ Q z := by
  haveI hN : ∀ U : Z.affineOpens, IsNoetherianRing (AffineOpenSections U) := fun U => IsLocallyNoetherian.component_noetherian U
  have hmap : ∀ (U D : Z.affineOpens) (ρ : AffineOpenSections U →+* AffineOpenSections D), fr D = spm ρ ≫ fr U →
      (pointCutOutIdeal Q hQ (fr U)).map ρ = pointCutOutIdeal Q hQ (fr D) := fun U D ρ e => by rw [e, pointCutOutIdeal_comp_eq_map Q hQ ρ (fr U)]
  have he : ∀ (U : Z.affineOpens) (f : Γ(Z, U)), fr (Z.affineBasicOpen f) =
      spm (Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op).hom ≫ fr U := fun U f => by
    rw [fr_eq, fr_eq]
    exact (IsAffineOpen.map_fromSpec U.2 (Z.affineBasicOpen f).2 (homOfLE (Z.basicOpen_le f)).op).symm
  let I : Z.IdealSheafData := { ideal := fun U => pointCutOutIdeal Q hQ (T := AffineOpenSections U) (fr U),
                                map_ideal_basicOpen := fun U f => hmap U (Z.affineBasicOpen f) _ (he U f) }
  have hI : ∀ U : Z.affineOpens, (I.ideal U : Ideal (AffineOpenSections U)) = pointCutOutIdeal Q hQ (fr U) := fun _ => rfl
  refine ⟨I.subscheme, I.subschemeι, inferInstance, fun {T _ _} z => ?_⟩
  have hN' : IsLocallyNoetherian (Sp T) := inferInstance
  have ch : ∀ (p : Sp T) (c : Ch z p ⊤) (ρ : AffineOpenSections c.U →+* c.C), spm ρ = c.s →
      (pointCutOutIdeal Q hQ (fr c.U)).map ρ = (pointCutOutIdeal Q hQ z).map c.φ ∧ IsNoetherianRing c.C := fun p c ρ hρ => by
    haveI : IsNoetherianRing c.C := UnitaryShimuraModels.Hf.noeth_of (spm c.φ)
    refine ⟨?_, inferInstance⟩
    rw [← pointCutOutIdeal_comp_eq_map, ← pointCutOutIdeal_comp_eq_map, hρ, c.w]
  constructor
  · rintro ⟨y, rfl⟩
    rw [q_iff Q hQ]
    refine (Submodule.eq_bot_iff _).2 fun t ht => ?_
    have h0 := affineChart_hom_ext (y ≫ I.subschemeι) ⊤ (fun _ => trivial)
      (m := spm (Polynomial.eval₂RingHom (Int.castRingHom T) t))
      (m' := spm (Polynomial.eval₂RingHom (Int.castRingHom T) 0)) fun p c => by
      obtain ⟨ρ, hρ⟩ := exists_specMap_eq c.s
      obtain ⟨e, -⟩ := ch p c ρ hρ
      have h1 : I.ideal c.U ≤ RingHom.ker ρ := (lift_iff I c.U ρ).1 ⟨spm c.φ ≫ y, by
        rw [Category.assoc, hρ, c.w]⟩
      have h2 : (pointCutOutIdeal Q hQ (y ≫ I.subschemeι)).map c.φ = ⊥ := by
        rw [← e, ← hI]; exact (Ideal.map_eq_bot_iff_le_ker _).2 h1
      have h3 : c.φ t = 0 := by
        have : c.φ t ∈ (pointCutOutIdeal Q hQ (y ≫ I.subschemeι)).map c.φ := Ideal.mem_map_of_mem _ ht
        rwa [h2] at this
      have h4 : c.φ.comp (Polynomial.eval₂RingHom (Int.castRingHom T) t) =
          c.φ.comp (Polynomial.eval₂RingHom (Int.castRingHom T) 0) :=
        Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [h3])
      rw [← specMap_ringHom_comp₂, ← specMap_ringHom_comp₂, h4]
    have h1 := congrArg (fun f : Polynomial ℤ →+* T => f Polynomial.X) (eq_of_specMap_eq₄ h0)
    simpa using h1
  · intro hz
    have hb := (q_iff Q hQ z).1 hz
    let c : ∀ p, Ch z p ⊤ := fun p => (Ch.ex z p ⊤ trivial).some
    have hm : ∀ p, ∃ m : Sp (c p).C ⟶ I.subscheme, m ≫ I.subschemeι = spm (c p).φ ≫ z := fun p => by
      obtain ⟨ρ, hρ⟩ := exists_specMap_eq (c p).s
      obtain ⟨e, -⟩ := ch p (c p) ρ hρ
      have h5 : pointCutOutIdeal Q hQ (fr (c p).U) ≤ RingHom.ker ρ :=
        (Ideal.map_eq_bot_iff_le_ker ρ).1 (e.trans (by rw [hb, Ideal.map_bot]))
      obtain ⟨y, hy⟩ := (lift_iff I (c p).U ρ).2 h5
      exact ⟨y, by rw [hy, hρ, (c p).w]⟩
    choose m hm using hm
    obtain ⟨n, hn⟩ := affineChart_exists_glue c m fun p q C _ α β h => by
      rw [← cancel_mono I.subschemeι, Category.assoc, Category.assoc, hm, hm, ← Category.assoc, h, Category.assoc]
    refine ⟨n, (cov c).hom_ext _ _ fun p => ?_⟩
    show spm (c p).φ ≫ n ≫ I.subschemeι = spm (c p).φ ≫ z
    rw [← Category.assoc, hn, hm]
end IwahoriModel.IsogenyCorrespondence.NoetherianPointIdeal
end
end
section
set_option linter.unusedSectionVars false
open IsLocalRing NumberField
noncomputable section
namespace UnitaryVanishing.ValuationSubringNumberFieldDvr

theorem mem_valuationSubring_of_isIntegral₂ {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) (x : Ω) (hx : IsIntegral ℤ x) : x ∈ 𝒪 := by
  have : IsIntegral 𝒪 x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  rw [← hy]
  exact y.2

theorem exists_dvr_inter_numberField {Ω : Type} [Field Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (K : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K] (ϖ : 𝒪) (h0 : ϖ ≠ 0) (h1 : ϖ ∈ maximalIdeal 𝒪) (h2 : (ϖ : Ω) ∈ K) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T) (ρ : T →+* 𝒪),
      IsLocalHom ρ ∧ Function.Injective ρ ∧ ∀ x : 𝒪, (x : Ω) ∈ K → x ∈ ρ.range := by
  have : NumberField K := ⟨⟩
  let ι : 𝓞 K →+* Ω := (K.val : K →+* Ω).comp (algebraMap (𝓞 K) K)
  have hι : ∀ a, ι a ∈ 𝒪 := fun a =>
    mem_valuationSubring_of_isIntegral₂ 𝒪 _ ((NumberField.RingOfIntegers.isIntegral_coe a).map (K.val : K →+* Ω).toIntAlgHom)
  let ρK : 𝓞 K →+* 𝒪 := ι.codRestrict 𝒪 hι
  have hρK : ∀ a, ((ρK a : 𝒪) : Ω) = (a : K) := fun _ => rfl
  have hinjK : Function.Injective ρK := fun a b h => by
    have : ((a : K) : Ω) = ((b : K) : Ω) := by rw [← hρK, ← hρK, h]
    exact RingOfIntegers.coe_injective (Subtype.ext this)
  let P : Ideal (𝓞 K) := (maximalIdeal 𝒪).comap ρK
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (⟨ϖ, h2⟩ : K)
  have hs0 : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have has : ρK a = ϖ * ρK s := by
    apply Subtype.ext
    have := congrArg (fun k : K => (k : Ω)) hs
    simp only [IntermediateField.coe_mul] at this
    rw [hρK, MulMemClass.coe_mul, hρK]
    exact this.symm
  have hne : P ≠ ⊥ := fun h => by
    have ha : a ∈ P := by
      show ρK a ∈ maximalIdeal 𝒪
      rw [has]
      exact Ideal.mul_mem_right _ _ h1
    rw [h, Ideal.mem_bot] at ha
    rw [ha, map_zero] at has
    exact (mul_ne_zero h0 ((map_ne_zero_iff ρK hinjK).2 hs0)) has.symm
  let T := Localization.AtPrime P
  have hd : IsDomain T := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have hv : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hne T
  have hu : ∀ y : P.primeCompl, IsUnit (ρK y) := fun y => by
    by_contra hy
    exact y.2 (show ρK y ∈ maximalIdeal 𝒪 from hy)
  let r₀ : T →+* 𝒪 := IsLocalization.lift hu
  have hr' : ∀ b, r₀ (algebraMap (𝓞 K) T b) = ρK b := fun b => IsLocalization.lift_eq hu b
  have key : ∀ x : T, ∃ (b : 𝓞 K) (t : P.primeCompl), x * algebraMap (𝓞 K) T t = algebraMap (𝓞 K) T b :=
    fun x => by
      obtain ⟨⟨b, t⟩, h⟩ := IsLocalization.surj P.primeCompl x
      exact ⟨b, t, h⟩
  have hsu : ∀ t : P.primeCompl, IsUnit (algebraMap (𝓞 K) T t) := IsLocalization.map_units T
  have hloc : IsLocalHom r₀ := ⟨fun x hx => by
    obtain ⟨b, t, h⟩ := key x
    have e1 : r₀ x * ρK t = ρK b := by rw [← hr' b, ← h, map_mul, hr']
    have e2 : IsUnit (ρK b) := e1 ▸ hx.mul (hu t)
    have e3 : b ∈ P.primeCompl := fun h' => (show ρK b ∈ maximalIdeal 𝒪 from h') e2
    exact isUnit_of_mul_isUnit_left (h ▸ hsu ⟨b, e3⟩)⟩
  have hinj : Function.Injective r₀ := (injective_iff_map_eq_zero r₀).2 fun x hx => by
    obtain ⟨b, t, h⟩ := key x
    have e1 : ρK b = 0 := by rw [← hr' b, ← h, map_mul, hx, zero_mul]
    have e2 : b = 0 := hinjK (e1.trans (map_zero ρK).symm)
    rw [e2, map_zero] at h
    exact ((hsu t).mul_left_eq_zero).1 h
  refine ⟨T, inferInstance, hd, hv, r₀, hloc, hinj, fun x hx => ?_⟩
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (⟨x, hx⟩ : K)
  have ht0 : ρK t ≠ 0 := (map_ne_zero_iff ρK hinjK).2 (nonZeroDivisors.ne_zero t.2)
  have hbt : ρK b = x * ρK t := by
    apply Subtype.ext
    have := congrArg (fun k : K => (k : Ω)) ht
    simp only [IntermediateField.coe_mul] at this
    rw [hρK, MulMemClass.coe_mul, hρK]
    exact this.symm
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap (𝓞 K) T b) (algebraMap (𝓞 K) T t)
  · have e1 : ρK b * r₀ c = ρK t := by rw [← hr', ← hr', ← map_mul, hc]
    have e2 : x * r₀ c = 1 := by
      apply mul_right_cancel₀ ht0
      linear_combination e1 - r₀ c * hbt
    obtain ⟨u, rfl⟩ := isUnit_of_map_unit r₀ c ⟨⟨r₀ c, x, by rw [mul_comm]; exact e2, e2⟩, rfl⟩
    refine ⟨(u⁻¹ : Tˣ), ?_⟩
    have e3 : r₀ (u⁻¹ : Tˣ) * r₀ u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    linear_combination x * e3 - (r₀ (u⁻¹ : Tˣ)) * e2
  · have e1 : ρK t * r₀ c = ρK b := by rw [← hr', ← hr', ← map_mul, hc]
    refine ⟨c, mul_left_cancel₀ ht0 ?_⟩
    rw [e1, hbt, mul_comm]

end UnitaryVanishing.ValuationSubringNumberFieldDvr
end
end
section
set_option linter.unusedSectionVars false
open IsLocalRing
noncomputable section
namespace UnitaryVanishing.GenericFibreDensity
variable {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω)

theorem exists_pow_associated_pow_of_dvr {O₀ : Type} [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] {l : O₀}
    (hl : l ∈ maximalIdeal O₀) (hl0 : l ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ ∀ c : O₀, c ≠ 0 → ∃ n : ℕ, Associated (c ^ e) (l ^ n) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O₀
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hl0 hϖ
  have hlu : ¬ IsUnit l := (mem_maximalIdeal l).1 hl
  refine ⟨e, Nat.pos_of_ne_zero fun h => hlu ?_, fun c hc => ?_⟩
  · subst h; simpa using he.isUnit_iff.2 (by simp)
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc hϖ
  refine ⟨n, (hn.pow_pow (n := e)).trans ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact (he.pow_pow (n := n)).symm

theorem powInj {R : Type} [CommRing R] [IsDomain R] {l : R} (hl0 : l ≠ 0) (hlu : ¬ IsUnit l) {a b : ℕ}
    (h : Associated (l ^ a) (l ^ b)) : a = b :=
  le_antisymm ((pow_dvd_pow_iff hl0 hlu).1 h.dvd) ((pow_dvd_pow_iff hl0 hlu).1 h.symm.dvd)

theorem cancelL {R : Type} [CommRing R] [IsDomain R] {l x : R} (hl0 : l ≠ 0) (hlu : ¬ IsUnit l) {a b d : ℕ}
    (h : Associated (l ^ a * x ^ d) (l ^ b)) : a ≤ b ∧ Associated (x ^ d) (l ^ (b - a)) := by
  by_cases hab : a ≤ b
  · refine ⟨hab, ?_⟩
    have : l ^ b = l ^ a * l ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [this] at h
    exact Associated.of_mul_left h (Associated.refl _) (pow_ne_zero _ hl0)
  · exfalso
    push Not at hab
    have : l ^ a = l ^ b * l ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    rw [this, mul_assoc] at h
    have h2 : Associated (l ^ (a - b) * x ^ d) 1 :=
      Associated.of_mul_left (by simpa using h) (Associated.refl _) (pow_ne_zero _ hl0)
    have hu : IsUnit (l ^ (a - b) * x ^ d) := associated_one_iff_isUnit.1 h2
    exact hlu (isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self l (by omega)) _) hu)
end UnitaryVanishing.GenericFibreDensity

namespace UnitaryVanishing.GenericFibreDensity
variable {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω)

theorem exists_ne_valuation_eq_of_sum_eq_zero {ι : Type} [DecidableEq ι] (s : Finset ι) (T : ι → Ω) (hs : ∑ i ∈ s, T i = 0)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (h0 : T i₀ ≠ 0) (hmax : ∀ j ∈ s, 𝒪.valuation (T j) ≤ 𝒪.valuation (T i₀)) :
    ∃ j ∈ s, j ≠ i₀ ∧ 𝒪.valuation (T j) = 𝒪.valuation (T i₀) := by
  by_contra hc
  push Not at hc
  have := Valuation.map_sum_eq_of_lt 𝒪.valuation hi₀ (f := T) fun j hj => by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    exact lt_of_le_of_ne (hmax j hj.1) (hc j hj.1 hj.2)
  rw [hs, map_zero] at this
  exact h0 ((Valuation.zero_iff _).1 this.symm)

theorem assocOf {x y : 𝒪} (h : 𝒪.valuation (x : Ω) = 𝒪.valuation (y : Ω)) : Associated x y := by
  obtain ⟨u, hu⟩ := (𝒪.valuation_eq_iff _ _).1 h.symm
  refine ⟨u, Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, ← hu, mul_comm]

theorem exists_pow_associated_of_mul_pow_associated {R : Type} [CommRing R] [IsDomain R] {L x y z : R} (hL0 : L ≠ 0) (hLu : ¬ IsUnit L)
    {e ny nz i j : ℕ} (hij : i < j) (he : 0 < e) (hx : x ≠ 0) (hy : Associated (y ^ e) (L ^ ny))
    (hz : Associated (z ^ e) (L ^ nz)) (h : Associated (y * x ^ i) (z * x ^ j)) :
    ∃ m k : ℕ, 0 < m ∧ Associated (x ^ m) (L ^ k) := by
  have h1 := h.pow_pow (n := e)
  rw [mul_pow, mul_pow] at h1
  have h2 : Associated (L ^ nz * x ^ ((j - i) * e) * (x ^ i) ^ e) (L ^ ny * (x ^ i) ^ e) := by
    have hxj : (x ^ j) ^ e = x ^ ((j - i) * e) * (x ^ i) ^ e := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      rw [← add_mul, Nat.sub_add_cancel hij.le]
    have := ((hy.symm.mul_right ((x ^ i) ^ e)).trans h1).trans (hz.mul_right ((x ^ j) ^ e))
    rw [hxj, ← mul_assoc] at this
    exact this.symm
  have h3 := Associated.of_mul_right h2 (Associated.refl _) (pow_ne_zero _ (pow_ne_zero _ hx))
  obtain ⟨-, h4⟩ := cancelL hL0 hLu h3
  exact ⟨_, _, Nat.mul_pos (Nat.sub_pos_of_lt hij) he, h4⟩

theorem asPow {O₀ : Type} [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] (r : O₀ →+* 𝒪)
    (hr : Function.Injective r) [IsLocalHom r] {l : O₀} (hl : l ∈ maximalIdeal O₀) (hl0 : l ≠ 0)
    (alg : ∀ x : Ω, IsAlgebraic (𝒪.subtype.comp r).range x) (a : 𝒪) (ha : a ≠ 0) :
    ∃ m k : ℕ, 0 < m ∧ Associated (a ^ m) (r l ^ k) := by
  classical
  obtain ⟨e, he, hE⟩ := exists_pow_associated_pow_of_dvr hl hl0
  have hrl0 : r l ≠ 0 := fun h => hl0 (hr (by simpa using h))
  have hrlu : ¬ IsUnit (r l) := fun h => (mem_maximalIdeal l).1 hl (isUnit_of_map_unit r l h)
  obtain ⟨p, hp0, hp⟩ := alg (a : Ω)
  have hc : ∀ i, ∃ c : O₀, ((r c : 𝒪) : Ω) = (p.coeff i : Ω) := fun i => by
    obtain ⟨c, hc⟩ := (p.coeff i).2
    exact ⟨c, hc⟩
  choose c hcc using hc
  let t : ℕ → 𝒪 := fun i => r (c i) * a ^ i
  have ht : ∀ i, ((t i : 𝒪) : Ω) = (p.coeff i : Ω) * (a : Ω) ^ i := fun i => by
    simp [t, hcc]
  have hsum : ∑ i ∈ p.support, ((t i : 𝒪) : Ω) = 0 := by
    rw [← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    simp_rw [ht]
    rfl
  have tne : ∀ i ∈ p.support, r (c i) ≠ 0 := fun i hi h => by
    have := hcc i
    rw [h] at this
    exact (Polynomial.mem_support_iff.1 hi) (Subtype.ext (by simpa using this.symm))
  have cne : ∀ i ∈ p.support, c i ≠ 0 := fun i hi h => tne i hi (by rw [h, map_zero])
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image p.support (fun i => 𝒪.valuation ((t i : 𝒪) : Ω))
    (Polynomial.support_nonempty.2 hp0)
  have t0 : ((t i₀ : 𝒪) : Ω) ≠ 0 := by
    simp only [ne_eq, ZeroMemClass.coe_eq_zero]
    exact mul_ne_zero (tne i₀ hi₀) (pow_ne_zero _ ha)
  obtain ⟨j, hj, hji, hv⟩ := exists_ne_valuation_eq_of_sum_eq_zero 𝒪 p.support (fun i => ((t i : 𝒪) : Ω)) hsum i₀ hi₀ t0 hmax
  have hA : Associated (t j) (t i₀) := assocOf 𝒪 hv
  obtain ⟨nj, hnj⟩ := hE _ (cne j hj)
  obtain ⟨ni, hni⟩ := hE _ (cne i₀ hi₀)
  have mj : Associated (r (c j) ^ e) (r l ^ nj) := by simpa using hnj.map r
  have mi : Associated (r (c i₀) ^ e) (r l ^ ni) := by simpa using hni.map r
  rcases lt_or_gt_of_ne hji with h | h
  · exact exists_pow_associated_of_mul_pow_associated hrl0 hrlu h he ha mj mi hA
  · exact exists_pow_associated_of_mul_pow_associated hrl0 hrlu h he ha mi mj hA.symm
end UnitaryVanishing.GenericFibreDensity
end
end
section
noncomputable section
namespace IwahoriModel
namespace UnitaryPath
open Matrix Complex selfAdjoint Unitary
open scoped Matrix.Norms.L2Operator

theorem unitary_path {n : Type*} [Fintype n] [DecidableEq n]
    (u : Matrix n n ℂ) (hu : uᴴ * u = 1) : ∃ M : unitInterval → Matrix n n ℂ,
    Continuous M ∧ (∀ t, (M t)ᴴ * M t = 1) ∧ M 0 = 1 ∧ M 1 = u := by
  have hu' : u ∈ unitary (Matrix n n ℂ) := by
    rw [Unitary.mem_iff]; exact ⟨hu, mul_eq_one_comm.1 hu⟩
  set U : unitary (Matrix n n ℂ) := ⟨u, hu'⟩
  have he : expUnitary (argSelfAdjoint U) = U := by
    apply Subtype.ext
    have : ContinuousOn arg (spectrum ℂ (U : Matrix n n ℂ)) :=
      (Matrix.finite_spectrum (U : Matrix n n ℂ)).continuousOn _
    rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
      ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ (U : Matrix n n ℂ)]
    refine cfc_congr fun y hy ↦ ?_
    have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary U.2 hy
    have : I * y.arg = log y :=
      Complex.ext (by simp [log_re, hy₁]) (by simp [log_im])
    simpa [← exp_eq_exp_ℂ, this] using exp_log (by rintro rfl; simp at hy₁)
  obtain ⟨γ⟩ := joined_one_expUnitary (argSelfAdjoint U)
  rw [he] at γ
  refine ⟨fun t => ((γ t : unitary (Matrix n n ℂ)) : Matrix n n ℂ), continuous_subtype_val.comp γ.continuous,
    fun t => ?_, by simp, by simp [U]⟩
  have := Unitary.star_mul_self_of_mem (γ t).2
  simpa [Matrix.star_eq_conjTranspose] using this

end UnitaryPath
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.CellPreimageFibre

theorem isPullback_specialFibre_restrict {C C' S S' Xs Xs' Ys Ys' : Scheme} {m : C' ⟶ C} {π₁ : C' ⟶ S'} {π₂ : C ⟶ S} {a : S' ⟶ S}
    (sq : IsPullback m π₁ π₂ a) (V : C.Opens) (V' : C'.Opens) (hV : m ⁻¹ᵁ V = V') {e : Ys ⟶ V} {f : Ys ⟶ Xs}
    {i : Xs ⟶ S} (hY : IsPullback e f (V.ι ≫ π₂) i) {e' : Ys' ⟶ V'} {f' : Ys' ⟶ Xs'} {i' : Xs' ⟶ S'}
    (hY' : IsPullback e' f' (V'.ι ≫ π₁) i') (q : Xs' ⟶ Xs) (hq : q ≫ i = i' ≫ a) :
    ∃ mV : V'.toScheme ⟶ V, mV ≫ V.ι = V'.ι ≫ m ∧ IsPullback mV (V'.ι ≫ π₁) (V.ι ≫ π₂) a ∧
      ∃ ψ : Ys' ⟶ Ys, IsPullback ψ f' f q ∧ ψ ≫ e = e' ≫ mV := by
  subst hV
  have sqV : IsPullback (m ∣_ V) ((m ⁻¹ᵁ V).ι ≫ π₁) (V.ι ≫ π₂) a :=
    (isPullback_morphismRestrict m V).paste_vert sq
  have outer := hY'.paste_horiz sqV
  have hc : (e' ≫ (m ∣_ V)) ≫ V.ι ≫ π₂ = (f' ≫ q) ≫ i := by
    rw [Category.assoc, sqV.w, ← Category.assoc, hY'.w, Category.assoc, Category.assoc, hq]
  refine ⟨m ∣_ V, morphismRestrict_ι m V, sqV, hY.lift _ _ hc, ?_, hY.lift_fst _ _ hc⟩
  refine IsPullback.of_right ?_ (hY.lift_snd _ _ hc) hY
  rw [hY.lift_fst _ _ hc, hq]
  exact outer

end IwahoriModel.CellPreimageFibre
end
end
