import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ClosedConditionsOnPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.TorsionBijections
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixIsogeny
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
set_option linter.style.haveILetI false
namespace IwahoriModel.KillsKernelCriterion
open _root_.MiddleDegreeVanishing.ZeroSectionKernelAffine (ker_aff pt_zero_iff exists_ideal_baseChange_le_ker_iff zeroSec)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
theorem kills_iff {T A : Type} [CommRing T] [CommRing A] {g : ℕ} {σ : T →+* A} {X Y Z : AbS T g}
    {X' Y' Z' : AbS A g} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A} {gZ : Z'.A ⟶ Z.A} (hX : IsBC σ X X' gX)
    (hY : IsBC σ Y Y' gY) (hZ : IsBC σ Z Z' gZ) {h : Hom X Y} {f : Hom X Z} {h' : Hom X' Y'} {f' : Hom X' Z'}
    (eh : Hom.m h' ≫ gY = gX ≫ Hom.m h) (ef : Hom.m f' ≫ gZ = gX ≫ Hom.m f) {K : Type} [CommRing K]
    [Algebra T K] (k : Sp K ⟶ X.A) (hkX : k ≫ X.f = spm (algebraMap T K))
    (hkh : k ≫ Hom.m h = spm (algebraMap T K) ≫ zeroSec Y)
    (univ : ∀ (A' : Type) [CommRing A'] (x : Sp A' ⟶ X.A), x ≫ Hom.m h = (x ≫ X.f) ≫ zeroSec Y →
      ∃ u : K →+* A', spm u ≫ k = x) :
    IsogenyCorrespondence.Kills h' f' ↔ ∀ (A' : Type) [CommRing A'] (β : K →+* A') (α : A →+* A'),
      β.comp (algebraMap T K) = α.comp σ → spm β ≫ k ≫ Hom.m f = spm β ≫ spm (algebraMap T K) ≫ zeroSec Z := by
  constructor
  · intro H A' _ β α hc
    letI : Algebra A A' := α.toAlgebra
    have hy : (spm β ≫ k) ≫ X.f = spm (algebraMap A A') ≫ spm σ := by
      rw [Category.assoc, hkX, ← UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hc, UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
    obtain ⟨x, hx⟩ := UnitaryShimuraModels.Cl.push_surj hX (spm (algebraMap A A')) ⟨spm β ≫ k, hy⟩
    have hx1 : x.1 ≫ gX = spm β ≫ k := congrArg Subtype.val hx
    have h0 : Hom.app h' _ x = 0 := by
      rw [pt_zero_iff hY, Hom.app_val, Category.assoc, eh, ← Category.assoc, hx1, ← hy]
      simp only [Category.assoc, hkh, hkX]
    have := H A' x h0
    rw [pt_zero_iff hZ, Hom.app_val, Category.assoc, ef, ← Category.assoc, hx1, ← hy] at this
    simpa only [Category.assoc, hkX] using this
  · intro H A' _ _ x hx
    rw [pt_zero_iff hY, Hom.app_val, Category.assoc, eh] at hx
    have hxX : (x.1 ≫ gX) ≫ X.f = spm (algebraMap A A') ≫ spm σ := by
      rw [Category.assoc, hX.pb.w, ← Category.assoc, x.2]
    obtain ⟨u, hu⟩ := univ A' (x.1 ≫ gX) (by rw [hxX]; simpa only [Category.assoc] using hx)
    have hc : u.comp (algebraMap T K) = (algebraMap A A').comp σ := by
      apply UnitaryShimuraModels.Hf.specMap_injective₇
      rw [UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, ← hkX, ← Category.assoc, hu, hxX]
    have e := H A' u _ hc
    rw [pt_zero_iff hZ, Hom.app_val, Category.assoc, ef, ← Category.assoc, ← hu, Category.assoc, e,
      ← Category.assoc, ← UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hc, UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
theorem kill_part {T : Type} [CommRing T] [IsNoetherianRing T] {g : ℕ} (X Y Z : AbS T g) (h : Hom X Y)
    (f : Hom X Z) (hh : IsIsog h) : ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' Y' Z' : AbS A g)
    (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A) (gZ : Z'.A ⟶ Z.A) (h' : Hom X' Y') (f' : Hom X' Z'), IsBC σ X X' gX →
    IsBC σ Y Y' gY → IsBC σ Z Z' gZ → Hom.m h' ≫ gY = gX ≫ Hom.m h → Hom.m f' ≫ gZ = gX ≫ Hom.m f →
    (IsogenyCorrespondence.Kills h' f' ↔ J ≤ RingHom.ker σ) := by
  obtain ⟨hfin, hfl, -⟩ := hh
  haveI := hfin
  haveI := hfl
  obtain ⟨K, _, _, k, hKf, hKp, hkX, hkh, univ⟩ := ker_aff h (zeroSec Y) (0 : Y.Pt (𝟙 _)).2
  have := Z.bundle.proper
  obtain ⟨JB, hJB⟩ := UnitaryShimuraModels.Md.IsClosedCondition.eq Z.f (k ≫ Hom.m f) (spm (algebraMap T K) ≫ zeroSec Z) (by
    rw [Category.assoc, Hom.over, hkX, Category.assoc, (0 : Z.Pt (𝟙 _)).2, Category.comp_id])
  haveI := hKf
  haveI := hKp
  obtain ⟨J, hJ⟩ := exists_ideal_baseChange_le_ker_iff (T := T) JB
  refine ⟨J, fun A _ σ X' Y' Z' gX gY gZ h' f' hX hY hZ eh ef => ?_⟩
  rw [kills_iff hX hY hZ eh ef k hkX hkh univ, ← hJ A σ]
  exact ⟨fun H A' _ β α hc => (hJB A' β).1 (H A' β α hc), fun H A' _ β α hc => (hJB A' β).2 (H A' β α hc)⟩
end IwahoriModel.KillsKernelCriterion
namespace IwahoriModel.IsogenyCorrespondence
theorem killsKernelIsClosed_holds : KillsKernelIsClosed := by
  intro T _ _ g X Y Z h f
  refine ⟨fun hh => KillsKernelCriterion.kill_part X Y Z h f hh, fun L N hL hN hL' hN' => ?_, fun x => MiddleDegreeVanishing.AbelianSchemeClosedConditions.section_eq_zero_iff_le_ker X x⟩
  obtain ⟨hs⟩ := UnitaryShimuraModels.Hf.exists_homScheme X Z L hL hL' N hN hN'
  exact MiddleDegreeVanishing.AbelianSchemeClosedConditions.exists_ideal_hom_eq_zero_iff_le_ker f hs
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.DegreeBaseChange
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
section bc
variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] {g : ℕ}
theorem nsmul_id_baseChange₂ {σ : R →+* S} {X : AbS R g} {X' : AbS S g} {a : X'.A ⟶ X.A} (hX : IsBC σ X X' a) (n : ℕ) :
    Hom.m (n • Hom.id X') ≫ a = a ≫ Hom.m (n • Hom.id X) := by
  obtain ⟨b, hb⟩ := bcHom_holds R S σ g g X X' a X X' a hX hX
  rw [← (hb _).1, map_nsmul, ← (hb (Hom.id X)).2 (Hom.id X') (by simp)]
theorem baseChange_comp_factor {σ : R →+* S} {τ : S →+* S'} {X : AbS R g} {X' : AbS S g} {X'' : AbS S' g} {a : X'.A ⟶ X.A}
    {G : X''.A ⟶ X.A} (hX : IsBC σ X X' a) (h : IsBC (τ.comp σ) X X'' G) :
    ∃ c : X''.A ⟶ X'.A, c ≫ a = G ∧ IsBC τ X' X'' c := by
  have w : G ≫ X.f = (X''.f ≫ spm τ) ≫ spm σ := by rw [h.pb.w, AbS.specMap_comp₂₈, Category.assoc]
  have e := hX.pb.lift_fst _ _ w
  exact ⟨_, e, IsBC.cancel hX (e.symm ▸ h) (hX.pb.lift_snd _ _ w)⟩
theorem hom_step {σ : R →+* S} {τ : S →+* S'} {X Y : AbS R g} {X' Y' : AbS S g} {X'' Y'' : AbS S' g}
    {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A} {c : X''.A ⟶ X'.A} {e : Y''.A ⟶ Y'.A}
    (hY : IsBC σ Y Y' b) (cX : IsBC τ X' X'' c) (cY : IsBC τ Y' Y'' e)
    {z : Hom X Y} {v : Hom X' Y'} {u : Hom X'' Y''}
    (hv : Hom.m v ≫ b = a ≫ Hom.m z) (hu : Hom.m u ≫ e ≫ b = (c ≫ a) ≫ Hom.m z) :
    Hom.m u ≫ e = c ≫ Hom.m v := by
  apply hY.pb.hom_ext
  · rw [Category.assoc, hu, Category.assoc, Category.assoc, hv]
  · rw [Category.assoc, Category.assoc, Hom.over, cY.pb.w, ← Category.assoc, Hom.over, cX.pb.w]
end bc
section loc
variable {T : Type} [CommRing T]
theorem lift_at (p : PrimeSpectrum T) {A : Type} [CommRing A] (σ : T →+* A) (h : ∀ y, y ∉ p.asIdeal → IsUnit (σ y)) :
    ∃ τ : Localization.AtPrime p.asIdeal →+* A, τ.comp (algebraMap T _) = σ :=
  ⟨IsLocalization.lift (M := p.asIdeal.primeCompl) (g := σ) fun y => h y y.2, IsLocalization.lift_comp _⟩
theorem loc_const [IsNoetherianRing T] (deg : PrimeSpectrum T → ℕ)
    (h : ∀ p q : PrimeSpectrum T, p.asIdeal ≤ q.asIdeal → deg p = deg q) : IsLocallyConstant deg := by
  have hF : {p : PrimeSpectrum T | p.asIdeal ∈ minimalPrimes T}.Finite :=
    (minimalPrimes.finite_of_isNoetherianRing T).preimage (fun _ _ _ _ e => PrimeSpectrum.ext e)
  have hc : ∀ S : Set ℕ, IsClosed (deg ⁻¹' S) := fun S => by
    have e : deg ⁻¹' S = ⋃ p ∈ {p : PrimeSpectrum T | p.asIdeal ∈ minimalPrimes T ∧ deg p ∈ S},
        PrimeSpectrum.zeroLocus (p.asIdeal : Set T) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus,
        SetLike.coe_subset_coe, exists_prop]
      constructor
      · intro hq
        obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := q.asIdeal) bot_le
        have : p.IsPrime := hp.1.1
        exact ⟨⟨p, this⟩, ⟨hp, by rwa [h ⟨p, this⟩ q hpq]⟩, hpq⟩
      · rintro ⟨p, ⟨-, hp⟩, hpq⟩
        rwa [← h p q hpq]
    rw [e]
    exact (hF.subset fun p hp => hp.1).isClosed_biUnion fun p _ => PrimeSpectrum.isClosed_zeroLocus _
  intro S
  rw [← isClosed_compl_iff, ← Set.preimage_compl]
  exact hc _
end loc
section dg
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] (L : SplitPlaceIdempotents O W) {g : ℕ}
theorem degreeAt_baseChange {T B A : Type} [CommRing T] [CommRing B] [CommRing A] [IsNoetherianRing B] [IsNoetherianRing A]
    [Nontrivial A] (s : T →+* B) (τ : B →+* A) {X Y : AbelianSchemeWithAction O T g} {XB YB : AbelianSchemeWithAction O B g} {XA YA : AbelianSchemeWithAction O A g}
    {a : XB.X.A ⟶ X.X.A} {b : YB.X.A ⟶ Y.X.A} {a' : XA.X.A ⟶ X.X.A} {b' : YA.X.A ⟶ Y.X.A}
    (oX : IsActionBaseChange s X XB a) (oY : IsActionBaseChange s Y YB b) (pX : IsActionBaseChange (τ.comp s) X XA a') (pY : IsActionBaseChange (τ.comp s) Y YA b')
    {φ : Hom X.X Y.X} {φB : Hom XB.X YB.X} {φA : Hom XA.X YA.X} (hB : Hom.m φB ≫ b = a ≫ Hom.m φ)
    (hA : Hom.m φA ≫ b' = a' ≫ Hom.m φ) {w : W} {d : ℕ} (h : L.HasKernelDegreeAtPlace w φB d) : L.HasKernelDegreeAtPlace w φA d := by
  obtain ⟨c, rfl, cX⟩ := baseChange_comp_factor oX.bc pX.bc
  obtain ⟨e, rfl, cY⟩ := baseChange_comp_factor oY.bc pY.bc
  have lin : ∀ (X₀ : AbelianSchemeWithAction O T g) (X₁ : AbelianSchemeWithAction O B g) (X₂ : AbelianSchemeWithAction O A g) (a₁ : X₁.X.A ⟶ X₀.X.A) (c₁ : X₂.X.A ⟶ X₁.X.A),
      IsActionBaseChange s X₀ X₁ a₁ → IsActionBaseChange (τ.comp s) X₀ X₂ (c₁ ≫ a₁) → IsBC τ X₁.X X₂.X c₁ → IsActionBaseChange τ X₁ X₂ c₁ :=
    fun X₀ X₁ X₂ a₁ c₁ o p q => ⟨q, fun o' => hom_step o.bc q q (o.lin o') (by
      rw [← Category.assoc]; exact p.lin o')⟩
  have k := (baseChange_calculus_of_divisibility divisibilityAtPlaceCalculus_holds O W L g B A τ).2 XB YB XB XA YA XA c e c (lin _ _ _ _ _ oX pX cX)
    (lin _ _ _ _ _ oY pY cY) (lin _ _ _ _ _ oX pX cX)
  exact (k.2.2 φB φA (hom_step oY.bc cX cY hB (by rw [← Category.assoc]; exact hA))).2.2.2.1 w d inferInstance h
theorem exists_baseChange_degreeAt {T B : Type} [CommRing T] [IsNoetherianRing T] [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (s : T →+* B) (w : W) {X Y : AbelianSchemeWithAction O T g} {φ : Hom X.X Y.X} (hφ : IsLinearQuasiInvertible φ) :
    ∃ (d : ℕ) (XB YB : AbelianSchemeWithAction O B g) (a : XB.X.A ⟶ X.X.A) (b : YB.X.A ⟶ Y.X.A) (φB : Hom XB.X YB.X), IsActionBaseChange s X XB a ∧
      IsActionBaseChange s Y YB b ∧ Hom.m φB ≫ b = a ≫ Hom.m φ ∧ IsLinearQuasiInvertible φB ∧ L.HasKernelDegreeAtPlace w φB d := by
  have K := baseChange_calculus_of_divisibility divisibilityAtPlaceCalculus_holds O W L g T B s
  obtain ⟨XB, a, oX⟩ := K.1 X
  obtain ⟨YB, b, oY⟩ := K.1 Y
  obtain ⟨u, hu⟩ := bcHom_holds T B s g g X.X XB.X a Y.X YB.X b oX.bc oY.bc
  have hq := ((K.2 X Y X XB YB XB a b a oX oY oX).2.2 φ (u φ) (hu φ).1).2.1 hφ
  obtain ⟨d, hd⟩ := (degreeAtPlaceCalculus_holds O W L g B w XB YB YB (u φ) hq).1
  exact ⟨d, XB, YB, a, b, u φ, oX, oY, (hu φ).1, hq, hd⟩
end dg
end IwahoriModel.IsogenyCorrespondence.DegreeBaseChange
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS DegreeBaseChange
theorem degreeAtPlaceLocallyConstant_holds : DegreeAtPlaceLocallyConstant := by
  intro O _ _ _ _ _ W _ L g T _ _ w X Y φ hφ
  have nt : ∀ p : PrimeSpectrum T, IsNoetherianRing (Localization.AtPrime p.asIdeal) := fun p =>
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl _ inferInstance
  have ex := fun p : PrimeSpectrum T => exists_baseChange_degreeAt L (algebraMap T (Localization.AtPrime p.asIdeal)) w hφ
  choose deg XB YB a b φB oX oY hB hQ hD using ex
  refine ⟨deg, loc_const deg fun p q hpq => ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := lift_at q (algebraMap T (Localization.AtPrime p.asIdeal)) fun y hy =>
      IsLocalization.map_units (M := p.asIdeal.primeCompl) _ ⟨y, fun h => hy (hpq h)⟩
    have h := degreeAt_baseChange L _ τ (oX q) (oY q) (hτ.symm ▸ oX p) (hτ.symm ▸ oY p) (hB q) (hB p) (hD q)
    exact (degreeAtPlaceCalculus_holds O W L g _ w (XB p) (YB p) (YB p) (φB p) (hQ p)).2.1 _ _ (hD p) h
  · intro A _ _ _ σ X' Y' a' b' φ' pX pY hc
    set p := PrimeSpectrum.comap σ (closedPoint A) with hp
    obtain ⟨τ, hτ⟩ := lift_at p σ fun y hy => by
      by_contra hu
      exact hy ((mem_maximalIdeal _).2 hu)
    exact degreeAt_baseChange L _ τ (oX p) (oY p) (hτ.symm ▸ pX) (hτ.symm ▸ pY) (hB p) hc (hD p)
theorem qiLoc : QuasiInverseIsLocal := by
  intro T _ _ g X Y φ ψ₀ n m hn hψ H
  have hiso : IsIsog φ := (isogOf_holds T g X Y φ ψ₀ n hn hψ).1
  obtain ⟨J, hJ⟩ := (killsKernelIsClosed_holds T g X Y X φ (m • Hom.id X)).1 hiso
  have hJ0 : J = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    obtain ⟨A, _, σ, X', Y', a, b, φ', ψ', hσ, hX, hY, hc, hq⟩ := H x hx0
    have hk : Kills φ' (m • Hom.id X') := by
      intro B _ _ y h0
      have e : Hom.app (Hom.comp ψ' φ') _ y = 0 := by
        rw [Hom.comp_app, h0]; simp
      rw [hq] at e
      exact e
    exact hσ ((hJ A σ X' Y' X' a b a φ' (m • Hom.id X') hX hY hX hc (nsmul_id_baseChange₂ hX m)).1 hk hx)
  have hk := (hJ T (RingHom.id T) X Y X (𝟙 _) (𝟙 _) (𝟙 _) φ (m • Hom.id X) (IsBC.id X) (IsBC.id Y) (IsBC.id X)
    (by simp) (by simp)).2 (by rw [hJ0]; exact bot_le)
  obtain ⟨χ, hχ, -⟩ := factor_holds T g g g X Y X φ (m • Hom.id X) hiso hk
  exact ⟨χ, hχ⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.KernelDivisibilityAtPoints
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem specMap_ringHomId (T : Type) [CommRing T] : spm (RingHom.id T) = 𝟙 _ := by simp [spm]

theorem iso_at (hO : ObjAt) {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω} {x : Sp Ω ⟶ c.S.X} {u u₀ : NaiveModuliObject c.i Ω}
    (hu : c.cx.IsObjectAtPoint s x u) (h₀ : c.cx.IsObjectAtPoint s x u₀) : u₀.Iso u := by
  have hA : c.cx.IsObjectAtPoint ((RingHom.id Ω).comp s) (spm (RingHom.id Ω) ≫ x) u₀ := by
    rw [RingHom.id_comp, specMap_ringHomId, Category.id_comp]; exact h₀
  obtain ⟨g, hg⟩ := ((hO c.cx).2.2.1 Ω Ω s (RingHom.id Ω) x u u₀ hu).1 hA
  obtain ⟨θ, hm, hi, hl, -, -⟩ := (hO c.cx).2.2.2.2.2.1 Ω u u₀ s g hg
  subst hm
  refine ⟨θ, hi, hl, hg.2.2.1, fun j => ?_, fun r => ?_⟩
  · rw [hg.2.2.2.1 j, specMap_ringHomId, Category.id_comp]
  · rw [hg.2.2.2.2 r, specMap_ringHomId, Category.id_comp]

theorem lat_le (a : c.ι) {b b' : ℕ} (h : b ≤ b') :
    UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) (c.dl a b) ⊆ UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) (c.dl a b') := by
  induction b', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (JumpCoordinateCovering.lat_mono (c.lw a).deg n)

theorem ker_pt₉ (hK : ModuliProblemHypotheses) (hk : KerPt) (hG : LocalGroupProperties) (X : FlagLevelScheme c (sJ Jf)) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (hs : Function.Injective s) (z : Sp Ω ⟶ X.C)
    (hz : z ≫ X.toXL₀.f = spm s) (u : NaiveModuliObject c.i Ω) (hu : c.cx.IsObjectAtPoint s (z ≫ X.π) u) (a : c.ι) (b b' : ℕ)
    (hb : (a, b) ∈ sJ Jf) (hb' : (a, b') ∈ sJ Jf) (hbb : b < b') (u₁ u₂ : NaiveModuliObject c.i Ω) (φ₁ : Hom u.X u₁.X)
    (φ₂ : Hom u.X u₂.X) (R₁ : (c.SubgroupSchemeAtPlace a b).Rep s (z ≫ X.pr (a, b) hb) u u₁ φ₁)
    (R₂ : (c.SubgroupSchemeAtPlace a b').Rep s (z ≫ X.pr (a, b') hb') u u₂ φ₂) (x : u.X.P Ω)
    (hx : c.L.KernelAtPlace (c.w a) (X := toAbelianSchemeWithAction u) φ₁ Ω x) : Hom.app φ₂ _ x = 0 := by
  obtain ⟨p, ⟨u₀, ⟨θ₀, hθ₀⟩, h₀⟩, hpts⟩ := X.surj Ω s z hs hz
  obtain ⟨θ, hθ⟩ := IsogenyThroughLevelPoints.isLevelImageBy_of_iso hθ₀ (iso_at hK.objAt hu h₀)
  have hb1 : 1 ≤ b ∧ b < 2 * Rank.r := ⟨hb.1, hb.2.1⟩
  have hb2 : 1 ≤ b' ∧ b' < 2 * Rank.r := ⟨hb'.1, hb'.2.1⟩
  have K₁ := ((hk c a _ (c.SubgroupSchemeAtPlace a b) Ω s _ u u₁ φ₁ p θ (by omega) (Nat.sub_le _ _) hs R₁ hθ (c.dl a b)
    ((hG c).1 a b (by omega)).1).1).1 (hpts (a, b) hb)
  have K₂ := ((hk c a _ (c.SubgroupSchemeAtPlace a b') Ω s _ u u₂ φ₂ p θ (by omega) (Nat.sub_le _ _) hs R₂ hθ (c.dl a b')
    ((hG c).1 a b' (by omega)).1).1).1 (hpts (a, b') hb')
  obtain ⟨n, hn, -⟩ := hx.2
  obtain ⟨y, rfl⟩ := UnitaryVanishing.TorsionMarkingLocal.gRead_char p θ hθ a x ⟨_, pow_pos c.L.prime.pos n, hn⟩ hx.2
  exact (K₂ y).2 (lat_le a hbb.le ((K₁ y).1 hx.1))

end UnitaryVanishing.KernelDivisibilityAtPoints
end
end
