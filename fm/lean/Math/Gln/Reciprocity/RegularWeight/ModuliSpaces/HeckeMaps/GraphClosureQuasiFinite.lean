import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DiscreteValuationRings.AdicCompletion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ForgetLevel
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.DedekindStatement
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.PositiveMultiplierIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG.HeckeGraphConditionDescent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG.Hf
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem den_dvd {δ : D.G} {m : ℕ} (h : ∀ y ∈ D.Λ, m • δ • y ∈ D.Λ) {c : ℚ} (uc : RatModInt ≃+ RatModInt) (hc0 : 0 < c)
    (hc : ∀ y y', D.ψ (δ • y) (δ • y') = uc (D.ψ (c • y) y')) : c.den ∣ m ^ 2 := by
  have key : ∀ y ∈ D.Λ, (m ^ 2) • c • y ∈ D.Λ := fun y hy => (D.perf _).2 fun y' hy' => by
    have h0 := (D.perf _).1 (h y hy) _ (h y' hy')
    simp only [map_nsmul, AddMonoidHom.nsmul_apply, hc] at h0
    rw [← map_nsmul, ← map_nsmul] at h0
    have h1 := uc.injective (h0.trans (map_zero uc).symm)
    rw [map_nsmul, AddMonoidHom.nsmul_apply, pow_two, mul_nsmul]
    exact h1
  set a := c.num.natAbs with ha
  set b := c.den with hb
  have hb0 : 0 < b := c.den_pos
  have hcab : c = (a : ℚ) * (b : ℚ)⁻¹ := by
    have : ((a : ℕ) : ℚ) = c.num := by
      rw [ha, Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0)]
    rw [this, ← div_eq_mul_inv]; exact (Rat.num_div_den c).symm
  have hcop : Nat.Coprime b a := (c.reduced).symm
  let l : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  let w : D.V := (b : ℚ)⁻¹ • D.e l
  have hbw : b • w = D.e l := by
    simp only [w]; exact nsmul_inv b hb0 _
  let N := m ^ 2 * a
  have hNw : N • w ∈ D.Λ := by
    have := key _ (D.e_mem l)
    have e : (m ^ 2) • c • D.e l = N • w := by
      simp only [w, N]
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, hcab]
      push_cast; ring_nf
    rwa [e] at this
  let d := Nat.gcd N b
  have hdw : d • w ∈ D.Λ := by
    have e : d • w = (Nat.gcdA N b) • (N • w) + (Nat.gcdB N b) • (b • w) := by
      rw [← natCast_zsmul, Nat.gcd_eq_gcd_ab, add_smul, mul_comm (N : ℤ), mul_comm (b : ℤ), mul_smul, mul_smul,
        natCast_zsmul, natCast_zsmul]
    rw [e, hbw]
    exact add_mem (zsmul_mem hNw _) (zsmul_mem (D.e_mem l) _)
  obtain ⟨b', hb'⟩ : d ∣ b := Nat.gcd_dvd_right N b
  have hz : b' • d • w = D.e l := by rw [← mul_nsmul, ← hb', hbw]
  have h1 := D.e_ind b' (Pi.single l 1) (d • w) hdw (by rw [hz]; simp [Pi.single_apply]) l
  rw [Pi.single_eq_same] at h1
  have hb1 : b' = 1 := by
    have := Int.natAbs_dvd_natAbs.2 h1
    simpa using this
  have hbN : b ∣ N := by
    rw [hb', hb1, mul_one]; exact Nat.gcd_dvd_left N b
  exact hcop.dvd_of_dvd_mul_right hbN

variable {i j : Lev D}

theorem cond_descent_of_isUnit (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChange₂) (p : Par i j) {T : Type}
    [CommRing T] [IsNoetherianRing T] (hM : IsUnit (p.M : T)) (hm : IsUnit (i.m : T)) (hn : IsUnit (j.n : T))
    (u : NaiveModuliObject i T) (v : NaiveModuliObject j T) (hF : Full p.q p.M u) (ι : Type) [Finite ι] (Ω : ι → Type)
    [∀ c, Field (Ω c)] (φ : ∀ c, T →+* Ω c) (hφ : ∀ t, (∀ c, φ c t = 0) → t = 0)
    (H : ∀ c, ∃ (u' : NaiveModuliObject i (Ω c)) (v' : NaiveModuliObject j (Ω c)) (a : _) (b : _) (Φ' : Hom u'.X v'.X), LevelBaseChange (φ c) u u' a ∧
      LevelBaseChange (φ c) v v' b ∧ Cond p u' v' Φ') : ∃ Φ, Cond p u v Φ := by
  obtain ⟨hs⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  have un : ∀ {T T' : Type} [CommRing T] [CommRing T'] (σ : T →+* T') (n : ℕ), IsUnit (n : T) →
      IsUnit (n : T') := fun σ n h => by simpa using h.map σ
  refine hom_desc bcE bcH
    (fun T _ => {o : NaiveModuliObject i T × NaiveModuliObject j T // (IsUnit (p.M : T) ∧ IsUnit (i.m : T) ∧ IsUnit (j.n : T)) ∧
      Full p.q p.M o.1})
    (fun o => o.1.1.X) (fun o => o.1.2.X) (fun σ o o' a b => LevelBaseChange σ o.1.1 o'.1.1 a ∧ LevelBaseChange σ o.1.2 o'.1.2 b)
    (fun h => ⟨h.1.bc, h.2.bc⟩) ?_ (fun o => ⟨.refl _, .refl _⟩) (fun h h' => ⟨h.1.comp h'.1, h.2.comp h'.2⟩) ?_
    (fun o Φ => Cond p o.1.1 o.1.2 Φ) (fun B e C => C.down bcH B.1 B.2 e) ?_ ?_ ⟨(u, v), ⟨hM, hm, hn⟩, hF⟩ hs ι Ω φ hφ ?_
  · intro T T' _ _ σ o
    obtain ⟨u', a, ha⟩ := (ob k D T T' σ).1 i o.1.1
    obtain ⟨v', b, hb⟩ := (ob k D T T' σ).1 j o.1.2
    exact ⟨⟨(u', v'), ⟨un σ _ o.2.1.1, un σ _ o.2.1.2.1, un σ _ o.2.1.2.2⟩, o.2.2.down (.of_baseChange₂ ha)⟩, a, b, .of_baseChange₂ ha,
      .of_baseChange₂ hb⟩
  · intro T T' _ _ σ o o₁ o₂ a₁ b₁ a₂ b₂ h₁ h₂
    obtain ⟨a, ha, ea⟩ := h₁.1.exists_factor_of_levelBaseChange h₂.1
    obtain ⟨b, hb, eb⟩ := h₁.2.exists_factor_of_levelBaseChange h₂.2
    exact ⟨a, b, ⟨ha, hb⟩, ea, eb⟩
  · intro T _ _ o Φ Φ' h h'
    exact h.uniq bcE isog fac o.2.1.1 o.2.1.2.2 o.2.2 h'
  · intro T _ _ o Φ ι _ Ω _ φ hφ H
    refine Cond.up bcE bcH isog fac o.2.1.2.1 Φ ι Ω φ hφ fun c => ?_
    obtain ⟨o', a, b, Φ', h, e, C⟩ := H c
    exact ⟨_, _, a, b, Φ', h.1, h.2, e, C⟩
  · intro c
    obtain ⟨u', v', a, b, Φ', h, h', C⟩ := H c
    exact ⟨⟨(u', v'), ⟨un (φ c) _ hM, un (φ c) _ hm, un (φ c) _ hn⟩, hF.down h⟩, a, b, Φ', ⟨h, h'⟩, C⟩

end IwahoriModel.SG.HeckeGraphConditionDescent
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace FiniteOfTorsionKernel
theorem finite_of_ker {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {X Y : AbS R g} (φ : Hom X Y) (n : ℕ) (hn : 0 < n)
    (hk : ∀ {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t), Hom.app φ t x = 0 → n • x = 0) : IsFinite (Hom.m φ) := by
  have := X.bundle.proper
  have := Y.bundle.proper
  have hp : IsProper (Hom.m φ) := by
    have : IsProper (Hom.m φ ≫ Y.f) := by rw [Hom.over]; infer_instance
    exact IsProper.of_comp (Hom.m φ) Y.f
  let p1 := pullback.fst (Hom.m φ) (Hom.m φ)
  let p2 := pullback.snd (Hom.m φ) (Hom.m φ)
  have hc : p1 ≫ Hom.m φ = p2 ≫ Hom.m φ := pullback.condition
  let tW := p1 ≫ X.f
  let a : X.Pt tW := ⟨p1, rfl⟩
  let b : X.Pt tW := ⟨p2, by
    show p2 ≫ X.f = p1 ≫ X.f
    rw [← Hom.over φ, ← Category.assoc, ← Category.assoc, hc]⟩
  let d : X.Pt tW := b - a
  have hd : Hom.app φ tW d = 0 := by
    rw [map_sub, sub_eq_zero]; exact Subtype.ext hc.symm
  have hnd : n • d = 0 := hk _ _ hd
  let N := Hom.m (n • Hom.id X)
  have hN : IsFinite N := by
    rw [show N = X.L.schemeNsmul n from Hom.m_nsmul_id n]
    exact (RelativeGroupLaw.isFinite_and_flat_schemeNsmul X.L X.bundle X.comm n hn).1
  let pP := pullback.snd N (Cl.e0 X)
  have : IsFinite pP := inferInstance
  let q := pullback.fst X.f pP
  have : IsFinite q := inferInstance
  have e1 : d.1 ≫ N = tW ≫ Cl.e0 X := by
    have h : (Hom.app (n • Hom.id X) tW d).1 = (0 : X.Pt tW).1 := by rw [Hom.app_nsmul_id, hnd]
    rwa [Hom.app_val, Cl.zero_val] at h
  let l : pullback (Hom.m φ) (Hom.m φ) ⟶ pullback X.f pP :=
    pullback.lift p1 (pullback.lift d.1 tW e1) (by rw [pullback.lift_snd])
  have hl : l ≫ q = p1 := pullback.lift_fst _ _ _
  have hm : Mono l := ⟨fun {Z} u v h => by
    have h1 : u ≫ p1 = v ≫ p1 := by
      have := congrArg (· ≫ q) h
      simpa only [Category.assoc, hl] using this
    have h2 : u ≫ d.1 = v ≫ d.1 := by
      have := congrArg (· ≫ pullback.snd X.f pP ≫ pullback.fst N (Cl.e0 X)) h
      simpa only [Category.assoc, l, pullback.lift_snd_assoc, pullback.lift_fst] using this
    have hv : v ≫ tW = u ≫ tW := by simp only [tW, ← Category.assoc, h1]
    have hb : b = d + a := by simp [d]
    have h3 : Pt.res X u rfl b = Pt.res X v hv b := by
      rw [hb, map_add, map_add]
      congr 1
      · exact Subtype.ext h2
      · exact Subtype.ext h1
    exact pullback.hom_ext h1 (congrArg Subtype.val h3)⟩
  have : LocallyOfFiniteType (l ≫ q) := by rw [hl]; infer_instance
  have : LocallyOfFiniteType l := locallyOfFiniteType_of_comp l q
  have : LocallyQuasiFinite l := inferInstance
  have hq : LocallyQuasiFinite p1 := by rw [← hl]; infer_instance
  have exists_place_above₆ : ∀ y, ((Hom.m φ) ⁻¹' {y}).Finite := fun y => by
    by_cases h : ∃ x, Hom.m φ x = y
    · obtain ⟨x, rfl⟩ := h
      refine ((p1.finite_preimage_singleton x).image p2).subset fun x' hx' => ?_
      obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback (f := Hom.m φ) (g := Hom.m φ) x x' hx'.symm
      exact ⟨z, h1, h2⟩
    · convert Set.finite_empty
      exact Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩
  have : LocallyQuasiFinite (Hom.m φ) := .of_finite_preimage_singleton _ exists_place_above₆
  exact .of_isProper_of_locallyQuasiFinite _
end FiniteOfTorsionKernel
theorem isogMult : IsogMult := by
  intro O _ _ T _ _ g X Y c c' t m φ ht hm hP hM
  have hk : ∀ {S : SmallScheme₄} (s : S ⟶ Sp T) (x : X.X.Pt s), Hom.app φ s x = 0 → (t * m) • x = 0 := by
    intro S s x hx
    refine UnitaryAlgebraSetting.pt_eq_of_affine X.X _ _ fun A _ _ u hu => ?_
    rw [map_nsmul, map_zero, mul_smul]
    have hx' : Hom.app φ _ (Pt.res X.X u hu x) = 0 := by rw [Hom.app_res, hx, map_zero]
    refine hP.ker A (m • Pt.res X.X u hu x) fun T' ψ y => ?_
    rw [map_nsmul, Cl.bil_nsmul_left, ← hM T' _ (Pt.res X.X ψ rfl (Pt.res X.X u hu x)) y, Hom.app_res, hx', map_zero,
      Cl.bil_zero_left]
  have hfin := FiniteOfTorsionKernel.finite_of_ker φ (t * m) (Nat.mul_pos ht hm) hk
  obtain ⟨hs, hf⟩ := UnitaryAlgebraSetting.isogenyFiniteHomSurjectiveFlat_holds T g X.X Y.X φ hfin
  obtain ⟨χ, h, -⟩ := factor_holds T g g g X.X Y.X X.X φ ((t * m) • Hom.id X.X) ⟨hfin, hf, hs⟩
    (fun A _ _ x hx => by rw [Hom.app_nsmul_id]; exact hk _ x hx)
  exact ⟨χ, h⟩
theorem hensExt : HensExt := by
  intro R _ _ _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨hdom, hdvr, hcpl, hirr, -, -⟩ :=
    IsDiscreteValuationRing.adicCompletion_isDomain_isDiscreteValuationRing_isAdicComplete R ϖ hϖ
  let Rh := AdicCompletion (maximalIdeal R) R
  let _ : IsDomain Rh := hdom
  let _ : IsDiscreteValuationRing Rh := hdvr
  let ι : R →+* Rh := algebraMap R Rh
  have hι : Function.Injective ι := fun a b h => AdicCompletion.of_injective (maximalIdeal R) R h
  have hmax : maximalIdeal Rh = Ideal.span {ι ϖ} := hirr.maximalIdeal_eq
  have hmaxR : maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hloc : IsLocalHom ι := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have ha' : a ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr hna
    rw [hmaxR] at ha'
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha'
    have : ι (b * ϖ) ∈ maximalIdeal Rh := by
      rw [hmax, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact (IsLocalRing.mem_maximalIdeal _).mp this ha
  have hh : HenselianLocalRing Rh :=
    { (inferInstance : IsLocalRing Rh) with
      is_henselian := fun f hf a h1 h2 => (IsAdicComplete.henselianRing Rh (maximalIdeal Rh)).is_henselian f hf a h1
        (h2.map _) }
  exact ⟨Rh, inferInstance, hdom, hdvr, hh, ι, hloc, hι⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq IsIsog isogOf_holds)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.UnitaryShimuraModels.SpecialisationMapLemmas
namespace ClosedIsogenyConditions
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i i' : IwahoriModel.SG.Lev D} {R : Type} [CommRing R]

theorem closed_and {P Q : ObjectHomProperty i i' R} (hP : P.Closed) (hQ : Q.Closed) :
    ObjectHomProperty.Closed (i := i) (i' := i') (R := R) fun T _ s u u' φ => P T s u u' φ ∧ Q T s u u' φ := by
  intro T _ _ s u u' φ
  obtain ⟨J, hJ⟩ := hP T s u u' φ
  obtain ⟨J', hJ'⟩ := hQ T s u u' φ
  refine ⟨J ⊔ J', fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  rw [sup_le_iff]
  exact and_congr (hJ A σ v v' g g' φ' h1 h2 h3) (hJ' A σ v v' g g' φ' h1 h2 h3)

theorem closed_forall {ι : Type} (P : ι → ObjectHomProperty i i' R) (hP : ∀ a, (P a).Closed) :
    ObjectHomProperty.Closed (i := i) (i' := i') (R := R) fun T _ s u u' φ => ∀ a, P a T s u u' φ := by
  intro T _ _ s u u' φ
  choose J hJ using fun a => hP a T s u u' φ
  refine ⟨⨆ a, J a, fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  simp only [iSup_le_iff]
  exact forall_congr' fun a => hJ a A σ v v' g g' φ' h1 h2 h3

section
variable {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B} {g₁ : ℕ} {X : AbS A g₁} {X' : AbS B g₁}
  {gX : X'.A ⟶ X.A} {T T' : SmallScheme₄} {t : T ⟶ Sp A} {t' : T' ⟶ Sp B}

theorem point_related_neg (h : IsBC φ X X' gX) {q : T' ⟶ T} (hq : q ≫ t = t' ≫ spm φ) {a : X.Pt t} {x : X'.Pt t'}
    (h1 : IsRestrictionOfPoint gX q a x) : IsRestrictionOfPoint gX q (-a) (-x) := by
  obtain ⟨y, hy⟩ := IsRestrictionOfPoint.ex h hq (-a)
  have h2 := IsRestrictionOfPoint.add h hq h1 hy
  rw [add_neg_cancel] at h2
  have h3 := IsRestrictionOfPoint.uniq h h2 (IsRestrictionOfPoint.zero h hq)
  rwa [show y = -x from (eq_neg_of_add_eq_zero_right h3)] at hy

theorem point_related_sub (h : IsBC φ X X' gX) {q : T' ⟶ T} (hq : q ≫ t = t' ≫ spm φ) {a b : X.Pt t} {x y : X'.Pt t'}
    (h1 : IsRestrictionOfPoint gX q a x) (h2 : IsRestrictionOfPoint gX q b y) : IsRestrictionOfPoint gX q (a - b) (x - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact IsRestrictionOfPoint.add h hq h1 (point_related_neg h hq h2)
end

section
variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B} {g₁ : ℕ} {X Y : AbS A g₁} {X' Y' : AbS B g₁}
  {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}

theorem baseChange_hom_sub (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) {f f₂ : Hom X Y} {f' f₂' : Hom X' Y'}
    (e : Hom.m f' ≫ gY = gX ≫ Hom.m f) (e₂ : Hom.m f₂' ≫ gY = gX ≫ Hom.m f₂) :
    Hom.m (f' - f₂') ≫ gY = gX ≫ Hom.m (f - f₂) :=
  (point_related_sub (q := gX) (a := f.1) (b := f₂.1) (x := f'.1) (y := f₂'.1) hY hX.pb.w e.symm e₂.symm).symm

theorem baseChange_nsmul_id (hX : IsBC σ X X' gX) (n : ℕ) :
    Hom.m (n • Hom.id X') ≫ gX = gX ≫ Hom.m (n • Hom.id X) :=
  (IsRestrictionOfPoint.nsmul (q := gX) (a := (Hom.id X).1) (x := (Hom.id X').1) hX hX.pb.w
    (by simp [IsRestrictionOfPoint, Hom.id]) n).symm
end

theorem closed_lin (kc : KillsKernelIsClosed) (b : D.O) : ObjectHomProperty.Closed (i := i) (i' := i') (R := R)
    fun T _ _ u u' φ => Hom.comp φ (End.h (u.ι b)) = Hom.comp (End.h (u'.ι b)) φ := by
  intro T _ _ s u u' φ
  obtain ⟨J, hJ⟩ := (kc T D.g u.X u.X u'.X 0 (Hom.comp φ (End.h (u.ι b)) - Hom.comp (End.h (u'.ι b)) φ)).2.1
    u.u.pol u'.u.pol u.u.pol_isInvertible u'.u.pol_isInvertible u.u.pol_veryAmple u'.u.pol_veryAmple
  refine ⟨J, fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  beta_reduce
  rw [← sub_eq_zero]
  refine hJ A σ v.X v'.X g g' _ h1.1 h2.1 (baseChange_hom_sub h1.1 h2.1 ?_ ?_)
  · change (Hom.m (End.h (v.ι b)) ≫ Hom.m φ') ≫ g' = g ≫ Hom.m (End.h (u.ι b)) ≫ Hom.m φ
    rw [Category.assoc, h3, ← Category.assoc, h1.2.1 b, Category.assoc]
  · change (Hom.m φ' ≫ Hom.m (End.h (v'.ι b))) ≫ g' = g ≫ Hom.m φ ≫ Hom.m (End.h (u'.ι b))
    rw [Category.assoc, h2.2.1 b, ← Category.assoc, h3, Category.assoc]

theorem closed_pt (kc : KillsKernelIsClosed) (p : ∀ {T : Type} [CommRing T] (u : NaiveModuliObject i T), u.X.Pt (𝟙 _))
    (p' : ∀ {T : Type} [CommRing T] (u : NaiveModuliObject i' T), u.X.Pt (𝟙 _))
    (hp : ∀ {T A : Type} [CommRing T] [CommRing A] (σ : T →+* A) (u : NaiveModuliObject i T) (v : NaiveModuliObject i A) g, IsBaseChangeUpToLocallyTrivial σ u v g →
      (p v).1 ≫ g = spm σ ≫ (p u).1)
    (hp' : ∀ {T A : Type} [CommRing T] [CommRing A] (σ : T →+* A) (u : NaiveModuliObject i' T) (v : NaiveModuliObject i' A) g, IsBaseChangeUpToLocallyTrivial σ u v g →
      (p' v).1 ≫ g = spm σ ≫ (p' u).1) (m : ℕ) : ObjectHomProperty.Closed (i := i) (i' := i') (R := R)
    fun T _ _ u u' φ => Hom.app φ _ (p u) = m • p' u' := by
  intro T _ _ s u u' φ
  obtain ⟨J, hJ⟩ := (kc T D.g u'.X u'.X u'.X 0 0).2.2 (Hom.app φ _ (p u) - m • p' u')
  refine ⟨J, fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  beta_reduce
  rw [← sub_eq_zero]
  have hq : spm σ ≫ 𝟙 (Sp T) = 𝟙 (Sp A) ≫ spm σ := by simp
  refine hJ A σ v'.X g' _ h2.1 (Eq.symm ?_)
  exact point_related_sub h2.1 hq (IsRestrictionOfPoint.hom h3 (hp σ u v g h1).symm) (IsRestrictionOfPoint.nsmul h2.1 hq (hp' σ u' v' g' h2).symm m)

theorem closed_kills (kc : KillsKernelIsClosed) {n : ℕ} (hn : 0 < n) (b : D.O) : ObjectHomProperty.Closed (i := i) (i' := i') (R := R)
    fun T _ _ u u' φ => Kills (n • Hom.id u.X) (Hom.comp φ (End.h (u.ι b))) := by
  intro T _ _ s u u' φ
  obtain ⟨J, hJ⟩ := (kc T D.g u.X u.X u'.X (n • Hom.id u.X) (Hom.comp φ (End.h (u.ι b)))).1
    (isogOf_holds T D.g u.X u.X (n • Hom.id u.X) (Hom.id u.X) n hn (Hom.ext' (Category.comp_id _))).1
  refine ⟨J, fun A _ σ v v' g g' φ' h1 h2 h3 => ?_⟩
  refine hJ A σ v.X v.X v'.X g g g' _ _ h1.1 h1.1 h2.1 (baseChange_nsmul_id h1.1 n) ?_
  change (Hom.m (End.h (v.ι b)) ≫ Hom.m φ') ≫ g' = g ≫ Hom.m (End.h (u.ι b)) ≫ Hom.m φ
  rw [Category.assoc, h3, ← Category.assoc, h1.2.1 b, Category.assoc]

def P0 (L : SplitPlaceIdempotents D.O D.I) (w : D.I) : ObjectHomProperty i i R := fun T _ _ u u' φ =>
  IsOrderLinearHom u.ι u'.ι φ ∧ Mult (pcl u) (pcl u') φ (L.l ^ 2) ∧ Lvl L.l u u' φ ∧
    Kills (L.l • Hom.id u.X) (Hom.comp φ (End.h (u.ι (1 - L.e w))))

theorem p0_closed (mc : MultiplierConditionClosed₂) (kc : KillsKernelIsClosed) (L : SplitPlaceIdempotents D.O D.I) (w : D.I) :
    (P0 (i := i) (R := R) L w).Closed :=
  closed_and (closed_forall _ fun b => closed_lin kc b) <|
    closed_and (mc k D i i R (L.l ^ 2)) <|
    closed_and (closed_and
      (closed_forall _ fun j => closed_pt kc (fun u => u.u.P j) (fun u => u.u.P j)
        (fun _ _ _ _ h => h.2.2.2.1 j) (fun _ _ _ _ h => h.2.2.2.1 j) L.l)
      (closed_forall _ fun s => closed_pt kc (fun u => u.Q s) (fun u => u.Q s)
        (fun _ _ _ _ h => h.2.2.2.2 s) (fun _ _ _ _ h => h.2.2.2.2 s) L.l))
      (closed_kills kc L.prime.pos _)

end ClosedIsogenyConditions
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.SG.DvrValuativeLifting
open _root_.MiddleDegreeVanishing.SG (DvrLiftAfterLocalExtension)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Hf _root_.UnitaryShimuraModels.Cl

theorem specMap_comp_eq₃ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  simp only [spm, ← Spec.map_comp]; rfl

theorem lift_closed {O L : Type} [CommRing O] [IsDomain O] [Field L] [Algebra O L] [IsFractionRing O L] {Z M : SmallScheme₄}
    (c : Z ⟶ M) [IsClosedImmersion c] (y : Sp O ⟶ M) (z : Sp L ⟶ Z) (h : z ≫ c = spm (algebraMap O L) ≫ y) :
    ∃ y' : Sp O ⟶ Z, y' ≫ c = y := by
  let pr := pullback.snd c y
  have hη : ∀ p : Sp O, (spm (algebraMap O L)) (closedPoint L) ⤳ p := fun p => by
    refine (PrimeSpectrum.le_iff_specializes (R := O) _ _).1 fun a ha => ?_
    have h1 := ha
    simp only [Spec.map_apply] at h1
    have h0 : a = 0 := by simpa using (show algebraMap O L a ∈ maximalIdeal L from h1)
    rw [h0]
    exact p.asIdeal.zero_mem
  have hr : (spm (algebraMap O L)) (closedPoint L) ∈ Set.range pr := ⟨pullback.lift z _ h (closedPoint L), by
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]⟩
  haveI : Surjective pr := ⟨fun p => (hη p).mem_closed (Scheme.Hom.isClosedEmbedding pr).isClosed_range hr⟩
  haveI : IsIso pr := isIso_of_isClosedImmersion_of_surjective pr
  exact ⟨inv pr ≫ pullback.fst c y, by rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem hom_inv {T : Type} [CommRing T] {g : ℕ} {X Y : AbS T g} (θ : Hom X Y) [IsIso (Hom.m θ)] :
    ∃ θ' : Hom Y X, Hom.comp θ' θ = Hom.id X := by
  let q : X.Pt Y.f := ⟨inv (Hom.m θ), by rw [IsIso.inv_comp_eq, Hom.over]⟩
  have key : ∀ {Z : SmallScheme₄} {t : Z ⟶ Sp T} (z : Y.Pt t), Hom.app θ t (Pt.res X z.1 z.2 q) = z := fun z =>
    Subtype.ext (by simp [q])
  have inj : ∀ {Z : SmallScheme₄} {t : Z ⟶ Sp T} (a b : X.Pt t), Hom.app θ t a = Hom.app θ t b → a = b := fun a b e =>
    Subtype.ext ((cancel_mono (Hom.m θ)).1 (by simpa using congrArg Subtype.val e))
  refine ⟨⟨q, fun t x y => inj _ _ (by rw [map_add, key, key, key])⟩, Hom.ext' (by rw [Hom.comp_m]; exact IsIso.hom_inv_id (Hom.m θ))⟩

def HenselianDvrLifting {X Y : SmallScheme₄} (f : X ⟶ Y) : Prop :=
  ∀ (S : ValuativeCommSq f), IsDiscreteValuationRing S.R → HenselianLocalRing S.R →
    ∃ (R' L' : Type) (_ : CommRing R') (_ : IsLocalRing R') (_ : Field L') (φ : S.R →+* R') (_ : IsLocalHom φ)
      (χ : S.K →+* L') (j : R' →+* L') (l : Sp R' ⟶ X),
      j.comp φ = χ.comp (algebraMap S.R S.K) ∧ spm j ≫ l = spm χ ≫ S.i₁ ∧ l ≫ f = spm φ ≫ S.i₂

theorem liftE_of_H {X Y : SmallScheme₄} {f : X ⟶ Y} (H : HenselianDvrLifting f) : DvrLiftAfterLocalExtension f := by
  intro S hS
  obtain ⟨T', _, _, _, _, ι, hl, hi⟩ := IwahoriModel.IsogenyCorrespondence.hensExt S.R
  let K₂ := FractionRing T'
  have inj₂ : Function.Injective ((algebraMap T' K₂).comp ι) := (IsFractionRing.injective T' K₂).comp hi
  let χ₀ : S.K →+* K₂ := IsFractionRing.lift inj₂
  have hχ₀ : χ₀.comp (algebraMap S.R S.K) = (algebraMap T' K₂).comp ι := IsLocalization.lift_comp _
  let S' : ValuativeCommSq f :=
    { R := T'
      K := K₂
      i₁ := spm χ₀ ≫ S.i₁
      i₂ := spm ι ≫ S.i₂
      commSq := ⟨by
        have e : spm χ₀ ≫ spm (algebraMap S.R S.K) = spm (algebraMap T' K₂) ≫ spm ι := by
          rw [← specMap_comp_eq₃, ← specMap_comp_eq₃, hχ₀]
        rw [Category.assoc, S.commSq.w, ← Category.assoc]; exact congrArg (· ≫ S.i₂) e⟩ }
  obtain ⟨R', L', _, _, _, φ, _, χ, j, l, hc, h1, h2⟩ := H S' inferInstance inferInstance
  refine ⟨R', L', inferInstance, inferInstance, inferInstance, φ.comp ι, inferInstance, χ.comp χ₀, j, l, ?_, ?_, ?_⟩
  · ext x
    have e1 : j (φ (ι x)) = χ (algebraMap T' K₂ (ι x)) := congrArg (· (ι x)) hc
    have e2 : χ₀ (algebraMap S.R S.K x) = algebraMap T' K₂ (ι x) := congrArg (· x) hχ₀
    simp only [RingHom.comp_apply]; rw [e1, e2]
  · rw [h1, specMap_comp_eq₃, Category.assoc]
  · rw [h2, specMap_comp_eq₃, Category.assoc]

theorem app_one {T : Type} [CommRing T] {g : ℕ} {X : AbS T g} {Z : SmallScheme₄} (t : Z ⟶ Sp T) (x : X.Pt t) :
    Hom.app (Hom.id X) t x = x := Subtype.ext (Category.comp_id _)

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K}

theorem ext_lift (se : ShEx) (ob : ObjectBaseChange₂) (gi : GoodIso) (hs₀ : Function.Injective s₀) {i j : Lev D}
    (S : Sh i s₀) (S' : Sh j s₀) {Q : SmallScheme₄} (ι : Q ⟶ pullback S.f S'.f) [IsClosedImmersion ι]
    (hQ : ∀ (L : Type) [Field L] (w : Sp L ⟶ Q), ∃ (s : K →+* L) (u : NaiveModuliObject i L) (v : NaiveModuliObject j L) (Φ : Hom u.X v.X)
      (Ψ : Hom v.X u.X) (m : ℕ), ((w ≫ ι) ≫ pullback.fst S.f S'.f) ≫ S.c = S.pt s u ∧
      ((w ≫ ι) ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ 0 < m ∧ Hom.comp Ψ Φ = m • Hom.id _) :
    DvrLiftAfterLocalExtension (ι ≫ pullback.fst S.f S'.f) := by
  refine liftE_of_H fun Sq hS hH => ?_
  obtain ⟨s, u, v, Φ, Ψ, m, e1, e2, hm, hΨ⟩ := hQ Sq.K Sq.i₁
  have w0 : Sq.i₁ ≫ ι ≫ pullback.fst S.f S'.f = spm (algebraMap Sq.R Sq.K) ≫ Sq.i₂ := Sq.commSq.w
  obtain ⟨sO, hsO⟩ := exists_ringHom_spm_eq (Sq.i₂ ≫ S.f)
  haveI : CharZero Sq.R := ⟨fun a b h => Nat.cast_injective (R := K) (sO.injective (by simpa using h))⟩
  obtain ⟨uO, huO⟩ := S.pt_surj sO (Sq.i₂ ≫ S.c) (by rw [Category.assoc]; exact hsO.symm)
  obtain ⟨uK, gu, hgu⟩ := (ob k D Sq.R Sq.K (algebraMap Sq.R Sq.K)).1 i uO
  have o1 : (((Sq.i₁ ≫ ι) ≫ pullback.fst S.f S'.f) ≫ S.c) ≫ S.π = spm s := by rw [e1, S.pt_over]
  have hs : s = (algebraMap Sq.R Sq.K).comp sO := specMap_injective₇ (by
    rw [specMap_comp_eq₃, ← o1, hsO]; simpa using congrArg (· ≫ S.c ≫ S.π) w0)
  subst hs
  have hpt : S.pt ((algebraMap Sq.R Sq.K).comp sO) uK = S.pt ((algebraMap Sq.R Sq.K).comp sO) u := by
    rw [S.pt_bc sO _ uO uK gu hgu, huO, ← e1]; simpa using (congrArg (· ≫ S.c) w0).symm
  obtain ⟨θ, hθi, -⟩ := (S.pt_iff _ uK u).1 hpt
  obtain ⟨θ', hθ'⟩ := hom_inv θ
  have hq : Hom.comp (Hom.comp θ' Ψ) (Hom.comp Φ θ) = m • Hom.id _ := by
    refine isQuasiInverse_iff.1 fun Z t x => ?_
    simp only [Hom.comp_app]
    rw [← Hom.comp_app Ψ Φ, hΨ, app_nsmul_id, map_nsmul, ← Hom.comp_app, hθ', app_one]
  obtain ⟨T₁, _, w₁, _, h₁, -⟩ := ex_aff (((Sq.i₁ ≫ ι) ≫ pullback.snd S.f S'.f) (closedPoint Sq.K)) ⊤ trivial
  have hk := ((se k D j K s₀ hs₀ (IwahoriModel.SG.HeckeLevelMaps.ok hs₀ j)).2 S').2 Sq.K _ v _ w₁.opensRange
    (isAffineOpen_opensRange w₁) (fun p _ => by rw [Subsingleton.elim p (closedPoint Sq.K)]; exact h₁) e2
  have un : ∀ n : ℕ, 0 < n → IsUnit (n : Sq.R) := fun n hn => by
    simpa using ((Nat.cast_ne_zero (R := K)).2 hn.ne').isUnit.map sO
  obtain ⟨O', K', _, _, _, _, _, _, φO, _, χ, v', vK, g₁, g₂, hc, hv1, hv2⟩ :=
    gi k D i j Sq.R Sq.K uO uK gu v (Hom.comp Φ θ) (Hom.comp θ' Ψ) m hgu hm hq (un _ (by have := j.hn; omega))
      (un _ (by have := j.ht; omega)) hk.2
  have gen : spm (algebraMap O' K') ≫ S'.pt (φO.comp sO) v' =
      spm χ ≫ (((Sq.i₁ ≫ ι) ≫ pullback.snd S.f S'.f) ≫ S'.c) := by
    rw [e2, ← S'.pt_bc _ χ v vK g₁ hv1, ← S'.pt_bc _ _ v' vK g₂ hv2, ← RingHom.comp_assoc, ← hc,
      RingHom.comp_assoc]
  have := S'.cl
  obtain ⟨y, hy⟩ := lift_closed S'.c (S'.pt (φO.comp sO) v') (spm χ ≫ (Sq.i₁ ≫ ι) ≫ pullback.snd S.f S'.f)
    (by rw [Category.assoc, gen])
  have eq1 : (spm φO ≫ Sq.i₂) ≫ S.f = y ≫ S'.f := by
    have : y ≫ S'.c ≫ S'.π = spm (φO.comp sO) := by rw [← Category.assoc, hy, S'.pt_over]
    rw [Category.assoc, ← hsO, ← specMap_comp_eq₃]; exact this.symm
  have gx : spm (algebraMap O' K') ≫ pullback.lift _ _ eq1 = spm χ ≫ Sq.i₁ ≫ ι := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc (spm _) (spm φO), ← specMap_comp_eq₃, ← hc, specMap_comp_eq₃, Category.assoc, ← w0]
    · rw [← cancel_mono S'.c]; simp only [Category.assoc, pullback.lift_snd]; rw [hy, gen]
      simp only [Category.assoc]
  obtain ⟨l, hl⟩ := lift_closed ι (pullback.lift _ _ eq1) (spm χ ≫ Sq.i₁) (by rw [Category.assoc, gx])
  refine ⟨O', K', inferInstance, inferInstance, inferInstance, φO, inferInstance, χ, algebraMap O' K', l, hc.symm,
    ?_, ?_⟩
  · rw [← cancel_mono ι, Category.assoc, hl, gx, Category.assoc]
  · rw [← Category.assoc, hl, pullback.lift_fst]

end IwahoriModel.SG.DvrValuativeLifting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Factor IsogOf Sp spm)
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open AbS Cl
theorem heckeFullLevelNonProper_holds (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChange₂) (rc : RelCalc)
    (act : Act) (ent : Entry) (lv : LevelStructureCalculus) (se : ShEx) (gi : GoodIso) : HeckeFullWithoutProperTarget := by
  intro k _ _ D i j δ
  obtain ⟨m, hm, h1⟩ := D.G_commensurable δ⁻¹
  obtain ⟨n₀, hn₀, h2⟩ := D.G_commensurable δ
  obtain ⟨c, uc, hc0, hc⟩ := D.G_sim δ
  have hjn : 0 < j.n := by have := j.hn; omega
  have hc₂ : 0 < c.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((m ^ 2 * c.den : ℕ) : ℚ) * c = m ^ 2 * (c.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  refine ⟨m ^ 2 * c.den * (n₀ * (j.n * j.m * m)), by have := c.den_pos; have := j.hm; positivity, ?_⟩
  intro M hM hd K _ _ s₀ S S' hs₀
  have hd' : n₀ * (j.n * j.m * m) ∣ M := (Dvd.intro_left _ rfl).trans hd
  let P : Par (i.full M hM) j :=
    { q := Fin.natAdd i.r, Y := fun c => m • δ⁻¹ • yv D M c, M := M, n₁ := m ^ 2 * c.den * j.t
      n₂ := c.num.natAbs * i.t, hM := hM, h₂ := Nat.mul_pos hc₂ (by have := i.ht; omega)
      hP := fun l => ex_c hm hM h1 h2 hd' (by
        rw [mul_comm, mul_smul, nsmul_inv _ hjn]; exact nsmul_mem (D.e_mem l) _)
      hQ := fun s => ex_c hm hM h1 h2 hd' (by rw [mul_smul]; exact nsmul_mem (j.hx s) _) }
  haveI := S.cl
  haveI := S'.cl
  haveI := S.red
  obtain ⟨mm, N, h, jj, hf, hj, hq, e⟩ := S.qp
  haveI : LocallyOfFiniteType S.π := by rw [← e]; infer_instance
  haveI : QuasiCompact S.π := by rw [← e]; infer_instance
  haveI : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  haveI : CompactSpace S.X := QuasiCompact.compactSpace_of_compactSpace S.f
  haveI : IsNoetherian S.X := {}
  have un : ∀ {T : Type} [CommRing T] (s : K →+* T) (n : ℕ), 0 < n → IsUnit (n : T) := fun s n hn => by
    simpa using ((Nat.cast_ne_zero (R := K)).2 hn.ne').isUnit.map s
  have hdis : D.dis ≠ 0 := by
    rw [Dat.dis]
    exact mul_ne_zero (Int.cast_ne_zero.mpr D.dZ_ne_zero) (Finset.prod_ne_zero_iff.mpr fun l _ =>
      Finset.prod_ne_zero_iff.mpr fun l' hl' => sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hl') (D.sep h).symm)
  have dis : ∀ {Ω : Type} [Field Ω] (s : K →+* Ω), IsUnit ((s.comp s₀) D.dis) := fun s =>
    ((map_ne_zero_iff (s.comp s₀) (s.injective.comp hs₀)).2 hdis).isUnit
  let R : ∀ (T : Type) [CommRing T], (Sp T ⟶ pullback S.f S'.f) → Prop := fun T _ z =>
    ∃ (s : K →+* T) (u : NaiveModuliObject (i.full M hM) T) (v : NaiveModuliObject j T) (Φ : Hom u.X v.X),
      (z ≫ pullback.fst S.f S'.f) ≫ S.c = S.pt s u ∧ (z ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ Cond P u v Φ
  have ov : ∀ {T : Type} [CommRing T] {s : K →+* T} {u} {x : Sp T ⟶ S.X}, x ≫ S.c = S.pt s u → x ≫ S.f = spm s :=
    fun h => by rw [← Category.assoc, h, S.pt_over]
  have bc : ∀ (T T' : Type) [CommRing T] [CommRing T'] [IsNoetherianRing T] [IsNoetherianRing T'] (φ : T →+* T') z,
      R T z → R T' (spm φ ≫ z) := by
    rintro T T' _ _ _ _ φ z ⟨s, u, v, Φ, e1, e2, C⟩
    obtain ⟨u', a, ha⟩ := (ob k D T T' φ).1 _ u
    obtain ⟨v', b, hb⟩ := (ob k D T T' φ).1 _ v
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.1 hb.1
    refine ⟨φ.comp s, u', v', β Φ, ?_, ?_, C.down bcH (.of_baseChange₂ ha) (.of_baseChange₂ hb) (hβ Φ).1⟩
    · rw [S.pt_bc s φ u u' a ha, ← e1]; simp only [Category.assoc]
    · rw [S'.pt_bc s φ v v' b hb, ← e2]; simp only [Category.assoc]
  have fn : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] z z', R T z → R T z' →
      z ≫ pullback.fst S.f S'.f = z' ≫ pullback.fst S.f S'.f → z = z' := by
    rintro T _ _ z z' ⟨s, u, v, Φ, e1, e2, C⟩ ⟨s', u', v', Φ', e1', e2', C'⟩ e
    obtain rfl : s = s' := specMap_injective₇ (by rw [← ov e1, ← ov e1', e])
    obtain ⟨a, ha⟩ := LevelBaseChange.of_iso ((S.pt_iff s u u').1 (by rw [← e1, ← e1', e]))
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.bc (LevelBaseChange.refl v').bc
    obtain ⟨θ, -, hθ⟩ := C.iso bcE isog fac (un s _ hM) (full_of_sh ob S s u _ e1)
      (C'.down bcH ha (.refl v') (hβ Φ').1)
    refine pullback.hom_ext e ?_
    rw [← cancel_mono S'.c, e2, e2']
    exact (S'.pt_iff s v v').2 ⟨θ, hθ⟩
  have rel : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p p' : InfiniteLevelPoint D (s.comp s₀))
      (u : NaiveModuliObject (i.full M hM) Ω) (v : NaiveModuliObject j Ω) (x : Sp Ω ⟶ S.X), Rel δ p p' → IsImageAtLevel _ p u → IsImageAtLevel j p' v →
      x ≫ S.c = S.pt s u → ∃ z, z ≫ pullback.fst S.f S'.f = x ∧
        (z ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ R Ω z := by
    intro Ω _ _ _ s p p' u v x hr hu hv hx
    obtain ⟨y, hy⟩ := (S'.adm s v s.injective).2 (((lv k D Ω _ j (dis s)).1 v).2 ⟨p', hv⟩)
    obtain ⟨Φ, C⟩ := cond_of_rel isog fac rc hm h1 ⟨uc, hc⟩ hc0 hc₂ he ((Dvd.intro _ rfl).trans hd) P rfl
      (fun _ => rfl) rfl rfl rfl hr hu hv
    have w : x ≫ S.f = y ≫ S'.f := by rw [ov hx, ← Category.assoc, hy, S'.pt_over]
    have hy' : (pullback.lift x y w ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v := by rw [pullback.lift_snd, hy]
    exact ⟨pullback.lift x y w, pullback.lift_fst _ _ _, hy', s, u, v, Φ, by rw [pullback.lift_fst, hx], hy', C⟩
  have tot : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ S.X),
      ∃ z, z ≫ pullback.fst S.f S'.f = x ∧ R Ω z := by
    intro Ω _ _ x
    obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (x ≫ S.f)
    haveI := cz s
    obtain ⟨u, hu⟩ := S.pt_surj s (x ≫ S.c) (by rw [hs, Category.assoc])
    obtain ⟨p, hp⟩ := ((lv k D Ω _ _ (dis s)).1 u).1 ((S.adm s u s.injective).1 ⟨x, hu.symm⟩)
    obtain ⟨p', hr⟩ := act k D Ω _ p δ (dis s)
    obtain ⟨v, hv⟩ := ent k D Ω _ j p'
    obtain ⟨z, z1, -, z2⟩ := rel Ω s p p' u v x hr hp hv hu.symm
    exact ⟨z, z1, z2⟩
  haveI : Finite (genericPoints S.X) :=
    (genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).to_subtype
  choose x hx using fun a : genericPoints S.X => ex_geom a.1
  choose z hz hz' using fun a : genericPoints S.X => tot _ (x a)
  have := (IwahoriModel.SG.HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S').1; have := (IwahoriModel.SG.HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S').2; have := S'.cl
  obtain ⟨mm', N', h', jj', hf', hj', hq', e'⟩ := S'.qp
  haveI : QuasiCompact S'.π := by rw [← e']; infer_instance
  obtain ⟨σ, hσ, -, hR⟩ := MiddleDegreeVanishing.SG.ValuativeSection.sect (pullback.fst S.f S'.f) R bc fn
    (fun a : genericPoints S.X => AlgebraicClosure (S.X.residueField a.1)) z
    ((dense_iff_closure_eq.2 genericPoints.closure).mono fun a ha =>
      Set.mem_iUnion.2 ⟨⟨a, ha⟩, IsLocalRing.closedPoint _, by rw [hz, hx]⟩)
    (by
      intro T _ _ w J φ e1 e2
      obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (w ≫ pullback.fst S.f S'.f ≫ S.f)
      obtain ⟨u, hu⟩ := S.pt_surj s ((w ≫ pullback.fst S.f S'.f) ≫ S.c) (by rw [hs]; simp only [Category.assoc])
      obtain ⟨v, hv⟩ := S'.pt_surj s ((w ≫ pullback.snd S.f S'.f) ≫ S'.c)
        (by rw [hs, pullback.condition]; simp only [Category.assoc])
      obtain ⟨Φ, C⟩ := cond_desc bcE bcH isog fac ob P (un s) u v (full_of_sh ob S s u _ hu.symm) J _ φ e2
        fun b => by
          obtain ⟨s', u', v', Φ', f1, f2, C⟩ := hz' b
          obtain rfl : s' = (φ b).comp s := specMap_injective₇ (by
            rw [← ov f1, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hs, ← e1]; simp only [Category.assoc])
          obtain ⟨a, ha⟩ := LevelBaseChange.of_pt ob S.toMod s u u' (by rw [← f1, hu, ← e1]; simp only [Category.assoc])
          obtain ⟨a', ha'⟩ := LevelBaseChange.of_pt ob S'.toMod s v v' (by rw [← f2, hv, ← e1]; simp only [Category.assoc])
          exact ⟨u', v', a, a', Φ', ha, ha', C⟩
      exact ⟨s, u, v, Φ, hu.symm, hv.symm, C⟩)
    (fun Q ι _ hQ => DvrValuativeLifting.ext_lift se ob gi hs₀ S S' ι fun L _ w => by
      obtain ⟨s, u, v, Φ, f1, f2, C⟩ := hQ L w
      obtain ⟨Ψ, hΨ⟩ := C.qi
      exact ⟨s, u, v, Φ, Ψ, P.M, f1, f2, P.hM, _root_.UnitaryShimuraModels.Hf.isQuasiInverse_iff.1 hΨ⟩)
  refine ⟨σ ≫ pullback.snd S.f S'.f, by rw [Category.assoc, ← pullback.condition, reassoc_of% hσ], ?_⟩
  intro Ω _ _ _ s p p' u v x hr hu hv hx
  obtain ⟨z, z1, z2, z3⟩ := rel Ω s p p' u v x hr hu hv hx
  rw [← z2, fn Ω z (x ≫ σ) z3 (hR Ω x) (by rw [z1, Category.assoc, hσ, Category.comp_id])]
  simp only [Category.assoc]
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.SG.HeckeGraphConditionDescent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Hf _root_.UnitaryShimuraModels.Cl _root_.IwahoriModel.SG.DvrValuativeLifting
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem heckeClosure_valuative_of_henselian (se : ShEx) (ob : ObjectBaseChange₂) (gi : GoodIso) {i i' : Lev D} {δ : D.G} {R : Type} [CommRing R]
    [IsDedekindDomain R] [CharZero R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] {s₀ : 𝓞 k →+* R}
    {S : Sh i s₀} {S' : Sh i' s₀} {SK : Sh i ((algebraMap R K).comp s₀)} {S'K : Sh i' ((algebraMap R K).comp s₀)}
    {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X} {jM' : S'K.M ⟶ S'.M} {j' : S'K.X ⟶ S'.X} {aK : S'K.X ⟶ SK.X} {Z : SmallScheme₄}
    {c : Z ⟶ pullback S'.f S.f} {jZ : S'K.X ⟶ Z} (hd : HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK)
    (e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j') (e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j)
    (hZ : IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)))
    (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [HenselianLocalRing T] [Field L] [CharZero L]
    [Algebra T L] [IsFractionRing T L] (x : Sp T ⟶ S'.X) (z : Sp L ⟶ Z) (s : R →+* T) (hx : x ≫ S'.f = spm s)
    (hs : Function.Injective s) (hz : z ≫ c ≫ pullback.fst S'.f S.f = spm (algebraMap T L) ≫ x) :
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧
      spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f := by
  obtain ⟨hs₀, hi, hi', -, -, -, ⟨-, hc, hp⟩, ⟨-, hc', hp'⟩, ⟨ha, -⟩, ⟨m, n, -, hn, -, -, H⟩⟩ := hd
  have hinj : Function.Injective ((algebraMap T L).comp s) := (IsFractionRing.injective T L).comp hs
  let sL : K →+* L := IsFractionRing.lift hinj
  have hsL : sL.comp (algebraMap R K) = (algebraMap T L).comp s :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r
  haveI : CharZero T := ⟨fun a b h => Nat.cast_injective (R := L) (by simpa using congrArg (algebraMap T L) h)⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hw : z ≫ c ≫ pullback.fst S'.f S.f ≫ S'.f = spm sL ≫ spm (algebraMap R K) := by
    rw [← specMap_comp_eq₃, hsL, specMap_comp_eq₃, ← hx, ← Category.assoc (spm _), ← hz]; simp only [Category.assoc]
  let zK : Sp L ⟶ S'K.X := hZ.lift z (spm sL) hw
  have z1 : zK ≫ jZ = z := hZ.lift_fst _ _ _
  have z2 : zK ≫ S'K.f = spm sL := hZ.lift_snd _ _ _
  obtain ⟨u, hu⟩ := S'K.pt_surj sL (zK ≫ S'K.c) (by rw [Category.assoc]; exact z2)
  obtain ⟨v, hv⟩ := SK.pt_surj sL (zK ≫ aK ≫ SK.c) (by
    have : aK ≫ SK.c ≫ SK.π = S'K.f := ha
    simp only [Category.assoc]; rw [this]; exact z2)
  obtain ⟨T₀, _, w₀, _, h₀, -⟩ := ex_aff (zK (closedPoint L)) ⊤ trivial
  obtain ⟨Φ, Ψ, -, -, hΨ, -, -⟩ := H L zK sL u v w₀.opensRange (isAffineOpen_opensRange w₀)
    (fun p _ => by rw [Subsingleton.elim p (closedPoint L)]; exact h₀) hu.symm hv.symm
  obtain ⟨uO, huO⟩ := S'.pt_surj s (x ≫ S'.c) (by rw [Category.assoc]; exact hx)
  obtain ⟨uL, gu, hgu⟩ := (ob k D T L (algebraMap T L)).1 i' uO
  have hpt : S'.pt ((algebraMap T L).comp s) uL = S'.pt ((algebraMap T L).comp s) u := by
    rw [S'.pt_bc s _ uO uL gu hgu, huO, ← hsL, ← hp' L sL u, hu, Category.assoc, ← hc', ← Category.assoc zK, ← e1,
      ← Category.assoc zK, z1, hz, Category.assoc]
  obtain ⟨θ, hθi, -⟩ := (S'.pt_iff _ uL u).1 hpt
  obtain ⟨θ', hθ'⟩ := hom_inv θ
  have hq : Hom.comp (Hom.comp θ' Ψ) (Hom.comp Φ θ) = n • Hom.id _ := by
    refine isQuasiInverse_iff.1 fun Z t x => ?_
    simp only [Hom.comp_app]
    rw [← Hom.comp_app Ψ Φ, hΨ, app_nsmul_id, map_nsmul, ← Hom.comp_app, hθ', app_one]
  obtain ⟨T₁, _, w₁, _, h₁, -⟩ := ex_aff ((zK ≫ aK) (closedPoint L)) ⊤ trivial
  have hsK : Function.Injective ((algebraMap R K).comp s₀) := (IsFractionRing.injective R K).comp hs₀
  have hk := ((se k D i K _ hsK (IwahoriModel.SG.HeckeLevelMaps.ok hsK i)).2 SK).2 L sL v (zK ≫ aK) w₁.opensRange
    (isAffineOpen_opensRange w₁) (fun p _ => by rw [Subsingleton.elim p (closedPoint L)]; exact h₁)
    (by rw [Category.assoc]; exact hv.symm)
  have un : ∀ n : ℕ, IsUnit (n : R) → IsUnit (n : T) := fun n h => by simpa using h.map s
  obtain ⟨O', K', _, _, _, _, _, _, φO, _, χ, v', vK, g₁, g₂, hcm, hv1, hv2⟩ :=
    gi k D i' i T L uO uL gu v (Hom.comp Φ θ) (Hom.comp θ' Ψ) n hgu hn hq (un _ hi.1) (un _ hi.2.1) hk.2
  have e3 : (z ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c = S.pt (sL.comp (algebraMap R K)) v := by
    rw [← hp L sL v, hv, ← z1]
    simp only [Category.assoc]
    rw [reassoc_of% e2, hc]
  have gen : spm (algebraMap O' K') ≫ S.pt (φO.comp s) v' = (spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c := by
    have hring : (algebraMap O' K').comp (φO.comp s) = χ.comp ((algebraMap T L).comp s) := by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, hcm]
    rw [Category.assoc, e3, ← S.pt_bc _ χ v vK g₁ hv1, ← S.pt_bc _ _ v' vK g₂ hv2, hsL, hring]
  have := S.cl
  obtain ⟨y, hy⟩ := lift_closed S.c (S.pt (φO.comp s) v') (spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f) gen.symm
  exact ⟨O', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φO,
    inferInstance, χ, y, hcm, by rw [← cancel_mono S.c, Category.assoc, hy, gen]⟩

theorem frac_ext (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] :
    ∃ (T₂ K₂ : Type) (_ : CommRing T₂) (_ : IsDomain T₂) (_ : IsDiscreteValuationRing T₂) (_ : HenselianLocalRing T₂)
      (_ : Field K₂) (_ : Algebra T₂ K₂) (_ : IsFractionRing T₂ K₂) (_ : CharZero K₂) (ι : T →+* T₂) (_ : IsLocalHom ι)
      (χ₀ : L →+* K₂), Function.Injective ι ∧ χ₀.comp (algebraMap T L) = (algebraMap T₂ K₂).comp ι := by
  obtain ⟨T₂, _, _, _, _, ι, hl, hi⟩ := IwahoriModel.IsogenyCorrespondence.hensExt T
  have inj₂ : Function.Injective ((algebraMap T₂ (FractionRing T₂)).comp ι) :=
    (IsFractionRing.injective T₂ (FractionRing T₂)).comp hi
  have hχ₀ : (IsFractionRing.lift inj₂ : L →+* FractionRing T₂).comp (algebraMap T L) =
      (algebraMap T₂ (FractionRing T₂)).comp ι := IsLocalization.lift_comp _
  exact ⟨T₂, FractionRing T₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, charZero_of_injective_ringHom (IsFractionRing.lift inj₂ : L →+* FractionRing T₂).injective, ι, hl,
    IsFractionRing.lift inj₂, hi, hχ₀⟩

theorem heckeClosure_valuative (se : ShEx) (ob : ObjectBaseChange₂) (gi : GoodIso) {i i' : Lev D} {δ : D.G} {R : Type} [CommRing R]
    [IsDedekindDomain R] [CharZero R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] {s₀ : 𝓞 k →+* R}
    {S : Sh i s₀} {S' : Sh i' s₀} {SK : Sh i ((algebraMap R K).comp s₀)} {S'K : Sh i' ((algebraMap R K).comp s₀)}
    {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X} {jM' : S'K.M ⟶ S'.M} {j' : S'K.X ⟶ S'.X} {aK : S'K.X ⟶ SK.X} {Z : SmallScheme₄}
    {c : Z ⟶ pullback S'.f S.f} {jZ : S'K.X ⟶ Z} (hd : HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK)
    (e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j') (e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j)
    (hZ : IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)))
    (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ S'.X) (z : Sp L ⟶ Z) (s : R →+* T) (hx : x ≫ S'.f = spm s)
    (hs : Function.Injective s) (hz : z ≫ c ≫ pullback.fst S'.f S.f = spm (algebraMap T L) ≫ x) :
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧
      spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f := by
  obtain ⟨T₂, K₂, _, _, _, _, _, _, _, _, ι, hl, χ₀, hi, hχ₀⟩ := frac_ext T L
  obtain ⟨O', K', _, _, _, _, _, _, φ, _, χ, y, h1, h2⟩ := heckeClosure_valuative_of_henselian se ob gi hd e1 e2 hZ T₂ K₂ (spm ι ≫ x) (spm χ₀ ≫ z)
    (ι.comp s) (by rw [Category.assoc, hx, specMap_comp_eq₃]) (hi.comp hs) (by
      rw [Category.assoc, hz, ← Category.assoc, ← specMap_comp_eq₃, hχ₀, specMap_comp_eq₃, Category.assoc])
  haveI : IsLocalHom (φ.comp ι) := RingHom.isLocalHom_comp φ ι
  refine ⟨O', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φ.comp ι,
    inferInstance, χ.comp χ₀, y, ?_, ?_⟩
  · rw [RingHom.comp_assoc, hχ₀, ← RingHom.comp_assoc, h1, RingHom.comp_assoc]
  · rw [h2, specMap_comp_eq₃]; simp only [Category.assoc]

end IwahoriModel.SG.HeckeGraphConditionDescent
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.SG.HeckeGraphConditionDescent
open _root_.MiddleDegreeVanishing.SG.HeckeGraphConditionDescent (chart)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf (ex_aff noeth_of)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem adm_q {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {u : NaiveModuliObject (i.full M hM) Ω} (h : u.Adm s) (c : Fin (2 * D.g) → ℤ) :
    M • TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u c = 0 ∧
      (TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u c = 0 → ∀ l, (M : ℤ) ∣ c l) := by
  obtain ⟨-, μ, -, h2⟩ := h
  have e := eta_Qc u μ.η h2 c
  have hy : M • yv D M c = ∑ l, c l • D.e l := by
    simp only [yv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm, nsmul_inv M hM]
  let g := Pt.res u.X (spm (algebraMap Ω Ω)) (Category.comp_id _)
  have e0 : ∀ z : u.X.Pt (𝟙 _), (g z).1 = z.1 := fun z => by
    show spm _ ≫ z.1 = z.1
    rw [specMap_algebraMap_eq_id, Category.id_comp]
  have hres : g (TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u c) = μ.η (yv D M c) :=
    Subtype.ext ((e0 _).trans e.symm)
  have gi : ∀ a b : u.X.Pt (𝟙 _), g a = g b → a = b := fun a b h =>
    Subtype.ext ((e0 a).symm.trans ((congrArg Subtype.val h).trans (e0 b)))
  refine ⟨gi _ _ ?_, fun hq => ?_⟩
  · rw [map_nsmul, hres, ← map_nsmul, map_zero, hy]
    exact (μ.ker _).2 (sum_mem fun l _ => zsmul_mem (D.e_mem l) _)
  · have : yv D M c ∈ D.Λ := (μ.ker _).1 (by rw [← hres, hq, map_zero])
    exact D.e_ind M c _ this hy.symm

variable {T T' : Type} [CommRing T] [CommRing T'] {σ : T →+* T'}

theorem pullback_levelPoint_eq_restrict {j : Lev D} {u : NaiveModuliObject j T} {u' : NaiveModuliObject j T'} {a} (h : LevelBaseChange σ u u' a) (q c) :
    Obj.pu h.bc (𝟙 _) (spm σ) (Category.id_comp _) (TorsionPointCombination q u' c) = Pt.res u.X (spm σ) (Category.comp_id _) (TorsionPointCombination q u c) :=
  Subtype.ext (h.torsionPointCombination_comp q c)

theorem nsmul_up {j : Lev D} {u : NaiveModuliObject j T} {u' : NaiveModuliObject j T'} {a} (h : LevelBaseChange σ u u' a) (q c) (n : ℕ)
    (hz : n • TorsionPointCombination q u' c = 0) : spm σ ≫ (n • TorsionPointCombination q u c).1 = spm σ ≫ (0 : u.X.Pt (𝟙 _)).1 :=
  congrArg Subtype.val (show Pt.res u.X (spm σ) (Category.comp_id _) (n • TorsionPointCombination q u c) =
    Pt.res u.X (spm σ) (Category.comp_id _) 0 by
      rw [map_nsmul, ← pullback_levelPoint_eq_restrict h, ← map_nsmul, hz, map_zero, map_zero])

theorem nsmul_down {j : Lev D} {u : NaiveModuliObject j T} {u' : NaiveModuliObject j T'} {a} (h : LevelBaseChange σ u u' a) (q c) (n : ℕ)
    (hz : n • TorsionPointCombination q u c = 0) : n • TorsionPointCombination q u' c = 0 :=
  Obj.pushforwardPoint_injective h.bc (𝟙 _) (spm σ) (Category.id_comp _) (by
    rw [map_nsmul, pullback_levelPoint_eq_restrict h, ← map_nsmul, hz, map_zero, map_zero])

theorem zero_down {j : Lev D} {u : NaiveModuliObject j T} {u' : NaiveModuliObject j T'} {a} (h : LevelBaseChange σ u u' a) (q c)
    (hz : spm σ ≫ (TorsionPointCombination q u c).1 = spm σ ≫ (0 : u.X.Pt (𝟙 _)).1) : TorsionPointCombination q u' c = 0 :=
  sec_uniq h.bc ((h.torsionPointCombination_comp q c).trans hz) (sec_zero h.bc)

theorem tors_span (ob : ObjectBaseChange₂) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {s₀ : 𝓞 k →+* R} (S : Sh (i.full M hM) s₀) (hMu : IsUnit (M : R)) {F : Type} [Field F] [IsAlgClosed F]
    (s : R →+* F) (u : NaiveModuliObject (i.full M hM) F) (x : Sp F ⟶ S.X) (h : x ≫ S.c = S.pt s u) (y : u.X.P F)
    (hy : M • y = 0) : ∃ c, y.1 = (TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u c).1 := by
  have := S.red
  have : Flat S.f := S.flat
  have dn := ((cl R (FractionRing R)).2 S.X _ S.f _ _
    (IsPullback.of_hasPullback S.f (spm (algebraMap R (FractionRing R))))).2.1
  have : LocallyOfFiniteType S.f := by
    obtain ⟨h1, -⟩ := MiddleDegreeVanishing.SG.Hk.locallyOfFiniteType_and_isSeparated_of_qProj S.qp
    have := S.cl
    infer_instance
  haveI : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  obtain ⟨T, _, w, _, hw, -⟩ := ex_aff (x (closedPoint F)) ⊤ trivial
  haveI := noeth_of w
  have hr : Set.range x ⊆ Set.range w := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (closedPoint F)]; exact hw
  obtain ⟨τ, hτ⟩ := exists_ringHom_spm_eq (IsOpenImmersion.lift w x hr)
  have hx : spm τ ≫ w = x := by rw [hτ]; exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨s₁, hs₁⟩ := exists_ringHom_spm_eq (w ≫ S.f)
  obtain ⟨u₀, hu₀⟩ := S.pt_surj s₁ (w ≫ S.c) (by rw [Category.assoc]; exact hs₁.symm)
  have hτs : τ.comp s₁ = s := specMap_injective₇ (by
    rw [DvrValuativeLifting.specMap_comp_eq₃, hs₁, ← S.pt_over s u, ← h, ← hx]; simp only [Category.assoc])
  subst hτs
  obtain ⟨a, ha⟩ := LevelBaseChange.of_pt ob S.toMod s₁ u₀ u (by rw [hu₀, ← h, ← hx, Category.assoc])
  obtain ⟨ι, _, Ω, _, _, φ, sc, hφ, hsc, hgen⟩ := chart S.f dn w
  have hcomp : ∀ c, sc c = (φ c).comp s₁ := fun c => specMap_injective₇ (by
    rw [DvrValuativeLifting.specMap_comp_eq₃, hs₁]; exact (hsc c).1.symm)
  have hz0 : ∀ c, CharZero (Ω c) := fun c => charZero_of_injective_ringHom (hsc c).2
  choose uc ac hbc using fun c => (ob k D T (Ω c) (φ c)).1 _ u₀
  have hA : ∀ c, (uc c).Adm ((sc c).comp s₀) := fun c => (S.adm (sc c) (uc c) (hsc c).2).1
    ⟨spm (φ c) ≫ w, by
      rw [Category.assoc, ← hu₀, hcomp c, S.pt_bc s₁ (φ c) u₀ (uc c) (ac c) (hbc c)]⟩
  have hMT : IsUnit (M : T) := by simpa using hMu.map s₁
  have hT : ∀ c₀, M • TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u₀ c₀ = 0 := fun c₀ =>
    sec_up Ω φ hφ fun d => nsmul_up (.of_baseChange₂ (hbc d)) _ c₀ M (adm_q (hA d) c₀).1
  have hdown : ∀ c₀, M • TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u c₀ = 0 := fun c₀ =>
    nsmul_down ha _ c₀ M (hT c₀)
  have hzero : ∀ c₀, TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u c₀ = 0 → ∀ l, (M : ℤ) ∣ c₀ l := fun c₀ hz => by
    obtain ⟨O, hO⟩ := tors_open u₀.X M hM hMT (TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u₀ c₀) (hT c₀)
    have h1 : spm τ ≫ (TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u₀ c₀).1 = spm τ ≫ (0 : u₀.X.Pt (𝟙 _)).1 := by
      rw [← ha.torsionPointCombination_comp, hz]; exact sec_zero ha.bc
    have h2 := (hO _ (spm τ)).1 h1
    obtain ⟨c, hc⟩ := hgen ((spm τ) (closedPoint F))
    have h3 : (spm (φ c)) (closedPoint (Ω c)) ∈ O := hc.mem_open O.2 (h2 ⟨_, rfl⟩)
    have h4 := (hO _ (spm (φ c))).2 (by
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q (closedPoint (Ω c))]; exact h3)
    exact (adm_q (hA c) c₀).2 (zero_down (.of_baseChange₂ (hbc c)) _ c₀ h4)
  haveI : NeZero M := ⟨hM.ne'⟩
  let g := Pt.res u.X (spm (algebraMap F F)) (Category.comp_id _)
  have e0 : ∀ z : u.X.Pt (𝟙 _), (g z).1 = z.1 := fun z => by
    show spm _ ≫ z.1 = z.1
    rw [specMap_algebraMap_eq_id, Category.id_comp]
  have gi : ∀ a b : u.X.Pt (𝟙 _), g a = g b → a = b := fun a b h =>
    Subtype.ext ((e0 a).symm.trans ((congrArg Subtype.val h).trans (e0 b)))
  let rep : (Fin (2 * D.g) → ZMod M) → (Fin (2 * D.g) → ℤ) := fun c l => ((c l).val : ℤ)
  let f : (Fin (2 * D.g) → ZMod M) → {x : u.X.P F // M • x = 0} := fun c =>
    ⟨g (TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u (rep c)), by rw [← map_nsmul, hdown, map_zero]⟩
  have finj : Function.Injective f := fun c c' e => by
    have e2 := gi _ _ (congrArg Subtype.val e)
    have e3 : TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u (rep c - rep c') = 0 := by
      have : TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u (rep c - rep c') =
          TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u (rep c) - TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u (rep c') := by
        simp only [TorsionPointCombination, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [this, e2, sub_self]
    funext l
    have h6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (hzero _ e3 l)
    simpa [rep, sub_eq_zero] using h6
  have hcard : Nat.card {x : u.X.P F // M • x = 0} = M ^ (2 * D.g) :=
    Obj.card_tors u.X M (by simpa using (hMu.map (τ.comp s₁)).ne_zero)
  haveI : Finite {x : u.X.P F // M • x = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hM.ne')
  have fb := finj.bijective_of_nat_card_le (by simp [hcard, Nat.card_eq_fintype_card, ZMod.card])
  obtain ⟨c, hc⟩ := fb.2 ⟨y, hy⟩
  refine ⟨rep c, ?_⟩
  exact (congrArg (fun z : {x : u.X.P F // M • x = 0} => z.1.1) hc).symm.trans (e0 _)

theorem full_of_shimura_point (ob : ObjectBaseChange₂) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {s₀ : 𝓞 k →+* R} (S : Sh (i.full M hM) s₀) (hMu : IsUnit (M : R)) (s : R →+* T) (u : NaiveModuliObject (i.full M hM) T)
    (x : Sp T ⟶ S.X) (h : x ≫ S.c = S.pt s u) : Full (i := i.full M hM) (Fin.natAdd i.r) M u := by
  intro F _ _ w y hy
  obtain ⟨φ, rfl⟩ := exists_ringHom_spm_eq w
  obtain ⟨u', a, ha⟩ := (ob k D T F φ).1 _ u
  have e : spm (algebraMap F F) ≫ spm φ = spm φ := by rw [specMap_algebraMap_eq_id, Category.id_comp]
  obtain ⟨y', rfl⟩ := Obj.exists_pu_eq ha.1 _ _ e y
  obtain ⟨c, hc⟩ := tors_span ob cl S hMu (φ.comp s) u' (spm φ ≫ x)
    (by rw [Category.assoc, h, S.pt_bc s φ u u' a ha]) y'
    (Obj.pushforwardPoint_injective ha.1 _ _ e (by rw [map_nsmul, hy, map_zero]))
  exact ⟨c, by rw [Obj.pushforwardPoint_val, hc, (LevelBaseChange.of_baseChange₂ ha).torsionPointCombination_comp]⟩

end IwahoriModel.SG.HeckeGraphConditionDescent
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.SG.HeckeGraphConditionDescent
open _root_.MiddleDegreeVanishing.SG.HeckeGraphConditionDescent (chart)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf (ex_aff noeth_of)
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem exists_isPullback_genericFibre_pullback {R K : Type} [CommRing R] [Field K] [Algebra R K] {X' X'' XK' XK'' Z : SmallScheme₄} (f' : X' ⟶ Sp R)
    (f'' : X'' ⟶ Sp R) (fK' : XK' ⟶ Sp K) (fK'' : XK'' ⟶ Sp K) (j' : XK' ⟶ X') (j'' : XK'' ⟶ X'') (q : X'' ⟶ X')
    (g : Z ⟶ X') (jZ : XK' ⟶ Z) (hq : q ≫ f' = f'') (h' : IsPullback j' fK' f' (spm (algebraMap R K)))
    (h'' : IsPullback j'' fK'' f'' (spm (algebraMap R K))) (hZ : IsPullback jZ fK' (g ≫ f') (spm (algebraMap R K)))
    (e : jZ ≫ g = j') :
    ∃ jP : XK'' ⟶ pullback g q, IsPullback jP fK'' (pullback.fst g q ≫ g ≫ f') (spm (algebraMap R K)) := by
  subst hq
  have hw : (j'' ≫ q) ≫ f' = fK'' ≫ spm (algebraMap R K) := by rw [Category.assoc, h''.w]
  let qK := h'.lift (j'' ≫ q) fK'' hw
  have q1 : qK ≫ j' = j'' ≫ q := h'.lift_fst _ _ _
  have q2 : qK ≫ fK' = fK'' := h'.lift_snd _ _ _
  have t : IsPullback j'' qK q j' := IsPullback.of_bot (by rw [q2]; exact h'') q1.symm h'
  have w2 : (qK ≫ jZ) ≫ g = j'' ≫ q := by rw [Category.assoc, e, q1]
  let jP := pullback.lift (qK ≫ jZ) j'' w2
  have p1 : jP ≫ pullback.fst g q = qK ≫ jZ := pullback.lift_fst _ _ _
  have p2 : jP ≫ pullback.snd g q = j'' := pullback.lift_snd _ _ _
  have u : IsPullback jP qK (pullback.fst g q) jZ :=
    IsPullback.of_right (by rw [p2, e]; exact t) p1 (IsPullback.of_hasPullback g q).flip
  have := u.paste_vert hZ
  rw [q2] at this
  exact ⟨jP, this⟩

theorem fib (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChange₂) (rc : RelCalc) (act : Act)
    (ent : Entry) (lv : LevelStructureCalculus) (se : ShEx) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (et : EtForR) {i i' : Lev D} {δ : D.G} {R : Type}
    [CommRing R] [IsDedekindDomain R] [CharZero R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {S' : Sh i' s₀} {SK : Sh i ((algebraMap R K).comp s₀)}
    {S'K : Sh i' ((algebraMap R K).comp s₀)} {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X} {jM' : S'K.M ⟶ S'.M}
    {j' : S'K.X ⟶ S'.X} {aK : S'K.X ⟶ SK.X} {Z : SmallScheme₄} {c : Z ⟶ pullback S'.f S.f} {jZ : S'K.X ⟶ Z}
    (hs₀ : Function.Injective s₀) (hi : i.Ok s₀) (hi' : i'.Ok s₀) (hm : IsUnit (i.m : R)) (hm' : IsUnit (i'.m : R))
    (hsm : Smooth S'.f) (hG : IsModelGenericFibre S SK jM j) (hG' : IsModelGenericFibre S' S'K jM' j') (hk : HeckePointDescription SK S'K δ aK)
    (ha : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ)
    (hcl : IsClosedImmersion c) (e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j')
    (e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j)
    (hZ : IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)))
    (hfl : Flat (c ≫ pullback.fst S'.f S.f ≫ S'.f)) (x : S'.X) :
    ((c ≫ pullback.fst S'.f S.f) ⁻¹' {x}).Finite := by
  obtain ⟨m, hm0, hmu, hmδ⟩ := ha
  have h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ := fun y hy => (hmδ y hy).2
  have h2 : ∀ y ∈ D.Λ, m • δ • y ∈ D.Λ := fun y hy => (hmδ y hy).1
  obtain ⟨c₀, uc, hc0, hc⟩ := D.G_sim δ
  have hden := den_dvd h2 uc hc0 hc
  have hin : 0 < i.n := by have := i.hn; omega
  have hc₂ : 0 < c₀.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((m ^ 2 * c₀.den : ℕ) : ℚ) * c₀ = m ^ 2 * (c₀.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  let M := m ^ 2 * c₀.den * (m * (i.n * i.m * m))
  have hM : 0 < M := by have := c₀.den_pos; have := i.hm; positivity
  have hdu : IsUnit (c₀.den : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hden) (by
    rw [Nat.cast_pow]; exact hmu.pow 2)
  have hMu : IsUnit (M : R) := by
    simp only [M, Nat.cast_mul, Nat.cast_pow]
    exact ((hmu.pow 2).mul hdu).mul (hmu.mul ((hi.1.mul hm).mul hmu))
  have hd' : m * (i.n * i.m * m) ∣ M := Dvd.intro_left _ rfl
  let P : Par (i'.full M hM) i :=
    { q := Fin.natAdd i'.r, Y := fun c => m • δ⁻¹ • yv D M c, M := M, n₁ := m ^ 2 * c₀.den * i.t
      n₂ := c₀.num.natAbs * i'.t, hM := hM, h₂ := Nat.mul_pos hc₂ (by have := i'.ht; omega)
      hP := fun l => ex_c hm0 hM h1 h2 hd' (by
        rw [mul_comm, mul_smul, nsmul_inv _ hin]; exact nsmul_mem (D.e_mem l) _)
      hQ := fun s => ex_c hm0 hM h1 h2 hd' (by rw [mul_smul]; exact nsmul_mem (i.hx s) _) }
  obtain ⟨⟨S''⟩, hS⟩ := se k D (i'.full M hM) R s₀ hs₀ ⟨hi'.1, hi'.2.1, hi'.2.2⟩
  obtain ⟨S''K, -, j'', hp'', -, -⟩ := (hS S'').1 K (nonZeroDivisors R)
  obtain ⟨q, hqf, hqe, hqs, hqp⟩ := et k D i' M hM R s₀ S' S'' hs₀ hi' hm' hMu hsm
  have lf : ∀ {i₀ : Lev D} (S₀ : Sh i₀ s₀), LocallyOfFiniteType S₀.f := fun S₀ => by
    obtain ⟨h1, -⟩ := MiddleDegreeVanishing.SG.Hk.locallyOfFiniteType_and_isSeparated_of_qProj S₀.qp
    have := S₀.cl
    infer_instance
  have := lf S
  have := lf S'
  obtain ⟨g, hg⟩ : ∃ g, g = c ≫ pullback.fst S'.f S.f := ⟨_, rfl⟩
  rw [← hg]
  have hgf : g ≫ S'.f = c ≫ pullback.fst S'.f S.f ≫ S'.f := by rw [hg, Category.assoc]
  obtain ⟨jP, hP⟩ := exists_isPullback_genericFibre_pullback S'.f S''.f S'K.f S''K.f j' j'' q g jZ hqp.1 hG'.1 hp'' (by rw [hgf]; exact hZ)
    (by rw [hg]; exact e1)
  have hpr : pullback.fst g q ≫ g ≫ S'.f = pullback.snd g q ≫ S''.f := by
    rw [pullback.condition_assoc, hqp.1]
  haveI : Flat q := inferInstance
  haveI : Flat (pullback.fst g q) := MorphismProperty.pullback_fst (P := @Flat) _ _ ‹_›
  haveI : Flat (g ≫ S'.f) := by rw [hgf]; exact hfl
  have cc := (cl R K).2 _ S''K.X (pullback.fst g q ≫ g ≫ S'.f) S''K.f jP hP
  have dn := cc.2.1
  haveI : IsReduced (pullback g q) := cc.2.2.1 S''K.red
  haveI := lf S''
  haveI : LocallyOfFiniteType g := by rw [hg]; infer_instance
  haveI : LocallyOfFiniteType (pullback.fst g q) := by infer_instance
  haveI : IsLocallyNoetherian (pullback g q) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst g q ≫ g ≫ S'.f)
  have gen : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ pullback g q) (s : R →+* Ω),
      y ≫ pullback.fst g q ≫ g ≫ S'.f = spm s → Function.Injective s →
      ∃ (u : NaiveModuliObject (i'.full M hM) Ω) (v : NaiveModuliObject i Ω) (Φ : Hom u.X v.X),
        (y ≫ pullback.snd g q) ≫ S''.c = S''.pt s u ∧
        (y ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c = S.pt s v ∧ Cond P u v Φ := by
    intro Ω _ _ y s hy hs
    haveI : CharZero Ω := charZero_of_injective_ringHom hs
    obtain ⟨sK, rfl⟩ : ∃ sK : K →+* Ω, sK.comp (algebraMap R K) = s :=
      ⟨IsFractionRing.lift hs, RingHom.ext fun r => IsFractionRing.lift_algebraMap hs r⟩
    have dis : IsUnit (((sK.comp (algebraMap R K)).comp s₀) D.dis) := hi'.2.2.map (sK.comp (algebraMap R K))
    obtain ⟨u, hu⟩ := S''.pt_surj (sK.comp (algebraMap R K)) ((y ≫ pullback.snd g q) ≫ S''.c) (by
      rw [← hy, hpr]; simp only [Category.assoc])
    obtain ⟨p, hp⟩ := ((lv k D Ω _ (i'.full M hM) dis).1 u).1
      ((S''.adm _ u hs).1 ⟨y ≫ pullback.snd g q, hu.symm⟩)
    obtain ⟨p', hr⟩ := act k D Ω _ p δ dis
    obtain ⟨v, hv⟩ := ent k D Ω _ i p'
    obtain ⟨u₀, hu₀⟩ := ent k D Ω _ i' p
    have hq1 := hqp.2 Ω _ p p u u₀ (y ≫ pullback.snd g q) hs ((rc k D Ω _).1 p) hp hu₀ hu.symm
    have hw : (y ≫ pullback.fst g q) ≫ c ≫ pullback.fst S'.f S.f ≫ S'.f = spm sK ≫ spm (algebraMap R K) := by
      rw [← IwahoriModel.SG.DvrValuativeLifting.specMap_comp_eq₃, ← hy, ← hgf]; simp only [Category.assoc]
    let zK : Sp Ω ⟶ S'K.X := hZ.lift _ (spm sK) hw
    have z1 : zK ≫ jZ = y ≫ pullback.fst g q := hZ.lift_fst _ _ _
    have z2 : zK ≫ S'K.f = spm sK := hZ.lift_snd _ _ _
    have z3 : zK ≫ j' = (y ≫ pullback.snd g q) ≫ q := by
      rw [← e1, ← hg, ← Category.assoc, z1, Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨w, hw'⟩ := S'K.pt_surj sK (zK ≫ S'K.c) (by rw [Category.assoc]; exact z2)
    have hK : zK ≫ S'K.c = S'K.pt sK u₀ := by
      have e' : S'.pt (sK.comp (algebraMap R K)) w = S'.pt (sK.comp (algebraMap R K)) u₀ := by
        rw [← hG'.2.2 Ω sK w, hw', ← hq1, Category.assoc, ← hG'.2.1, ← Category.assoc, z3, Category.assoc]
      rw [← hw']
      exact (S'K.pt_iff sK w u₀).2 ((S'.pt_iff _ w u₀).1 e')
    have hvK := hk.2 Ω sK p p' u₀ v zK sK.injective hr hu₀ hv hK
    obtain ⟨Φ, C⟩ := cond_of_rel isog fac rc hm0 h1 ⟨uc, hc⟩ hc0 hc₂ he ((Dvd.intro _ rfl : m ^ 2 * c₀.den ∣ M))
      P rfl (fun _ => rfl) rfl rfl rfl hr hp hv
    refine ⟨u, v, Φ, hu.symm, ?_, C⟩
    have z4 : y ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f = zK ≫ aK ≫ j := by
      rw [← Category.assoc y, ← z1, Category.assoc, e2]
    rw [← hG.2.2 Ω sK v, ← hvK, z4]
    simp only [Category.assoc]
    rw [hG.2.1]
  have chartC : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (w : Sp T ⟶ pullback g q) [IsOpenImmersion w],
      ∃ (s : R →+* T) (u : NaiveModuliObject (i'.full M hM) T) (v : NaiveModuliObject i T) (Φ : Hom u.X v.X),
        (w ≫ pullback.snd g q) ≫ S''.c = S''.pt s u ∧
        (w ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c = S.pt s v ∧ Cond P u v Φ := by
    intro T _ _ w _
    obtain ⟨ι, _, Ω, _, _, φ, sc, hφ, hsc, -⟩ := chart _ dn w
    obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (w ≫ pullback.fst g q ≫ g ≫ S'.f)
    obtain ⟨u, hu⟩ := S''.pt_surj s ((w ≫ pullback.snd g q) ≫ S''.c) (by
      rw [hs, hpr]; simp only [Category.assoc])
    obtain ⟨v, hv⟩ := S.pt_surj s ((w ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c) (by
      rw [hs, hgf]
      simp only [Category.assoc]
      rw [pullback.condition])
    have hF := full_of_shimura_point ob cl S'' hMu s u _ hu.symm
    have un : ∀ n : ℕ, IsUnit (n : R) → IsUnit (n : T) := fun n h => by simpa using h.map s
    obtain ⟨Φ, C⟩ := cond_descent_of_isUnit bcE bcH isog fac ob P (un _ hMu)
      (un _ (show IsUnit ((i'.m * M : ℕ) : R) by rw [Nat.cast_mul]; exact hm'.mul hMu)) (un _ hi.1) u v hF ι Ω φ hφ
      fun d => by
        obtain ⟨u', v', Φ', f1, f2, C⟩ := gen (Ω d) (spm (φ d) ≫ w) (sc d)
          (by simpa only [Category.assoc] using (hsc d).1) (hsc d).2
        have hsd : sc d = (φ d).comp s := specMap_injective₇ (by
          rw [IwahoriModel.SG.DvrValuativeLifting.specMap_comp_eq₃, hs]; exact (hsc d).1.symm)
        obtain ⟨a, ha⟩ := LevelBaseChange.of_pt ob S''.toMod s u u' (by
          rw [← hsd, ← f1, hu]; simp only [Category.assoc])
        obtain ⟨b, hb⟩ := LevelBaseChange.of_pt ob S.toMod s v v' (by
          rw [← hsd, ← f2, hv]; simp only [Category.assoc])
        exact ⟨u', v', a, b, Φ', ha, hb, C⟩
    exact ⟨s, u, v, Φ, hu.symm, hv.symm, C⟩
  have ptC : ∀ (F : Type) [Field F] [IsAlgClosed F] (y : Sp F ⟶ pullback g q),
      ∃ (s : R →+* F) (u : NaiveModuliObject (i'.full M hM) F) (v : NaiveModuliObject i F) (Φ : Hom u.X v.X),
        (y ≫ pullback.snd g q) ≫ S''.c = S''.pt s u ∧
        (y ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f) ≫ S.c = S.pt s v ∧ Cond P u v Φ := by
    intro F _ _ y
    obtain ⟨T, _, w, _, hw, -⟩ := ex_aff (y (closedPoint F)) ⊤ trivial
    haveI := noeth_of w
    have hr : Set.range y ⊆ Set.range w := by
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p (closedPoint F)]; exact hw
    obtain ⟨τ, hτ⟩ := exists_ringHom_spm_eq (IsOpenImmersion.lift w y hr)
    have hy : spm τ ≫ w = y := by rw [hτ]; exact IsOpenImmersion.lift_fac _ _ _
    obtain ⟨s, u, v, Φ, f1, f2, C⟩ := chartC T w
    obtain ⟨u', a, ha⟩ := (ob k D T F τ).1 _ u
    obtain ⟨v', b, hb⟩ := (ob k D T F τ).1 _ v
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.1 hb.1
    refine ⟨τ.comp s, u', v', β Φ, ?_, ?_, C.down bcH (.of_baseChange₂ ha) (.of_baseChange₂ hb) (hβ Φ).1⟩
    · rw [S''.pt_bc s τ u u' a ha, ← f1, ← hy]; simp only [Category.assoc]
    · rw [S.pt_bc s τ v v' b hb, ← f2, ← hy]; simp only [Category.assoc]
  have inj : ∀ z₁ z₂ : ↥(pullback g q), pullback.snd g q z₁ = pullback.snd g q z₂ → z₁ = z₂ := by
    intro z₁ z₂ h
    obtain ⟨t, t1, t2⟩ := Scheme.Pullback.exists_preimage_pullback z₁ z₂ h
    obtain ⟨w, hw⟩ := ex_geom t
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = w ≫ pullback.fst (pullback.snd g q) (pullback.snd g q) := ⟨_, rfl⟩
    obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = w ≫ pullback.snd (pullback.snd g q) (pullback.snd g q) := ⟨_, rfl⟩
    have e : w₁ ≫ pullback.snd g q = w₂ ≫ pullback.snd g q := by
      rw [hw₁, hw₂, Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨s, u, v, Φ, f1, f2, C⟩ := ptC _ w₁
    obtain ⟨s', u', v', Φ', f1', f2', C'⟩ := ptC _ w₂
    have o1 : ((w₁ ≫ pullback.snd g q) ≫ S''.c) ≫ S''.π = spm s := by rw [f1, S''.pt_over]
    have o2 : ((w₂ ≫ pullback.snd g q) ≫ S''.c) ≫ S''.π = spm s' := by rw [f1', S''.pt_over]
    obtain rfl : s = s' := specMap_injective₇ (by rw [← o1, ← o2, e])
    obtain ⟨a, ha⟩ := LevelBaseChange.of_iso ((S''.pt_iff s u u').1 (by rw [← f1, ← f1', e]))
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.bc (LevelBaseChange.refl v').bc
    obtain ⟨θ, -, hθ⟩ := C.iso bcE isog fac (by simpa using hMu.map s) (full_of_shimura_point ob cl S'' hMu s u _ f1)
      (C'.down bcH ha (.refl v') (hβ Φ').1)
    have := S.cl
    have hsn : w₁ ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f = w₂ ≫ pullback.fst g q ≫ c ≫ pullback.snd S'.f S.f := by
      rw [← cancel_mono S.c, f2, f2']
      exact (S.pt_iff s v v').2 ⟨θ, hθ⟩
    have hfs : w₁ ≫ pullback.fst g q ≫ c ≫ pullback.fst S'.f S.f = w₂ ≫ pullback.fst g q ≫ c ≫ pullback.fst S'.f S.f := by
      have e3 : pullback.fst g q ≫ c ≫ pullback.fst S'.f S.f = pullback.snd g q ≫ q := by
        rw [← hg]; exact pullback.condition
      rw [e3, ← Category.assoc, ← Category.assoc, e]
    have hcc : (w₁ ≫ pullback.fst g q) ≫ c = (w₂ ≫ pullback.fst g q) ≫ c := by
      apply pullback.hom_ext <;> simp only [Category.assoc] <;> assumption
    have hww : w₁ = w₂ := pullback.hom_ext ((cancel_mono c).1 hcc) e
    have p1 : z₁ = w₁ (closedPoint _) := by
      rw [hw₁, Scheme.Hom.comp_apply, hw, t1]
    have p2 : z₂ = w₂ (closedPoint _) := by
      rw [hw₂, Scheme.Hom.comp_apply, hw, t2]
    rw [p1, p2, hww]
  have hB : (q ⁻¹' {x}).Finite := q.finite_preimage_singleton x
  have hsur : Surjective (pullback.fst g q) := MorphismProperty.pullback_fst (P := @Surjective) _ _ hqs
  have hch : ∀ z, pullback.fst g q (Classical.choose (hsur.surj z)) = z := fun z => Classical.choose_spec (hsur.surj z)
  refine Set.Finite.of_injOn (f := fun z => pullback.snd g q (Classical.choose (hsur.surj z))) ?_ ?_ hB
  · intro z hz
    have : (pullback.snd g q ≫ q) (Classical.choose (hsur.surj z)) = x := by
      rw [← pullback.condition, Scheme.Hom.comp_apply, hch]; exact hz
    rwa [Scheme.Hom.comp_apply] at this
  · intro z₁ _ z₂ _ h
    rw [← hch z₁, ← hch z₂, inj _ _ h]

end IwahoriModel.SG.HeckeGraphConditionDescent
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def HeckeClosureQuasiFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (Z : SmallScheme₄) (c : Z ⟶ pullback S'.f S.f) (jZ : S'K.X ⟶ Z),
  HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK → Smooth S'.f →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  IsClosedImmersion c → jZ ≫ c ≫ pullback.fst S'.f S.f = j' →
  jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j →
  IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)) →
  Flat (c ≫ pullback.fst S'.f S.f ≫ S'.f) →
  (∀ x : S'.X, ((c ≫ pullback.fst S'.f S.f) ⁻¹' {x}).Finite) ∧
  ∀ (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ S'.X) (z : Sp L ⟶ Z) (s : R →+* T), x ≫ S'.f = spm s →
    Function.Injective s → z ≫ c ≫ pullback.fst S'.f S.f = spm (algebraMap T L) ≫ x →
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧
      spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f

theorem heckeClosureQuasiFinite_holds (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChange₂) (rc : RelCalc) (act : Act)
    (ent : Entry) (lv : LevelStructureCalculus) (se : ShEx) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (et : EtForR) (gi : GoodIso) : HeckeClosureQuasiFinite := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK Z c jZ hd hsm ha hcl e1 e2 hZ hfl
  obtain ⟨hs₀, hi, hi', -, hm, hm', hG, hG', hk, -⟩ := id hd
  exact ⟨fun x => HeckeGraphConditionDescent.fib bcE bcH isog fac ob rc act ent lv se cl et hs₀ hi hi' hm hm' hsm hG hG' hk ha hcl e1 e2 hZ
    hfl x, fun T L _ _ _ _ _ _ _ x z s hx hs hz => HeckeGraphConditionDescent.heckeClosure_valuative se ob gi hd e1 e2 hZ T L x z s hx hs hz⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Polynomial
open scoped TensorProduct nonZeroDivisors
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def FiniteBirationalIsIso : Prop := ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (X XK Z : SmallScheme₄) (f : X ⟶ Sp R) (fK : XK ⟶ Sp K) (j : XK ⟶ X) (q : Z ⟶ X) (s : XK ⟶ Z),
  IsPullback j fK f (spm (algebraMap R K)) → Smooth f → IsFinite q → Flat (q ≫ f) →
  IsPullback s fK (q ≫ f) (spm (algebraMap R K)) → s ≫ q = j → IsIso q
namespace FiniteBirationalGraphMap
theorem core {R A B : Type} [CommRing R] [IsDomain R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Module.Finite A B] (tA : ∀ r : R, r ≠ 0 → ∀ a : A, r • a = 0 → a = 0)
    (tB : ∀ r : R, r ≠ 0 → ∀ b : B, r • b = 0 → b = 0) (h1 : Function.Injective (algebraMap A B))
    (h2 : ∀ b : B, ∃ (r : R) (a : A), r ≠ 0 ∧ r • b = algebraMap A B a)
    (hm : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m) ∧
      IsIntegrallyClosed (Localization.AtPrime m)) : Function.Bijective (algebraMap A B) := by
  refine ⟨h1, fun b => ?_⟩
  obtain ⟨r, a, hr, hb⟩ := h2 b
  set s : A := algebraMap R A r with hs
  have hsb : algebraMap A B s * b = algebraMap A B a := by
    rw [← hb, Algebra.smul_def, hs, ← IsScalarTower.algebraMap_apply]
  obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  have hroot : eval₂ (RingHom.id A) a (scaleRoots p s) = 0 := by
    apply h1
    have h3 := scaleRoots_eval₂_mul (p := p) (algebraMap A B) b s
    rw [hpb, mul_zero, hsb] at h3
    rw [map_zero, ← h3, hom_eval₂]
    simp
  let J : Ideal A :=
    { carrier := {x | ∃ y, x * a = s * y}
      add_mem' := fun {x x'} ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', by rw [add_mul, hy, hy', mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c x ⟨y, hy⟩ => ⟨c * y, by
        rw [smul_eq_mul, mul_assoc, hy, mul_left_comm]⟩ }
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hmax, hJm⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨hd, hi⟩ := hm m
    let L := Localization.AtPrime m
    let F := FractionRing L
    let f : L →+* F := algebraMap L F
    let g : A →+* L := algebraMap A L
    have hf : Function.Injective f := IsFractionRing.injective L F
    have hs0 : g s ≠ 0 := fun h => by
      obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl L s).1 h
      have : (c : A) = 0 := tA r hr _ (by
        rw [Algebra.smul_def, ← hs, mul_comm]; exact hc)
      exact c.2 (this ▸ m.zero_mem)
    have hfs : f (g s) ≠ 0 := fun h => hs0 (hf (by rw [h, map_zero]))
    let x : F := f (g a) / f (g s)
    have hx : f (g s) * x = f (g a) := mul_div_cancel₀ _ hfs
    have hxr : eval₂ f x (p.map g) = 0 := by
      have h3 := scaleRoots_eval₂_mul (p := p.map g) f x (g s)
      rw [hx] at h3
      have h4 : eval₂ f (f (g a)) (scaleRoots (p.map g) (g s)) = 0 := by
        rw [← map_scaleRoots p s g (by rw [hp.leadingCoeff, map_one]; exact one_ne_zero), eval₂_map]
        have := hom_eval₂ (scaleRoots p s) (RingHom.id A) (f.comp g) a
        rw [hroot, map_zero, RingHom.comp_id] at this
        exact this.symm
      rw [h4] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ hfs)
    have hxi : IsIntegral L x := ⟨p.map g, hp.map g, hxr⟩
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxi
    have hst : g s * t = g a := hf (by rw [map_mul, ht, hx])
    obtain ⟨y, u, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl t
    have h5 : g (s * y) = g (a * u) := by
      rw [map_mul, map_mul, ← hst, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl L).1 h5
    have hcu : (c * u : A) ∈ J := ⟨c * y, by
      have : (c : A) * (s * y) = c * (a * u) := hc
      linear_combination -this⟩
    exact (m.primeCompl.mul_mem c.2 u.2) (hJm hcu)
  obtain ⟨a', ha'⟩ : (1 : A) ∈ J := hJ ▸ Submodule.mem_top
  refine ⟨a', ?_⟩
  have : r • (algebraMap A B a' - b) = 0 := by
    rw [smul_sub, hb, Algebra.smul_def, IsScalarTower.algebraMap_apply R A B, ← hs, ← map_mul, ← one_mul a, ha']
    simp [hs]
  exact sub_eq_zero.1 (tB r hr _ this)
theorem spec_case {R K A B : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Module.Finite A B] [Module.Flat R A]
    [Module.Flat R B] {W : SmallScheme₄} (j : W ⟶ Sp A) (fK : W ⟶ Sp K) (s : W ⟶ Sp B)
    (hj : IsPullback j fK (spm (algebraMap R A)) (spm (algebraMap R K)))
    (hs : IsPullback s fK (spm (algebraMap R B)) (spm (algebraMap R K))) (e : s ≫ spm (algebraMap A B) = j)
    (hm : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m) ∧
      IsIntegrallyClosed (Localization.AtPrime m)) : Function.Bijective (algebraMap A B) := by
  have pA := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R K A).flip
  have pB := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R K B).flip
  let g : K ⊗[R] A →ₐ[K] K ⊗[R] B := Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom R A B)
  let ψ := Spec.map (CommRingCat.ofHom g.toRingHom)
  have hψ : ψ = (hs.isoIsPullback _ _ pB).inv ≫ (hj.isoIsPullback _ _ pA).hom := by
    apply pA.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, ← e, IsPullback.isoIsPullback_inv_fst_assoc, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 1
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, IsPullback.isoIsPullback_inv_snd, ← Spec.map_comp]
      congr 1
      ext a
      simp [g]
  have hbij : Function.Bijective g := by
    have : IsIso ψ := by rw [hψ]; infer_instance
    exact isIso_SpecMap_iff.1 this
  let mA : A →ₗ[R] K ⊗[R] A := TensorProduct.mk R K A 1
  let mB : B →ₗ[R] K ⊗[R] B := TensorProduct.mk R K B 1
  have lA : IsLocalizedModule R⁰ mA :=
    (isLocalizedModule_iff_isBaseChange R⁰ K mA).2 (TensorProduct.isBaseChange R A K)
  have lB : IsLocalizedModule R⁰ mB :=
    (isLocalizedModule_iff_isBaseChange R⁰ K mB).2 (TensorProduct.isBaseChange R B K)
  have hg : ∀ a, g (mA a) = mB (algebraMap A B a) := fun a => by simp [g, mA, mB]
  have tA : ∀ r : R, r ≠ 0 → ∀ a : A, r • a = 0 → a = 0 := fun r hr a h => by
    simpa [hr] using h
  have tB : ∀ r : R, r ≠ 0 → ∀ b : B, r • b = 0 → b = 0 := fun r hr a h => by
    simpa [hr] using h
  refine core tA tB (fun a a' h => ?_) (fun b => ?_) hm
  · have h2 : mA a = mA a' := hbij.1 (by rw [hg, hg, h])
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists R⁰ mA).1 h2
    have h3 : (c : R) • (a - a') = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hc
    exact sub_eq_zero.1 (tA c (nonZeroDivisors.ne_zero c.2) _ h3)
  · obtain ⟨y, hy⟩ := hbij.2 (mB b)
    obtain ⟨⟨a, r⟩, hr⟩ := IsLocalizedModule.surj R⁰ mA y
    have h2 : mB ((r : R) • b) = mB (algebraMap A B a) := by
      rw [← hg, ← hr, map_smul, ← hy]
      exact (map_smul (g.restrictScalars R) (r : R) y).symm
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists R⁰ mB).1 h2
    refine ⟨c * r, (c : R) • a, mul_ne_zero (nonZeroDivisors.ne_zero c.2) (nonZeroDivisors.ne_zero r.2), ?_⟩
    rw [mul_smul]
    exact hc.trans (map_smul (IsScalarTower.toAlgHom R A B) (c : R) a).symm
theorem aff_case {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X XK Z : SmallScheme₄} [IsAffine X] (f : X ⟶ Sp R) (fK : XK ⟶ Sp K) (j : XK ⟶ X) (q : Z ⟶ X) (s : XK ⟶ Z)
    (hj : IsPullback j fK f (spm (algebraMap R K))) [Smooth f] [IsFinite q] [Flat (q ≫ f)]
    (hs : IsPullback s fK (q ≫ f) (spm (algebraMap R K))) (e : s ≫ q = j) : IsIso q := by
  have : IsAffine Z := isAffine_of_isAffineHom q
  let ρ : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let φ : Γ(X, ⊤) →+* Γ(Z, ⊤) := q.appTop.hom
  let _ : Algebra R Γ(X, ⊤) := ρ.toAlgebra
  let _ : Algebra Γ(X, ⊤) Γ(Z, ⊤) := φ.toAlgebra
  let _ : Algebra R Γ(Z, ⊤) := (φ.comp ρ).toAlgebra
  have : IsScalarTower R Γ(X, ⊤) Γ(Z, ⊤) := .of_algebraMap_eq' rfl
  have hf : X.isoSpec.inv ≫ f = spm (algebraMap R Γ(X, ⊤)) := by
    have h := Scheme.isoSpec_inv_naturality f
    rw [← h, Scheme.isoSpec_Spec_inv]
    exact (Spec.map_comp _ _).symm
  have hq : Z.isoSpec.inv ≫ q = spm (algebraMap Γ(X, ⊤) Γ(Z, ⊤)) ≫ X.isoSpec.inv :=
    (Scheme.isoSpec_inv_naturality q).symm
  have hf' : Z.isoSpec.inv ≫ q ≫ f = spm (algebraMap R Γ(Z, ⊤)) := by
    rw [← Category.assoc, hq, Category.assoc, hf]
    exact (Spec.map_comp _ _).symm
  have : Module.Finite Γ(X, ⊤) Γ(Z, ⊤) := q.finite_appTop
  have : Module.Flat R Γ(X, ⊤) := by
    have : Flat (spm (algebraMap R Γ(X, ⊤))) := hf ▸ inferInstance
    exact Flat.SpecMap_iff.1 this
  have : Module.Flat R Γ(Z, ⊤) := by
    have : Flat (spm (algebraMap R Γ(Z, ⊤))) := hf' ▸ inferInstance
    exact Flat.SpecMap_iff.1 this
  have hj' : IsPullback (j ≫ X.isoSpec.hom) fK (spm (algebraMap R Γ(X, ⊤))) (spm (algebraMap R K)) :=
    hj.of_iso (Iso.refl _) X.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [← hf]) (by simp)
  have hs' : IsPullback (s ≫ Z.isoSpec.hom) fK (spm (algebraMap R Γ(Z, ⊤))) (spm (algebraMap R K)) :=
    hs.of_iso (Iso.refl _) Z.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [← hf']) (by simp)
  have e' : (s ≫ Z.isoSpec.hom) ≫ spm (algebraMap Γ(X, ⊤) Γ(Z, ⊤)) = j ≫ X.isoSpec.hom := by
    rw [← e, Category.assoc, Category.assoc, ← cancel_mono X.isoSpec.inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← hq, Iso.hom_inv_id_assoc]
  have hb := spec_case (R := R) (K := K) _ fK _ hj' hs' e' fun m _ => by
    let y : PrimeSpectrum Γ(X, ⊤) := ⟨m, inferInstance⟩
    have hy : (isAffineOpen_top X).fromSpec y ∈ (⊤ : X.Opens) := trivial
    have hl := (isAffineOpen_top X).isLocalization_stalk' y hy
    let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨(isAffineOpen_top X).fromSpec y, hy⟩ : (⊤ : X.Opens))
    have hl' : IsLocalization m.primeCompl (X.presheaf.stalk ((isAffineOpen_top X).fromSpec y)) := hl
    let ee := IsLocalization.algEquiv m.primeCompl (X.presheaf.stalk ((isAffineOpen_top X).fromSpec y))
      (Localization.AtPrime m)
    let e₀ := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    have : IsDomain Γ(Sp R, ⊤) := e₀.toMulEquiv.isDomain
    have : IsIntegrallyClosed Γ(Sp R, ⊤) := IsIntegrallyClosed.of_equiv e₀.symm
    obtain ⟨h1, h2⟩ := Smooth.isDomain_and_isIntegrallyClosed_stalk f ((isAffineOpen_top X).fromSpec y)
    exact ⟨ee.symm.toRingEquiv.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv ee.toRingEquiv⟩
  have : IsIso (spm (algebraMap Γ(X, ⊤) Γ(Z, ⊤))) := isIso_SpecMap_iff.2 hb
  have h3 : q = Z.isoSpec.hom ≫ spm (algebraMap Γ(X, ⊤) Γ(Z, ⊤)) ≫ X.isoSpec.inv := by rw [← hq, Iso.hom_inv_id_assoc]
  rw [h3]
  infer_instance
end FiniteBirationalGraphMap
theorem finiteBirationalIsIso_holds : FiniteBirationalIsIso := by
  intro R K _ _ _ _ _ X XK Z f fK j q s hj hsm hfin hfl hs e
  subst e
  refine (MorphismProperty.isomorphisms.iff q).1 (IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x => ?_)
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  refine ⟨U, hx, ?_⟩
  have : IsAffine U := hU
  have h2 := (isPullback_morphismRestrict s (q ⁻¹ᵁ U)).paste_vert hs
  have e1 : (q ⁻¹ᵁ U).ι ≫ q ≫ f = q ∣_ U ≫ U.ι ≫ f := by rw [morphismRestrict_ι_assoc]
  rw [e1] at h2
  have : Flat (q ∣_ U ≫ U.ι ≫ f) := e1 ▸ inferInstance
  exact FiniteBirationalGraphMap.aff_case (U.ι ≫ f) _ _ (q ∣_ U) _ ((isPullback_morphismRestrict (s ≫ q) U).paste_vert hj) h2
    (morphismRestrict_comp s q U).symm
namespace FiniteBirationalGraphMap
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem quasiProjective_structureMap {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : IsFiniteOverQuasiProjective S.f := by
  obtain ⟨m, M, h, j, hh, hj, hq, e⟩ := S.qp
  have := S.cl
  exact ⟨m, M, S.c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩
theorem fin_f {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) :
    LocallyOfFiniteType S.f ∧ QuasiCompact S.f ∧ IsSeparated S.f :=
  ⟨(HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (quasiProjective_structureMap S)).1, ShimuraModelExistence.of_qproj _ (quasiProjective_structureMap S), (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (quasiProjective_structureMap S)).2⟩
theorem graph_map (gc : GraphClosed) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (cp : FlatCorrValuativeProper) (hc : HeckeClosureQuasiFinite) {i i' : Lev D} {δ : D.G}
    {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {S' : Sh i' s₀} {SK : Sh i ((algebraMap R K).comp s₀)}
    {S'K : Sh i' ((algebraMap R K).comp s₀)} {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X} {jM' : S'K.M ⟶ S'.M} {j' : S'K.X ⟶ S'.X}
    {aK : S'K.X ⟶ SK.X} (hd : HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK)
    (hMa : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) (hsm : Smooth S'.f) :
    ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ j' ≫ a = aK ≫ j := by
  obtain ⟨-, -, -, -, -, -, ⟨hpb, -, -⟩, ⟨hpb', -, -⟩, ⟨ha1, -⟩, -⟩ := id hd
  obtain ⟨hl, hq, hs⟩ := fin_f S
  obtain ⟨hl', hq', hs'⟩ := fin_f S'
  obtain ⟨-, -, hsK'⟩ := fin_f SK
  have h₁ : j' ≫ S'.f = (aK ≫ j) ≫ S.f := by
    rw [hpb'.w, Category.assoc aK j S.f, hpb.w, ← Category.assoc aK, ha1]
  have h₂ : pullback.lift j' (aK ≫ j) h₁ ≫ pullback.fst S'.f S.f ≫ S'.f = S'K.f ≫ spm (algebraMap R K) := by
    rw [pullback.lift_fst_assoc, hpb'.w]
  have hg := gc R K S'.X S.X S'K.X SK.X S'.f S.f S'K.f SK.f j' j aK hpb' hpb hsK' ha1 h₁ h₂
  obtain ⟨Z, c, jZ, hcl, hjc, hZpb, hfl⟩ := (cl R K).1 (pullback S'.f S.f) S'K.X (pullback.fst S'.f S.f ≫ S'.f)
    S'K.f (pullback.lift j' (aK ≫ j) h₁) h₂ hg
  have e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j' := by rw [← Category.assoc, hjc, pullback.lift_fst]
  have e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j := by rw [← Category.assoc, hjc, pullback.lift_snd]
  obtain ⟨exists_place_above₆, hdvr⟩ := hc k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK Z c jZ hd hsm hMa hcl e1 e2 hZpb hfl
  have hw : (c ≫ pullback.snd S'.f S.f) ≫ S.f = (c ≫ pullback.fst S'.f S.f) ≫ S'.f := by
    simp only [Category.assoc, pullback.condition]
  have hsym : pullback.lift _ _ hw = c ≫ (pullbackSymmetry S'.f S.f).hom := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  have hpr : IsProper (c ≫ pullback.fst S'.f S.f) := cp R S'.X S.X Z S'.f S.f _ _ hw (quasiProjective_structureMap S) hl
    (by rw [hsym]; infer_instance) (by simpa only [Category.assoc] using hfl)
    (fun T L _ _ _ _ _ _ _ x z s hx hs hz => by
      simpa only [Category.assoc] using hdvr T L x z s hx hs (by simpa only [Category.assoc] using hz))
  have : LocallyQuasiFinite (c ≫ pullback.fst S'.f S.f) := locallyQuasiFinite_iff_finite_preimage_singleton.2 exists_place_above₆
  have hI : IsIso (c ≫ pullback.fst S'.f S.f) := finiteBirationalIsIso_holds R K S'.X S'K.X Z S'.f S'K.f j' _ jZ hpb' hsm
    (IsFinite.of_isProper_of_locallyQuasiFinite _) (by simpa only [Category.assoc] using hfl)
    (by simpa only [Category.assoc] using hZpb) e1
  have e3 : j' ≫ inv (c ≫ pullback.fst S'.f S.f) = jZ := by
    rw [← e1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨inv (c ≫ pullback.fst S'.f S.f) ≫ c ≫ pullback.snd S'.f S.f, ?_, ?_⟩
  · simp only [Category.assoc, ← pullback.condition]
    rw [← Category.assoc c, IsIso.inv_hom_id_assoc]
  · rw [← Category.assoc, e3, e2]
end FiniteBirationalGraphMap
theorem heckeMapExtends_q (cp : FlatCorrValuativeProper) (hc : HeckeClosureQuasiFinite) : HeckeMapExtends := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK hd hMa _ hsm
  exact FiniteBirationalGraphMap.graph_map graphClosed_holds clos_holds cp hc hd hMa hsm
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
theorem heckeMapsOverDedekind_holds (hF : HeckeMapsOverField) (se : ShEx) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (gc : GraphClosed)
    (cp : FlatCorrValuativeProper) (hc : HeckeClosureQuasiFinite) (he : HeckeExtensionOverDedekind) : HeckeMapsOverDedekind := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' hs₀ hi hi' hK hm hm' hsmS hsm hMa
  let K := FractionRing R
  obtain ⟨SK, jM, j, hpb, hc1, hpt⟩ := ((se k D i R s₀ hs₀ hi).2 S).1 K (nonZeroDivisors R)
  obtain ⟨S'K, jM', j', hpb', hc1', hpt'⟩ := ((se k D i' R s₀ hs₀ hi').2 S').1 K (nonZeroDivisors R)
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hsK : Function.Injective ((algebraMap R K).comp s₀) := (IsFractionRing.injective R K).comp hs₀
  have hMaK : ∃ M : ℕ, 0 < M ∧ IsUnit (M : K) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ := by
    obtain ⟨M, hM0, hMu, hMl⟩ := hMa
    exact ⟨M, hM0, by simpa using hMu.map (algebraMap R K), hMl⟩
  obtain ⟨aK, ha1, -, -, hpts, hiso⟩ := hF k D i i' δ K ((algebraMap R K).comp s₀) SK S'K hsK hK hMaK
    (fun x hx => IsUnit.mk0 x hx)
  have hd : HeckeModelHypotheses δ S S' SK S'K jM j jM' j' aK :=
    ⟨hs₀, hi, hi', hK, hm, hm', ⟨hpb, hc1, hpt⟩, ⟨hpb', hc1', hpt'⟩, ⟨ha1, fun Ω _ _ _ s p p' u u' x _ => hpts Ω s p p' u u' x⟩, hiso⟩
  obtain ⟨a, ha, hj⟩ := FiniteBirationalGraphMap.graph_map gc cl cp hc hd hMa hsm
  obtain ⟨hfin, het, hpt2, hiso2⟩ := he k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK a hd hMa hsmS hsm ha hj
  exact ⟨a, ha, hfin, het, hpt2.2, hiso2⟩
end IwahoriModel.SG
end
end
