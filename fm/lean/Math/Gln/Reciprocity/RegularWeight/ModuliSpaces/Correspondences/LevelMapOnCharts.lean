import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.FiniteEtale
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel
namespace IsogenyChartGluing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HomBaseChange)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (etCount)

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}
  {J' : HeckeCorrespondenceScheme X'.cx w j} {J : HeckeCorrespondenceScheme X.cx w j} {a : X'.S.X ⟶ X.S.X} {δ : b.D.G} {A : Type} [CommRing A]
  [IsNoetherianRing A] {w₀ : Sp A ⟶ J'.C}

theorem pt_core' (hO : ObjAt) (bh : HomBaseChange) (ob : ObjectBaseChange₂) (tl : IsogenyThroughLevelPoints.HeckeInputs) (C : ChartA J' a δ A w₀) {B : Type}
    [CommRing B] {β : A →+* B} {y₀ : Sp B ⟶ J.C} {I : Ideal B} (hI : Crit C β y₀ I) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (σ : B →+* Ω) (τ : A →+* Ω) (e : σ.comp β = τ)
    (hinj : Function.Injective (τ.comp C.s)) {G : b.D.G} (hc : Commute δ G) {p p' q q' : InfiniteLevelPoint b.D ((τ.comp C.s).comp b.s₀)}
    (h' : IsPt J' (τ.comp C.s) G (spm τ ≫ w₀) p p') (hq : Rel δ p q) (hq' : Rel δ p' q')
    (h : IsPt J (τ.comp C.s) G (spm σ ≫ y₀) q q') : I ≤ RingHom.ker σ := by
  subst e
  exact pt_core hO bh ob tl C hI σ hinj hc h' hq hq' h
end

theorem rel_conj {b : TowerBaseData} {δ : b.D.G} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 b.k →+* Ω}
    {G : b.D.G} (hc : Commute δ G) {p p' q q' : InfiniteLevelPoint b.D s} (h : Rel G p p') (hq : Rel δ p q) (hq' : Rel δ p' q') :
    Rel G q q' := by
  have R := Done.relCalc b.k b.D Ω s
  have := R.2.1 _ _ _ _ _ (R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ hq) h) hq'
  rwa [mul_assoc, ← hc.eq, inv_mul_cancel_left] at this

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}
  {J' : HeckeCorrespondenceScheme X'.cx w j} {J : HeckeCorrespondenceScheme X.cx w j} {a : X'.S.X ⟶ X.S.X} {δ : b.D.G} {A : Type} [CommRing A]
  [IsNoetherianRing A] {w₀ : Sp A ⟶ J'.C}

theorem chart (hK : KillsKernelIsClosed) (hO : ObjAt) (bh : HomBaseChange) (ob : ObjectBaseChange₂) (tl : IsogenyThroughLevelPoints.HeckeInputs) (hD : IsogenyLatticeDictionary) (hP : HeckeCorrGeometricPoints)
    (hk : HeckePointDescription X.S X'.S δ a) {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace b.D b.L w v)
    (hcm : ∀ g, Commute δ (lw.inc g)) (h1 : 1 ≤ j) (h2 : j ≤ 2 * Rank.r) (C : ChartA J' a δ A w₀)
    [IsOpenImmersion w₀] :
    ∃ mW : Sp A ⟶ J.C, mW ≫ J.c₂ = w₀ ≫ J'.c₂ ≫ a ∧ mW ≫ J.c₁ = w₀ ≫ J'.c₁ ≫ a ∧ ChartIsogenySquare C mW ∧
      PtZero v lw J' J δ w₀ mW := by
  have ha : a ≫ X.cx.S.f = X'.cx.S.f := hk.1
  let L := pullback.lift J.c₁ J.c₂ J.ov
  let L' : Sp A ⟶ pullback X.cx.S.f X.cx.S.f := pullback.lift (w₀ ≫ J'.c₁ ≫ a) (w₀ ≫ J'.c₂ ≫ a)
    (by simp only [Category.assoc, ha]; exact congrArg (w₀ ≫ ·) J'.ov)
  have : IsFinite L := J.fin
  have : IsAffine (pullback L L') := isAffine_of_isAffineHom (pullback.snd L L')
  obtain ⟨B, _, ⟨eP⟩⟩ : ∃ (B : Type) (_ : CommRing B), Nonempty (pullback L L' ≅ Sp B) :=
    ⟨Γ(pullback L L', ⊤), inferInstance, ⟨(pullback L L').isoSpec⟩⟩
  have : IsLocallyNoetherian (pullback L L') := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd L L')
  have : IsLocallyNoetherian (Sp B) := isLocallyNoetherian_of_isOpenImmersion eP.inv
  have : IsNoetherianRing B := isLocallyNoetherian_Spec.mp this
  obtain ⟨β, hβ⟩ := TopCorrLegsMono.exists_ring (eP.inv ≫ pullback.snd L L')
  have c₂ : pullback.fst L L' ≫ J.c₂ = pullback.snd L L' ≫ w₀ ≫ J'.c₂ ≫ a := by
    have := pullback.condition (f := L) (g := L') =≫ pullback.snd X.cx.S.f X.cx.S.f
    simp only [Category.assoc, L, L'] at this
    erw [pullback.lift_snd, pullback.lift_snd] at this
    exact this
  have c₁ : pullback.fst L L' ≫ J.c₁ = pullback.snd L L' ≫ w₀ ≫ J'.c₁ ≫ a := by
    have := pullback.condition (f := L) (g := L') =≫ pullback.fst X.cx.S.f X.cx.S.f
    simp only [Category.assoc, L, L'] at this
    erw [pullback.lift_fst, pullback.lift_fst] at this
    exact this
  have l₂ : (eP.inv ≫ pullback.fst L L') ≫ J.c₂ = spm β ≫ w₀ ≫ J'.c₂ ≫ a := by
    rw [hβ, Category.assoc, c₂, Category.assoc]
  have l₁ : (eP.inv ≫ pullback.fst L L') ≫ J.c₁ = spm β ≫ w₀ ≫ J'.c₁ ≫ a := by
    rw [hβ, Category.assoc, c₁, Category.assoc]
  obtain ⟨I, hI⟩ := ideal_ex hK hO bh ob C β _ l₂ l₁
  obtain ⟨π, hπ⟩ : ∃ π : Sp (B ⧸ I) ⟶ Sp A, π = spm ((Ideal.Quotient.mk I).comp β) := ⟨_, rfl⟩
  have hπ' : π = spm (Ideal.Quotient.mk I) ≫ eP.inv ≫ pullback.snd L L' := by rw [hπ, specMap_comp_three_rings, hβ]
  have : IsFinite (pullback.snd L L') := MorphismProperty.pullback_snd (P := @IsFinite) _ _ J.fin
  have : IsClosedImmersion (spm (Ideal.Quotient.mk I)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsFinite π := by rw [hπ']; infer_instance
  have mπ : Mono π := etCount.1 _ _ π fun T _ _ _ z z' e => by
    obtain ⟨κ, rfl⟩ := TopCorrLegsMono.exists_ring z
    obtain ⟨κ', rfl⟩ := TopCorrLegsMono.exists_ring z'
    have k₁ : I ≤ RingHom.ker (κ.comp (Ideal.Quotient.mk I)) := fun x hx => by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    have k₂ : I ≤ RingHom.ker (κ'.comp (Ideal.Quotient.mk I)) := fun x hx => by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    have eβ : (κ'.comp (Ideal.Quotient.mk I)).comp β = (κ.comp (Ideal.Quotient.mk I)).comp β :=
      HeckeLevelMaps.HeckeMapGenericPoints.specMap_injective₁₄ (by rw [hπ, ← specMap_comp_three_rings, ← specMap_comp_three_rings] at e; exact e.symm)
    have e₀ := mono_core hO bh ob tl C hI _ _ k₁ k₂ eβ
    have hP : spm (κ.comp (Ideal.Quotient.mk I)) ≫ eP.inv = spm (κ'.comp (Ideal.Quotient.mk I)) ≫ eP.inv := by
      apply pullback.hom_ext
      · simpa only [Category.assoc] using e₀
      · rw [Category.assoc, Category.assoc, ← hβ, ← specMap_comp_three_rings, ← specMap_comp_three_rings, eβ]
    have e₁ := HeckeLevelMaps.HeckeMapGenericPoints.specMap_injective₁₄ ((cancel_mono eP.inv).1 hP)
    rw [Ideal.Quotient.ringHom_ext e₁]
  have : IsClosedImmersion π := (IsClosedImmersion.iff_isProper_and_mono π).2 ⟨inferInstance, mπ⟩
  have key : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (τ : A →+* Ω), Function.Injective (τ.comp C.s) →
      ∀ (G : b.D.G), Commute δ G → ∀ (p p' q q' : InfiniteLevelPoint b.D ((τ.comp C.s).comp b.s₀)) (z' : Sp Ω ⟶ J.C),
      IsPt J' (τ.comp C.s) G (spm τ ≫ w₀) p p' → Rel δ p q → Rel δ p' q' → IsPt J (τ.comp C.s) G z' q q' →
      ∃ y' : Sp Ω ⟶ Sp (B ⧸ I), y' ≫ π = spm τ ∧ y' ≫ spm (Ideal.Quotient.mk I) ≫ eP.inv ≫ pullback.fst L L' = z' := by
    intro Ω _ _ _ τ hinj G hc p p' q q' z' h' hq hq' h
    obtain ⟨e₂, e₁⟩ := legs_core hk hinj h' hq hq' h
    let pt : Sp Ω ⟶ pullback L L' := pullback.lift z' (spm τ) (by
      apply pullback.hom_ext
      · simp only [Category.assoc, L, L']
        erw [pullback.lift_fst, pullback.lift_fst]
        rw [e₁, Category.assoc]
      · simp only [Category.assoc, L, L']
        erw [pullback.lift_snd, pullback.lift_snd]
        rw [e₂, Category.assoc])
    obtain ⟨σ, hσ⟩ := TopCorrLegsMono.exists_ring (pt ≫ eP.hom)
    have hy : spm σ ≫ eP.inv ≫ pullback.fst L L' = z' := by
      rw [hσ, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst]
    have hb : σ.comp β = τ := HeckeLevelMaps.HeckeMapGenericPoints.specMap_injective₁₄ (by
      rw [specMap_comp_three_rings, hσ, hβ, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_snd])
    have hI' := pt_core' hO bh ob tl C hI σ τ hb hinj hc h' hq hq' (by rw [hy]; exact h)
    refine ⟨spm (Ideal.Quotient.lift I σ fun x hx => hI' hx), ?_, ?_⟩
    · rw [hπ, ← specMap_comp_three_rings, ← RingHom.comp_assoc, Ideal.Quotient.lift_comp_mk, hb]
    · rw [← Category.assoc, ← specMap_comp_three_rings, Ideal.Quotient.lift_comp_mk, hy]
  have : IsReduced (Sp A) := by have := J'.red; exact isReduced_of_isOpenImmersion w₀
  have : Flat (J'.c₂ ≫ X'.S.f) := J'.flat
  have : Flat (spm C.s) := by rw [C.hs]; infer_instance
  have : IsIso π := TopCorrIsoOfDense.iso_of_dense π (fun y => ((spm C.s).base y).asIdeal = ⊥)
    (fun x => HeckeLevelMaps.HeckeMapGenericPoints.gen_of_flat (spm C.s) x) fun y hy => by
      obtain ⟨Ω, _, _, s, x, hx, hs, t, rfl⟩ := TopCorrIsoOfDense.exists_geom (spm C.s) y hy
      have : CharZero Ω := charZero_of_injective_ringHom hs
      obtain ⟨τ, rfl⟩ := TopCorrLegsMono.exists_ring x
      obtain rfl : s = τ.comp C.s := HeckeLevelMaps.HeckeMapGenericPoints.specMap_injective₁₄ (by rw [specMap_comp_three_rings]; exact hx.symm)
      have f₂ : (spm τ ≫ w₀ ≫ J'.c₂) ≫ X'.S.f = spm (τ.comp C.s) := by
        rw [specMap_comp_three_rings, C.hs]; simp only [Category.assoc]
      have f₁ : (spm τ ≫ w₀ ≫ J'.c₁) ≫ X'.S.f = spm (τ.comp C.s) := by
        rw [← f₂]; simp only [Category.assoc]; exact congrArg (fun h => spm τ ≫ w₀ ≫ h) J'.ov
      obtain ⟨u, p, hu, hp⟩ := HeckeLevelMaps.HeckeMapGenericPoints.pts' X'.S X'.ok Done.levelStructureCalculus_holds (τ.comp C.s) hs _ f₂
      obtain ⟨u₁, A₁⟩ := (hO X'.cx).1 Ω (τ.comp C.s) _ f₁
      obtain ⟨φ, r⟩ := J'.ex (τ.comp C.s) (spm τ ≫ w₀) u u₁
        (by show _ = _; rw [hu]; simp only [Category.assoc]) (by have := A₁; rwa [← Category.assoc] at this)
      have ad : u₁.Adm ((τ.comp C.s).comp b.s₀) := (X'.S.adm (τ.comp C.s) u₁ hs).1 ⟨_, A₁⟩
      obtain ⟨G, hG, p', hr, hat⟩ := (hD b.k b.D i' b.L w E v lw Ω ((τ.comp C.s).comp b.s₀) j X'.hn X'.ht X'.hm
        (HeckeLevelMaps.HeckeMapGenericPoints.isUnit_dis_of_ok X'.ok _) h1 h2).2.2.2.2.1 p u u₁ φ hp ad (J'.typ r)
      obtain ⟨q, hq⟩ := Done.act b.k b.D Ω _ p δ (HeckeLevelMaps.HeckeMapGenericPoints.isUnit_dis_of_ok X'.ok _)
      obtain ⟨q', hq'⟩ := Done.act b.k b.D Ω _ p' δ (HeckeLevelMaps.HeckeMapGenericPoints.isUnit_dis_of_ok X'.ok _)
      obtain ⟨z', hz', -⟩ := (hP X.cx w j J E v lw Ω (τ.comp C.s) h1 h2 hs G hG).1 q q'
        (rel_conj (hcm G) hr hq hq')
      obtain ⟨y', hy', -⟩ := key Ω τ hs (lw.inc G) (hcm G) p p' q q' z' ⟨hr, u, u₁, φ, hat, r⟩ hq hq' hz'
      exact ⟨y' t, by rw [← hy', Scheme.Hom.comp_apply]⟩
  have eq : spm (Ideal.Quotient.mk I) ≫ eP.inv ≫ pullback.snd L L' = π := hπ'.symm
  refine ⟨inv π ≫ spm (Ideal.Quotient.mk I) ≫ eP.inv ≫ pullback.fst L L', ?_, ?_, ?_, ?_⟩
  · simp only [Category.assoc]; rw [c₂, reassoc_of% eq, IsIso.inv_hom_id_assoc]
  · simp only [Category.assoc]; rw [c₁, reassoc_of% eq, IsIso.inv_hom_id_assoc]
  · intro T _ _ τ u' u₁' u u₁ g gu ψ φ' φ ng nu eψ r' r
    obtain ⟨κ, hκ⟩ := TopCorrLegsMono.exists_ring (spm τ ≫ inv π)
    have kI : I ≤ RingHom.ker (κ.comp (Ideal.Quotient.mk I)) := fun x hx => by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    have hb : (κ.comp (Ideal.Quotient.mk I)).comp β = τ := HeckeLevelMaps.HeckeMapGenericPoints.specMap_injective₁₄ (by
      rw [RingHom.comp_assoc, specMap_comp_three_rings, ← hπ, hκ, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
    have hm : spm τ ≫ inv π ≫ spm (Ideal.Quotient.mk I) ≫ eP.inv ≫ pullback.fst L L' =
        spm (κ.comp (Ideal.Quotient.mk I)) ≫ eP.inv ≫ pullback.fst L L' := by
      rw [specMap_comp_three_rings, hκ]; simp only [Category.assoc]
    subst hb
    rw [hm] at r
    exact exists_linear_isogeny_square hO bh C hI _ kI ng nu eψ r' r
  · intro Ω _ _ _ s hs g hg t p p' q q' h' hq hq'
    obtain ⟨τ, rfl⟩ := TopCorrLegsMono.exists_ring t
    have hs' : s = τ.comp C.s := by
      obtain ⟨_, u, _, _, _, r⟩ := id h'
      have := (hO X'.cx).2.1 Ω s _ u (J'.at₂ r)
      exact HeckeLevelMaps.HeckeMapGenericPoints.specMap_injective₁₄ (by rw [← this, specMap_comp_three_rings, C.hs]; simp only [Category.assoc])
    subst hs'
    obtain ⟨z', hz', -⟩ := (hP X.cx w j J E v lw Ω (τ.comp C.s) h1 h2 hs g hg).1 q q'
      (rel_conj (hcm g) h'.1 hq hq')
    obtain ⟨y', hy', hz⟩ := key Ω τ hs (lw.inc g) (hcm g) p p' q q' z' h' hq hq' hz'
    have e' : spm τ ≫ inv π = y' := by rw [← hy', Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, e', hz]
    exact hz'
end

end IsogenyChartGluing
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel
namespace IsogenyChartGluing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HomBaseChange)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence

def IsogenyClauseFixedConstants {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
    (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G) (a : S'.X ⟶ S.X) (m n : ℕ) : Prop :=
  ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S'.X) (s : R →+* T) (u : NaiveModuliObject i' T) (u' : NaiveModuliObject i T)
    (U : S'.X.Opens), IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
    ∃ (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), IsOrderLinearHom u.ι u'.ι φ ∧ IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp ψ φ = n • Hom.id _ ∧
      Hom.comp φ ψ = n • Hom.id _ ∧ IsogenyClauseCharZero s₀ s δ m u u' φ

theorem exists_isogenyClauseFixedConstants {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G} {a : S'.X ⟶ S.X} (h : IsogCl S S' δ a) :
    ∃ m n : ℕ, 0 < n ∧ IsUnit (n : R) ∧ IsogenyClauseFixedConstants S S' δ a m n := by
  obtain ⟨m, n, -, hn, -, hu, H⟩ := h
  exact ⟨m, n, hn, hu, H⟩

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i₁ i₂ : Lev D}

theorem isogenyClauseCharZero_baseChange (bh : HomBaseChange) (ob : ObjectBaseChange₂) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] {s₀ : 𝓞 k →+* R}
    {sR : R →+* R'} {δ : D.G} {m : ℕ} {u : NaiveModuliObject i₁ R'} {u' : NaiveModuliObject i₂ R'} {φ : Hom u.X u'.X}
    (hC : IsogenyClauseCharZero s₀ sR δ m u u' φ) (ρ : R' →+* A) {v : NaiveModuliObject i₁ A} {v' : NaiveModuliObject i₂ A} {g g'} (hg : IsBaseChangeUpToLocallyTrivial ρ u v g)
    (hg' : IsBaseChangeUpToLocallyTrivial ρ u' v' g') {φA : Hom v.X v'.X} (e : Hom.m φA ≫ g' = g ≫ Hom.m φ) : IsogenyClauseCharZero s₀ (ρ.comp sR) δ m v v' φA := by
  intro Ω _ _ _ σ w w' gw gw' φΩ p p' θ θ' hinj hb hb' eΩ hr hθ hθ' y
  exact charZero_condition_baseChange bh ob hC (τ := σ.comp ρ) hinj (LevelIsoBaseChangeTransport.objBaseChange_comp hg (LevelIsoBaseChangeTransport.objBaseChange_of_baseChange hb))
    (LevelIsoBaseChangeTransport.objBaseChange_comp hg' (LevelIsoBaseChangeTransport.objBaseChange_of_baseChange hb')) (baseChange_hom_trans e eΩ) hr hθ hθ' y
end

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}

structure ChartS (a : X'.S.X ⟶ X.S.X) (δ : b.D.G) (m n : ℕ) (R : Type) [CommRing R] (x : Sp R ⟶ X'.S.X) : Type 1 where
  s : b.O₀ →+* R
  hs : spm s = x ≫ X'.S.f
  u' : NaiveModuliObject i' R
  u : NaiveModuliObject i R
  a' : X'.cx.IsObjectAtPoint s x u'
  au : X.cx.IsObjectAtPoint s (x ≫ a) u
  ψ : Hom u'.X u.X
  χ : Hom u.X u'.X
  lψ : IsOrderLinearHom u'.ι u.ι ψ
  cψ : Hom.comp χ ψ = n • Hom.id _
  gψ : IsogenyClauseCharZero b.s₀ s δ m u' u ψ

theorem nonempty_chartS (hO : ObjAt) {δ : b.D.G} {a : X'.S.X ⟶ X.S.X} {m n : ℕ} (H : IsogenyClauseFixedConstants X.S X'.S δ a m n)
    (ha : a ≫ X.S.f = X'.S.f) {R : Type} [CommRing R] (x : Sp R ⟶ X'.S.X) {U : X'.S.X.Opens} (hU : IsAffineOpen U)
    (r : ⊤ ≤ x ⁻¹ᵁ U) : Nonempty (ChartS (X := X) a δ m n R x) := by
  obtain ⟨s, hs⟩ := TopCorrLegsMono.exists_ring (x ≫ X'.S.f)
  obtain ⟨u', a'⟩ := (hO X'.cx).1 R s x hs.symm
  obtain ⟨u, au⟩ := (hO X.cx).1 R s (x ≫ a) (by rw [Category.assoc]; erw [ha]; exact hs.symm)
  obtain ⟨ψ, χ, lψ, -, cψ, -, gψ⟩ := H R x s u' u U hU r a' (by have := au; simp only [Cx.IsObjectAtPoint, Category.assoc] at this ⊢; exact this)
  exact ⟨⟨s, hs, u', u, a', au, ψ, χ, lψ, cψ, gψ⟩⟩

theorem exists_chartA_of_chartS (hO : ObjAt) (bh : HomBaseChange) (ob : ObjectBaseChange₂) {δ : b.D.G} {a : X'.S.X ⟶ X.S.X} {m n : ℕ}
    (H : IsogenyClauseFixedConstants X.S X'.S δ a m n) (hn : ¬ b.L.l ∣ n) (pos : 0 < n) (ha : a ≫ X.S.f = X'.S.f) (J' : HeckeCorrespondenceScheme X'.cx w j)
    {R : Type} [CommRing R] {xR : Sp R ⟶ X'.S.X} (S : ChartS (X := X) a δ m n R xR) {A : Type} [CommRing A]
    [IsNoetherianRing A] (w₀ : Sp A ⟶ J'.C) (ρ : R →+* A) (hρ : spm ρ ≫ xR = w₀ ≫ J'.c₂) {U₁ : X'.S.X.Opens}
    (h₁ : IsAffineOpen U₁) (r₁ : ⊤ ≤ (w₀ ≫ J'.c₁) ⁻¹ᵁ U₁) :
    ∃ C : ChartA J' a δ A w₀, C.n = n ∧ ∃ gW gWu, IsBaseChangeUpToLocallyTrivial ρ S.u' C.u' gW ∧ IsBaseChangeUpToLocallyTrivial ρ S.u C.u gWu ∧
      Hom.m C.ψ ≫ gWu = gW ≫ Hom.m S.ψ := by
  have hs : spm (ρ.comp S.s) = w₀ ≫ J'.c₂ ≫ X'.S.f := by rw [specMap_comp_three_rings, S.hs, ← Category.assoc, hρ, Category.assoc]
  obtain ⟨u', gW, nW, a'⟩ := obj_B hO ob ρ S.a'
  obtain ⟨u, gWu, nWu, au⟩ := obj_B hO ob ρ S.au
  rw [hρ] at a'
  rw [← Category.assoc, hρ, Category.assoc] at au
  obtain ⟨ψ, eψ⟩ := exists_baseChange_hom₂ bh nW.1 nWu.1 S.ψ
  obtain ⟨χ, eχ⟩ := exists_baseChange_hom₂ bh nWu.1 nW.1 S.χ
  have e₁ : (w₀ ≫ J'.c₁) ≫ X'.S.f = spm (ρ.comp S.s) := by
    rw [hs, Category.assoc]; exact congrArg (w₀ ≫ ·) J'.ov
  obtain ⟨u₁', a₁'⟩ := (hO X'.cx).1 A _ _ e₁
  obtain ⟨u₁, au₁⟩ := (hO X.cx).1 A (ρ.comp S.s) (w₀ ≫ J'.c₁ ≫ a)
    (by rw [← e₁]; simp only [Category.assoc]; erw [ha])
  obtain ⟨φ', rep⟩ := J'.ex _ w₀ u' u₁' a' a₁'
  obtain ⟨ψ₁, χ₁, lψ₁, -, cψ₁, -, gψ₁⟩ := H A (w₀ ≫ J'.c₁) (ρ.comp S.s) u₁' u₁ U₁ h₁ r₁ a₁'
    (by have := au₁; simp only [Cx.IsObjectAtPoint, Category.assoc] at this ⊢; exact this)
  exact ⟨⟨ρ.comp S.s, hs, u', u₁', u, u₁, a', a₁', au, au₁, φ', rep, n, m, hn, pos, ψ, χ, ψ₁, χ₁,
    oLin_baseChange bh nW nWu eψ S.lψ, lψ₁, comp_eq_nsmul_id_baseChange bh nW eψ eχ S.cψ, cψ₁, isogenyClauseCharZero_baseChange bh ob S.gψ ρ nW nWu eψ, gψ₁⟩,
    rfl, gW, gWu, nW, nWu, eψ⟩
end

end IsogenyChartGluing
namespace IsogenyChartGluing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HomBaseChange)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence

theorem lift_local {Y : SmallScheme₄} {T : Type} [CommRing T] [IsLocalRing T] (x : Sp T ⟶ Y) (U : Y.Opens)
    (h : x.base (closedPoint T) ∈ U) : ∃ x' : Sp T ⟶ U.toScheme, x' ≫ U.ι = x := by
  refine ⟨IsOpenImmersion.lift U.ι x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨p, rfl⟩
  rw [Scheme.Opens.range_ι]
  exact ((IsLocalRing.specializes_closedPoint p).map x.continuous).mem_open U.isOpen h

theorem lift_aff {Y : SmallScheme₄} {T : Type} [CommRing T] [IsLocalRing T] (x : Sp T ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (h : x.base (closedPoint T) ∈ U) : ∃ ρ : Γ(Y, U) →+* T, spm ρ ≫ hU.fromSpec = x := by
  obtain ⟨x', hx'⟩ := lift_local x U h
  obtain ⟨ρ, hρ⟩ := TopCorrLegsMono.exists_ring (x' ≫ hU.isoSpec.hom)
  refine ⟨ρ, ?_⟩
  rw [hρ, ← hU.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc, hx']

theorem noeth {c : Cx} {w : c.D.I} {j : ℕ} (J' : HeckeCorrespondenceScheme c w j) :
    LocallyOfFiniteType (J'.c₂ ≫ c.S.f) ∧ IsSeparated (J'.c₂ ≫ c.S.f) ∧ IsLocallyNoetherian J'.C := by
  have := J'.fin
  obtain ⟨l1, l2⟩ := HeckeLevelMaps.HeckeMapGenericPoints.locallyOfFiniteType_and_isSeparated c.S
  have e : J'.c₂ = pullback.lift J'.c₁ J'.c₂ J'.ov ≫ pullback.snd c.S.f c.S.f := (pullback.lift_snd _ _ _).symm
  have h1 : LocallyOfFiniteType (J'.c₂ ≫ c.S.f) := by rw [e]; infer_instance
  have h2 : IsSeparated (J'.c₂ ≫ c.S.f) := by rw [e]; infer_instance
  exact ⟨h1, h2, LocallyOfFiniteType.isLocallyNoetherian (J'.c₂ ≫ c.S.f)⟩

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}
  {J' : HeckeCorrespondenceScheme X'.cx w j} {J : HeckeCorrespondenceScheme X.cx w j} {a : X'.S.X ⟶ X.S.X} {δ : b.D.G}

theorem exists_isPt_geometric_point (hO : ObjAt) (hD : IsogenyLatticeDictionary) {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
    (lw : PELLocalDataAtPlace b.D b.L w v) (h1 : 1 ≤ j) (h2 : j ≤ 2 * Rank.r) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (s : b.O₀ →+* Ω) (hs : Function.Injective s) (z : Sp Ω ⟶ J'.C) (hz : z ≫ J'.c₂ ≫ X'.S.f = spm s) :
    ∃ G ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∃ p p', IsPt J' s (lw.inc G) z p p' := by
  have f₂ : (z ≫ J'.c₂) ≫ X'.S.f = spm s := by rw [Category.assoc, hz]
  have f₁ : (z ≫ J'.c₁) ≫ X'.S.f = spm s := by rw [← f₂, Category.assoc, Category.assoc]; exact congrArg (z ≫ ·) J'.ov
  obtain ⟨u, p, hu, hp⟩ := HeckeLevelMaps.HeckeMapGenericPoints.pts' X'.S X'.ok Done.levelStructureCalculus_holds s hs _ f₂
  obtain ⟨u₁, A₁⟩ := (hO X'.cx).1 Ω s _ f₁
  obtain ⟨φ, r⟩ := J'.ex s z u u₁ hu.symm A₁
  have ad : u₁.Adm (s.comp b.s₀) := (X'.S.adm s u₁ hs).1 ⟨_, A₁⟩
  obtain ⟨G, hG, p', hr, hat⟩ := (hD b.k b.D i' b.L w E v lw Ω (s.comp b.s₀) j X'.hn X'.ht X'.hm
    (HeckeLevelMaps.HeckeMapGenericPoints.isUnit_dis_of_ok X'.ok _) h1 h2).2.2.2.2.1 p u u₁ φ hp ad (J'.typ r)
  exact ⟨G, hG, p, p', hr, u, u₁, φ, hat, r⟩

theorem uniq (hO : ObjAt) (hD : IsogenyLatticeDictionary) (hP : HeckeCorrGeometricPoints) {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
    (lw : PELLocalDataAtPlace b.D b.L w v) (h1 : 1 ≤ j) (h2 : j ≤ 2 * Rank.r) (ha : a ≫ X.S.f = X'.S.f) {Y : SmallScheme₄} [IsReduced Y]
    (ι : Y ⟶ J'.C) [Flat (ι ≫ J'.c₂ ≫ X'.S.f)] [LocallyOfFiniteType (ι ≫ J'.c₂ ≫ X'.S.f)] {m₁ m₂ : Y ⟶ J.C}
    (e₁ : m₁ ≫ J.c₂ = ι ≫ J'.c₂ ≫ a) (e₂ : m₂ ≫ J.c₂ = ι ≫ J'.c₂ ≫ a) (p₁ : PtZero v lw J' J δ ι m₁)
    (p₂ : PtZero v lw J' J δ ι m₂) : m₁ = m₂ := by
  obtain ⟨-, hsep, -⟩ := noeth J
  refine HeckeLevelMaps.HeckeMapGenericPoints.ext_gen (ι ≫ J'.c₂ ≫ X'.S.f) (J.c₂ ≫ X.cx.S.f) ?_ ?_ fun x hx => ?_
  · rw [← Category.assoc, e₁]; simp only [Category.assoc]; erw [ha]
  · rw [← Category.assoc, e₂]; simp only [Category.assoc]; erw [ha]
  · have hs := HeckeLevelMaps.HeckeMapGenericPoints.gp_injective (R := b.O₀)
    obtain ⟨G, hG, p, p', hpt⟩ := exists_isPt_geometric_point hO hD lw h1 h2 _ hs (x ≫ ι) (by simpa only [Category.assoc] using hx)
    obtain ⟨q, hq⟩ := Done.act b.k b.D _ _ p δ (HeckeLevelMaps.HeckeMapGenericPoints.isUnit_dis_of_ok X'.ok _)
    obtain ⟨q', hq'⟩ := Done.act b.k b.D _ _ p' δ (HeckeLevelMaps.HeckeMapGenericPoints.isUnit_dis_of_ok X'.ok _)
    have A₁ := p₁ _ _ hs G hG x p p' q q' hpt hq hq'
    have A₂ := p₂ _ _ hs G hG x p p' q q' hpt hq hq'
    exact ((hP X.cx w j J E v lw _ _ h1 h2 hs G hG).1 q q' A₁.1).unique A₁ A₂

theorem ptZero_comp {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {lw : PELLocalDataAtPlace b.D b.L w v} {Y Y' : SmallScheme₄}
    {ι : Y ⟶ J'.C} {m : Y ⟶ J.C} (h : PtZero v lw J' J δ ι m) (k : Y' ⟶ Y) : PtZero v lw J' J δ (k ≫ ι) (k ≫ m) := by
  intro Ω _ _ _ s hs g hg t p p' q q' h' hq hq'
  rw [← Category.assoc] at h' ⊢
  exact h Ω s hs g hg _ p p' q q' h' hq hq'
end

end IsogenyChartGluing
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel
namespace IsogenyChartGluing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HomBaseChange)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence

theorem glue_fam {Y Z : SmallScheme₄} {s : Type} (U : s → Y.Opens) (hU : TopologicalSpace.IsOpenCover U)
    (mW : ∀ W, (U W).toScheme ⟶ Z)
    (compat : ∀ W₁ W₂, pullback.fst (U W₁).ι (U W₂).ι ≫ mW W₁ = pullback.snd (U W₁).ι (U W₂).ι ≫ mW W₂) :
    ∃ mm : Y ⟶ Z, ∀ W, (U W).ι ≫ mm = mW W :=
  ⟨(Y.openCoverOfIsOpenCover U hU).glueMorphisms mW compat,
    fun W => Scheme.Cover.ι_glueMorphisms (Y.openCoverOfIsOpenCover U hU) mW compat W⟩

theorem ext_fam {Y Z : SmallScheme₄} {s : Type} (U : s → Y.Opens) (hU : TopologicalSpace.IsOpenCover U) (f g : Y ⟶ Z)
    (h : ∀ W, (U W).ι ≫ f = (U W).ι ≫ g) : f = g :=
  (Y.openCoverOfIsOpenCover U hU).hom_ext f g h

section
variable {b : TowerBaseData} {i i' : Lev b.D} {dm : ℕ} {X : TowerLevelModel b i dm} {X' : TowerLevelModel b i' dm} {w : b.D.I} {j : ℕ}
  {J' : HeckeCorrespondenceScheme X'.cx w j} {J : HeckeCorrespondenceScheme X.cx w j} {a : X'.S.X ⟶ X.S.X} {δ : b.D.G}

theorem small_aff (J' : HeckeCorrespondenceScheme X'.cx w j) (y : J'.C) (U₂ : X'.S.X.Opens) (h₂ : IsAffineOpen U₂) (y₂ : J'.c₂.base y ∈ U₂) :
    ∃ (W U₁ : _) (_ : IsAffineOpen W) (_ : IsAffineOpen U₁), y ∈ W ∧ W ≤ J'.c₂ ⁻¹ᵁ U₂ ⊓ J'.c₁ ⁻¹ᵁ U₁ := by
  obtain ⟨_, ⟨U₁, h₁, rfl⟩, y₁, -⟩ :=
    X'.S.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (J'.c₁.base y)) isOpen_univ
  have hy : y ∈ J'.c₂ ⁻¹ᵁ U₂ ⊓ J'.c₁ ⁻¹ᵁ U₁ := ⟨y₂, y₁⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, yW, hWV⟩ :=
    J'.C.isBasis_affineOpens.exists_subset_of_mem_open hy (J'.c₂ ⁻¹ᵁ U₂ ⊓ J'.c₁ ⁻¹ᵁ U₁).isOpen
  exact ⟨W, U₁, hW, h₁, yW, hWV⟩

theorem fromSpec_mem {Y : SmallScheme₄} {W : Y.Opens} (hW : IsAffineOpen W) (x : Sp Γ(Y, W)) : hW.fromSpec.base x ∈ W := by
  have : hW.fromSpec.base x ∈ Set.range hW.fromSpec.base := ⟨x, rfl⟩
  rwa [hW.range_fromSpec] at this

theorem top_pre {Y Z : SmallScheme₄} {W : Y.Opens} (hW : IsAffineOpen W) (f : Y ⟶ Z) {U : Z.Opens} (h : W ≤ f ⁻¹ᵁ U) :
    ⊤ ≤ (hW.fromSpec ≫ f) ⁻¹ᵁ U := fun x _ => by
  show (hW.fromSpec ≫ f).base x ∈ U
  rw [Scheme.Hom.comp_apply]; exact h (fromSpec_mem hW x)

theorem chart_W (hK : KillsKernelIsClosed) (hO : ObjAt) (bh : HomBaseChange) (ob : ObjectBaseChange₂) (tl : IsogenyThroughLevelPoints.HeckeInputs) (hD : IsogenyLatticeDictionary) (hP : HeckeCorrGeometricPoints)
    (hk : HeckePointDescription X.S X'.S δ a) {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace b.D b.L w v)
    (hcm : ∀ g, Commute δ (lw.inc g)) (h1 : 1 ≤ j) (h2 : j ≤ 2 * Rank.r) {m n : ℕ} (H : IsogenyClauseFixedConstants X.S X'.S δ a m n)
    (hn : ¬ b.L.l ∣ n) (pos : 0 < n) {U₂ : X'.S.X.Opens} (hU₂ : IsAffineOpen U₂)
    (S : ChartS (X := X) a δ m n Γ(X'.S.X, U₂) hU₂.fromSpec) {W : J'.C.Opens} {U₁ : X'.S.X.Opens} (hW : IsAffineOpen W)
    (h₁ : IsAffineOpen U₁) (hle : W ≤ J'.c₂ ⁻¹ᵁ U₂ ⊓ J'.c₁ ⁻¹ᵁ U₁) :
    ∃ (C : ChartA J' a δ Γ(J'.C, W) hW.fromSpec) (mW : Sp Γ(J'.C, W) ⟶ J.C) (ρ : Γ(X'.S.X, U₂) →+* Γ(J'.C, W)),
      spm ρ ≫ hU₂.fromSpec = hW.fromSpec ≫ J'.c₂ ∧ C.n = n ∧
      (∃ gW gWu, IsBaseChangeUpToLocallyTrivial ρ S.u' C.u' gW ∧ IsBaseChangeUpToLocallyTrivial ρ S.u C.u gWu ∧ Hom.m C.ψ ≫ gWu = gW ≫ Hom.m S.ψ) ∧
      mW ≫ J.c₂ = hW.fromSpec ≫ J'.c₂ ≫ a ∧ mW ≫ J.c₁ = hW.fromSpec ≫ J'.c₁ ≫ a ∧ ChartIsogenySquare C mW ∧
      PtZero v lw J' J δ hW.fromSpec mW := by
  have := (noeth J').2.2
  have : IsNoetherianRing Γ(J'.C, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have hr : Set.range (hW.fromSpec ≫ J'.c₂).base ⊆ Set.range hU₂.fromSpec.base := by
    rintro _ ⟨x, rfl⟩
    rw [hU₂.range_fromSpec, Scheme.Hom.comp_apply]
    exact (hle (fromSpec_mem hW x)).1
  obtain ⟨ρ, hρ⟩ := TopCorrLegsMono.exists_ring (IsOpenImmersion.lift hU₂.fromSpec _ hr)
  have eρ : spm ρ ≫ hU₂.fromSpec = hW.fromSpec ≫ J'.c₂ := by rw [hρ, IsOpenImmersion.lift_fac]
  obtain ⟨C, hC, hψ⟩ := exists_chartA_of_chartS hO bh ob H hn pos hk.1 J' S hW.fromSpec ρ eρ h₁
    (top_pre hW J'.c₁ fun x hx => (hle hx).2)
  obtain ⟨mW, l₂, l₁, gd, pt⟩ := chart hK hO bh ob tl hD hP hk lw hcm h1 h2 C
  exact ⟨C, mW, ρ, eρ, hC, hψ, l₂, l₁, gd, pt⟩

theorem glue_ex (hK : KillsKernelIsClosed) (hO : ObjAt) (bh : HomBaseChange) (ob : ObjectBaseChange₂) (tl : IsogenyThroughLevelPoints.HeckeInputs) (hD : IsogenyLatticeDictionary) (hP : HeckeCorrGeometricPoints)
    (hk : HeckePointDescription X.S X'.S δ a) {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace b.D b.L w v)
    (hcm : ∀ g, Commute δ (lw.inc g)) (h1 : 1 ≤ j) (h2 : j ≤ 2 * Rank.r) {m n : ℕ} (H : IsogenyClauseFixedConstants X.S X'.S δ a m n)
    (hn : ¬ b.L.l ∣ n) (pos : 0 < n) :
    ∃ mm : J'.C ⟶ J.C, mm ≫ J.c₂ = J'.c₂ ≫ a ∧ mm ≫ J.c₁ = J'.c₁ ≫ a ∧ PtZero v lw J' J δ (𝟙 _) mm := by
  let s := {W : J'.C.Opens // IsAffineOpen W ∧ ∃ U₂ U₁ : X'.S.X.Opens, IsAffineOpen U₂ ∧ IsAffineOpen U₁ ∧
    W ≤ J'.c₂ ⁻¹ᵁ U₂ ⊓ J'.c₁ ⁻¹ᵁ U₁}
  have mem : ∀ y : J'.C, ∃ W : s, y ∈ W.1 := fun y => by
    obtain ⟨_, ⟨U₂, h₂, rfl⟩, y₂, -⟩ :=
      X'.S.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (J'.c₂.base y)) isOpen_univ
    obtain ⟨W, U₁, hW, h₁, yW, hle⟩ := small_aff J' y U₂ h₂ y₂
    exact ⟨⟨W, hW, U₂, U₁, h₂, h₁, hle⟩, yW⟩
  have hcov : TopologicalSpace.IsOpenCover (fun W : s => W.1) :=
    eq_top_iff.2 fun y _ => TopologicalSpace.Opens.mem_iSup.2 (mem y)
  have ch : ∀ W : s, ∃ mW : W.1.toScheme ⟶ J.C, mW ≫ J.c₂ = W.1.ι ≫ J'.c₂ ≫ a ∧
      mW ≫ J.c₁ = W.1.ι ≫ J'.c₁ ≫ a ∧ PtZero v lw J' J δ W.1.ι mW := by
    rintro ⟨W, hW, U₂, U₁, h₂, h₁, hle⟩
    obtain ⟨S⟩ := nonempty_chartS hO H hk.1 h₂.fromSpec h₂ (top_pre h₂ (𝟙 _) (by simp))
    obtain ⟨-, mW, -, -, -, -, l₂, l₁, -, pt⟩ :=
      chart_W hK hO bh ob tl hD hP hk lw hcm h1 h2 H hn pos h₂ (by simpa using S) hW h₁ hle
    refine ⟨hW.isoSpec.hom ≫ mW, ?_, ?_, ?_⟩
    · rw [Category.assoc, l₂, ← hW.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]
    · rw [Category.assoc, l₁, ← hW.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]
    · have := ptZero_comp pt hW.isoSpec.hom
      rwa [← hW.isoSpec_inv_ι, Iso.hom_inv_id_assoc] at this
  choose mW hl₂ hl₁ hpt using ch
  have := J'.red
  have := (noeth J').1
  have : Flat (J'.c₂ ≫ X'.S.f) := J'.flat
  have compat : ∀ W₁ W₂ : s, pullback.fst W₁.1.ι W₂.1.ι ≫ mW W₁ = pullback.snd W₁.1.ι W₂.1.ι ≫ mW W₂ := by
    intro W₁ W₂
    have : IsReduced (pullback W₁.1.ι W₂.1.ι) := isReduced_of_isOpenImmersion (pullback.fst W₁.1.ι W₂.1.ι ≫ W₁.1.ι)
    have cnd : pullback.snd W₁.1.ι W₂.1.ι ≫ W₂.1.ι = pullback.fst W₁.1.ι W₂.1.ι ≫ W₁.1.ι := pullback.condition.symm
    have p₂ : PtZero v lw J' J δ (pullback.fst W₁.1.ι W₂.1.ι ≫ W₁.1.ι) (pullback.snd W₁.1.ι W₂.1.ι ≫ mW W₂) :=
      cnd ▸ ptZero_comp (hpt W₂) (pullback.snd W₁.1.ι W₂.1.ι)
    refine uniq hO hD hP lw h1 h2 hk.1 (pullback.fst W₁.1.ι W₂.1.ι ≫ W₁.1.ι) ?_ ?_ (ptZero_comp (hpt W₁) _) p₂
    · rw [Category.assoc, hl₂, Category.assoc]
    · rw [Category.assoc, hl₂, ← Category.assoc, cnd, Category.assoc]
  obtain ⟨mm, hmm⟩ := glue_fam (fun W : s => W.1) hcov mW compat
  refine ⟨mm, ?_, ?_, ?_⟩
  · exact ext_fam (fun W : s => W.1) hcov _ _ fun W => by rw [reassoc_of% (hmm W)]; exact hl₂ W
  · exact ext_fam (fun W : s => W.1) hcov _ _ fun W => by rw [reassoc_of% (hmm W)]; exact hl₁ W
  · intro Ω _ _ _ s' hs g hg t p p' q q' h' hq hq'
    obtain ⟨W, hW⟩ := mem (t.base (closedPoint Ω))
    obtain ⟨t', rfl⟩ := lift_local t W.1 hW
    rw [Category.assoc, hmm W]
    rw [Category.assoc, Category.comp_id] at h'
    exact hpt W Ω s' hs g hg t' p p' q q' h' hq hq'
end

end IsogenyChartGluing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HomBaseChange)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
open IsogenyChartGluing

theorem heckeCorr_map_exists (hIU : HomBaseChangeLift.HeckeMapAffineIsogeny) (hK : KillsKernelIsClosed) (hO : ObjAt) (tl : IsogenyThroughLevelPoints.HeckeInputs) (hD : IsogenyLatticeDictionary) (hP : HeckeCorrGeometricPoints) :
    HeckeCorrMapExists := by
  have bh := tl.bcH
  have ob := tl.ob
  intro b i i' dm X X' w E _ _ v lw δ a _ _ j J' J h1 h2 _ hk hKd hcm hint
  obtain ⟨M, hM, hMΛ⟩ := hint
  have hIA : HomBaseChangeLift.IntAway b.D b.O₀ δ :=
    ⟨M, Nat.pos_of_ne_zero fun h => hM (h ▸ dvd_zero _), isUnit_natCast_of_not_dvd₄ b.L.prime b.ov.1 hM, hMΛ⟩
  have hI := (hIU b.k b.D i i' δ b.O₀ b.s₀ X.S X'.S a b.inj X.ok X'.ok (isUnit_natCast_of_not_dvd₄ b.L.prime b.ov.1 X.hm)
    (isUnit_natCast_of_not_dvd₄ b.L.prime b.ov.1 X'.hm) (SmoothOfRelativeDimension.smooth dm X.S.f)
    (SmoothOfRelativeDimension.smooth dm X'.S.f) hKd hIA hk).2
  obtain ⟨m, n, pos, hnu, H⟩ := exists_isogenyClauseFixedConstants hI
  have hn : ¬ b.L.l ∣ n := not_dvd_of_isUnit_natCast b.ov.1 hnu
  obtain ⟨mm, l₂, l₁, pt⟩ := glue_ex hK hO bh ob tl hD hP hk lw hcm h1 h2 H hn pos
  refine ⟨mm, l₂, l₁, fun Ω _ _ _ s hs g hg z p p' q q' h' hq hq' => ?_, ?_⟩
  · have := pt Ω s hs g hg z p p' q q' (by rwa [Category.comp_id]) hq hq'
    exact this
  intro T _ _ _ s x u' u A' Au
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X'.S.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (x.base (closedPoint T))) isOpen_univ
  obtain ⟨ρ, hρ⟩ := lift_aff x hU hxU
  obtain ⟨S⟩ := nonempty_chartS hO H hk.1 hU.fromSpec hU (top_pre hU (𝟙 _) (by simp))
  have hs : s = ρ.comp S.s := HeckeLevelMaps.HeckeMapGenericPoints.specMap_injective₁₄ (by
    rw [specMap_comp_three_rings, S.hs, ← Category.assoc, hρ]; exact ((hO X'.cx).2.1 T s x u' A').symm)
  subst hs
  obtain ⟨g, ng⟩ := exists_nbc_of_at (c := X'.cx) hO S.s ρ S.a' (by rw [hρ]; exact A')
  obtain ⟨gu, nu⟩ := exists_nbc_of_at (c := X.cx) hO S.s ρ S.au (by rw [← Category.assoc, hρ]; exact Au)
  obtain ⟨ψ, eψ⟩ := exists_baseChange_hom₂ bh ng.1 nu.1 S.ψ
  obtain ⟨χ, eχ⟩ := exists_baseChange_hom₂ bh nu.1 ng.1 S.χ
  refine ⟨n, ψ, χ, hn, oLin_baseChange bh ng nu eψ S.lψ, comp_eq_nsmul_id_baseChange bh ng eψ eχ S.cψ, fun z u₁' φ' u₁ φ hz r' r => ?_⟩
  have hz₂ : J'.c₂.base (z.base (closedPoint T)) ∈ U := by rw [← Scheme.Hom.comp_apply, hz]; exact hxU
  obtain ⟨W, U₁, hW, h₁, zW, hle⟩ := small_aff J' (z.base (closedPoint T)) U hU hz₂
  obtain ⟨C, mW, ρW, eρW, hCn, ⟨gW, gWu, nW, nWu, eψW⟩, l₂W, -, gd, ptW⟩ :=
    chart_W hK hO bh ob tl hD hP hk lw hcm h1 h2 H hn pos hU S hW h₁ hle
  obtain ⟨τ, hτ⟩ := lift_aff z hW zW
  have := J'.red
  have : IsReduced (Sp Γ(J'.C, W)) := isReduced_of_isOpenImmersion hW.fromSpec
  have : Flat (J'.c₂ ≫ X'.S.f) := J'.flat
  have := (noeth J').1
  have emW : mW = hW.fromSpec ≫ mm := uniq hO hD hP lw h1 h2 hk.1 hW.fromSpec l₂W (by rw [Category.assoc, l₂]) ptW
    (by have := ptZero_comp pt hW.fromSpec; rwa [Category.comp_id] at this)
  have eρ : ρ = τ.comp ρW := HeckeLevelMaps.HeckeMapGenericPoints.specMap_injective₁₄ ((cancel_mono hU.fromSpec).1 (by
    rw [hρ, specMap_comp_three_rings, Category.assoc, eρW, ← Category.assoc, hτ, hz]))
  subst eρ
  obtain ⟨h, nh, eh⟩ := exists_nbc_factor ob nW ng
  obtain ⟨hu, nhu, ehu⟩ := exists_nbc_factor ob nWu nu
  obtain ⟨ψT, eψT⟩ := exists_baseChange_hom₂ bh nh.1 nhu.1 C.ψ
  have eq : ψT = ψ := baseChange_hom_unique₃ bh ng.1 nu.1 (by rw [← eh, ← ehu]; exact baseChange_hom_trans eψW eψT) eψ
  have es : (τ.comp ρW).comp S.s = τ.comp C.s := HeckeLevelMaps.HeckeMapGenericPoints.specMap_injective₁₄ (by
    rw [specMap_comp_three_rings, specMap_comp_three_rings, specMap_comp_three_rings, S.hs, C.hs]; simp only [Category.assoc]; rw [reassoc_of% eρW])
  have r1 : J'.Rep (τ.comp C.s) (spm τ ≫ hW.fromSpec) u' u₁' φ' := by rw [hτ, ← es]; exact r'
  have r2 : J.Rep (τ.comp C.s) (spm τ ≫ mW) u u₁ φ := by rw [emW, ← Category.assoc, hτ, ← es]; exact r
  obtain ⟨ψ₁, χ₁, l, c, e⟩ := gd T τ u' u₁' u u₁ h hu ψT φ' φ nh nhu eψT r1 r2
  rw [eq] at e
  rw [hCn] at c
  exact ⟨ψ₁, χ₁, l, c, e⟩
end IwahoriModel
end
end
