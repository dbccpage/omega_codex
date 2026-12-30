import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
section
open CategoryTheory Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open LatticeMultiplicationMembership CorrespondenceModelLegs ChainIsogenyIndices
namespace GeometricPointBaseChange
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)}

def famG {T Ω : Type} [CommRing T] [CommRing Ω] {A : {x // x ∈ S} → AbS T c.D.g} {B : AbS T c.D.g}
    {C : {x // x ∈ S'} → AbS T c.D.g} {A' : {x // x ∈ S} → AbS Ω c.D.g} {B' : AbS Ω c.D.g}
    {C' : {x // x ∈ S'} → AbS Ω c.D.g} (gA : ∀ x, (A' x).A ⟶ (A x).A) (gB : B'.A ⟶ B.A) (gC : ∀ x, (C' x).A ⟶ (C x).A) :
    ∀ i, (fam A' B' C' i).A ⟶ (fam A B C i).A
  | Sum.inl x => gA x
  | Sum.inr (Sum.inl _) => gB
  | Sum.inr (Sum.inr x) => gC x

theorem specMap_comp₂₇ {T Ω : Type} [CommRing T] [CommRing Ω] (sT : c.O₀ →+* T) (σ : T →+* Ω) :
    spm σ ≫ spm sT = spm (σ.comp sT) := by
  simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem exists_object_baseChange (h : ModuliProblemHypotheses) {T Ω : Type} [CommRing T] [CommRing Ω] (sT : c.O₀ →+* T) (σ : T →+* Ω) (zT : Sp T ⟶ c.cx.S.X)
    (w : NaiveModuliObject c.i T) (hw : c.cx.IsObjectAtPoint sT zT w) :
    ∃ (v : NaiveModuliObject c.i Ω) (g : v.X.A ⟶ w.X.A), c.cx.IsObjectAtPoint (σ.comp sT) (spm σ ≫ zT) v ∧ IsBaseChangeUpToLocallyTrivial σ w v g := by
  have OA := h.objAt c.cx
  have e : (spm σ ≫ zT) ≫ c.cx.S.f = spm (σ.comp sT) := by
    rw [Category.assoc, OA.2.1 T sT zT w hw, specMap_comp₂₇]
  obtain ⟨v, hv⟩ := OA.1 Ω (σ.comp sT) _ e
  obtain ⟨g, hg⟩ := (OA.2.2.1 T Ω sT σ zT w v hw).1 hv
  exact ⟨v, g, hv, hg⟩

theorem exists_isogeny_baseChange (h : ModuliProblemHypotheses) {w₀ : c.D.I} {j₀ : ℕ} (J : HeckeCorrespondenceScheme c.cx w₀ j₀) {T Ω : Type} [CommRing T] [IsNoetherianRing T] [Field Ω]
    (sT : c.O₀ →+* T) (σ : T →+* Ω) (z : Sp T ⟶ J.C) (w w' : NaiveModuliObject c.i T) (φ : Hom w.X w'.X) (hR : J.Rep sT z w w' φ)
    (v : NaiveModuliObject c.i Ω) (g : v.X.A ⟶ w.X.A) (hg : IsBaseChangeUpToLocallyTrivial σ w v g) :
    ∃ (v' : NaiveModuliObject c.i Ω) (g' : v'.X.A ⟶ w'.X.A) (ψ : Hom v.X v'.X), IsBaseChangeUpToLocallyTrivial σ w' v' g' ∧ Hom.m ψ ≫ g' = g ≫ Hom.m φ ∧
      J.Rep (σ.comp sT) (spm σ ≫ z) v v' ψ := by
  obtain ⟨v', g', -, hg'⟩ := exists_object_baseChange h sT σ _ w' (J.at₁ hR)
  obtain ⟨ψ, hψ⟩ := IwahoriModel.DivisibilityAtPlaceDescent.exists_baseChange_hom hg.1 hg'.1 φ
  exact ⟨v', g', ψ, hg', hψ, J.bc σ v v' ψ g g' hR hg hg' hψ⟩

variable (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r)

theorem bcF (h : ModuliProblemHypotheses) {T Ω : Type} [CommRing T] [IsNoetherianRing T] [Field Ω] (sT : c.O₀ →+* T) (σ : T →+* Ω)
    (τ : Sp T ⟶ WW X X' (c.J a j hj))
    (u : NaiveModuliObject c.i T) (ux : {x // x ∈ S} → NaiveModuliObject c.i T) (φx : ∀ x, Hom u.X (ux x).X)
    (hx : ∀ x : {x // x ∈ S}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep sT ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) u (ux x) (φx x))
    (u' : NaiveModuliObject c.i T) (φg : Hom u.X u'.X) (hm : (c.J a j hj).Rep sT (τ ≫ wm X X' (c.J a j hj)) u u' φg)
    (u'x : {x // x ∈ S'} → NaiveModuliObject c.i T) (φ'x : ∀ x, Hom u'.X (u'x x).X)
    (hx' : ∀ x : {x // x ∈ S'}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep sT ((τ ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) u' (u'x x) (φ'x x))
    (hu : c.cx.IsObjectAtPoint sT ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.π) u) (v : NaiveModuliObject c.i Ω)
    (hv : c.cx.IsObjectAtPoint (σ.comp sT) (((spm σ ≫ τ) ≫ w₂ X X' (c.J a j hj)) ≫ X.π) v) :
    ∃ (g : v.X.A ⟶ u.X.A) (vx : {x // x ∈ S} → NaiveModuliObject c.i Ω) (ψx : ∀ x, Hom v.X (vx x).X)
      (gx : ∀ x, (vx x).X.A ⟶ (ux x).X.A) (v' : NaiveModuliObject c.i Ω) (ψg : Hom v.X v'.X) (g' : v'.X.A ⟶ u'.X.A)
      (v'x : {x // x ∈ S'} → NaiveModuliObject c.i Ω) (ψ'x : ∀ x, Hom v'.X (v'x x).X) (g'x : ∀ x, (v'x x).X.A ⟶ (u'x x).X.A),
      IsBaseChangeUpToLocallyTrivial σ u v g ∧
      (∀ i, IsBC σ (fam (fun x => (ux x).X) u'.X (fun x => (u'x x).X) i) (fam (fun x => (vx x).X) v'.X (fun x => (v'x x).X) i)
          (famG gx g' g'x i) ∧
        Hom.m (isogenyFamily (U := v.X) (fun x => (vx x).X) v'.X (fun x => (v'x x).X) ψx ψg ψ'x i) ≫ famG gx g' g'x i =
          g ≫ Hom.m (isogenyFamily (U := u.X) (fun x => (ux x).X) u'.X (fun x => (u'x x).X) φx φg φ'x i)) ∧
      (∀ x : {x // x ∈ S}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep (σ.comp sT) (((spm σ ≫ τ) ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) v (vx x) (ψx x)) ∧
      (c.J a j hj).Rep (σ.comp sT) ((spm σ ≫ τ) ≫ wm X X' (c.J a j hj)) v v' ψg ∧
      (∀ x : {x // x ∈ S'}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep (σ.comp sT) (((spm σ ≫ τ) ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) v' (v'x x) (ψ'x x)) := by
  have e : ((spm σ ≫ τ) ≫ w₂ X X' (c.J a j hj)) ≫ X.π = spm σ ≫ ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.π) := by
    simp only [Category.assoc]
  rw [e] at hv
  obtain ⟨g, hg⟩ := ((h.objAt c.cx).2.2.1 T Ω sT σ _ u v hu).1 hv
  have HS : ∀ x : {x // x ∈ S}, ∃ (vx : NaiveModuliObject c.i Ω) (gx : vx.X.A ⟶ (ux x).X.A) (ψx : Hom v.X vx.X),
      IsBaseChangeUpToLocallyTrivial σ (ux x) vx gx ∧ Hom.m ψx ≫ gx = g ≫ Hom.m (φx x) ∧
      (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep (σ.comp sT) (((spm σ ≫ τ) ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) v vx ψx := by
    intro x
    obtain ⟨v1, g1, ψ1, h1, h2, h3⟩ := exists_isogeny_baseChange h _ sT σ _ u (ux x) (φx x) (hx x) v g hg
    refine ⟨v1, g1, ψ1, h1, h2, ?_⟩
    have e2 : ((spm σ ≫ τ) ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2 = spm σ ≫ ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) := by
      simp only [Category.assoc]
    rw [e2]; exact h3
  choose vx gx ψx hNx hCx hRx using HS
  obtain ⟨v', g', ψg, hN', hC', hR'⟩ := exists_isogeny_baseChange h (c.J a j hj) sT σ _ u u' φg hm v g hg
  have HS' : ∀ x : {x // x ∈ S'}, ∃ (vx : NaiveModuliObject c.i Ω) (gx : vx.X.A ⟶ (u'x x).X.A) (ψx : Hom v'.X vx.X),
      IsBaseChangeUpToLocallyTrivial σ (u'x x) vx gx ∧ Hom.m ψx ≫ gx = g' ≫ Hom.m (φ'x x) ∧
      (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep (σ.comp sT) (((spm σ ≫ τ) ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) v' vx ψx := by
    intro x
    obtain ⟨v1, g1, ψ1, h1, h2, h3⟩ := exists_isogeny_baseChange h _ sT σ _ u' (u'x x) (φ'x x) (hx' x) v' g' hN'
    refine ⟨v1, g1, ψ1, h1, h2, ?_⟩
    have e2 : ((spm σ ≫ τ) ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2 = spm σ ≫ ((τ ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) := by
      simp only [Category.assoc]
    rw [e2]; exact h3
  choose v'x g'x ψ'x hN'x hC'x hR'x using HS'
  have em : (spm σ ≫ τ) ≫ wm X X' (c.J a j hj) = spm σ ≫ (τ ≫ wm X X' (c.J a j hj)) := Category.assoc _ _ _
  refine ⟨g, vx, ψx, gx, v', ψg, g', v'x, ψ'x, g'x, hg, ?_, hRx, em ▸ hR', hR'x⟩
  rintro (x | _ | x)
  · exact ⟨(hNx x).1, hCx x⟩
  · exact ⟨hN'.1, hC'⟩
  · exact ⟨(hN'x x).1, IwahoriModel.DivisibilityAtPlaceDescent.baseChange_hom_comp hC' (hC'x x)⟩

end GeometricPointBaseChange
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open LatticeMultiplicationMembership CorrespondenceModelLegs ChainIsogenyIndices GeometricPointBaseChange
namespace CorrespondenceSpecialisationStability
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r)

theorem gen {O Ω : Type} [CommRing O] [Field Ω] (s : O →+* Ω) (hs : Function.Injective s) :
    ((spm s).base (closedPoint Ω)).asIdeal = ⊥ := by
  change Ideal.comap s (closedPoint Ω).asIdeal = ⊥
  rw [@Ideal.eq_bot_of_prime Ω _ _ (closedPoint Ω).isPrime]
  exact Ideal.comap_bot_of_injective _ hs

theorem fin_sub {T : Set (c.ι × ℕ)} (hT : T ⊆ SIw c.ι) : Finite {x // x ∈ T} :=
  ((Set.finite_univ.prod (Set.finite_Iio (2 * Rank.r))).subset (fun x hx => ⟨Set.mem_univ _, (hT hx).2⟩)).to_subtype

theorem lft (h : ModuliProblemHypotheses) : LocallyOfFiniteType (w₂ X X' (c.J a j hj) ≫ X.toXL₀.f) := by
  haveI := isProper_snd_leg X X' (c.J a j hj) h
  haveI := X.isProperProj
  haveI := c.S.cl
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.S.π c.S.qp
  have : LocallyOfFiniteType c.S.f := inferInstanceAs (LocallyOfFiniteType (c.cx.S.c ≫ c.cx.S.π))
  show LocallyOfFiniteType (w₂ X X' (c.J a j hj) ≫ X.π ≫ c.S.f)
  infer_instance

theorem main (h : ModuliProblemHypotheses) (h1 : TorsInv) (h2 : KerPt) (h3 : LocalGroupProperties) (hS : S ⊆ SIw c.ι) (hS' : S' ⊆ SIw c.ι) (hj1 : 1 ≤ j)
    (g : LocalGL₃ (c.v a)) (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) {t₁ t₂ : WW X X' (c.J a j hj)}
    (ht : t₁ ⤳ t₂ ∨ t₂ ⤳ t₁) (Ω₁ Ω₂ : Type) [Field Ω₁] [IsAlgClosed Ω₁]
    [CharZero Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] [CharZero Ω₂] (s₁ : c.O₀ →+* Ω₁) (s₂ : c.O₀ →+* Ω₂)
    (q₁ : Sp Ω₁ ⟶ WW X X' (c.J a j hj)) (q₂ : Sp Ω₂ ⟶ WW X X' (c.J a j hj)) (hs₁ : Function.Injective s₁)
    (hs₂ : Function.Injective s₂) (e₁ : q₁ ≫ w₂ X X' (c.J a j hj) ≫ X.toXL₀.f = spm s₁)
    (e₂ : q₂ ≫ w₂ X X' (c.J a j hj) ≫ X.toXL₀.f = spm s₂)
    (hq₁ : q₁.base (closedPoint Ω₁) = t₁) (hq₂ : q₂.base (closedPoint Ω₂) = t₂)
    (hp : ∃ p p', X.toXL₀.IsLevelPointOf s₁ (q₁ ≫ w₂ X X' (c.J a j hj)) p ∧ X'.toXL₀.IsLevelPointOf s₁ (q₁ ≫ w₁ X X' (c.J a j hj)) p' ∧
      IsPt (c.J a j hj) s₁ ((c.lw a).inc g) (q₁ ≫ wm X X' (c.J a j hj)) p p') :
    ∃ p p', X.toXL₀.IsLevelPointOf s₂ (q₂ ≫ w₂ X X' (c.J a j hj)) p ∧ X'.toXL₀.IsLevelPointOf s₂ (q₂ ≫ w₁ X X' (c.J a j hj)) p' ∧
      IsPt (c.J a j hj) s₂ ((c.lw a).inc g) (q₂ ≫ wm X X' (c.J a j hj)) p p' := by
  haveI := lft X X' a j hj h
  haveI := fin_sub hS
  haveI := fin_sub hS'
  have hb₁ : ((w₂ X X' (c.J a j hj) ≫ X.toXL₀.f).base t₁).asIdeal = ⊥ := by
    have e := gen s₁ hs₁
    rw [← e₁] at e
    rw [← hq₁]; exact e
  have hb₂ : ((w₂ X X' (c.J a j hj) ≫ X.toXL₀.f).base t₂).asIdeal = ⊥ := by
    have e := gen s₂ hs₂
    rw [← e₂] at e
    rw [← hq₂]; exact e
  have F : ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T) (_ : Algebra ℚ T)
      (sT : c.O₀ →+* T) (τ : Sp T ⟶ WW X X' (c.J a j hj)) (σ₁ : T →+* Ω₁) (σ₂ : T →+* Ω₂),
      τ ≫ (w₂ X X' (c.J a j hj) ≫ X.toXL₀.f) = spm sT ∧ spm σ₁ ≫ τ = q₁ ∧ spm σ₂ ≫ τ = q₂ := by
    rcases ht with ht | ht
    · exact SpecMapFactorization₂.fac _ ht hb₂ q₁ q₂ (Or.inl hq₁) (Or.inr hq₂)
    · exact SpecMapFactorization₂.fac _ ht hb₁ q₁ q₂ (Or.inr hq₁) (Or.inl hq₂)
  obtain ⟨T, _, _, _, _, sT, τ, σ₁, σ₂, eτ, eq₁, eq₂⟩ := F
  have c₁ := SpecMapFactorization₂.comp_eq _ eτ eq₁ e₁
  have c₂ := SpecMapFactorization₂.comp_eq _ eτ eq₂ e₂
  subst c₁ c₂ eq₁ eq₂
  obtain ⟨u, ux, φx, u', φg, u'x, φ'x, hu, hx, hm, hx'⟩ :=
    TorsionIsogenyData.exists_objects_isogenies_along_point X X' a j hj h sT τ (by rw [Category.assoc]; exact eτ)
  obtain ⟨p, p', hC⟩ := hp
  obtain ⟨v₁, ⟨θ, hθ⟩, hv₁⟩ := hC.1.1
  obtain ⟨g₁, vx₁, ψx₁, gx₁, v₁', ψg₁, g₁', v'x₁, ψ'x₁, g'x₁, hN₁, hB₁, hR₁x, hR₁m, hR₁x'⟩ :=
    bcF X X' a j hj h sT σ₁ τ u ux φx hx u' φg hm u'x φ'x hx' hu v₁ hv₁
  have cf₁ := ChainIsogenyIndices.fwd X X' a j hj h h2 h3 hS hS' hj1 g hg (σ₁.comp sT) hs₁ (spm σ₁ ≫ τ) v₁ vx₁ ψx₁ hR₁x v₁' ψg₁
    hR₁m v'x₁ ψ'x₁ hR₁x' p p' θ hθ hC
  have ey : (((spm σ₂ ≫ τ) ≫ w₂ X X' (c.J a j hj)) ≫ X.π) ≫ c.cx.S.f = spm (σ₂.comp sT) := by
    rw [Category.assoc, Category.assoc]; exact e₂
  obtain ⟨v₂, hv₂⟩ := (h.objAt c.cx).1 Ω₂ (σ₂.comp sT) _ ey
  obtain ⟨g₂, vx₂, ψx₂, gx₂, v₂', ψg₂, g₂', v'x₂, ψ'x₂, g'x₂, hN₂, hB₂, hR₂x, hR₂m, hR₂x'⟩ :=
    bcF X X' a j hj h sT σ₂ τ u ux φx hx u' φg hm u'x φ'x hx' hu v₂ hv₂
  obtain ⟨p₂, cf₂⟩ := h1 c (IsogenyPlaceIndex S S') (pl a) rr (γf a g) T sT ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.π) u
    (fam (fun x => (ux x).X) u'.X (fun x => (u'x x).X)) (isogenyFamily (fun x => (ux x).X) u'.X (fun x => (u'x x).X) φx φg φ'x)
    (c.L.l ^ 4) hu (pow_pos (Nat.pos_of_ne_zero c.lne) 4)
    (TorsionIsogenyData.psiN X X' a j hj sT τ u ux φx hx u' φg hm u'x φ'x hx') Ω₁ Ω₂ σ₁ σ₂ v₁ v₂
    (fam (fun x => (vx₁ x).X) v₁'.X (fun x => (v'x₁ x).X)) (fam (fun x => (vx₂ x).X) v₂'.X (fun x => (v'x₂ x).X))
    g₁ g₂ (famG gx₁ g₁' g'x₁) (famG gx₂ g₂' g'x₂)
    (isogenyFamily (fun x => (vx₁ x).X) v₁'.X (fun x => (v'x₁ x).X) ψx₁ ψg₁ ψ'x₁)
    (isogenyFamily (fun x => (vx₂ x).X) v₂'.X (fun x => (v'x₂ x).X) ψx₂ ψg₂ ψ'x₂) hN₁ hN₂ hB₁ hB₂ ⟨p, cf₁⟩
  obtain ⟨p₂', H⟩ := ChainIsogenyIndices.bwd X X' a j hj h h2 h3 hS hS' hj1 g hg (σ₂.comp sT) hs₂ (spm σ₂ ≫ τ) v₂ vx₂ ψx₂ hR₂x v₂'
    ψg₂ hR₂m v'x₂ ψ'x₂ hR₂x' p₂ cf₂
  exact ⟨p₂, p₂', H⟩

end CorrespondenceSpecialisationStability
end UnitaryVanishing
end
end
