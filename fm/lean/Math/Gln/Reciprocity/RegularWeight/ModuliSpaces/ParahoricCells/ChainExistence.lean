import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.OrdinaryLocus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.IsogenyQuasiInverse
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.IsogenyKernelClosed
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.KernelDivisibilityAtPoints
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]

def IsVertexAt (X : FlagLevelScheme c (sJ Jf)) (s : c.O₀ →+* T) (z : Sp T ⟶ X.C) (u : NaiveModuliObject c.i T) (a : c.ι) (b : ℕ)
    (y : IwahoriModel.Tgt (toAbelianSchemeWithAction u) c.i.t) : Prop :=
  ∃ (zb : Sp T ⟶ (c.SubgroupSchemeAtPlace a b).C) (u' : NaiveModuliObject c.i T) (φ : Hom u.X u'.X) (h : IwahoriModel.IsPol (toAbelianSchemeWithAction u') (pcl u') c.i.t),
    zb ≫ (c.SubgroupSchemeAtPlace a b).c₂ = z ≫ X.π ∧ (∀ hb : (a, b) ∈ sJ Jf, zb = z ≫ X.pr (a, b) hb) ∧ (c.SubgroupSchemeAtPlace a b).Rep s zb u u' φ ∧
      y = ⟨toAbelianSchemeWithAction u', pcl u', h, φ⟩

theorem exists_isVertexAt (hK : ModuliProblemHypotheses) (X : FlagLevelScheme c (sJ Jf)) (s : c.O₀ →+* T) (z : Sp T ⟶ X.C) (hz : z ≫ X.toXL₀.f = spm s)
    (u : NaiveModuliObject c.i T) (hu : c.cx.IsObjectAtPoint s (z ≫ X.π) u) (a : c.ι) (b : ℕ) (hb : b < 2 * Rank.r) (h0 : b = 0 ∨ b ∈ Jf a) :
    ∃ y, IsVertexAt X s z u a b y := by
  have oa := hK.objAt
  obtain ⟨zb, h2, hs⟩ : ∃ zb : Sp T ⟶ (c.SubgroupSchemeAtPlace a b).C, zb ≫ (c.SubgroupSchemeAtPlace a b).c₂ = z ≫ X.π ∧
      ∀ hb : (a, b) ∈ sJ Jf, zb = z ≫ X.pr (a, b) hb := by
    by_cases hs : (a, b) ∈ sJ Jf
    · exact ⟨z ≫ X.pr (a, b) hs, by rw [Category.assoc, X.ov], fun _ => rfl⟩
    · have e : b = 0 := by
        rcases h0 with h | h
        · exact h
        · by_contra hne; exact hs ⟨Nat.one_le_iff_ne_zero.2 hne, hb, h⟩
      subst e
      have := iso_two hK a (c.SubgroupSchemeAtPlace a 0) (Nat.sub_zero _)
      exact ⟨z ≫ X.π ≫ inv (c.SubgroupSchemeAtPlace a 0).c₂, by simp, fun h => absurd h hs⟩
  have hf : (zb ≫ (c.SubgroupSchemeAtPlace a b).c₁) ≫ c.S.f = spm s := by
    rw [Category.assoc, (c.SubgroupSchemeAtPlace a b).ov, ← Category.assoc, h2, Category.assoc]; exact hz
  obtain ⟨u', hu'⟩ := (oa c.cx).1 T s _ hf
  obtain ⟨φ, R⟩ := (c.SubgroupSchemeAtPlace a b).ex s zb u u' (by rw [h2]; exact hu) hu'
  exact ⟨_, zb, u', φ, ((oa c.cx).2.2.2.1 T s _ u' hu').2.2, h2, hs, R, rfl⟩

theorem dvdAt_refl (hK : ModuliProblemHypotheses) (w : c.D.I) {X Y : IwahoriModel.AbelianSchemeWithAction c.D.O T c.D.g} (f : Hom X.X Y.X) : c.L.DividesAtPlace w f f :=
  ⟨1, Hom.id _, ((hK.basicHypotheses.dv _ _ c.L c.D.g T).1 w).1, by
    rw [map_one]; exact (Hom.comp_id _).trans (Hom.id_comp _).symm⟩

theorem id_dvdAt (hK : ModuliProblemHypotheses) (w : c.D.I) {X Y : IwahoriModel.AbelianSchemeWithAction c.D.O T c.D.g} (f : Hom X.X Y.X) :
    c.L.DividesAtPlace w (Y₁ := X) (Hom.id X.X) f :=
  ⟨1, f, ((hK.basicHypotheses.dv _ _ c.L c.D.g T).1 w).1, by rw [map_one]; exact (Hom.comp_id _).trans (Hom.comp_id _).symm⟩

theorem dvdAt_trans₂ (hK : ModuliProblemHypotheses) (w : c.D.I) {X Y₁ Y₂ Y₃ : IwahoriModel.AbelianSchemeWithAction c.D.O T c.D.g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    {f₃ : Hom X.X Y₃.X} (h₁ : c.L.DividesAtPlace w f₁ f₂) (h₂ : c.L.DividesAtPlace w f₂ f₃) : c.L.DividesAtPlace w f₁ f₃ := by
  obtain ⟨b₁, ρ₁, u₁, e₁⟩ := h₁
  obtain ⟨b₂, ρ₂, u₂, e₂⟩ := h₂
  refine ⟨b₂ * b₁, Hom.comp ρ₂ ρ₁, ((hK.basicHypotheses.dv _ _ c.L c.D.g T).1 w).2.2.1 _ _ u₂ u₁, ?_⟩
  calc Hom.comp f₃ (End.h (X.i (b₂ * b₁))) = Hom.comp (Hom.comp f₃ (End.h (X.i b₂))) (End.h (X.i b₁)) := by
        rw [map_mul, Hom.comp_assoc]; rfl
    _ = Hom.comp ρ₂ (Hom.comp f₂ (End.h (X.i b₁))) := by rw [e₂, Hom.comp_assoc]
    _ = Hom.comp (Hom.comp ρ₂ ρ₁) f₁ := by rw [e₁, Hom.comp_assoc]

theorem rep_vertex_baseChange (hK : ModuliProblemHypotheses) {T₀ : Type} [CommRing T₀] [IsNoetherianRing T₀] (σ : T₀ →+* T) {a : c.ι} {j : ℕ}
    (J : HeckeCorrespondenceScheme c.cx (c.w a) j) {s : c.O₀ →+* T₀} {zb : Sp T₀ ⟶ J.C} {u u' : NaiveModuliObject c.i T₀} {φ : Hom u.X u'.X}
    (R : J.Rep s zb u u' φ) {v v' : NaiveModuliObject c.i T} {φ' : Hom v.X v'.X} (R' : J.Rep (σ.comp s) (spm σ ≫ zb) v v' φ')
    {e : v.X.A ⟶ u.X.A} (ne : IsBaseChangeUpToLocallyTrivial σ u v e) : ∃ ea, IsBaseChangeUpToLocallyTrivial σ u' v' ea ∧ Hom.m φ' ≫ ea = e ≫ Hom.m φ := by
  have oa := hK.objAt
  obtain ⟨ea, nea⟩ := ((oa c.cx).2.2.1 T₀ T s σ _ u' v' (J.at₁ R)).1 (by simpa only [Category.assoc] using J.at₁ R')
  obtain ⟨φ'', h''⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ ne.1 nea.1 φ
  have R'' := J.bc σ v v' φ'' e ea R ne nea h''
  obtain rfl := (J.eq_iff R' R'').1 rfl
  exact ⟨ea, nea, h''⟩

theorem dv_isogenies_of_lt (hK : ModuliProblemHypotheses) (hX : LevelChartExists) (hC : LevelChartKernelsNested) (X : FlagLevelScheme c (sJ Jf)) (s : c.O₀ →+* T)
    (z : Sp T ⟶ X.C) (hz : z ≫ X.toXL₀.f = spm s) (u : NaiveModuliObject c.i T) (hu : c.cx.IsObjectAtPoint s (z ≫ X.π) u) (a : c.ι) (b b' : ℕ)
    (hb : (a, b) ∈ sJ Jf) (hb' : (a, b') ∈ sJ Jf) (hbb : b < b') (u₁ u₂ : NaiveModuliObject c.i T) (φ₁ : Hom u.X u₁.X)
    (φ₂ : Hom u.X u₂.X) (R₁ : (c.SubgroupSchemeAtPlace a b).Rep s (z ≫ X.pr (a, b) hb) u u₁ φ₁)
    (R₂ : (c.SubgroupSchemeAtPlace a b').Rep s (z ≫ X.pr (a, b') hb') u u₂ φ₂) :
    c.L.DividesAtPlace (c.w a) (X := toAbelianSchemeWithAction u) (Y₁ := toAbelianSchemeWithAction u₁) (Y₂ := toAbelianSchemeWithAction u₂) φ₁ φ₂ := by
  obtain ⟨V, hV, hq, -, ⟨K⟩⟩ := hX c Jf X (z.base (closedPoint T)) ⊤ trivial
  have := K.noe
  have H : Set.range z ⊆ Set.range hV.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    exact ((specializes_closedPoint (R := T) p).map z.continuous).mem_open V.isOpen hq
  obtain ⟨ψ, hzψ⟩ : ∃ ψ : Γ(X.C, V) →+* T, z = spm ψ ≫ hV.fromSpec :=
    ⟨(Spec.preimage (IsOpenImmersion.lift hV.fromSpec z H)).hom,
      (IsOpenImmersion.lift_fac hV.fromSpec z H).symm.trans (by
        congr 1
        exact (Spec.map_preimage _).symm)⟩
  have hs : s = ψ.comp K.s := congrArg CommRingCat.Hom.hom (Spec.map_injective (by
    show spm s = spm (ψ.comp K.s)
    rw [← hz, AbS.specMap_comp₂₈, hzψ, Category.assoc, K.ov]))
  subst hs
  subst hzψ
  have oa := hK.objAt
  obtain ⟨e, ne⟩ := ((oa c.cx).2.2.1 _ T K.s ψ _ K.u u K.hu).1 (by simpa only [Category.assoc] using hu)
  obtain ⟨e₁, n₁, c₁⟩ := rep_vertex_baseChange hK ψ (c.SubgroupSchemeAtPlace a b) (K.rep _ hb) (by simpa only [Category.assoc] using R₁) ne
  obtain ⟨e₂, n₂, c₂⟩ := rep_vertex_baseChange hK ψ (c.SubgroupSchemeAtPlace a b') (K.rep _ hb') (by simpa only [Category.assoc] using R₂) ne
  have D := hC c Jf X V hV K a b b' hb hb' hbb.le
  have B := (hK.basicHypotheses.bc _ _ c.L c.D.g Γ(X.C, V) T ψ).2 (toAbelianSchemeWithAction K.u) (toAbelianSchemeWithAction (K.v _ hb)) (toAbelianSchemeWithAction (K.v _ hb')) (toAbelianSchemeWithAction u)
    (toAbelianSchemeWithAction u₁) (toAbelianSchemeWithAction u₂) e e₁ e₂ ⟨ne.1, ne.2.1⟩ ⟨n₁.1, n₁.2.1⟩ ⟨n₂.1, n₂.2.1⟩
  exact ((B.2.2 _ _ c₁).2.2.2.2.2 (c.w a) _ _ c₂).1 D

theorem dvdAt_of_isVertexAt (hK : ModuliProblemHypotheses) (hX : LevelChartExists) (hC : LevelChartKernelsNested) (X : FlagLevelScheme c (sJ Jf)) (s : c.O₀ →+* T)
    (z : Sp T ⟶ X.C) (hz : z ≫ X.toXL₀.f = spm s) (u : NaiveModuliObject c.i T) (hu : c.cx.IsObjectAtPoint s (z ≫ X.π) u) (a : c.ι) (b b' : ℕ)
    (hb : b ∈ Jf a) (hb' : b' ∈ Jf a) (hbb : b < b') (h2 : b' < 2 * Rank.r) (y y' : IwahoriModel.Tgt (toAbelianSchemeWithAction u) c.i.t)
    (hy : IsVertexAt X s z u a b y) (hy' : IsVertexAt X s z u a b' y') : c.L.DividesAtPlace (c.w a) y.f y'.f := by
  obtain ⟨zb, u₁, φ₁, h₁, -, hs, R₁, rfl⟩ := hy
  obtain ⟨zb', u₂, φ₂, h₂, -, hs', R₂, rfl⟩ := hy'
  have hs2 : (a, b') ∈ sJ Jf := ⟨by omega, h2, hb'⟩
  rw [hs' hs2] at R₂
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · subst h0
    have A := ((c.SubgroupSchemeAtPlace a 0).typ R₁).1
    have hq := isLinearQuasiInvertible_of_atW hK.basicHypotheses A.toAtW
    have d0 : c.L.HasKernelDegreeAtPlace (c.w a) (X := toAbelianSchemeWithAction u) φ₁ 0 := by simpa using A.dg
    have D0 := ((hK.basicHypotheses.dg _ _ c.L c.D.g T (c.w a) (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u₁) (toAbelianSchemeWithAction u₁) φ₁ hq).2.2.2.2.1).1 d0
    exact dvdAt_trans₂ hK _ D0 (id_dvdAt hK _ _)
  · have hs1 : (a, b) ∈ sJ Jf := ⟨h0, by omega, hb⟩
    rw [hs hs1] at R₁
    exact dv_isogenies_of_lt hK hX hC X s z hz u hu a b b' hs1 hs2 hbb u₁ u₂ φ₁ φ₂ R₁ R₂

end UnitaryVanishing.KernelDivisibilityAtPoints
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
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]

theorem nonempty_chAt (hK : ModuliProblemHypotheses) (hD : DK) (hX : LevelChartExists) (hC : LevelChartKernelsNested) (X : FlagLevelScheme c (sJ Jf)) (s : c.O₀ →+* T)
    (hJ : OkJ Jf) (z : Sp T ⟶ X.C) (hz : z ≫ X.toXL₀.f = spm s) : Nonempty (IsogenyChainsAtPoint X s z) := by
  have oa := hK.objAt
  obtain ⟨u, hu⟩ := (oa c.cx).1 T s (z ≫ X.π) (by rw [Category.assoc]; exact hz)
  have pu := ((oa c.cx).2.2.2.1 T s _ u hu).2.2
  have hy : ∀ a b, ∃ y : IwahoriModel.Tgt (toAbelianSchemeWithAction u) c.i.t, (b < 2 * Rank.r → (b = 0 ∨ b ∈ Jf a) → IsVertexAt X s z u a b y) ∧
      (2 * Rank.r ≤ b → y = topVertexMul u pu) := by
    intro a b
    by_cases hb : b < 2 * Rank.r
    · by_cases h0 : b = 0 ∨ b ∈ Jf a
      · obtain ⟨y, hy⟩ := exists_isVertexAt hK X s z hz u hu a b hb h0
        exact ⟨y, fun _ _ => hy, fun h => absurd h (not_le.2 hb)⟩
      · exact ⟨topVertexMul u pu, fun _ h => absurd h h0, fun h => absurd h (not_le.2 hb)⟩
    · exact ⟨topVertexMul u pu, fun h => absurd h hb, fun _ => rfl⟩
  choose Y hY1 hY2 using hy
  have le2 : ∀ a, ∀ b ∈ Jf a, b ≤ 2 * Rank.r := fun a b hb =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 ((hJ a).2.2 hb))
  have typ : ∀ a b, b ≤ 2 * Rank.r → (b = 0 ∨ b ∈ Jf a) →
      c.L.IsIsogenyOfHeckeType (c.w a) (2 * Rank.r - b) (X := toAbelianSchemeWithAction u) (pcl u) (Y a b).c (Y a b).f := by
    intro a b hb h0
    rcases hb.lt_or_eq with hb | hb
    · obtain ⟨zb, u', φ, h, -, -, R, e⟩ := hY1 a b hb h0
      rw [e]; exact ((c.SubgroupSchemeAtPlace a b).typ R).1
    · subst hb; rw [hY2 a _ le_rfl]; exact typ_topVertexMul hK _ u pu
  refine ⟨{ u := u, hu := hu, C := fun a => ?_, rep := ?_, fr := ?_ }⟩
  · refine ⟨Y a, pu, degree_mul_eq_height_of_rank hK _ u, (hJ a).1, (hJ a).2.1,
      fun b hb => ⟨le2 a b hb, typ a b (le2 a b hb) (Or.inr hb)⟩, ?_⟩
    intro b hb b' hb' hbb
    rcases (le2 a b' hb').lt_or_eq with h2 | h2
    · rcases hbb.lt_or_eq with hlt | heq
      · exact dvdAt_of_isVertexAt hK hX hC X s z hz u hu a b b' hb hb' hlt h2 _ _
          (hY1 a b (lt_trans hlt h2) (Or.inr hb)) (hY1 a b' h2 (Or.inr hb'))
      · subst heq; exact dvdAt_refl hK _ _
    · subst h2; rw [hY2 a _ le_rfl]; exact (typ a b (le2 a b hb) (Or.inr hb)).dv
  · rintro ⟨a, b⟩ hx
    obtain ⟨zb, u', φ, h, -, hs, R, e⟩ := hY1 a b hx.2.1 (Or.inr hx.2.2)
    refine ⟨u', φ, h, ?_, e⟩
    rw [← hs hx]; exact R
  · intro E hE
    refine ⟨frm_of hK hD E hE s hu, fun a b hb => ?_⟩
    rcases (le2 a b hb).lt_or_eq with h2 | h2
    · obtain ⟨zb, u', φ, h, -, -, R, e⟩ := hY1 a b h2 (Or.inr hb)
      show Nonempty (Frm (E.map s) (Y a b).Y)
      rw [e]; exact frm_of hK hD E hE s ((c.SubgroupSchemeAtPlace a b).at₁ R)
    · subst h2
      show Nonempty (Frm (E.map s) (Y a _).Y)
      rw [hY2 a _ le_rfl]; exact frm_of hK hD E hE s hu

end UnitaryVanishing.KernelDivisibilityAtPoints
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
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl IwahoriModel.SG IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique

section mult
variable {R : Type} [CommRing R] {g : ℕ}

theorem bil_of_mult {X : AbS R g} {c c' : Pic X.A} (h : IwahoriModel.Mult c c' (Hom.id X) 1) {S : SmallScheme₄} (t : S ⟶ Sp R)
    (x y : X.Pt t) : bil c' x y = bil c x y := by
  have := h S t x y; simpa [Hom.app_id] using this

theorem mult_tr {X Y : AbS R g} {c₁ c₁' : Pic X.A} {c₂ c₂' : Pic Y.A} {f : Hom X Y} {m : ℕ}
    (h₁ : IwahoriModel.Mult c₁ c₁' (Hom.id X) 1) (h₂ : IwahoriModel.Mult c₂' c₂ (Hom.id Y) 1) (h : IwahoriModel.Mult c₁' c₂' f m) : IwahoriModel.Mult c₁ c₂ f m :=
  fun S t x y => by rw [bil_of_mult h₂, h, bil_of_mult h₁]

theorem mult_rfl {X : AbS R g} (c : Pic X.A) : IwahoriModel.Mult c c (Hom.id X) 1 := fun S t x y => by simp [Hom.app_id]
end mult

section typ
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : IwahoriModel.SplitPlaceIdempotents O W} {R : Type} [CommRing R] {g : ℕ}
  {X Y : IwahoriModel.AbelianSchemeWithAction O R g} {c₁ c₁' : Pic X.X.A} {c₂ c₂' : Pic Y.X.A} {f : Hom X.X Y.X}

theorem atW_of_mult_one {w : W} {r : ℕ} (h₁ : IwahoriModel.Mult c₁ c₁' (Hom.id X.X) 1) (h₂ : IwahoriModel.Mult c₂' c₂ (Hom.id Y.X) 1)
    (A : L.AtW w r c₁' c₂' f) : L.AtW w r c₁ c₂ f := ⟨A.lin, A.qi, mult_tr h₁ h₂ A.mult, A.off⟩
end typ

variable {c : AllPlacesAboveLSetting} {T T' : Type} [CommRing T] [IsNoetherianRing T] [CommRing T'] [IsNoetherianRing T'] [IsLocalRing T']

theorem mult_polarisationClass_baseChange {σ : T →+* T'} {u : NaiveModuliObject c.i T} {v : NaiveModuliObject c.i T'} {e : v.X.A ⟶ u.X.A} (ne : IsBaseChangeUpToLocallyTrivial σ u v e) :
    IwahoriModel.Mult (pcl v) (pbc e (pcl u)) (Hom.id v.X) 1 := by
  intro S t x y
  have sc := (_root_.UnitaryShimuraModels.Done.clCalc T' c.D.g c.D.g v.X v.X).2.1 _ _ (invertible_pullback _ u.u.pol_isInvertible)
    v.u.pol_isInvertible ne.2.2.1
  have := (sameCl_iff (invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).1 sc S t x y
  have h3 : bil (pbc e (pcl u)) x y = bil (pcl v) x y := this
  rw [Hom.app_id, Hom.app_id, one_smul]
  exact h3

theorem vertex_baseChange (hK : ModuliProblemHypotheses) (σ : T →+* T') {u : NaiveModuliObject c.i T} {v : NaiveModuliObject c.i T'} {e : v.X.A ⟶ u.X.A} (ne : IsBaseChangeUpToLocallyTrivial σ u v e)
    (w : c.D.I) (j : ℕ) (y : IwahoriModel.Tgt (toAbelianSchemeWithAction u) c.i.t) :
    ∃ (y' : IwahoriModel.Tgt (toAbelianSchemeWithAction v) c.i.t) (ea : y'.Y.X.A ⟶ y.Y.X.A), IwahoriModel.IsActionBaseChange σ y.Y y'.Y ea ∧
      IwahoriModel.Mult y'.c (pbc ea y.c) (Hom.id _) 1 ∧ Hom.m y'.f ≫ ea = e ≫ Hom.m y.f ∧
      (c.L.IsIsogenyOfHeckeType w j (X := toAbelianSchemeWithAction u) (pcl u) y.c y.f → c.L.IsIsogenyOfHeckeType w j (X := toAbelianSchemeWithAction v) (pcl v) y'.c y'.f) := by
  have bc := hK.basicHypotheses.bc _ _ c.L c.D.g T T' σ
  obtain ⟨Y', ea, hY⟩ := bc.1 y.Y
  have hX : IwahoriModel.IsActionBaseChange σ (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v) e := ⟨ne.1, ne.2.1⟩
  obtain ⟨f', hf⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ hX.bc hY.bc y.f
  have B := bc.2 (toAbelianSchemeWithAction u) y.Y (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v) Y' (toAbelianSchemeWithAction v) e ea e hX hY hX
  refine ⟨⟨Y', pbc ea y.c, (bc.2 y.Y y.Y y.Y Y' Y' Y' ea ea ea hY hY hY).1 y.c c.i.t y.pol, f'⟩, ea, hY, mult_rfl _, hf, fun A => ?_⟩
  obtain ⟨-, -, -, hDg, hAt, hDv⟩ := B.2.2 y.f f' hf
  have hm : Hom.m (c.L.mul (toAbelianSchemeWithAction v) 1) ≫ e = e ≫ Hom.m (c.L.mul (toAbelianSchemeWithAction u) 1) :=
    IwahoriModel.DivisibilityAtPlaceDescent.baseChange_hom_nsmul hX.bc hX.bc _ IwahoriModel.DivisibilityAtPlaceDescent.baseChange_hom_id
  exact { toAtW := atW_of_mult_one (mult_polarisationClass_baseChange ne) (mult_rfl _) (hAt w 1 _ _ A.toAtW)
          dv := ((hDv w _ _ hm).1 A.dv)
          dg := hDg w _ inferInstance A.dg
          dgc := hDg _ _ inferInstance A.dgc }

theorem exists_rep_vertex_baseChange (hK : ModuliProblemHypotheses) (σ : T →+* T') {a : c.ι} {j : ℕ} (J : HeckeCorrespondenceScheme c.cx (c.w a) j) {s : c.O₀ →+* T} {zb : Sp T ⟶ J.C}
    {u u' : NaiveModuliObject c.i T} {φ : Hom u.X u'.X} (R : J.Rep s zb u u' φ) {v : NaiveModuliObject c.i T'} {e : v.X.A ⟶ u.X.A}
    (ne : IsBaseChangeUpToLocallyTrivial σ u v e) : ∃ (u'' : NaiveModuliObject c.i T') (φ' : Hom v.X u''.X) (ea : u''.X.A ⟶ u'.X.A),
      J.Rep (σ.comp s) (spm σ ≫ zb) v u'' φ' ∧ IsBaseChangeUpToLocallyTrivial σ u' u'' ea ∧ Hom.m φ' ≫ ea = e ≫ Hom.m φ := by
  have oa := hK.objAt
  have h1 := J.at₁ R
  have hf : (spm σ ≫ zb ≫ J.c₁) ≫ c.S.f = spm (σ.comp s) := by
    rw [Category.assoc, (oa c.cx).2.1 T s _ u' h1, ← AbS.specMap_comp₂₈]
  obtain ⟨u'', hu''⟩ := (oa c.cx).1 T' (σ.comp s) _ hf
  obtain ⟨ea, nea⟩ := ((oa c.cx).2.2.1 T T' s σ _ u' u'' h1).1 hu''
  obtain ⟨φ', hφ'⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ ne.1 nea.1 φ
  exact ⟨u'', φ', ea, J.bc σ v u'' φ' e ea R ne nea hφ', nea, hφ'⟩

end UnitaryVanishing.KernelDivisibilityAtPoints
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
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl IwahoriModel.SG IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]

theorem exists_chAt_baseChange (hK : ModuliProblemHypotheses) (hD : DK) (X : FlagLevelScheme c (sJ Jf)) (s : c.O₀ →+* T) (z : Sp T ⟶ X.C) (K : IsogenyChainsAtPoint X s z)
    (T' : Type) [CommRing T'] [IsNoetherianRing T'] [IsLocalRing T'] (σ : T →+* T') :
    ∃ (K' : IsogenyChainsAtPoint X (σ.comp s) (spm σ ≫ z)) (e : K'.u.X.A ⟶ K.u.X.A), IsBaseChangeUpToLocallyTrivial σ K.u K'.u e ∧
      ∀ a, ∃ ea, (K.C a).IsChainBaseChange σ (K'.C a) e ea := by
  have oa := hK.objAt
  have hf : (spm σ ≫ z ≫ X.π) ≫ c.S.f = spm (σ.comp s) := by
    rw [Category.assoc, (oa c.cx).2.1 T s _ K.u K.hu, ← AbS.specMap_comp₂₈]
  obtain ⟨v, hv⟩ := (oa c.cx).1 T' (σ.comp s) _ hf
  obtain ⟨e, ne⟩ := ((oa c.cx).2.2.1 T T' s σ _ K.u v K.hu).1 hv
  have hX : IwahoriModel.IsActionBaseChange σ (toAbelianSchemeWithAction K.u) (toAbelianSchemeWithAction v) e := ⟨ne.1, ne.2.1⟩
  have pv := ((oa c.cx).2.2.2.1 T' _ _ v hv).2.2
  have hy : ∀ a b, ∃ (y' : IwahoriModel.Tgt (toAbelianSchemeWithAction v) c.i.t) (ea : y'.Y.X.A ⟶ ((K.C a).y b).Y.X.A),
      IwahoriModel.IsActionBaseChange σ ((K.C a).y b).Y y'.Y ea ∧ IwahoriModel.Mult y'.c (pbc ea ((K.C a).y b).c) (Hom.id _) 1 ∧
      Hom.m y'.f ≫ ea = e ≫ Hom.m ((K.C a).y b).f ∧
      (c.L.IsIsogenyOfHeckeType (c.w a) (2 * Rank.r - b) (X := toAbelianSchemeWithAction K.u) (pcl K.u) ((K.C a).y b).c ((K.C a).y b).f →
        c.L.IsIsogenyOfHeckeType (c.w a) (2 * Rank.r - b) (X := toAbelianSchemeWithAction v) (pcl v) y'.c y'.f) ∧
      ∀ hb : (a, b) ∈ sJ Jf, ∃ (u'' : NaiveModuliObject c.i T') (φ' : Hom v.X u''.X) (h : IwahoriModel.IsPol (toAbelianSchemeWithAction u'') (pcl u'') c.i.t),
        (c.SubgroupSchemeAtPlace a b).Rep (σ.comp s) ((spm σ ≫ z) ≫ X.pr (a, b) hb) v u'' φ' ∧ y' = ⟨toAbelianSchemeWithAction u'', pcl u'', h, φ'⟩ := by
    intro a b
    by_cases hb : (a, b) ∈ sJ Jf
    · obtain ⟨u', φ, h, R, hy⟩ := K.rep (a, b) hb
      obtain ⟨u'', φ', ea, R', nea, sq⟩ := exists_rep_vertex_baseChange hK σ _ R ne
      have p'' := ((oa c.cx).2.2.2.1 T' _ _ u'' ((c.SubgroupSchemeAtPlace a b).at₁ R')).2.2
      have hy' : (K.C a).y b = ⟨toAbelianSchemeWithAction u', pcl u', h, φ⟩ := hy
      rw [hy']
      refine ⟨⟨toAbelianSchemeWithAction u'', pcl u'', p'', φ'⟩, ea, ⟨nea.1, nea.2.1⟩, mult_polarisationClass_baseChange nea, sq, fun _ => ((c.SubgroupSchemeAtPlace a b).typ R').1,
        fun _ => ⟨u'', φ', p'', by rw [Category.assoc]; exact R', rfl⟩⟩
    · obtain ⟨y', ea, h1, h2, h3, h4⟩ := vertex_baseChange hK σ ne (c.w a) (2 * Rank.r - b) ((K.C a).y b)
      exact ⟨y', ea, h1, h2, h3, h4, fun h => absurd h hb⟩
  choose Y EA hO hM hS hT hR using hy
  have bc := hK.basicHypotheses.bc _ _ c.L c.D.g T T' σ
  let Cc : ∀ a, IsogenyChainAtPlace c.L (c.w a) c.i.t (toAbelianSchemeWithAction v) (pcl v) (Jf a) := fun a =>
    ⟨Y a, pv, degree_mul_eq_height_of_rank hK _ v, (K.C a).bot, (K.C a).top,
      fun b hb => ⟨((K.C a).typ b hb).1, hT a b ((K.C a).typ b hb).2⟩,
      fun b hb b' hb' hbb => ((((bc.2 (toAbelianSchemeWithAction K.u) ((K.C a).y b).Y ((K.C a).y b').Y (toAbelianSchemeWithAction v) (Y a b).Y (Y a b').Y e (EA a b)
        (EA a b') hX (hO a b) (hO a b')).2.2 _ _ (hS a b)).2.2.2.2.2 (c.w a) _ _ (hS a b')).1
        ((K.C a).dv b hb b' hb' hbb))⟩
  refine ⟨{ u := v, hu := by rw [Category.assoc]; exact hv, C := Cc, rep := ?_, fr := ?_ }, e, ne,
    fun a => ⟨EA a, hX, mult_polarisationClass_baseChange ne, fun b _ => ⟨hO a b, hM a b, hS a b⟩⟩⟩
  · rintro ⟨a, b⟩ hx
    exact hR a b hx
  · intro E hE
    refine ⟨frm_of hK hD E hE (σ.comp s) hv, fun a b hb => ?_⟩
    obtain ⟨F⟩ := (K.fr E hE).2 a b hb
    obtain ⟨F', -, -⟩ := (hD.frCalc _ _ c.L c.D.g T (E.map s) (c.w a)).2.2 T' σ _ _ _ _ _ _ (hO a b) (hO a b) F F
    exact ⟨F'⟩

end UnitaryVanishing.KernelDivisibilityAtPoints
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

theorem locNoeth (X : FlagLevelScheme c (sJ Jf)) : IsLocallyNoetherian X.C := by
  have : Smooth c.S.f := SmoothOfRelativeDimension.smooth c.dm c.S.f
  have : LocallyOfFiniteType c.S.f := inferInstance
  have := X.isProperProj
  have : LocallyOfFiniteType X.π := inferInstance
  have : IsLocallyNoetherian c.S.X := LocallyOfFiniteType.isLocallyNoetherian c.S.f
  exact LocallyOfFiniteType.isLocallyNoetherian X.π

abbrev chartStructureMap₂ (X : FlagLevelScheme c (sJ Jf)) (U : X.C.Opens) : c.O₀ →+* Γ(X.C, U) :=
  ((Scheme.ΓSpecIso (.of c.O₀)).inv ≫ X.toXL₀.f.appLE ⊤ U le_top).hom

theorem injective_sections_localization (X : FlagLevelScheme c (sJ Jf)) (U : X.C.Opens) (hU : IsAffineOpen U) :
    Function.Injective (algebraMap Γ(X.C, U) (Localization (Submonoid.map (chartStructureMap₂ X U) (nonZeroDivisors c.O₀)))) := by
  have hfl := X.flat
  set ρ := chartStructureMap₂ X U
  refine IsLocalization.injective (M := Submonoid.map ρ (nonZeroDivisors c.O₀)) (Localization _) ?_
  rintro _ ⟨r, hr, rfl⟩
  have h1 : RingHom.Flat (X.toXL₀.f.appLE ⊤ U le_top).hom :=
    HasRingHomProperty.appLE @Flat X.toXL₀.f hfl ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have h2 : RingHom.Flat ρ := RingHom.Flat.comp (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of c.O₀)).inv)) h1
  let _ := ρ.toAlgebra
  have : Module.Flat c.O₀ Γ(X.C, U) := h2
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have hreg : IsSMulRegular c.O₀ r := fun x y hxy => mul_left_cancel₀ hr0 hxy
  have H : IsSMulRegular Γ(X.C, U) r := hreg.of_flat
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => H (show r • x = r • (0 : Γ(X.C, U)) by rw [smul_zero, Algebra.smul_def]; exact hx),
    fun x hx => H (show r • x = r • (0 : Γ(X.C, U)) by rw [smul_zero, Algebra.smul_def, mul_comm]; exact hx)⟩

theorem densePts (X : FlagLevelScheme c (sJ Jf)) (U : X.C.Opens) (hU : IsAffineOpen U) (b : Γ(X.C, U)) (hb : b ≠ 0) :
    ∃ (κ : Type) (_ : Field κ) (φ : Γ(X.C, U) →+* κ), φ b ≠ 0 ∧ Function.Injective (φ.comp (chartStructureMap₂ X U)) := by
  have := X.red
  have := locNoeth X
  have : IsNoetherianRing Γ(X.C, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  set ρ := chartStructureMap₂ X U
  set M := Submonoid.map ρ (nonZeroDivisors c.O₀)
  set L := Localization M
  have hf' : algebraMap Γ(X.C, U) L b ≠ 0 := fun h => hb (injective_sections_localization X U hU (by rw [h, map_zero]))
  have hred : _root_.IsReduced L := isReduced_localizationPreserves M L inferInstance
  obtain ⟨J, hJ, hfJ⟩ : ∃ J : Ideal L, J.IsPrime ∧ algebraMap Γ(X.C, U) L b ∉ J := by
    by_contra hne
    push Not at hne
    exact hf' (IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 hne))
  refine ⟨FractionRing (L ⧸ J), inferInstance,
    (algebraMap (L ⧸ J) _).comp ((Ideal.Quotient.mk J).comp (algebraMap Γ(X.C, U) L)), ?_, ?_⟩
  · intro h
    apply hfJ
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ J) (FractionRing (L ⧸ J)) (by rw [map_zero]; exact h)
  · rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    have hu : IsUnit (algebraMap Γ(X.C, U) L (ρ r)) :=
      IsLocalization.map_units L ⟨ρ r, Submonoid.mem_map_of_mem _ (mem_nonZeroDivisors_of_ne_zero hr0)⟩
    exact ((hu.map (Ideal.Quotient.mk J)).map (algebraMap (L ⧸ J) (FractionRing (L ⧸ J)))).ne_zero hr

theorem s_eq (X : FlagLevelScheme c (sJ Jf)) (U : X.C.Opens) (hU : IsAffineOpen U) (s : c.O₀ →+* Γ(X.C, U))
    (h : hU.fromSpec ≫ X.toXL₀.f = spm s) : s = chartStructureMap₂ X U :=
  IsogenyDataBaseChange.ringHom_eq_of_specMap_eq₃ (h.symm.trans (_root_.UnitaryShimuraModels.ShimuraModelExistence.fromSpec_f X.toXL₀.f hU))

end UnitaryVanishing.KernelDivisibilityAtPoints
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

section gen
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : IwahoriModel.SplitPlaceIdempotents O W) {g : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R]

abbrev cutSq (w : W) {X : IwahoriModel.AbelianSchemeWithAction O R g} {Y : AbS R g} (φ : Hom X.X Y) : Hom X.X Y :=
  Hom.comp φ (End.h (X.i (L.e w ^ 2)))

theorem oLin_comp_end {X Y : IwahoriModel.AbelianSchemeWithAction O R g} {φ : Hom X.X Y.X} (b : O) (h : IsOrderLinearHom X.i Y.i φ) :
    IsOrderLinearHom X.i Y.i (Hom.comp φ (End.h (X.i b))) := fun b' => by
  have e : Hom.comp (End.h (X.i b)) (End.h (X.i b')) = Hom.comp (End.h (X.i b')) (End.h (X.i b)) := by
    show X.i b * X.i b' = X.i b' * X.i b
    rw [← map_mul, ← map_mul, mul_comm]
  rw [Hom.comp_assoc, e, ← Hom.comp_assoc, h b', Hom.comp_assoc]

theorem dv_of_kills_cutSq (dv : IwahoriModel.DivisibilityAtPlaceCalculus) (w : W) {X X' Y : IwahoriModel.AbelianSchemeWithAction O R g} {F : Hom X.X X'.X} {φ : Hom X.X Y.X}
    (hF : IwahoriModel.IsLinearQuasiInvertible F) (hφ : IsOrderLinearHom X.i Y.i φ) (h : Kills F (cutSq L w φ)) : L.DividesAtPlace w F φ := by
  have H := (dv O W L g R).2.2.2.2.2 w X X' Y F (cutSq L w φ) hF (oLin_comp_end _ hφ)
  obtain ⟨b, ρ, hb, e⟩ := H.1.2 fun A _ _ x hx => ⟨h A x hx.1, hx.2⟩
  have U := (dv O W L g R).1 w
  refine ⟨L.e w ^ 2 * b, ρ, U.2.2.1 _ _ (by rw [pow_two]; exact U.2.2.1 _ _ U.2.1 U.2.1) hb, ?_⟩
  rw [← e, Hom.comp_assoc]
  congr 1
  rw [map_mul]
  rfl

theorem kills_cutSq_of_dvdAt (dv : IwahoriModel.DivisibilityAtPlaceCalculus) (w : W) {X X' Y : IwahoriModel.AbelianSchemeWithAction O R g} {F : Hom X.X X'.X} {V : Hom X'.X X.X}
    {φ : Hom X.X Y.X} (hF : IwahoriModel.IsLinearQuasiInvertible F) (hφ : IsOrderLinearHom X.i Y.i φ) (hV : Hom.comp V F = L.mul X (2 * 1))
    (h : L.DividesAtPlace w F φ) : Kills F (cutSq L w φ) := by
  intro A _ _ x hx
  have hl : L.l ^ 2 • x = 0 := by
    have e := Hom.comp_app V F _ x
    rw [hV, hx, map_zero, IwahoriModel.SplitPlaceIdempotents.mul, Hom.app_nsmul_id] at e
    exact e
  have H := (dv O W L g R).2.2.2.2.2 w X X' Y F φ hF hφ
  have hy : Hom.app F _ (orderActionOnPoints X.i (L.e w ^ 2) x) = 0 := by
    have e := congrArg (fun q => Hom.app q _ x) (hF.1 (L.e w ^ 2))
    simp only [Hom.comp_app] at e
    rw [e, hx, map_zero]
  obtain ⟨b, hb⟩ := IdempotentKernelIdeal.e_idem L w
  have hpr : L.IsPrimaryPoint X w (orderActionOnPoints X.i (L.e w ^ 2) x) := by
    refine ⟨2, ?_, ?_⟩
    · rw [← IdempotentKernelIdeal.act_nat X, IdempotentKernelIdeal.act_mul, mul_comm, ← IdempotentKernelIdeal.act_mul, IdempotentKernelIdeal.act_nat, hl,
        IdempotentKernelIdeal.act_zero]
    · have e2 : (1 - L.e w) ^ 2 * L.e w ^ 2 = b ^ 2 * ((L.l ^ 2 : ℕ) : O) := by
        rw [← mul_pow, ← pow_one (1 - L.e w), hb]; push_cast; ring
      rw [IdempotentKernelIdeal.act_mul, e2, ← IdempotentKernelIdeal.act_mul, IdempotentKernelIdeal.act_nat, hl, IdempotentKernelIdeal.act_zero]
  rw [Hom.comp_app]
  exact (H.1.1 h A _ ⟨hy, hpr⟩).1
end gen

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem quasiInvertible_of_rep {T : Type} [CommRing T] [IsNoetherianRing T] {a : c.ι} {j : ℕ} (J : HeckeCorrespondenceScheme c.cx (c.w a) j)
    {s : c.O₀ →+* T} {zb : Sp T ⟶ J.C} {u u' : NaiveModuliObject c.i T} {φ : Hom u.X u'.X} (R : J.Rep s zb u u' φ) :
    IwahoriModel.IsLinearQuasiInvertible (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') φ ∧ ∃ f' : Hom u'.X u.X, Hom.comp f' φ = c.L.mul (toAbelianSchemeWithAction u) (2 * 1) := by
  obtain ⟨f', hf'⟩ := (J.atPlace₃ R).1.qi
  exact ⟨⟨(J.atPlace₃ R).1.lin, f', _, pow_pos c.L.prime.pos _, hf'⟩, f', hf'⟩

theorem ker_pt (hK : ModuliProblemHypotheses) (hD : DK) (hP : LevelModelGeometricPoints) (hk : KerPt) (hG : LocalGroupProperties) (X : FlagLevelScheme c (sJ Jf)) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (hs : Function.Injective s) (z : Sp Ω ⟶ X.C)
    (hz : z ≫ X.toXL₀.f = spm s) (u : NaiveModuliObject c.i Ω) (hu : c.cx.IsObjectAtPoint s (z ≫ X.π) u) (a : c.ι) (b b' : ℕ)
    (hb : (a, b) ∈ sJ Jf) (hb' : (a, b') ∈ sJ Jf) (hbb : b < b') (u₁ u₂ : NaiveModuliObject c.i Ω) (φ₁ : Hom u.X u₁.X)
    (φ₂ : Hom u.X u₂.X) (R₁ : (c.SubgroupSchemeAtPlace a b).Rep s (z ≫ X.pr (a, b) hb) u u₁ φ₁)
    (R₂ : (c.SubgroupSchemeAtPlace a b').Rep s (z ≫ X.pr (a, b') hb') u u₂ φ₂) (x : u.X.P Ω)
    (hx : c.L.KernelAtPlace (c.w a) (X := toAbelianSchemeWithAction u) φ₁ Ω x) : Hom.app φ₂ _ x = 0 :=
  ker_pt₉ hK hk hG X s hs z hz u hu a b b' hb hb' hbb u₁ u₂ φ₁ φ₂ R₁ R₂ x hx

theorem dvdAt_geometric_point_charZero (hK : ModuliProblemHypotheses) (hD : DK) (hP : LevelModelGeometricPoints) (hk : KerPt) (hG : LocalGroupProperties) (X : FlagLevelScheme c (sJ Jf)) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (hs : Function.Injective s) (z : Sp Ω ⟶ X.C)
    (hz : z ≫ X.toXL₀.f = spm s) (u : NaiveModuliObject c.i Ω) (hu : c.cx.IsObjectAtPoint s (z ≫ X.π) u) (a : c.ι) (b b' : ℕ)
    (hb : (a, b) ∈ sJ Jf) (hb' : (a, b') ∈ sJ Jf) (hbb : b < b') (u₁ u₂ : NaiveModuliObject c.i Ω) (φ₁ : Hom u.X u₁.X)
    (φ₂ : Hom u.X u₂.X) (R₁ : (c.SubgroupSchemeAtPlace a b).Rep s (z ≫ X.pr (a, b) hb) u u₁ φ₁)
    (R₂ : (c.SubgroupSchemeAtPlace a b').Rep s (z ≫ X.pr (a, b') hb') u u₂ φ₂) :
    c.L.DividesAtPlace (c.w a) (X := toAbelianSchemeWithAction u) (Y₁ := toAbelianSchemeWithAction u₁) (Y₂ := toAbelianSchemeWithAction u₂) φ₁ φ₂ :=
  (hD.genK _ _ c.L c.D.g Ω Ω (c.w a) (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u₁) φ₁ (quasiInvertible_of_rep _ R₁).1).2 (toAbelianSchemeWithAction u₂) φ₂ (quasiInvertible_of_rep _ R₂).1.1
    (ker_pt hK hD hP hk hG X s hs z hz u hu a b b' hb hb' hbb u₁ u₂ φ₁ φ₂ R₁ R₂)

end UnitaryVanishing.KernelDivisibilityAtPoints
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

end UnitaryVanishing.KernelDivisibilityAtPoints

namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence KernelDivisibilityAtPoints

theorem levelChartKernelsNested_of (hK : ModuliProblemHypotheses) (hD : DK) (hP : LevelModelGeometricPoints) (hk : KerPt) (hG : LocalGroupProperties) : LevelChartKernelsNested := by
  intro c Jf X V hV K a b b' h h' hbb
  have := K.noe
  rcases hbb.lt_or_eq with hlt | rfl
  swap
  · exact ⟨1, Hom.id _, ((hK.basicHypotheses.dv _ _ c.L c.D.g Γ(X.C, V)).1 _).1, by
      rw [map_one]; exact (Hom.comp_id _).trans (Hom.id_comp _).symm⟩
  obtain ⟨q₁, f', hf'⟩ := quasiInvertible_of_rep (c.SubgroupSchemeAtPlace a b) (K.rep _ h)
  have l₂ := (quasiInvertible_of_rep (c.SubgroupSchemeAtPlace a b') (K.rep _ h')).1.1
  refine dv_of_kills_cutSq c.L hK.basicHypotheses.dv (c.w a) q₁ l₂ ?_
  obtain ⟨J, hJ⟩ := (hK.killingLocusClosed Γ(X.C, V) c.D.g (K.u).X (K.v _ h).X (K.v _ h').X (K.φ _ h)
    (cutSq c.L (c.w a) (X := toAbelianSchemeWithAction K.u) (K.φ _ h'))).1
    (_root_.UnitaryShimuraModels.isogOf_holds _ _ _ _ _ f' _ (pow_pos c.L.prime.pos _) hf').1
  have hJ0 : J = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨κ, _, φ, hφ, hinj⟩ := densePts X V hV x hx0
    have hs := s_eq X V hV K.s K.ov
    have : CharZero κ := _root_.UnitaryShimuraModels.ShimuraModelExistence.charZero_of_inj _ hinj
    let σ : Γ(X.C, V) →+* AlgebraicClosure κ := (algebraMap κ (AlgebraicClosure κ)).comp φ
    have hσ : Function.Injective (σ.comp K.s) := by
      rw [hs]; exact (algebraMap κ (AlgebraicClosure κ)).injective.comp hinj
    have : CharZero (AlgebraicClosure κ) :=
      charZero_of_injective_algebraMap (algebraMap κ (AlgebraicClosure κ)).injective
    have oa := hK.objAt
    have hz : (spm σ ≫ hV.fromSpec) ≫ X.toXL₀.f = spm (σ.comp K.s) := by
      rw [Category.assoc, K.ov, ← AbS.specMap_comp₂₈]
    obtain ⟨v, hv⟩ := (oa c.cx).1 _ (σ.comp K.s) ((spm σ ≫ hV.fromSpec) ≫ X.π)
      (by rw [Category.assoc]; exact hz)
    obtain ⟨e, ne⟩ := ((oa c.cx).2.2.1 _ _ K.s σ _ K.u v K.hu).1 (by simpa only [Category.assoc] using hv)
    obtain ⟨v₁, ψ₁, e₁, R₁, n₁, c₁⟩ := exists_rep_vertex_baseChange hK σ (c.SubgroupSchemeAtPlace a b) (K.rep _ h) ne
    obtain ⟨v₂, ψ₂, e₂, R₂, n₂, c₂⟩ := exists_rep_vertex_baseChange hK σ (c.SubgroupSchemeAtPlace a b') (K.rep _ h') ne
    have D := dvdAt_geometric_point_charZero hK hD hP hk hG X (σ.comp K.s) hσ (spm σ ≫ hV.fromSpec) hz v hv a b b' h h' hlt v₁ v₂ ψ₁ ψ₂
      (by simpa only [Category.assoc] using R₁) (by simpa only [Category.assoc] using R₂)
    obtain ⟨q₁', g', hg'⟩ := quasiInvertible_of_rep (c.SubgroupSchemeAtPlace a b) R₁
    have K1 := kills_cutSq_of_dvdAt c.L hK.basicHypotheses.dv (c.w a) q₁' (quasiInvertible_of_rep (c.SubgroupSchemeAtPlace a b') R₂).1.1 hg' D
    have c₃ : Hom.m (cutSq c.L (c.w a) (X := toAbelianSchemeWithAction v) ψ₂) ≫ e₂ =
        e ≫ Hom.m (cutSq c.L (c.w a) (X := toAbelianSchemeWithAction K.u) (K.φ _ h')) := by
      change (Hom.m (End.h (v.ι _)) ≫ Hom.m ψ₂) ≫ e₂ = e ≫ Hom.m (End.h (K.u.ι _)) ≫ Hom.m (K.φ _ h')
      rw [Category.assoc, c₂, ← Category.assoc, ne.2.1, Category.assoc]
    have hx' := (hJ _ σ v.X v₁.X v₂.X e e₁ e₂ ψ₁ _ ne.1 n₁.1 n₂.1 c₁ c₃).1 K1 hx
    apply hφ
    apply (algebraMap κ (AlgebraicClosure κ)).injective
    rw [map_zero]
    exact hx'
  refine (hJ _ (RingHom.id _) _ _ _ (𝟙 _) (𝟙 _) (𝟙 _) _ _ (_root_.UnitaryShimuraModels.Hf.isBaseChange_refl _) (_root_.UnitaryShimuraModels.Hf.isBaseChange_refl _)
    (_root_.UnitaryShimuraModels.Hf.isBaseChange_refl _) (by simp) (by simp)).2 ?_
  rw [hJ0]
  exact bot_le

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory
noncomputable section
namespace UnitaryVanishing

theorem chainExists_of (hK : ModuliProblemHypotheses) (hD : DK) (hP : LevelModelGeometricPoints) (hk : KerPt) (hG : LocalGroupProperties) (hX : LevelChartExists) : IsogenyChainsExist := by
  intro c Jf X T _ _ _ s hJ
  exact ⟨fun z hz => KernelDivisibilityAtPoints.nonempty_chAt hK hD hX (levelChartKernelsNested_of hK hD hP hk hG) X s hJ z hz,
    fun z K T' _ _ _ σ => KernelDivisibilityAtPoints.exists_chAt_baseChange hK hD X s z K T' σ,
    fun z z' K K' θ m hi hl hm hv hE => KernelDivisibilityAtPoints.eq_pts hK K K' θ m hi hl hm hv hE⟩

end UnitaryVanishing
end
end
