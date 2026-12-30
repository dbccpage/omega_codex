import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData02
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.FullLocalisation
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.ClosedPointObjects
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse)
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (ClosedPointsClosure RationalPointOver)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
section hom
variable {T : Type} [CommRing T] {g : ℕ}
theorem inv_hom {X Y : AbS T g} (θ : Hom X Y) (h : IsIso (Hom.m θ)) : ∃ ψ : Hom Y X, Hom.comp ψ θ = Hom.id X ∧
    Hom.comp θ ψ = Hom.id Y := by
  let ψ₀ : X.Pt Y.f := ⟨inv (Hom.m θ), by rw [IsIso.inv_comp_eq, Hom.over]⟩
  have inj : ∀ {S : SmallScheme₄} {t : S ⟶ Sp T} (a b : X.Pt t), Hom.app θ t a = Hom.app θ t b → a = b := fun a b e =>
    Subtype.ext ((cancel_mono (Hom.m θ)).1 (congrArg Subtype.val e))
  have key : ∀ {S : SmallScheme₄} {t : S ⟶ Sp T} (y : Y.Pt t), Hom.app θ t (Pt.res X y.1 y.2 ψ₀) = y := fun y =>
    Subtype.ext (by show (y.1 ≫ inv (Hom.m θ)) ≫ Hom.m θ = y.1; simp)
  refine ⟨⟨ψ₀, fun t x y => inj _ _ ?_⟩, Hom.ext' (IsIso.hom_inv_id _), Hom.ext' (IsIso.inv_hom_id _)⟩
  rw [map_add, key, key, key]
end hom
theorem specMap_id₃ (R : Type) [CommRing R] : spm (RingHom.id R) = 𝟙 _ := by
  rw [spm, CommRingCat.ofHom_id, Spec.map_id]
variable (c : Cy)
instance algk : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
theorem lz : (c.L.l : c.κ) = 0 := by
  have h1 : ((c.L.l : ℕ) : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : c.r (c.L.l : c.O₀) ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r _).2 h1
  have h3 := (residue_eq_zero_iff _).2 h2
  simpa using h3
theorem pt_over (x : c.A.Pts) : (x.1 ≫ c.ia) ≫ c.S.f = spm c.sκ := by
  have e1 : c.a ≫ c.S.f = c.A.f ≫ spm c.r := c.sq.w
  have e2 : c.A.i ≫ c.A.f = c.A.fs ≫ spm (residue c.𝒪) := c.A.sqs.w
  have e3 : x.1 ≫ c.A.fs = 𝟙 _ := x.2
  simp only [Cy.ia, Category.assoc, e1]
  rw [reassoc_of% e2, reassoc_of% e3, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem pts_inj {x y : c.A.Pts} (h : x.1 ≫ c.ia = y.1 ≫ c.ia) : x = y := by
  have e2 : c.A.i ≫ c.A.f = c.A.fs ≫ spm (residue c.𝒪) := c.A.sqs.w
  have ex : x.1 ≫ c.A.fs = 𝟙 _ := x.2
  have ey : y.1 ≫ c.A.fs = 𝟙 _ := y.2
  refine Subtype.ext (c.A.sqs.hom_ext (c.sq.hom_ext ?_ ?_) (ex.trans ey.symm))
  · simpa [Cy.ia] using h
  · rw [Category.assoc, Category.assoc, e2, reassoc_of% ex, reassoc_of% ey]
variable {c}
theorem ex_at (ho : ObjAt) (x : c.A.Pts) : ∃ u, c.AtK x u := (ho c.toCx).1 _ c.sκ _ (pt_over c x)
theorem iso_at (ho : ObjAt) {x : Sp c.κ ⟶ c.S.X} {u u' : NaiveModuliObject c.i c.κ} (h : c.toCx.IsObjectAtPoint c.sκ x u) (h' : c.toCx.IsObjectAtPoint c.sκ x u') :
    ∃ θ : Hom u'.X u.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom u'.ι u.ι θ ∧ Mult (pcl u') (pcl u) θ 1 ∧ Lvl 1 u' u θ := by
  have e : c.toCx.IsObjectAtPoint ((RingHom.id c.κ).comp c.sκ) (spm (RingHom.id c.κ) ≫ x) u' := by
    rw [RingHom.id_comp, specMap_id₃, Category.id_comp]; exact h'
  obtain ⟨g, hg⟩ := ((ho c.toCx).2.2.1 _ _ c.sκ (RingHom.id c.κ) x u u' h).1 e
  obtain ⟨θ, rfl, h1, h2, h3, h4⟩ := (ho c.toCx).2.2.2.2.2.1 _ u u' c.sκ g hg
  exact ⟨θ, h1, h2, h3, h4⟩
theorem iso_q {O : Type} [CommRing O] [StarRing O] {T : Type} [CommRing T] {g : ℕ}
    {X Y : AbelianSchemeWithAction O T g} (θ : Hom X.X Y.X) (h : IsIso (Hom.m θ)) (hl : IsOrderLinearHom X.i Y.i θ) : IsLinearQuasiInvertible θ := by
  obtain ⟨ψ, h1, -⟩ := inv_hom θ h
  exact ⟨hl, ψ, 1, one_pos, by rw [h1, one_smul]⟩
theorem pol_at (ho : ObjAt) {x : c.A.Pts} {u} (h : c.AtK x u) : IsPol (toAbelianSchemeWithAction u) (pcl u) c.i.t :=
  ((ho c.toCx).2.2.2.1 _ c.sκ _ u h).2.2
theorem rk_at (ho : ObjAt) {x : c.A.Pts} {u} (h : c.AtK x u) : c.L.HasHeightAndDimension (toAbelianSchemeWithAction u) :=
  (ho c.toCx).2.2.2.2.2.2 _ c.sκ _ u h
theorem str_iff (ho : ObjAt) (hn : NilCalc) {x : c.A.Pts} {u u'} (h : c.AtK x u) (h' : c.AtK x u') (w : c.D.I) :
    (c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u') ↔ c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u)) ∧ True := by
  obtain ⟨θ, h1, h2, -, -⟩ := iso_at ho h h'
  have q := iso_q (X := toAbelianSchemeWithAction u') (Y := toAbelianSchemeWithAction u) θ h1 h2
  exact ⟨((hn _ _ c.L _ _ (lz c) w (toAbelianSchemeWithAction u') (rk_at ho h')).2.2.2.2.2.1 (toAbelianSchemeWithAction u) θ q).2.1, trivial⟩
theorem mem_closure_iff_of_ptClosed (hc : ClosedPointsClosure) {P : Set (RationalPointOver c.A.fs)} (h : PtClosed P) (x : c.A.Pts) : x.pt ∈ c.clo P ↔ (x : RationalPointOver c.A.fs) ∈ P := by
  have : LocallyOfFiniteType c.A.fs := by
    have := c.A.proj.isProper
    have : LocallyOfFiniteType c.A.f := by
      rw [← c.A.jf]
      infer_instance
    exact MorphismProperty.of_isPullback c.A.sqs inferInstance
  exact (hc c.κ c.A.Xs c.A.fs).1 P h x
theorem has_iff (Q : AbelianSchemeWithAction c.D.O c.κ c.D.g → Prop) {x : c.A.Pts} {u} (h : c.AtK x u)
    (hQ : ∀ u', c.AtK x u' → (Q (toAbelianSchemeWithAction u') ↔ Q (toAbelianSchemeWithAction u))) : (x : RationalPointOver c.A.fs) ∈ c.Has Q ↔ Q (toAbelianSchemeWithAction u) :=
  ⟨fun ⟨u', h1, h2⟩ => (hQ u' h1).1 h2, fun h2 => ⟨u, h, h2⟩⟩
end IwahoriModel.ModuliPoints.ClosedPointObjects
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.ClosedPointObjects
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
section pts
variable {T : Type} [CommRing T] {g : ℕ} {X Y Z : AbS T g} {S : SmallScheme₄} {t : S ⟶ Sp T}
theorem pt_iso {l n N₁ N₂ : ℕ} {f₁ : Hom X Y} {f₂ : Hom X Z} {θ : Hom Y Z} {a : X.Pt t} {b₁ : Y.Pt t} {b₂ : Z.Pt t}
    (e : Hom.comp θ f₁ = f₂) (h₁ : Hom.app (l ^ N₁ • f₁) t a = l ^ (N₁ + n) • b₁)
    (h₂ : Hom.app (l ^ N₂ • f₂) t a = l ^ (N₂ + n) • b₂) :
    Hom.app (l ^ (N₁ + N₂ + n) • θ) t b₁ = l ^ (N₁ + N₂ + n) • b₂ := by
  rw [_root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul] at h₁ h₂ ⊢
  subst e
  rw [Hom.comp_app] at h₂
  calc l ^ (N₁ + N₂ + n) • Hom.app θ t b₁ = l ^ N₂ • Hom.app θ t (l ^ (N₁ + n) • b₁) := by
        rw [map_nsmul, smul_smul, ← pow_add, show N₂ + (N₁ + n) = N₁ + N₂ + n by omega]
    _ = l ^ N₁ • (l ^ N₂ • Hom.app θ t (Hom.app f₁ t a)) := by rw [← h₁, map_nsmul, smul_comm]
    _ = _ := by rw [h₂, smul_smul, ← pow_add, show N₁ + (N₂ + n) = N₁ + N₂ + n by omega]
end pts
section lvl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T : Type} [CommRing T]
def LevelScaledUpToPower (l n : ℕ) (u u' : NaiveModuliObject i T) (f : Hom u.X u'.X) : Prop := ∃ N, Lvl (l ^ (N + n)) u u' (l ^ N • f)
variable {u u' u'' : NaiveModuliObject i T} {l n : ℕ}
theorem LevelScaledUpToPower.of {f : Hom u.X u'.X} (h : Lvl (l ^ n) u u' f) : LevelScaledUpToPower l n u u' f :=
  ⟨0, by simpa using h⟩
theorem LevelScaledUpToPower.iso {f₁ : Hom u.X u'.X} {f₂ : Hom u.X u''.X} {θ : Hom u'.X u''.X} (h₁ : LevelScaledUpToPower l n u u' f₁) (h₂ : LevelScaledUpToPower l n u u'' f₂)
    (e : Hom.comp θ f₁ = f₂) : ∃ m, Lvl (l ^ m) u' u'' (l ^ m • θ) := by
  obtain ⟨N₁, a₁, b₁⟩ := h₁
  obtain ⟨N₂, a₂, b₂⟩ := h₂
  exact ⟨N₁ + N₂ + n, fun j => pt_iso e (a₁ j) (a₂ j), fun s => pt_iso e (b₁ s) (b₂ s)⟩
end lvl
end IwahoriModel.ModuliPoints.ClosedPointObjects
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.ClosedPointObjects
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
theorem quasiInvertible_of_isogenyAtPlace {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {T : Type} [CommRing T] {g : ℕ}
    {X Y : AbelianSchemeWithAction O T g} {a : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {b : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {w : W} {r : ℕ} {f : Hom X.X Y.X}
    (h : L.AtW w r a b f) : IsLinearQuasiInvertible f :=
  ⟨h.lin, let ⟨f', e⟩ := h.qi; ⟨f', L.l ^ (2 * r), pow_pos L.prime.pos _, e⟩⟩
section pt
variable {c : Cy}
theorem eq_of_iso (ho : ObjAt) {x₁ x₂ : c.A.Pts} {u₁ u₂ : NaiveModuliObject c.i c.κ} (h₁ : c.AtK x₁ u₁) (h₂ : c.AtK x₂ u₂)
    (θ : Hom u₁.X u₂.X) (hi : IsIso (Hom.m θ)) (hl : IsOrderLinearHom u₁.ι u₂.ι θ) (hm : Mult (pcl u₁) (pcl u₂) θ 1) {m : ℕ}
    (hv : Lvl (c.L.l ^ m) u₁ u₂ (c.L.l ^ m • θ)) : x₁ = x₂ :=
  pts_inj c ((ho c.toCx).2.2.2.2.1 _ c.sκ _ _ u₁ u₂ θ m h₁ h₂ hi hl hm hv).1
theorem fin_set (ho : ObjAt) {u₀ : NaiveModuliObject c.i c.κ} {n : ℕ} {S : Set c.A.Pts} {A : Tgt (toAbelianSchemeWithAction u₀) c.i.t → Prop} (hF : FinCl A)
    (pick : ∀ x ∈ S, ∃ (u' : NaiveModuliObject c.i c.κ) (φ : Hom u₀.X u'.X), c.AtK x u' ∧ LevelScaledUpToPower c.L.l n u₀ u' φ ∧
      ∀ hp, A ⟨toAbelianSchemeWithAction u', pcl u', hp, φ⟩) : S.Finite := by
  obtain ⟨ι, _, lab, hl⟩ := hF
  choose u' φ h₁ h₂ h₃ using pick
  let F : S → ι := fun x => lab ⟨toAbelianSchemeWithAction (u' x.1 x.2), pcl _, pol_at ho (h₁ x.1 x.2), φ x.1 x.2⟩
  have hi : Function.Injective F := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    obtain ⟨θ, i₁, i₂, i₃, i₄⟩ := hl _ _ (h₃ a ha _) (h₃ b hb _) e
    obtain ⟨m, hm⟩ := (h₂ a ha).iso (h₂ b hb) i₄
    exact Subtype.ext (eq_of_iso ho (h₁ a ha) (h₁ b hb) θ i₁ i₂ i₃ hm)
  have := Finite.of_injective F hi
  exact Set.toFinite S
end pt
section
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {c : Cy} {w : c.D.I} (G : GD₀ c w v)
theorem exists_type_of_rel (ha : HeckeLiftsAndCounts) {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ 2 * Rank.r) {x' x : c.A.Pts} {u u'} (hr : (G.T j).Rel x' x)
    (h : c.AtK x u) (h' : c.AtK x' u') : ∃ φ, TyL c.L w j u u' φ :=
  let ⟨_, φ, _, t⟩ := (((ha c w E v G).2.2.2 j h₁ h₂).2.2.2 x' x u u' h h').1 hr; ⟨φ, t⟩
theorem cl₁ (ho : ObjAt) (hm : StrMem) (hL : LatticesOfHeckeType) (he : RSysEq) (p δ δ') (hB : (G.R.pt p).red.pt ∉ c.clo (c.NonOrdinaryStratum w))
    (hS : SameInv (G.R.sys.W₁ p) (G.R.sys.W₂ p) δ δ') : (G.R.pt (G.R.act p δ)).red = (G.R.pt (G.R.act p δ')).red := by
  obtain ⟨r₁, a₁⟩ := (hL E v _ G.lw.deg).1 δ
  obtain ⟨r₂, a₂⟩ := (hL E v _ G.lw.deg).1 δ'
  have b₁ := a₁ (max r₁ r₂) (le_max_left _ _)
  have b₂ := a₂ (max r₁ r₂) (le_max_right _ _)
  obtain ⟨φ, e₁, l₁⟩ := G.R.isog p δ _ b₁
  obtain ⟨φ', e₂, l₂⟩ := G.R.isog p δ' _ b₂
  have o : c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction (G.R.u p)) := by_contra fun h => hB (((hm c w).2.2.2 _ _ (G.R.holds_at_field p)).2.2.1.2 h)
  obtain ⟨θ, i₁, i₂, i₃, i₄⟩ := (he _ _ c.L _ _ E v w c.i.t G.R.sys (lz c) G.lw.deg c.ht p δ δ' _ φ φ' b₁ b₂ e₁ e₂).1 o hS
  obtain ⟨m, hv⟩ := (LevelScaledUpToPower.of l₁).iso (LevelScaledUpToPower.of l₂) i₄
  exact eq_of_iso ho (G.R.holds_at_field _) (G.R.holds_at_field _) θ i₁ i₂ i₃ hv
theorem cl₂ (ho : ObjAt) (hm : StrMem) (ha : HeckeLiftsAndCounts) (hF : FiniteIsogenyType) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 2 * Rank.r) (x : c.A.Pts)
    (hx : x.pt ∉ c.clo (c.NonOrdinaryStratum w)) : {x' | (G.T j).Rel x' x}.Finite := by
  obtain ⟨u, hu⟩ := ex_at ho x
  have s := (hm c w).2.2.2 x u hu
  have o : c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u) := by_contra fun h => hx (s.2.2.1.2 h)
  refine fin_set (n := 1) ho (hF _ _ c.L _ _ (lz c) w 1 c.i.t (toAbelianSchemeWithAction u) (pcl u) c.ht s.2.1 s.1 o (s.2.2.2.2.2.1 o))
    fun x' hr => ?_
  obtain ⟨u', hu'⟩ := ex_at ho x'
  obtain ⟨φ, hφ⟩ := exists_type_of_rel G ha h₁ h₂ hr hu hu'
  exact ⟨u', φ, hu', LevelScaledUpToPower.of (by simpa using hφ.2), fun _ => hφ.1.toAtW⟩
theorem cl₃ (ho : ObjAt) (hm : StrMem) (hn : NilCalc) (ha : HeckeLiftsAndCounts) (w' : c.D.I) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 2 * Rank.r)
    (x' x : c.A.Pts) (hr : (G.T j).Rel x' x) : (x'.pt ∈ c.clo (c.NonOrdinaryStratum w') ↔ x.pt ∈ c.clo (c.NonOrdinaryStratum w')) ∧ True := by
  obtain ⟨u, hu⟩ := ex_at ho x
  obtain ⟨u', hu'⟩ := ex_at ho x'
  obtain ⟨φ, hφ⟩ := exists_type_of_rel G ha h₁ h₂ hr hu hu'
  have s := (hm c w').2.2.2 x u hu
  have s' := (hm c w').2.2.2 x' u' hu'
  have a := (hn _ _ c.L _ _ (lz c) w' (toAbelianSchemeWithAction u) s.2.1).2.2.2.2.2.1 (toAbelianSchemeWithAction u') φ (quasiInvertible_of_isogenyAtPlace hφ.1.toAtW)
  refine ⟨?_, trivial⟩
  rw [s.2.2.1, s'.2.2.1]
  exact not_congr a.2.1.symm
end
end IwahoriModel.ModuliPoints.ClosedPointObjects
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (ClosedPointsClosure)
open _root_.IwahoriModel.ModuliPoints.ClosedPointObjects _root_.UnitaryShimuraModels.AbS
theorem strMem (ho : ObjAt) (hc : ClosedPointsClosure) (hs : StrEq) (hn : NilCalc) (hj : OrdSymC) : StrMem := by
  intro c w
  obtain ⟨sY, -⟩ := hs c w
  refine ⟨ex_at ho, trivial, trivial, fun x u h => ⟨pol_at ho h, rk_at ho h, ?_, trivial, trivial, hj c w x u h⟩⟩
  rw [mem_closure_iff_of_ptClosed hc sY]
  exact has_iff _ h fun u' h' => not_congr (str_iff ho hn h h' w).1
theorem geoB (ho : ObjAt) (hc : ClosedPointsClosure) (hs : StrEq) (hn : NilCalc) (hj : OrdSymC) (ha : HeckeLiftsAndCounts) (hL : LatticesOfHeckeType) (he : RSysEq)
    (hF : FiniteIsogenyType) (_hAt : AtCalc) : OrdinaryReductionAndStrata :=
  have hm := strMem ho hc hs hn hj
  fun _ _ _ _ _ _ G => ⟨cl₁ G ho hm hL he, cl₂ G ho hm ha hF, cl₃ G ho hm hn ha, trivial, trivial⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
structure UniversalIsogenyChart {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} (X : FlagLevelScheme c (sJ Jf)) (V : X.C.Opens) (hV : IsAffineOpen V) : Type 1 where
  noe : IsNoetherianRing Γ(X.C, V)
  s : c.O₀ →+* Γ(X.C, V)
  ov : hV.fromSpec ≫ X.toXL₀.f = spm s
  u : NaiveModuliObject c.i Γ(X.C, V)
  hu : c.cx.IsObjectAtPoint s (hV.fromSpec ≫ X.π) u
  v : ∀ x ∈ sJ Jf, NaiveModuliObject c.i Γ(X.C, V)
  φ : ∀ x hx, Hom u.X (v x hx).X
  rep : ∀ x hx, (c.SubgroupSchemeAtPlace x.1 x.2).Rep s (hV.fromSpec ≫ X.pr x hx) u (v x hx) (φ x hx)
  E : PlaceEmbeddings c.L c.O₀
  hE : ∀ j, E.χ j = c.s₀.comp (c.D.τ j)
  F : Frm (E.map s) (toAbelianSchemeWithAction u)
  G : ∀ x hx, Frm (E.map s) (toAbelianSchemeWithAction (v x hx))
def LevelChartExists : Prop := ∀ (c : AllPlacesAboveLSetting) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (p : X.C) (W : X.C.Opens), p ∈ W →
  ∃ (V : X.C.Opens) (hV : IsAffineOpen V), p ∈ V ∧ V ≤ W ∧ Nonempty (UniversalIsogenyChart X V hV)
def LevelChartKernelsNested : Prop := ∀ (c : AllPlacesAboveLSetting) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (V : X.C.Opens) (hV : IsAffineOpen V) (K : UniversalIsogenyChart X V hV)
  (a : c.ι) (b b' : ℕ) (h : (a, b) ∈ sJ Jf) (h' : (a, b') ∈ sJ Jf), b ≤ b' →
  c.L.DividesAtPlace (c.w a) (X := toAbelianSchemeWithAction K.u) (Y₁ := toAbelianSchemeWithAction (K.v _ h)) (Y₂ := toAbelianSchemeWithAction (K.v _ h')) (K.φ _ h) (K.φ _ h')
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
namespace DifferentialDeterminantBaseChange
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

abbrev lCst (X : FlagLevelScheme c (sJ Jf)) (V : X.C.Opens) : Γ(X.C, V) :=
  X.toXL₀.f.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of c.O₀)).inv ((c.L.l : c.O₀) ^ (2 * Rank.r)))

def LocDet (X : FlagLevelScheme c (sJ Jf)) (V : X.C.Opens) (x : c.ι × ℕ) (δV : Γ(X.C, V)) : Prop :=
  ∀ (E : PlaceEmbeddings c.L c.O₀), (∀ j, E.χ j = c.s₀.comp (c.D.τ j)) → ∀ (T : Type) [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] (ρ : T →+* c.𝒪) (s : c.O₀ →+* T) (z : Sp T ⟶ X.C) (hx : x ∈ sJ Jf) (u u' : NaiveModuliObject c.i T)
    (φ : Hom u.X u'.X) (δ : T) (h : ⊤ ≤ (spm ρ ≫ z) ⁻¹ᵁ V), ρ.comp s = c.r →
    (c.SubgroupSchemeAtPlace x.1 x.2).Rep s (z ≫ X.pr x hx) u u' φ → IsDifferentialDetAt (E.map s) (c.w x.1) (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') φ δ →
    Associated (ρ δ) ((Scheme.ΓSpecIso (.of c.𝒪)).hom ((spm ρ ≫ z).appLE V ⊤ h δV))

def Charts (X : FlagLevelScheme c (sJ Jf)) {I : Type} (κ : I → c.ι × ℕ) : Prop :=
  ∃ (V : X.C → X.C.Opens) (δ : ∀ p, I → Γ(X.C, V p)), (∀ p, p ∈ V p ∧ IsAffineOpen (V p)) ∧
    (∀ p i, δ p i ∣ lCst X (V p)) ∧ (∀ p i, LocDet X (V p) (κ i) (δ p i)) ∧
    ∀ p q i, Associated (NearbyCycles.rsF (inf_le_left : V p ⊓ V q ≤ _) (δ p i)) (NearbyCycles.rsF inf_le_right (δ q i))

end DifferentialDeterminantBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
namespace DifferentialDeterminantBaseChange
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)

theorem top_of_closed {R : Type} [CommRing R] [IsLocalRing R] (W : (Sp R).Opens)
    (h : (closedPoint R : Sp R) ∈ W) : ⊤ ≤ W := by
  intro x _
  have hx : (x : PrimeSpectrum R) ⤳ closedPoint R :=
    (PrimeSpectrum.le_iff_specializes _ _).1 (le_maximalIdeal x.isPrime.ne_top)
  exact hx.mem_open W.2 h

theorem traitValuation_eq_of_associated {O : Type} [CommRing O] (ν : NearbyCycles.TraitValuation O) {a b : O} (h : Associated a b) : ν.v a = ν.v b := by
  by_cases ha : a = 0
  · have hb : b = 0 := h.eq_zero_iff.1 ha
    rw [ha, hb]
  · have hb : b ≠ 0 := fun hb => ha (h.eq_zero_iff.2 hb)
    exact le_antisymm ((ν.dvd a b ha hb).1 h.dvd) ((ν.dvd b a hb ha).1 h.symm.dvd)

theorem appLE_congr {X Y : Scheme} {f g : X ⟶ Y} (e : f = g) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (h' : V ≤ g ⁻¹ᵁ U) (s : Γ(Y, U)) : f.appLE U V h s = g.appLE U V h' s := by
  subst e; rfl

theorem restrict_appLE₂ {X Y : Scheme} (f : X ⟶ Y) {V V' : Y.Opens} {W W' : X.Opens} (hV : V' ≤ V) (hW : W' ≤ W)
    (e : W ≤ f ⁻¹ᵁ V) (e' : W' ≤ f ⁻¹ᵁ V') (s : Γ(Y, V)) :
    NearbyCycles.rsF hW (f.appLE V W e s) = f.appLE V' W' e' (NearbyCycles.rsF hV s) := by
  simp only [NearbyCycles.rsF]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

theorem appLE_appLE {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (V : Y.Opens) (W : X.Opens)
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (s : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ s) = (f ≫ g).appLE U W (e₂.trans (f.preimage_mono e₁)) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

theorem spec_const {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (a : R) :
    (spm σ).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of R)).inv a) = (Scheme.ΓSpecIso (.of S)).inv (σ a) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ)
  have h2 : (spm σ).appLE ⊤ ⊤ le_top = (spm σ).appTop := rfl
  rw [h2]
  apply (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.injective
  change ((spm σ).appTop ≫ (Scheme.ΓSpecIso (.of S)).hom) _ = ((Scheme.ΓSpecIso (.of S)).inv ≫ (Scheme.ΓSpecIso (.of S)).hom) _
  rw [h, Iso.inv_hom_id]
  change σ (((Scheme.ΓSpecIso (.of R)).inv ≫ (Scheme.ΓSpecIso (.of R)).hom) a) = σ a
  rw [Iso.inv_hom_id]
  rfl

end DifferentialDeterminantBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
namespace DifferentialDeterminantBaseChange
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem bAff (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) : IsAffineHom M.b :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) M.sq.flip inferInstance

section
variable (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) {I : Type} (V : X.C → X.C.Opens)
    (δ : ∀ p, I → Γ(X.C, V p))

abbrev dB (p : X.C) (i : I) : Γ(M.A.M, M.b ⁻¹ᵁ V p) := M.b.appLE (V p) (M.b ⁻¹ᵁ V p) le_rfl (δ p i)

variable {X M V δ}

theorem associated_dB_restrict (ha : ∀ p q i, Associated (NearbyCycles.rsF (inf_le_left : V p ⊓ V q ≤ _) (δ p i)) (NearbyCycles.rsF inf_le_right (δ q i)))
    (p q : X.C) (i : I) : Associated (NearbyCycles.rsF (inf_le_left : M.b ⁻¹ᵁ V p ⊓ M.b ⁻¹ᵁ V q ≤ _) (dB X M V δ p i))
      (NearbyCycles.rsF inf_le_right (dB X M V δ q i)) := by
  have e1 := restrict_appLE₂ M.b (inf_le_left : V p ⊓ V q ≤ V p) (inf_le_left : M.b ⁻¹ᵁ V p ⊓ M.b ⁻¹ᵁ V q ≤ _) le_rfl
    (fun _ hx => hx) (δ p i)
  have e2 := restrict_appLE₂ M.b (inf_le_right : V p ⊓ V q ≤ V q) (inf_le_right : M.b ⁻¹ᵁ V p ⊓ M.b ⁻¹ᵁ V q ≤ _) le_rfl
    (fun _ hx => hx) (δ q i)
  simp only [dB]
  rw [e1, e2]
  exact (ha p q i).map (M.b.appLE (V p ⊓ V q) (M.b ⁻¹ᵁ V p ⊓ M.b ⁻¹ᵁ V q) le_rfl).hom

theorem cst_eq (W : X.C.Opens) (t : c.O₀) :
    M.b.appLE W (M.b ⁻¹ᵁ W) le_rfl (X.toXL₀.f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of c.O₀)).inv t)) =
      M.A.cst (M.b ⁻¹ᵁ W) (c.r t) := by
  simp only [NearbyCycles.IntegralModel₂.cst]
  calc _ = (M.b ≫ X.toXL₀.f).appLE ⊤ (M.b ⁻¹ᵁ W) le_top ((Scheme.ΓSpecIso (.of c.O₀)).inv t) :=
        appLE_appLE _ _ _ _ _ le_top le_rfl _
    _ = (M.A.f ≫ spm c.r).appLE ⊤ (M.b ⁻¹ᵁ W) le_top ((Scheme.ΓSpecIso (.of c.O₀)).inv t) :=
        appLE_congr M.sq.w _ _ _ _ _
    _ = M.A.f.appLE ⊤ (M.b ⁻¹ᵁ W) le_top ((spm c.r).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of c.O₀)).inv t)) :=
        (appLE_appLE _ _ _ _ _ le_top le_top _).symm
    _ = _ := by rw [spec_const]

theorem dB_dvd_cst_pow (hd : ∀ p i, δ p i ∣ lCst X (V p)) (p : X.C) (i : I) :
    dB X M V δ p i ∣ M.A.cst (M.b ⁻¹ᵁ V p) (c.r ((c.L.l : c.O₀) ^ (2 * Rank.r))) := by
  rw [← cst_eq]
  exact map_dvd (M.b.appLE (V p) (M.b ⁻¹ᵁ V p) le_rfl).hom (hd p i)

theorem ev_restrict (y : M.A.Pt) {W W' : M.A.M.Opens} (hW : W' ≤ W) (h : ⊤ ≤ y.1 ⁻¹ᵁ W) (h' : ⊤ ≤ y.1 ⁻¹ᵁ W')
    (s : Γ(M.A.M, W)) : y.ev h s = y.ev h' (NearbyCycles.rsF hW s) := by
  simp only [NearbyCycles.IntegralModel₂.Pt.ev, NearbyCycles.rsF]
  rw [← CommRingCat.comp_apply (M.A.M.presheaf.map _), Scheme.Hom.map_appLE]

theorem ev_associated_on_overlap (ha : ∀ p q i, Associated (NearbyCycles.rsF (inf_le_left : V p ⊓ V q ≤ _) (δ p i)) (NearbyCycles.rsF inf_le_right (δ q i)))
    (y : M.A.Pt) (p q : X.C) (hp : ⊤ ≤ y.1 ⁻¹ᵁ (M.b ⁻¹ᵁ V p)) (hq : ⊤ ≤ y.1 ⁻¹ᵁ (M.b ⁻¹ᵁ V q)) (i : I) :
    Associated (y.ev hp (dB X M V δ p i)) (y.ev hq (dB X M V δ q i)) := by
  have hpq : ⊤ ≤ y.1 ⁻¹ᵁ (M.b ⁻¹ᵁ V p ⊓ M.b ⁻¹ᵁ V q) := fun x hx => ⟨hp hx, hq hx⟩
  rw [ev_restrict y inf_le_left hp hpq, ev_restrict y inf_le_right hq hpq]
  exact (associated_dB_restrict ha p q i).map ((Scheme.ΓSpecIso (.of c.𝒪)).hom.hom.comp (y.1.appLE _ ⊤ hpq).hom)

end
end DifferentialDeterminantBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
namespace DifferentialDeterminantBaseChange
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.IsogenyCorrespondence
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

def degreesOfCharts (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (ν : NearbyCycles.TraitValuation c.𝒪) {I : Type} (V : X.C → X.C.Opens)
    (δ : ∀ p, I → Γ(X.C, V p)) (hV : ∀ p, p ∈ V p ∧ IsAffineOpen (V p)) (hd : ∀ p i, δ p i ∣ lCst X (V p))
    (ha : ∀ p q i, Associated (NearbyCycles.rsF (inf_le_left : V p ⊓ V q ≤ _) (δ p i)) (NearbyCycles.rsF inf_le_right (δ q i))) :
    NearbyCycles.DegreeFunctions ν M.A I where
  I := X.C
  U p := M.b ⁻¹ᵁ V p
  aff p := by have := bAff X M; exact (hV p).2.preimage M.b
  cov x := ⟨M.b x, (hV (M.b x)).1⟩
  δ := dB X M V δ
  ass := associated_dB_restrict ha
  dv p i := ⟨c.r ((c.L.l : c.O₀) ^ (2 * Rank.r)),
    (map_ne_zero_iff _ c.rinj).2 (pow_ne_zero _ (by exact_mod_cast c.lne)), dB_dvd_cst_pow hd p i⟩
  deg i y := haveI := Classical.propDecidable; if h : ∃ p, ⊤ ≤ y.1 ⁻¹ᵁ (M.b ⁻¹ᵁ V p) then ν.v (y.ev h.choose_spec (dB X M V δ h.choose i)) else 0
  deg_eq p i y h := by
    refine (dif_pos ⟨p, h⟩).trans ?_
    exact traitValuation_eq_of_associated ν (ev_associated_on_overlap ha y _ p _ h i)

theorem exists_chainDegreeSystem_of_charts (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (ν : NearbyCycles.TraitValuation c.𝒪) {I : Type}
    (κ : I → c.ι × ℕ) (hκ : ∀ i, κ i ∈ sJ Jf) (hC : Charts X κ) :
    ∃ Δ : NearbyCycles.DegreeFunctions ν M.A I, IsChainDegreeSystem M κ Δ ∧ LocalFunctionsComeFromModel M Δ := by
  obtain ⟨V, δ, hV, hd, hL, ha⟩ := hC
  refine ⟨degreesOfCharts X M ν V δ hV hd ha, ?_, fun p => ⟨V p, δ p, le_rfl, (hV p).2, rfl, fun i => ⟨rfl, hd p i⟩⟩⟩
  intro E hE T _ _ _ ρ s z K y i δ0 hρ hz hδ
  let p : X.C := M.b (y.1 (closedPoint c.𝒪))
  have hp : ⊤ ≤ y.1 ⁻¹ᵁ (M.b ⁻¹ᵁ V p) := top_of_closed _ (hV p).1
  rw [(degreesOfCharts X M ν V δ hV hd ha).deg_eq p i y hp]
  obtain ⟨u', φ, polarization_condition, hR, hy⟩ := K.rep (κ i) (hκ i)
  rw [hy] at hδ
  have hz' : ⊤ ≤ (spm ρ ≫ z) ⁻¹ᵁ V p := by
    rw [hz]
    exact hp
  rw [traitValuation_eq_of_associated ν (hL p i E hE T ρ s z (hκ i) K.u u' φ δ0 hz' hρ hR hδ)]
  congr 1
  simp only [NearbyCycles.IntegralModel₂.Pt.ev]
  congr 1
  exact (appLE_appLE _ _ _ _ _ _ _ _).trans (appLE_congr hz.symm _ _ _ _ _)

end DifferentialDeterminantBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
namespace DifferentialDeterminantBaseChange
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

def ComputesStalkDet (X : FlagLevelScheme c (sJ Jf)) (V : X.C.Opens) (x : c.ι × ℕ) (δV : Γ(X.C, V)) : Prop :=
  ∀ (E : PlaceEmbeddings c.L c.O₀), (∀ j, E.χ j = c.s₀.comp (c.D.τ j)) → ∀ (T : Type) [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] (s : c.O₀ →+* T) (z : Sp T ⟶ X.C) (hx : x ∈ sJ Jf) (u u' : NaiveModuliObject c.i T)
    (φ : Hom u.X u'.X) (δ : T) (h : ⊤ ≤ z ⁻¹ᵁ V),
    (c.SubgroupSchemeAtPlace x.1 x.2).Rep s (z ≫ X.pr x hx) u u' φ → IsDifferentialDetAt (E.map s) (c.w x.1) (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') φ δ →
    Associated δ ((Scheme.ΓSpecIso (.of T)).hom (z.appLE V ⊤ h δV))

theorem stalkNoeth (X : FlagLevelScheme c (sJ Jf)) (q : X.C) : IsNoetherianRing (X.C.presheaf.stalk q) := by
  have : Smooth c.S.f := SmoothOfRelativeDimension.smooth c.dm c.S.f
  have : LocallyOfFiniteType c.S.f := inferInstance
  have := X.isProperProj
  have : LocallyOfFiniteType X.π := inferInstance
  have : IsLocallyNoetherian c.S.X := LocallyOfFiniteType.isLocallyNoetherian c.S.f
  have : IsLocallyNoetherian X.C := LocallyOfFiniteType.isLocallyNoetherian X.π
  infer_instance

theorem germ_prime_pow_nonZeroDivisor (X : FlagLevelScheme c (sJ Jf)) (V : X.C.Opens) (q : X.C) (hq : q ∈ V) (a : X.C.presheaf.stalk q) :
    X.C.presheaf.germ V q hq (lCst X V) * a = 0 → a = 0 := by
  intro h
  have := X.flat
  let b := (Sp c.O₀).presheaf.germ ⊤ (X.toXL₀.f q) trivial
    ((Scheme.ΓSpecIso (.of c.O₀)).inv ((c.L.l : c.O₀) ^ (2 * Rank.r)))
  have hb0 : b ≠ 0 := by
    intro hb
    have ht := germ_injective_of_isIntegral (Sp c.O₀) (U := ⊤) (X.toXL₀.f q) trivial (hb.trans (map_zero _).symm)
    have h2 := congrArg (Scheme.ΓSpecIso (.of c.O₀)).hom ht
    rw [map_zero] at h2
    change ((Scheme.ΓSpecIso (.of c.O₀)).inv ≫ (Scheme.ΓSpecIso (.of c.O₀)).hom) _ = 0 at h2
    rw [Iso.inv_hom_id] at h2
    exact pow_ne_zero _ (by exact_mod_cast c.lne) h2
  have hg : X.C.presheaf.germ V q hq (lCst X V) = X.toXL₀.f.stalkMap q b := by
    simp only [b]
    erw [Scheme.Hom.germ_stalkMap_apply]
    simp only [lCst, Scheme.Hom.appLE]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  let _ := (X.toXL₀.f.stalkMap q).hom.toAlgebra
  have : Module.Flat _ (X.C.presheaf.stalk q) := Flat.stalkMap X.toXL₀.f q
  have hreg : IsSMulRegular ((Sp c.O₀).presheaf.stalk (X.toXL₀.f q)) b :=
    fun x y hxy => mul_left_cancel₀ hb0 hxy
  apply hreg.of_flat
  show (X.toXL₀.f.stalkMap q).hom b * a = (X.toXL₀.f.stalkMap q).hom b * 0
  rw [mul_zero, ← hg]
  exact h

theorem associated_of_germ_associated {Y : Scheme.{0}} (W : Y.Opens) (s s' : Γ(Y, W))
    (hz : ∀ q (hq : q ∈ W) (a : Y.presheaf.stalk q), Y.presheaf.germ W q hq s * a = 0 → a = 0)
    (ha : ∀ q (hq : q ∈ W), Associated (Y.presheaf.germ W q hq s) (Y.presheaf.germ W q hq s')) :
    Associated s s' := by
  have loc : ∀ q : W, ∃ (U : Y.Opens) (hU : U ≤ W) (_ : (q : Y) ∈ U) (t : Γ(Y, U)),
      ∀ r (hr : r ∈ U), Y.presheaf.germ W r (hU hr) s * Y.presheaf.germ U r hr t =
        Y.presheaf.germ W r (hU hr) s' := by
    rintro ⟨q, hq⟩
    obtain ⟨u, hu⟩ := ha q hq
    obtain ⟨U₀, hq0, t₀, ht₀⟩ := Y.presheaf.exists_germ_eq (u : Y.presheaf.stalk q)
    have hq1 : q ∈ U₀ ⊓ W := ⟨hq0, hq⟩
    have e : Y.presheaf.germ (U₀ ⊓ W) q hq1 (NearbyCycles.rsF inf_le_right s * NearbyCycles.rsF inf_le_left t₀) =
        Y.presheaf.germ (U₀ ⊓ W) q hq1 (NearbyCycles.rsF inf_le_right s') := by
      simp only [NearbyCycles.rsF, map_mul, TopCat.Presheaf.germ_res_apply, ht₀, hu]
    obtain ⟨U₂, hq2, i1, i2, e2⟩ := Y.presheaf.germ_eq q hq1 hq1 _ _ e
    refine ⟨U₂, i1.le.trans inf_le_right, hq2, NearbyCycles.rsF (i1.le.trans inf_le_left) t₀, fun r hr => ?_⟩
    have := congrArg (Y.presheaf.germ U₂ r hr) e2
    simpa only [NearbyCycles.rsF, map_mul, TopCat.Presheaf.germ_res_apply] using this
  choose U hU hqU t ht using loc
  have canc : ∀ r (hr : r ∈ W) (a b : Y.presheaf.stalk r), Y.presheaf.germ W r hr s * a =
      Y.presheaf.germ W r hr s * b → a = b := fun r hr a b h =>
    sub_eq_zero.1 (hz r hr _ (by rw [mul_sub, h, sub_self]))
  have hcov : W ≤ iSup U := fun q hq => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨q, hq⟩, hqU _⟩
  obtain ⟨g, hg, -⟩ := Y.sheaf.existsUnique_gluing' U W (fun q => homOfLE (hU q)) hcov t (by
    intro a b
    apply TopCat.Presheaf.section_ext Y.sheaf
    intro r hr
    change Y.presheaf.germ _ r hr (Y.presheaf.map _ (t a)) = Y.presheaf.germ _ r hr (Y.presheaf.map _ (t b))
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact canc r (hU a hr.1) _ _ ((ht a r hr.1).trans (ht b r hr.2).symm))
  have hgerm : ∀ r (hr : r ∈ W), Y.presheaf.germ W r hr s * Y.presheaf.germ W r hr g =
      Y.presheaf.germ W r hr s' := by
    intro r hr
    obtain ⟨q, hq⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcov hr)
    have h2 : Y.presheaf.germ (U q) r hq (t q) = Y.presheaf.germ W r hr g := by
      rw [← hg q]
      exact TopCat.Presheaf.germ_res_apply Y.presheaf _ _ _ _
    rw [← h2]
    exact ht q r hq
  have hunit : IsUnit g := by
    apply Y.toRingedSpace.isUnit_of_isUnit_germ
    intro r hr
    obtain ⟨u, hu⟩ := ha r hr
    have : Y.presheaf.germ W r hr g = u := canc r hr _ _ ((hgerm r hr).trans hu.symm)
    rw [this]
    exact u.isUnit
  refine ⟨hunit.unit, ?_⟩
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro r hr
  rw [IsUnit.unit_spec]
  change Y.presheaf.germ W r hr (s * (show Γ(Y, W) from g)) = Y.presheaf.germ W r hr s'
  rw [map_mul]
  exact hgerm r hr

theorem ev_stalk {Y : Scheme} (W : Y.Opens) (q : Y) (hq : q ∈ W) (h : ⊤ ≤ (Y.fromSpecStalk q) ⁻¹ᵁ W) (s : Γ(Y, W)) :
    (Scheme.ΓSpecIso (.of (Y.presheaf.stalk q))).hom ((Y.fromSpecStalk q).appLE W ⊤ h s) =
      Y.presheaf.germ W q hq s := by
  change ((Y.fromSpecStalk q).appLE W ⊤ h ≫ (Scheme.ΓSpecIso (Y.presheaf.stalk q)).hom) s = _
  rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hq]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [show ((homOfLE le_top).op ≫ (homOfLE h).op : Opposite.op (⊤ : (Spec (Y.presheaf.stalk q)).Opens) ⟶ _) = 𝟙 _
    from rfl]
  simp

end DifferentialDeterminantBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
namespace DifferentialDeterminantBaseChange
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem at_id (hK : ModuliProblemHypotheses) {T : Type} [CommRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X) (u : NaiveModuliObject c.i T)
    (hu : c.cx.IsObjectAtPoint s x u) : ∃ g, IsBaseChangeUpToLocallyTrivial (RingHom.id T) u u g := by
  refine ((hK.objAt c.cx).2.2.1 T T s (RingHom.id T) x u u hu).1 ?_
  rw [RingHom.id_comp]
  show Spec.map (CommRingCat.ofHom (RingHom.id T)) ≫ x ≫ c.S.c = _
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  exact hu

theorem frEmb (hK : ModuliProblemHypotheses) (hD : DK) (c : AllPlacesAboveLSetting) : ∃ E : PlaceEmbeddings c.L c.O₀, (∀ j, E.χ j = c.s₀.comp (c.D.τ j)) ∧
    ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X)
      (u : NaiveModuliObject c.i T), c.cx.IsObjectAtPoint s x u → Nonempty (Frm (E.map s) (toAbelianSchemeWithAction u)) := by
  obtain ⟨E, hE, hF⟩ := hD.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  refine ⟨E, hE, fun T _ _ _ s x u hu => ?_⟩
  have hk := ((hK.objAt c.cx).2.2.2.1 T s x u hu).1
  obtain ⟨f, hf, hfr⟩ := hF T s (toAbelianSchemeWithAction u) ⟨maximalIdeal T, inferInstance⟩ hk
  obtain ⟨g, hg⟩ := at_id hK s x u hu
  have := hfr T (RingHom.id T) (toAbelianSchemeWithAction u) g (IsLocalRing.notMem_maximalIdeal.1 hf) ⟨hg.1, hg.2.1⟩
  rwa [RingHom.id_comp] at this

theorem exists_stalk_step_det (hK : ModuliProblemHypotheses) (hD : DK) (X : FlagLevelScheme c (sJ Jf)) (q : X.C) (x : c.ι × ℕ) (hx : x ∈ sJ Jf) :
    ∃ (E : PlaceEmbeddings c.L c.O₀) (_ : ∀ j, E.χ j = c.s₀.comp (c.D.τ j)) (s : c.O₀ →+* X.C.presheaf.stalk q)
      (u u' : NaiveModuliObject c.i (X.C.presheaf.stalk q)) (φ : Hom u.X u'.X) (δ : X.C.presheaf.stalk q),
      (c.SubgroupSchemeAtPlace x.1 x.2).Rep s ((X.C.fromSpecStalk q : Sp (X.C.presheaf.stalk q) ⟶ X.C) ≫ X.pr x hx) u u' φ ∧
      IsDifferentialDetAt (E.map s) (c.w x.1) (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') φ δ := by
  have := stalkNoeth X q
  obtain ⟨E, hE, hF⟩ := frEmb hK hD c
  let z : Sp (X.C.presheaf.stalk q) ⟶ X.C := X.C.fromSpecStalk q
  let s : c.O₀ →+* X.C.presheaf.stalk q := (Spec.preimage (z ≫ X.toXL₀.f)).hom
  have hs : z ≫ X.toXL₀.f = spm s := by
    show z ≫ X.toXL₀.f = Spec.map (CommRingCat.ofHom (Spec.preimage (z ≫ X.toXL₀.f)).hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨u, hu⟩ := (hK.objAt c.cx).1 _ s (z ≫ X.π) (by rw [Category.assoc]; exact hs)
  obtain ⟨u', hu'⟩ := (hK.objAt c.cx).1 _ s (z ≫ X.pr x hx ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₁) (by
    rw [Category.assoc, Category.assoc, (c.SubgroupSchemeAtPlace x.1 x.2).ov, ← Category.assoc (X.pr x hx), X.ov]
    exact hs)
  have hu2 : c.cx.IsObjectAtPoint s ((z ≫ X.pr x hx) ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₂) u := by
    rw [Category.assoc, X.ov]
    exact hu
  obtain ⟨φ, hφ⟩ := (c.SubgroupSchemeAtPlace x.1 x.2).ex s (z ≫ X.pr x hx) u u' hu2 (by rw [Category.assoc]; exact hu')
  obtain ⟨F⟩ := hF _ s _ u hu
  obtain ⟨F'⟩ := hF _ s _ u' hu'
  exact ⟨E, hE, s, u, u', φ, (F.mat F' (c.w x.1) φ).det, hφ, F, F', rfl⟩

end DifferentialDeterminantBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace InvertibleLocusCharts
variable {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)}
def IsOpenOnResiduePoints (X : FlagLevelScheme c S) (P : (Sp c.κ ⟶ X.C) → Prop) : Prop :=
  ∀ x : Sp c.κ ⟶ X.C, x ≫ X.toXL₀.f = spm c.sκ → P x → ∃ W : X.C.Opens, x (closedPoint c.κ) ∈ W ∧
    ∀ x' : Sp c.κ ⟶ X.C, x' ≫ X.toXL₀.f = spm c.sκ → x' (closedPoint c.κ) ∈ W → P x'
variable {X : FlagLevelScheme c S}
theorem IsOpenOnResiduePoints.of_iff {P Q : (Sp c.κ ⟶ X.C) → Prop} (hP : IsOpenOnResiduePoints X P) (h : ∀ x, P x ↔ Q x) : IsOpenOnResiduePoints X Q := by
  have : P = Q := funext fun x => propext (h x)
  rw [← this]; exact hP
theorem IsOpenOnResiduePoints.and {P Q : (Sp c.κ ⟶ X.C) → Prop} (hP : IsOpenOnResiduePoints X P) (hQ : IsOpenOnResiduePoints X Q) :
    IsOpenOnResiduePoints X fun x => P x ∧ Q x := by
  intro x hx h
  obtain ⟨W, hW, hW'⟩ := hP x hx h.1
  obtain ⟨W', hV, hV'⟩ := hQ x hx h.2
  exact ⟨W ⊓ W', ⟨hW, hV⟩, fun x' hx' hm => ⟨hW' x' hx' hm.1, hV' x' hx' hm.2⟩⟩
theorem IsOpenOnResiduePoints.triv (X : FlagLevelScheme c S) : IsOpenOnResiduePoints X fun _ => True :=
  fun _ _ _ => ⟨⊤, trivial, fun _ _ _ => trivial⟩
theorem IsOpenOnResiduePoints.finset {α : Type} (s : Finset α) {P : α → (Sp c.κ ⟶ X.C) → Prop} (h : ∀ i ∈ s, IsOpenOnResiduePoints X (P i)) :
    IsOpenOnResiduePoints X fun x => ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (IsOpenOnResiduePoints.triv X).of_iff fun x => by simp
  | insert a s ha ih =>
    exact ((h a (Finset.mem_insert_self _ _)).and (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).of_iff
      fun x => by simp
theorem IsOpenOnResiduePoints.all {α : Type} [Fintype α] {P : α → (Sp c.κ ⟶ X.C) → Prop} (h : ∀ i, IsOpenOnResiduePoints X (P i)) :
    IsOpenOnResiduePoints X fun x => ∀ i, P i x :=
  (IsOpenOnResiduePoints.finset Finset.univ fun i _ => h i).of_iff fun x => by simp
def primeInvertibleLocus (X : FlagLevelScheme c S) : X.C.Opens := X.toXL₀.f ⁻¹ᵁ PrimeSpectrum.basicOpen ((c.L.l : ℕ) : c.O₀)
theorem gen_mem (t : X.C) (ht : (X.toXL₀.f t).asIdeal = ⊥) : t ∈ primeInvertibleLocus X := by
  show ((c.L.l : ℕ) : c.O₀) ∉ (X.toXL₀.f t).asIdeal
  rw [ht, Ideal.mem_bot]
  exact_mod_cast c.lne
theorem not_mem (x : Sp c.κ ⟶ X.C) (hx : x ≫ X.toXL₀.f = spm c.sκ) : x (closedPoint c.κ) ∉ primeInvertibleLocus X := by
  show ¬ ((c.L.l : ℕ) : c.O₀) ∉ (X.toXL₀.f (x (closedPoint c.κ))).asIdeal
  have h1 : X.toXL₀.f (x (closedPoint c.κ)) = (spm c.sκ) (closedPoint c.κ) := by
    rw [← hx]; rfl
  rw [h1, not_not]
  show ((c.L.l : ℕ) : c.O₀) ∈ Ideal.comap c.sκ (closedPoint c.κ).asIdeal
  rw [Ideal.mem_comap]
  show c.sκ _ ∈ maximalIdeal c.κ
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
  show residue c.𝒪 (c.r _) = 0
  rw [residue_eq_zero_iff]
  exact map_nonunit c.r _ c.ov.1
variable {Jf : c.ι → Finset ℕ}
theorem hasType_iff_chain_steps (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (x : Sp c.κ ⟶ X.C) :
    HasStepTypesAtClosedPoint X A x ↔ ∀ a, (∀ b ∈ (A a).1, ∀ K : IsogenyChainsAtPoint X c.sκ x, (K.C a).StM c.κ b (b + 1)) ∧
      ∀ b ∈ (A a).2, ∀ K : IsogenyChainsAtPoint X c.sκ x, (K.C a).StE c.κ b (b + 1) :=
  ⟨fun h a => ⟨fun b hb K => (h K a).1 b hb, fun b hb K => (h K a).2 b hb⟩,
    fun h K a => ⟨fun b hb => (h a).1 b hb K, fun b hb => (h a).2 b hb K⟩⟩
theorem isCell_of (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ)
    (hM : ∀ a, ∀ b ∈ (A a).1, IsOpenOnResiduePoints X fun x => ∀ K : IsogenyChainsAtPoint X c.sκ x, (K.C a).StM c.κ b (b + 1))
    (hE : ∀ a, ∀ b ∈ (A a).2, IsOpenOnResiduePoints X fun x => ∀ K : IsogenyChainsAtPoint X c.sκ x, (K.C a).StE c.κ b (b + 1)) :
    ∃ V, IsCell X A V := by
  have hT : IsOpenOnResiduePoints X (HasStepTypesAtClosedPoint X A) :=
    (IsOpenOnResiduePoints.all fun a => (IsOpenOnResiduePoints.finset _ (hM a)).and (IsOpenOnResiduePoints.finset _ (hE a))).of_iff
      fun x => (hasType_iff_chain_steps X A x).symm
  refine ⟨primeInvertibleLocus X ⊔ sSup {W : X.C.Opens | ∀ x' : Sp c.κ ⟶ X.C, x' ≫ X.toXL₀.f = spm c.sκ →
    x' (closedPoint c.κ) ∈ W → HasStepTypesAtClosedPoint X A x'}, fun t ht => Or.inl (gen_mem t ht), fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases h with h | h
    · exact absurd h (not_mem x hx)
    · obtain ⟨W, hW, hxW⟩ := (TopologicalSpace.Opens.mem_sSup).1 h
      exact hW x hx hxW
  · obtain ⟨W, hW, hW'⟩ := hT x hx h
    exact Or.inr ((TopologicalSpace.Opens.mem_sSup).2 ⟨W, hW', hW⟩)
end InvertibleLocusCharts
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace LevelSchemeChartExistence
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

theorem objs (hK : ModuliProblemHypotheses) (X : FlagLevelScheme c (sJ Jf)) {T : Type} [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T)
    (z : Sp T ⟶ X.C) (hz : z ≫ X.toXL₀.f = spm s) :
    ∃ (u : NaiveModuliObject c.i T) (v : ∀ x ∈ sJ Jf, NaiveModuliObject c.i T) (φ : ∀ x hx, Hom u.X (v x hx).X),
      c.cx.IsObjectAtPoint s (z ≫ X.π) u ∧ (∀ x hx, c.cx.IsObjectAtPoint s (z ≫ X.pr x hx ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₁) (v x hx)) ∧
      ∀ x hx, (c.SubgroupSchemeAtPlace x.1 x.2).Rep s (z ≫ X.pr x hx) u (v x hx) (φ x hx) := by
  obtain ⟨u, hu⟩ := (hK.objAt c.cx).1 _ s (z ≫ X.π) (by rw [Category.assoc]; exact hz)
  have hv : ∀ x (hx : x ∈ sJ Jf), ∃ v, c.cx.IsObjectAtPoint s (z ≫ X.pr x hx ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₁) v := fun x hx =>
    (hK.objAt c.cx).1 _ s _ (by
      rw [Category.assoc, Category.assoc, (c.SubgroupSchemeAtPlace x.1 x.2).ov, ← Category.assoc (X.pr x hx), X.ov]
      exact hz)
  choose v hv using hv
  have hφ : ∀ x (hx : x ∈ sJ Jf), ∃ φ, (c.SubgroupSchemeAtPlace x.1 x.2).Rep s (z ≫ X.pr x hx) u (v x hx) φ := fun x hx =>
    (c.SubgroupSchemeAtPlace x.1 x.2).ex s (z ≫ X.pr x hx) u (v x hx) (by rw [Category.assoc, X.ov]; exact hu)
      (by rw [Category.assoc]; exact hv x hx)
  choose φ hφ using hφ
  exact ⟨u, v, φ, hu, hv, hφ⟩

theorem exists_ringHom_affineOpen_structureMap (X : FlagLevelScheme c (sJ Jf)) {V : X.C.Opens} (hV : IsAffineOpen V) :
    ∃ s : c.O₀ →+* Γ(X.C, V), hV.fromSpec ≫ X.toXL₀.f = spm s := by
  refine ⟨(Spec.preimage (hV.fromSpec ≫ X.toXL₀.f)).hom, ?_⟩
  show _ = Spec.map (CommRingCat.ofHom (Spec.preimage (hV.fromSpec ≫ X.toXL₀.f)).hom)
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]

theorem finite_sJ (Jf : c.ι → Finset ℕ) : (sJ Jf).Finite :=
  (Set.finite_univ.prod (Set.finite_Iio (2 * Rank.r))).subset fun _ hx => ⟨trivial, hx.2.1⟩

end LevelSchemeChartExistence
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace LevelSchemeChartExistence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem chart (hK : ModuliProblemHypotheses) (hD : DK) (X : FlagLevelScheme c (sJ Jf)) (p : X.C) (W : X.C.Opens) (hp : p ∈ W) :
    ∃ (V : X.C.Opens) (hV : IsAffineOpen V), p ∈ V ∧ V ≤ W ∧ Nonempty (UniversalIsogenyChart X V hV) := by
  classical
  have := locNoeth X
  obtain ⟨E, hE, hF⟩ := hD.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  obtain ⟨V₀, hV₀, hpV₀, hV₀W⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.C.isBasis_affineOpens hp
  have : IsNoetherianRing Γ(X.C, V₀) := IsLocallyNoetherian.component_noetherian ⟨V₀, hV₀⟩
  obtain ⟨s₀, hs₀⟩ := exists_ringHom_affineOpen_structureMap X (V := V₀) hV₀
  obtain ⟨u₀, v₀, -, hu₀, hv₀, -⟩ := objs hK X s₀ _ hs₀
  let 𝔭 : PrimeSpectrum Γ(X.C, V₀) := IsAffineOpen.primeIdealOf hV₀ ⟨p, hpV₀⟩
  obtain ⟨f₀, hf₀, hfr₀⟩ := hF _ s₀ (toAbelianSchemeWithAction u₀) 𝔭 ((hK.objAt c.cx).2.2.2.1 _ s₀ _ u₀ hu₀).1
  have hx := fun x (hx : x ∈ sJ Jf) =>
    hF _ s₀ (toAbelianSchemeWithAction (v₀ x hx)) 𝔭 ((hK.objAt c.cx).2.2.2.1 _ s₀ _ _ (hv₀ x hx)).1
  choose fx hfx hfrx using hx
  let g : c.ι × ℕ → Γ(X.C, V₀) := fun x => if h : x ∈ sJ Jf then fx x h else 1
  let f : Γ(X.C, V₀) := f₀ * ∏ x ∈ (finite_sJ Jf).toFinset, g x
  have hf : f ∈ 𝔭.asIdeal.primeCompl := by
    refine 𝔭.asIdeal.primeCompl.mul_mem hf₀ (Submonoid.prod_mem _ fun x _ => ?_)
    by_cases h : x ∈ sJ Jf
    · simp only [g, dif_pos h]; exact hfx x h
    · simp only [g, dif_neg h]; exact 𝔭.asIdeal.primeCompl.one_mem
  have hV : IsAffineOpen (X.C.basicOpen f) := hV₀.basicOpen f
  have hpV : p ∈ X.C.basicOpen f := by
    have h1 : 𝔭 ∈ hV₀.fromSpec ⁻¹ᵁ X.C.basicOpen f := by
      rw [hV₀.fromSpec_preimage_basicOpen]; exact hf
    have h2 : hV₀.fromSpec 𝔭 ∈ X.C.basicOpen f := h1
    rwa [hV₀.fromSpec_primeIdealOf ⟨p, hpV₀⟩] at h2
  have : IsNoetherianRing Γ(X.C, X.C.basicOpen f) := IsLocallyNoetherian.component_noetherian ⟨_, hV⟩
  let ρ : Γ(X.C, V₀) →+* Γ(X.C, X.C.basicOpen f) := (X.C.presheaf.map (X.C.basicOpen_le f).hom.op).hom
  have hρ : IsUnit (ρ f) := X.C.toRingedSpace.isUnit_res_basicOpen f
  have hρx : ∀ x (hx : x ∈ sJ Jf), IsUnit (ρ (fx x hx)) := fun x hx => by
    refine isUnit_of_dvd_unit (map_dvd ρ ?_) hρ
    have : fx x hx ∣ ∏ x ∈ (finite_sJ Jf).toFinset, g x := by
      have h := Finset.dvd_prod_of_mem g ((finite_sJ Jf).mem_toFinset.2 hx)
      simp only [g, dif_pos hx] at h
      exact h
    exact this.trans (dvd_mul_left _ _)
  have hz : hV.fromSpec = spm ρ ≫ hV₀.fromSpec := by
    rw [← hV₀.map_fromSpec hV (X.C.basicOpen_le f).hom.op]
    show _ = Spec.map (CommRingCat.ofHom (X.C.presheaf.map _).hom) ≫ _
    rw [CommRingCat.ofHom_hom]
  have hov : hV.fromSpec ≫ X.toXL₀.f = spm (ρ.comp s₀) := by
    rw [hz, Category.assoc, hs₀]
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  obtain ⟨u, v, φ, hu, hv, hφ⟩ := objs hK X (ρ.comp s₀) _ hov
  have hFu : Nonempty (Frm (E.map (ρ.comp s₀)) (toAbelianSchemeWithAction u)) := by
    have hu' := hu
    rw [hz, Category.assoc] at hu'
    obtain ⟨a, ha⟩ := ((hK.objAt c.cx).2.2.1 _ _ s₀ ρ _ u₀ u hu₀).1 hu'
    exact hfr₀ _ ρ (toAbelianSchemeWithAction u) a (isUnit_of_dvd_unit (map_dvd ρ (dvd_mul_right _ _)) hρ) ⟨ha.1, ha.2.1⟩
  have hFv : ∀ x hx, Nonempty (Frm (E.map (ρ.comp s₀)) (toAbelianSchemeWithAction (v x hx))) := fun x hx => by
    have hv' := hv x hx
    rw [hz, Category.assoc] at hv'
    obtain ⟨a, ha⟩ := ((hK.objAt c.cx).2.2.1 _ _ s₀ ρ _ _ (v x hx) (hv₀ x hx)).1 hv'
    exact hfrx x hx _ ρ (toAbelianSchemeWithAction (v x hx)) a (hρx x hx) ⟨ha.1, ha.2.1⟩
  exact ⟨X.C.basicOpen f, hV, hpV, (X.C.basicOpen_le f).trans hV₀W, ⟨{
    noe := inferInstance
    s := ρ.comp s₀
    ov := hov
    u := u
    hu := hu
    v := v
    φ := φ
    rep := hφ
    E := E
    hE := hE
    F := hFu.some
    G := fun x hx => (hFv x hx).some }⟩⟩

end LevelSchemeChartExistence
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace UnitaryVanishing

theorem levelChartExists_of (hK : ModuliProblemHypotheses) (hD : DK) : LevelChartExists := fun _ _ X p W hp => LevelSchemeChartExistence.chart hK hD X p W hp

end UnitaryVanishing
end
end
