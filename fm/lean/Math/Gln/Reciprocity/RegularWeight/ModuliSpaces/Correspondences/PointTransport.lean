import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
namespace CorrespondencePointTransport
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T : Type} [CommRing T] {g : ℕ}

def IsObjectIso (u v : NaiveModuliObject i T) (θ : Hom u.X v.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom u.ι v.ι θ ∧ LocallyIsomorphicOnBase u.X (pb (Hom.m θ) v.u.pol) u.u.pol ∧
    (∀ j, (u.u.P j).1 ≫ Hom.m θ = (v.u.P j).1) ∧ ∀ s, (u.Q s).1 ≫ Hom.m θ = (v.Q s).1

theorem IsObjectIso.nbc {u v : NaiveModuliObject i T} {θ : Hom v.X u.X} (h : IsObjectIso v u θ) : IsBaseChangeUpToLocallyTrivial (RingHom.id T) u v (Hom.m θ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨_root_.UnitaryShimuraModels.Hf.isBaseChange_of_isIso θ, fun b => congrArg Hom.m (h1 b), h2,
    fun j => by rw [_root_.UnitaryShimuraModels.Hf.specMap_ringHom_id₅, Category.id_comp]; exact h3 j,
    fun s => by rw [_root_.UnitaryShimuraModels.Hf.specMap_ringHom_id₅, Category.id_comp]; exact h4 s⟩

theorem rep_move {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c w j) {T : Type} [CommRing T] [IsNoetherianRing T]
    {s : c.O₀ →+* T} {z : Sp T ⟶ J.C} {u u' v v' : NaiveModuliObject c.i T} {θ : Hom u.X v.X} {θ' : Hom u'.X v'.X}
    (h : IsObjectIso u v θ) (h' : IsObjectIso u' v' θ') {ψ : Hom v.X v'.X} {ψ' : Hom u.X u'.X}
    (e : Hom.m ψ' ≫ Hom.m θ' = Hom.m θ ≫ Hom.m ψ) (r : J.Rep s z v v' ψ) : J.Rep s z u u' ψ' := by
  have := J.bc (RingHom.id T) u u' ψ' (Hom.m θ) (Hom.m θ') r h.nbc h'.nbc e
  rwa [RingHom.id_comp, _root_.UnitaryShimuraModels.Hf.specMap_ringHom_id₅, Category.id_comp] at this

theorem orderLinear_inverse_of_schemeHom_inverse {X Y : AbS T g} {O : Type} [Ring O] {a : O →+* End X} {b : O →+* End Y} {θ : Hom X Y} {ι : Hom Y X}
    (h₁ : Hom.m ι ≫ Hom.m θ = 𝟙 _) (h₂ : Hom.m θ ≫ Hom.m ι = 𝟙 _) (h : IsOrderLinearHom a b θ) : IsOrderLinearHom b a ι := fun c => by
  have e := congrArg Hom.m (h c)
  simp only [Hom.comp_m] at e
  apply Hom.ext'
  simp only [Hom.comp_m]
  symm
  calc Hom.m ι ≫ Hom.m (End.h (a c)) = Hom.m ι ≫ (Hom.m (End.h (a c)) ≫ Hom.m θ) ≫ Hom.m ι := by
        rw [Category.assoc, h₂, Category.comp_id]
    _ = Hom.m (End.h (b c)) ≫ Hom.m ι := by
        rw [e, Category.assoc, reassoc_of% h₁]

theorem loc_move {Q V U : SmallScheme₄} {R : Type} [CommRing R] (fQ : Q ⟶ Sp R) (fU : U ⟶ Sp R) (a : Q ⟶ V) (ι : V ⟶ U) (θ : U ⟶ V)
    (cv : _root_.UnitaryShimuraModels.Cl.Pic V) (cu : _root_.UnitaryShimuraModels.Cl.Pic U) (t : _root_.UnitaryShimuraModels.Cl.Pic Q) (h : ι ≫ θ = 𝟙 _) (w : (a ≫ ι) ≫ fU = fQ)
    (c1 : _root_.UnitaryShimuraModels.Cl.pbc θ cv - cu ∈ _root_.UnitaryShimuraModels.Cl.Loc fU) (c2 : _root_.UnitaryShimuraModels.Cl.pbc a cv - t ∈ _root_.UnitaryShimuraModels.Cl.Loc fQ) :
    _root_.UnitaryShimuraModels.Cl.pbc (a ≫ ι) cu - t ∈ _root_.UnitaryShimuraModels.Cl.Loc fQ := by
  have c3 := _root_.UnitaryShimuraModels.Cl.picPullback_mem_loc_of_mem_loc fQ (a ≫ ι) (𝟙 _) (by rw [Category.comp_id, w]) c1
  have c4 := sub_mem c2 c3
  rw [map_sub, _root_.UnitaryShimuraModels.Cl.picPullback_comp, Category.assoc, h, Category.comp_id] at c4
  convert c4 using 1
  abel

theorem pt_move {Q S S' V U : SmallScheme₄} (x : S' ⟶ Q) (a : Q ⟶ V) (ι : V ⟶ U) (θ : U ⟶ V) (e : S' ⟶ S) (y : S ⟶ V)
    (y' : S ⟶ U) (h : θ ≫ ι = 𝟙 _) (l : y' ≫ θ = y) (ha : x ≫ a = e ≫ y) : x ≫ a ≫ ι = e ≫ y' := by
  rw [← Category.assoc, ha, Category.assoc, ← l, Category.assoc, h, Category.comp_id]

theorem isLevelImageBy_comp_of_isObjectIso {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {q : InfiniteLevelPoint D s} {u v : NaiveModuliObject i Ω} {θ : Hom u.X v.X}
    {ϑ : Hom q.X v.X} {ι : Hom v.X u.X} (h : IsObjectIso u v θ) (h₁ : Hom.m ι ≫ Hom.m θ = 𝟙 _)
    (h₂ : Hom.m θ ≫ Hom.m ι = 𝟙 _) (a : IsLevelImageBy i q v ϑ) : IsLevelImageBy i q u (Hom.comp ι ϑ) := by
  obtain ⟨h0, l1, l2, l3, l4⟩ := h
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  have c1 := (_root_.UnitaryShimuraModels.Cl.locIso_iff u.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ v.u.pol_isInvertible) u.u.pol_isInvertible).1 l2
  have c2 := (_root_.UnitaryShimuraModels.Cl.locIso_iff q.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ v.u.pol_isInvertible)
    (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower q.inv _)).1 a2
  have : IsIso (Hom.m ι) := ⟨Hom.m θ, h₁, h₂⟩
  refine ⟨by rw [Hom.comp_m]; infer_instance, _root_.UnitaryShimuraModels.HeckeRelationCalculus.oLinear_comp a1 (orderLinear_inverse_of_schemeHom_inverse h₁ h₂ l1),
    (_root_.UnitaryShimuraModels.Cl.locIso_iff q.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ u.u.pol_isInvertible) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower q.inv _)).2 ?_,
    fun j => ?_, fun r => ?_⟩
  · rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ v.u.pol_isInvertible] at c1 c2
    rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ u.u.pol_isInvertible]
    exact loc_move q.X.f u.X.f (Hom.m ϑ) (Hom.m ι) (Hom.m θ) _ _ _ h₁ (by rw [Category.assoc, Hom.over, Hom.over]) c1 c2
  · exact pt_move _ (Hom.m ϑ) (Hom.m ι) (Hom.m θ) _ _ _ h₂ (l3 j) (a3 j)
  · exact pt_move _ (Hom.m ϑ) (Hom.m ι) (Hom.m θ) _ _ _ h₂ (l4 r) (a4 r)

theorem move {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c w j) {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω}
    {z : Sp Ω ⟶ J.C} {q q' : InfiniteLevelPoint c.D (s.comp c.s₀)} {m : ℕ} {δ : c.D.G} {u u' v v' : NaiveModuliObject c.i Ω} {ψ : Hom v.X v'.X}
    (e : u.Iso v) (e' : u'.Iso v') (a : IsAttachedIsogeny m δ q q' v v' ψ) (r : J.Rep s z v v' ψ) :
    ∃ ψ' : Hom u.X u'.X, IsAttachedIsogeny m δ q q' u u' ψ' ∧ J.Rep s z u u' ψ' := by
  obtain ⟨θ, hθ⟩ := e
  obtain ⟨θ', hθ'⟩ := e'
  have h : IsObjectIso u v θ := hθ
  have h' : IsObjectIso u' v' θ' := hθ'
  have := h.1
  have := h'.1
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  obtain ⟨ι', hι'⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ'
  obtain ⟨ϑ, ϑ', b, b', f⟩ := a
  have k₁ : Hom.m ι ≫ Hom.m θ = 𝟙 _ := by simp [hι]
  have k₂ : Hom.m θ ≫ Hom.m ι = 𝟙 _ := by simp [hι]
  have k₁' : Hom.m ι' ≫ Hom.m θ' = 𝟙 _ := by simp [hι']
  have k₂' : Hom.m θ' ≫ Hom.m ι' = 𝟙 _ := by simp [hι']
  refine ⟨Hom.comp ι' (Hom.comp ψ θ), ⟨Hom.comp ι ϑ, Hom.comp ι' ϑ', isLevelImageBy_comp_of_isObjectIso h k₁ k₂ b, isLevelImageBy_comp_of_isObjectIso h' k₁' k₂' b', fun y => ?_⟩,
    rep_move J h h' (by simp [hι']) r⟩
  have k : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) (x : v.X.Pt t), Hom.app θ t (Hom.app ι t x) = x := fun t x =>
    Subtype.ext (by simp [hι])
  simp only [Hom.comp_app, k]
  rw [f y]

end CorrespondencePointTransport
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
namespace TypeSetDoubleCoset
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG

theorem exists_doubleCoset_of_mem_heckeSet {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E} {N j : ℕ} {a b : UnitarySimilitudeShimura.GLw w N}
    (h : a ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w N j) (h' : b ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w N j) :
    ∃ x ∈ UnitarySimilitudeShimura.KOs w N, ∃ y ∈ UnitarySimilitudeShimura.KOs w N, b = x * a * y := by
  obtain ⟨p, hp, q, hq, t, ht, e⟩ := h
  obtain ⟨p', hp', q', hq', t', ht', e'⟩ := h'
  have ht0 : t ≠ 0 := fun h0 => by rw [h0, map_zero] at ht; exact WithZero.zero_ne_coe ht
  have ht0' : t' ≠ 0 := fun h0 => by rw [h0, map_zero] at ht'; exact WithZero.zero_ne_coe ht'
  have v1 : Valued.v (t' / t) = 1 := by rw [map_div₀, ht, ht', div_self (by simp)]
  have v2 : Valued.v (t / t') = 1 := by rw [map_div₀, ht, ht', div_self (by simp)]
  let d : UnitarySimilitudeShimura.GLw w N := ⟨Matrix.diagonal fun i : Fin N => if i.val < j then t' / t else 1,
    Matrix.diagonal fun i : Fin N => if i.val < j then t / t' else 1,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
      split_ifs <;> field_simp,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
      split_ifs <;> field_simp⟩
  have hd : d ∈ UnitarySimilitudeShimura.KOs w N := by
    rw [UnitarySimilitudeShimura.LocalHeckeLift.mem_kos]
    have key : ∀ (x : DefiniteUnitaryGroup.Ew E w) , Valued.v x = 1 → ∀ a b : Fin N,
        Valued.v (Matrix.diagonal (fun i : Fin N => if i.val < j then x else 1) a b) ≤ 1 := fun x hx a b => by
      rw [Matrix.diagonal_apply]
      split_ifs <;> simp [hx]
    exact ⟨key _ v1, key _ v2⟩
  have ka := (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos p).2 hp
  have kb := (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos q).2 hq
  have ka' := (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos p').2 hp'
  have kb' := (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos q').2 hq'
  refine ⟨p' * p⁻¹, mul_mem ka' (inv_mem ka), q⁻¹ * d * q', mul_mem (mul_mem (inv_mem kb) hd) kb', Units.ext ?_⟩
  have hDD : (Matrix.diagonal fun i : Fin N => if i.val < j then t' else 1) =
      (Matrix.diagonal fun i : Fin N => if i.val < j then t else 1) * d.val := by
    show _ = _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    split_ifs <;> field_simp
  have hp1 : (p⁻¹).val * p.val = 1 := by rw [← Units.val_mul]; simp
  have hq1 : q.val * (q⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  simp only [Units.val_mul]
  rw [e, e', hDD]
  calc _ = p'.val * ((p⁻¹).val * p.val) * (Matrix.diagonal fun i : Fin N => if i.val < j then t else 1) *
        (q.val * (q⁻¹).val) * d.val * q'.val := by rw [hp1, hq1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end TypeSetDoubleCoset
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG CorrespondencePointTransport TypeSetDoubleCoset

theorem heckeCorrGeometricPoints_of_inputs (hD : IsogenyLatticeDictionary) (hO : ObjAt) (hR : RelCalc) (hA : Act) (hE : Entry) (hL : LevelStructureCalculus) : HeckeCorrGeometricPoints := by
  intro c w j J E _ _ v lw Ω _ _ _ s h1 h4 hinj δ hδ
  have hdis : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s
  obtain ⟨d1, -, d3, d4, d5, d6⟩ := hD c.k c.D c.i c.L w E v lw Ω (s.comp c.s₀) j c.hn c.ht c.hm hdis h1 h4
  obtain ⟨r1, r2, r3, -, -, -⟩ := hR c.k c.D Ω (s.comp c.s₀)
  obtain ⟨l1, -, l3⟩ := hL c.k c.D Ω (s.comp c.s₀) c.i hdis
  have ad : ∀ {x : Sp Ω ⟶ c.S.X} {u : NaiveModuliObject c.i Ω}, c.IsObjectAtPoint s x u → u.Adm (s.comp c.s₀) :=
    fun {x u} h => (c.S.adm s u hinj).1 ⟨x, h⟩
  have ie : ∀ {x : Sp Ω ⟶ c.S.X} {u v : NaiveModuliObject c.i Ω}, c.IsObjectAtPoint s x u → c.IsObjectAtPoint s x v → u.Iso v :=
    fun {x u v} h h' => (c.S.pt_iff s u v).1 (Eq.trans (Eq.symm h) h')
  have pe : ∀ (a b : c.D.G) (z z' : Sp Ω ⟶ J.C) (p p' q q' : InfiniteLevelPoint c.D (s.comp c.s₀)), IsPt J s a z p p' →
      IsPt J s b z' q q' → (z = z' ↔ ∃ e ∈ c.i.K, Rel e p q ∧ a⁻¹ * e * b ∈ c.i.K) := by
    rintro a b z z' p p' q q' ⟨ra, u, u', φ, aa, Ra⟩ ⟨rb, v₁, v₂, ψ, ab, Rb⟩
    obtain ⟨θ₁, θ₂, b₁, b₂, -⟩ := id aa
    obtain ⟨θ₃, θ₄, b₃, b₄, -⟩ := id ab
    constructor
    · rintro rfl
      obtain ⟨ψ', a3, R3⟩ := move J (ie (J.at₂ Ra) (J.at₂ Rb)) (ie (J.at₁ Ra) (J.at₁ Rb)) ab Rb
      exact (d6 p p' q q' u u' φ ψ' a b ra rb aa a3).1 ((J.eq_iff Ra R3).1 rfl)
    · rintro ⟨e, he, re, hb⟩
      have i1 : u.Iso v₁ := (l3 p q u v₁ ⟨θ₁, b₁⟩ ⟨θ₃, b₃⟩).2 ⟨e, he, re⟩
      have i2 : u'.Iso v₂ := (l3 p' q' u' v₂ ⟨θ₂, b₂⟩ ⟨θ₄, b₄⟩).2
        ⟨_, hb, r2 _ _ _ _ _ (r2 _ _ _ _ _ (r3 _ _ _ ra) re) rb⟩
      obtain ⟨ψ', a3, R3⟩ := move J i1 i2 ab Rb
      exact (J.eq_iff Ra R3).2 ((d6 p p' q q' u u' φ ψ' a b ra rb aa a3).2 ⟨e, he, re, hb⟩)
  have ex : ∀ δ₀ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∀ p p', Rel (lw.inc δ₀) p p' → ∃ z, IsPt J s (lw.inc δ₀) z p p' := by
    intro δ₀ h₀ p p' r
    obtain ⟨u, lu⟩ := hE c.k c.D Ω (s.comp c.s₀) c.i p
    obtain ⟨u', lu'⟩ := hE c.k c.D Ω (s.comp c.s₀) c.i p'
    obtain ⟨φ, a⟩ := d3 p p' u u' δ₀ h₀ r lu lu'
    obtain ⟨x, hx⟩ := (c.S.adm s u hinj).2 ((l1 u).2 ⟨p, lu⟩)
    obtain ⟨x', hx'⟩ := (c.S.adm s u' hinj).2 ((l1 u').2 ⟨p', lu'⟩)
    obtain ⟨z, rz⟩ := J.gen s x x' u u' φ hinj hx hx' (d4 p p' u u' φ δ₀ h₀ r a)
    exact ⟨z, r, u, u', φ, a, rz⟩
  have ofp : ∀ (z : Sp Ω ⟶ J.C) p, c.IsPointOfTowerPoint s p (z ≫ J.c₂) → ∃ δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∃ p', IsPt J s (lw.inc δ') z p p' := by
    rintro z p ⟨u, lp, au⟩
    have ov : (z ≫ J.c₂) ≫ c.S.f = spm s := (hO c).2.1 Ω s _ u au
    obtain ⟨u', au'⟩ := (hO c).1 Ω s (z ≫ J.c₁) (by rw [Category.assoc, J.ov, ← Category.assoc, ov])
    obtain ⟨φ, rz⟩ := J.ex s z u u' au au'
    obtain ⟨δ', h', p', r, a⟩ := d5 p u u' φ lp (ad au') (J.typ rz)
    exact ⟨δ', h', p', r, u, u', φ, a, rz⟩
  refine ⟨fun p p' r => ?_, ?_, fun z hz => ?_, ofp, fun δ' _ z z' p p' q q' a b => pe _ _ _ _ _ _ _ _ a b⟩
  · obtain ⟨z, hz⟩ := ex δ hδ p p' r
    exact ⟨z, hz, fun y hy => (pe _ _ _ _ _ _ _ _ hy hz).2 ⟨1, one_mem _, r1 p, by
      rw [mul_one, inv_mul_cancel]; exact one_mem _⟩⟩
  · rintro z p p' ⟨-, u, u', φ, ⟨θ, θ', b₁, b₂, -⟩, rz⟩
    exact ⟨⟨u, ⟨θ, b₁⟩, J.at₂ rz⟩, ⟨u', ⟨θ', b₂⟩, J.at₁ rz⟩⟩
  · obtain ⟨u, au⟩ := (hO c).1 Ω s (z ≫ J.c₂) (by rw [Category.assoc]; exact hz)
    obtain ⟨p, lp⟩ := (l1 u).1 (ad au)
    obtain ⟨δ', hδ', p₁, pt⟩ := ofp z p ⟨u, lp, au⟩
    obtain ⟨x, hx, y, hy, e⟩ := exists_doubleCoset_of_mem_heckeSet hδ' hδ
    obtain ⟨q, rq⟩ := hA c.k c.D Ω (s.comp c.s₀) p (lw.inc x⁻¹) hdis
    obtain ⟨q', rq'⟩ := hA c.k c.D Ω (s.comp c.s₀) q (lw.inc δ) hdis
    obtain ⟨z₂, pt₂⟩ := ex δ hδ q q' rq'
    have ee : (lw.inc δ')⁻¹ * lw.inc x⁻¹ * lw.inc δ = lw.inc y := by
      rw [e, map_mul, map_mul, map_inv]; group
    have := (pe _ _ _ _ _ _ _ _ pt pt₂).2 ⟨lw.inc x⁻¹, (d1 _).2 (inv_mem hx), rq, by rw [ee]; exact (d1 _).2 hy⟩
    exact ⟨q, q', this ▸ pt₂⟩

end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.SpecializationFactorization
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG

variable {T : Type} [CommRing T] {g : ℕ}

theorem fieldPoint_factors_through_squareZero_quotient {k : Type} [Field k] (I : Ideal T) (hI : I * I = ⊥) (t : Sp k ⟶ Sp T) :
    ∃ t' : Sp k ⟶ Sp (T ⧸ I), t = t' ≫ spm (Ideal.Quotient.mk I) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  have hk : ∀ a ∈ I, φ.hom a = 0 := fun a ha => by
    have h1 : a * a = 0 := by
      have := Ideal.mul_mem_mul ha ha
      rwa [hI, Ideal.mem_bot] at this
    have h2 := congrArg φ.hom h1
    simpa using h2
  refine ⟨spm (Ideal.Quotient.lift I φ.hom hk), ?_⟩
  rw [spm, spm, ← Spec.map_comp]
  congr 1

section
variable {Tq : Type} [CommRing Tq] {σ : T →+* Tq} {X Y₁ Y₂ : AbS T g} {X' Y' : AbS Tq g} {g₀ : X'.A ⟶ X.A}
  {g₁ : Y'.A ⟶ Y₁.A} {g₂ : Y'.A ⟶ Y₂.A} {f₁ : Hom X Y₁} {f₂ : Hom X Y₂} {f' : Hom X' Y'}

theorem pt_step (hX : IsBC σ X X' g₀) (h₁ : IsBC σ Y₁ Y' g₁) (h₂ : IsBC σ Y₂ Y' g₂)
    (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂) {Z : SmallScheme₄} (t' : Z ⟶ Sp Tq)
    (x : X.Pt (t' ≫ spm σ)) (hx : Hom.app f₁ _ x = 0) : Hom.app f₂ _ x = 0 := by
  obtain ⟨eX, hX'⟩ := _root_.UnitaryShimuraModels.bcPt_holds T Tq σ g X X' g₀ hX Z t'
  obtain ⟨a₁, b₁⟩ := _root_.UnitaryShimuraModels.bcPt_holds T Tq σ g Y₁ Y' g₁ h₁ Z t'
  obtain ⟨a₂, b₂⟩ := _root_.UnitaryShimuraModels.bcPt_holds T Tq σ g Y₂ Y' g₂ h₂ Z t'
  have hx' : (eX.symm x).1 ≫ g₀ = x.1 := by rw [← hX', AddEquiv.apply_symm_apply]
  have c₁ : a₁ (Hom.app f' t' (eX.symm x)) = Hom.app f₁ _ x := Subtype.ext (by
    rw [b₁, Hom.app_val, Hom.app_val, Category.assoc, e₁, ← Category.assoc, hx'])
  have c₂ : a₂ (Hom.app f' t' (eX.symm x)) = Hom.app f₂ _ x := Subtype.ext (by
    rw [b₂, Hom.app_val, Hom.app_val, Category.assoc, e₂, ← Category.assoc, hx'])
  have z : Hom.app f' t' (eX.symm x) = 0 := a₁.injective (by rw [c₁, hx, map_zero])
  rw [← c₂, z, map_zero]

theorem pt_step' (hX : IsBC σ X X' g₀) (h₁ : IsBC σ Y₁ Y' g₁) (h₂ : IsBC σ Y₂ Y' g₂)
    (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂) {Z : SmallScheme₄} (t : Z ⟶ Sp T) (t' : Z ⟶ Sp Tq)
    (h : t = t' ≫ spm σ) (x : X.Pt t) (hx : Hom.app f₁ _ x = 0) : Hom.app f₂ _ x = 0 := by
  subst h
  exact pt_step hX h₁ h₂ e₁ e₂ t' x hx
end

section
variable {I : Ideal T} {X Y₁ Y₂ : AbS T g} {X' Y' : AbS (T ⧸ I) g} {g₀ : X'.A ⟶ X.A}
  {g₁ : Y'.A ⟶ Y₁.A} {g₂ : Y'.A ⟶ Y₂.A} {f₁ : Hom X Y₁} {f₂ : Hom X Y₂} {f' : Hom X' Y'}

theorem tors_mod (hI : I * I = ⊥) (hX : IsBC (Ideal.Quotient.mk I) X X' g₀) (h₁ : IsBC (Ideal.Quotient.mk I) Y₁ Y' g₁)
    (h₂ : IsBC (Ideal.Quotient.mk I) Y₂ Y' g₂) (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂)
    {M : ℕ} (hM : 0 < M) (hu : IsUnit (M : T)) {A : Type} [CommRing A] [Algebra T A] (x : X.P A)
    (hx : Hom.app f₁ _ x = 0) (hMx : M • Hom.app f₂ _ x = 0) : Hom.app f₂ _ x = 0 := by
  refine _root_.UnitaryShimuraModels.Hf.tors_zero Y₂ M hM hu _ hMx fun k _ _ w => ?_
  obtain ⟨t', ht⟩ := fieldPoint_factors_through_squareZero_quotient I hI (w ≫ spm (algebraMap T A))
  rw [← Hom.app_res]
  refine pt_step' hX h₁ h₂ e₁ e₂ _ t' ht _ ?_
  rw [Hom.app_res, hx, map_zero]
end

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  [IsNoetherianRing T] {I : Ideal T} {X Y₁ Y₂ : AbelianSchemeWithAction O T g} {X' Y' : AbS (T ⧸ I) g} {g₀ : X'.A ⟶ X.X.A}
  {g₁ : Y'.A ⟶ Y₁.X.A} {g₂ : Y'.A ⟶ Y₂.X.A} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f' : Hom X' Y'}

theorem dvdAt_of_eq_mod_ideal (dv : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents O W) (w : W) (hI : I * I = ⊥) (hX : IsBC (Ideal.Quotient.mk I) X.X X' g₀)
    (h₁ : IsBC (Ideal.Quotient.mk I) Y₁.X Y' g₁) (h₂ : IsBC (Ideal.Quotient.mk I) Y₂.X Y' g₂)
    (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂) {M : ℕ} (hM : 0 < M) (hu : IsUnit (M : T))
    (q₁ : IsLinearQuasiInvertible f₁) (l₂ : IsOrderLinearHom X.i Y₂.i f₂) (ψ : Hom Y₁.X X.X) (hψ : Hom.comp ψ f₁ = M • Hom.id X.X) : L.DividesAtPlace w f₁ f₂ := by
  refine ((dv O W L g T).2.2.2.2.2 w X Y₁ Y₂ f₁ f₂ q₁ l₂).1.2 fun A _ _ x hx => ⟨?_, hx.2⟩
  refine tors_mod hI hX h₁ h₂ e₁ e₂ hM hu x hx.1 ?_
  have h : M • x = 0 := by
    rw [← Hom.app_nsmul_id, ← hψ, Hom.comp_app, hx.1, map_zero]
  rw [← map_nsmul, h, map_zero]

theorem eqv_mod (dv : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents O W) (w : W) (hI : I * I = ⊥) (hX : IsBC (Ideal.Quotient.mk I) X.X X' g₀)
    (h₁ : IsBC (Ideal.Quotient.mk I) Y₁.X Y' g₁) (h₂ : IsBC (Ideal.Quotient.mk I) Y₂.X Y' g₂)
    (e₁ : Hom.m f' ≫ g₁ = g₀ ≫ Hom.m f₁) (e₂ : Hom.m f' ≫ g₂ = g₀ ≫ Hom.m f₂) {M : ℕ} (hM : 0 < M) (hu : IsUnit (M : T))
    (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) (ψ₁ : Hom Y₁.X X.X) (hψ₁ : Hom.comp ψ₁ f₁ = M • Hom.id X.X)
    (ψ₂ : Hom Y₂.X X.X) (hψ₂ : Hom.comp ψ₂ f₂ = M • Hom.id X.X) : L.Eqv w f₁ f₂ :=
  ⟨dvdAt_of_eq_mod_ideal dv L w hI hX h₁ h₂ e₁ e₂ hM hu q₁ q₂.1 ψ₁ hψ₁, dvdAt_of_eq_mod_ideal dv L w hI hX h₂ h₁ e₂ e₁ hM hu q₂ q₁.1 ψ₂ hψ₂⟩
end
end IwahoriModel.IsogenyCorrespondence.SpecializationFactorization
end
end
