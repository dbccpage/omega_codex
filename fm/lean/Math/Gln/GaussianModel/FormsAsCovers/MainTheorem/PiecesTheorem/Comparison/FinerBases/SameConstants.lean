import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.LongBoxLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ParameterFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.BaseHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.SectionJets

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume

variable {P P' P₁ : Type} [Divisors P'] [Divisors P₁] {d d' d₁ : ℕ} {X : Model P' d'} {Y : X.Over} {X₁ : Model P₁ d₁}

structure Beside (K : Type) [OpField K] (X₁ : Model P₁ d₁) where
  F : Type
  [field : OpField F]
  [consts : Consts K F]
  [points : HasPoints K F]
  change : Change X₁.k X₁.F K F

attribute [instance] Beside.field Beside.consts Beside.points

abbrev Beside.toOver {K : Type} [OpField K] [Algebra ℚ K] (b : Beside K X₁) : X₁.Over := ⟨K, b.F, b.change⟩

variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} [FormsAsCovers.Graph.Meets d P] {W : Counted P}

theorem exists_beside (H : Marked F W) (A : W.Atlas) (i : Op (Far.Const L) →ₒ Y.K) : ∃ b : Beside Y.K A.model, baseConstsEmbedding b.toOver H (Hom.refl A.model).lower = i := by
  obtain ⟨e, ee⟩ : ∃ e : Op (Far.Const L) →ₒ W.K, e = H.consts.comp (ofFEmb (F.sqConst.codRestrict F.sqConsts fun _ _ => F.sqConst.range_self)) := ⟨_, rfl⟩
  obtain ⟨κ, inv⟩ := exists_factor e (.id _) (ee ▸ H.onto.comp fun a => ((range_graph_iff F.sqConst).1 ((Volume.const_iff F.sqConsts).2 ⟨a, rfl⟩)).imp fun c k =>
    (emb _ (Op F.Sq)).injective (.trans (Op.graph_inj.1 ((graph_ofFEmb ..).trans (by simp))) k)) fun _ _ => rfl
  obtain ⟨R, _, _, _, c, same⟩ := Summit.exists_change A.model.F (K := A.model.k) (i.comp κ)
  exact ⟨⟨R, c⟩, DFunLike.ext _ _ fun a => show c.j _ = _ from congr($same _).trans (congrArg i (e.injective ((inv _).trans congr($ee.symm a))))⟩

theorem turn_sqMap [IsCover F] [IsCover F'] {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω) (le : F.field ≤ F'.field) (s t x) :
    ofFEmb ((σ.comp (toClosure F')).comp (turn F' s t)) (ofFEmb (FormsAsCovers.Cover.ClassField.sqMap le) x) = ofFEmb ((σ.comp (toClosure F)).comp (turn F s t)) x := Op.graph_inj.1 <| by
  rw [graph_ofFEmb, graph_ofFEmb, graph_ofFEmb]
  refine congrArg (σ ·) (range_le_of_legs (σ := .id F.Sq) (E := .equalizer ((toClosure F').comp ((turn F' s t).comp (FormsAsCovers.Cover.ClassField.sqMap le))) ((toClosure F).comp (turn F s t)))
    (fun b _ _ A => ?_) ((SitedFieldEmbedding.id F.Sq).range_self x.graph))
  have flow (t) : intoClosure F' (F'.flow t (SubField.inclusion le A)) = intoClosure F (F.flow t A) := (CoverField.closure L).incl.isometry.injective (by simp)
  change toClosure F' (turn F' _ _ (finer le (leg F b A))) = toClosure F (turn F _ _ (leg F b A))
  rw [finer_leg]; cases b <;> simp [leg, flow]

theorem turned_sqMap [IsCover F] [IsCover F'] {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω) (le : F.field ≤ F'.field) (a) :
    ofFEmb (turned F' σ) (Volume.ofMap (Auto.hom (FormsAsCovers.Cover.ClassField.sqMap le).toHom a).1) = ofFEmb (turned F σ) (Volume.ofMap a.1) := by
  have k {F : CoverField L} [IsCover F] (x) : ofFEmb ((σ.comp (toClosure F)).comp (turn F 0 0)) x = ofFEmb (turned F σ) x := Op.graph_inj.1 (by simp)
  rw [← k, ← k, ← turn_sqMap σ le]; exact congrArg _ (Op.graph_inj.1 (by simp [Auto.val_hom]))

namespace ClosureSquareData.CompositumEmbedding
variable [IsCover F] [IsCover F'] {K R R' : Type} [OpField K] [OpField R] [OpField R'] [Consts K R] [Consts K R'] [Serves K R] [Serves K R'] {i : Op (Far.Const L) →ₒ K} {M : ClosureSquareData i}
  {c : Change (Op F.sqConsts.lin) (Op F.Sq) K R} {c' : Change (Op F'.sqConsts.lin) (Op F'.Sq) K R'} (E : M.CompositumEmbedding c) (E' : M.CompositumEmbedding c')

theorem isGuest {r : Fin 2 → ℚ} (pos : ∀ j, 0 < r j) (s : E.s = .log (r 0)) (t : E.t = .log (r 1)) : IsLegSwappedEmbedding c M.k M.σ r (E.ψ.comp Bunch.incl).toRingHom :=
  ⟨pos, fun a => (M.mem _).2 ⟨Bunch.incl a, (E.const _).symm.trans (congrArg E.ψ (Bunch.change.const a).symm)⟩, s ▸ t ▸ E.same⟩

theorem exists_into (le : F.field ≤ F'.field) (gen : Laurent.Generates (Sum.elim (emb K R) c.hom)) (s : E'.s = E.s) (t : E'.t = E.t) : ∃ j : R →ₒ R',
    (∀ a, j (emb K R a) = emb K R' a) ∧ (∀ x, j (c.hom x) = c'.hom (ofFEmb (FormsAsCovers.Cover.ClassField.sqMap le) x)) ∧ ∀ J x, E'.ψ (Bunch.of (QuaternionForms.move J (j x))) = E.ψ (Bunch.of (QuaternionForms.move J x)) := by
  have const (a : K) : E'.ψ (Bunch.of (emb K R' a)) = E.ψ (Bunch.of (emb K R a)) := (E'.const (Bunch.of a)).trans (E.const _).symm
  have first (a : K) : E'.ψ (Bunch.incl (emb K R' a)) = E.ψ (Bunch.incl (emb K R a)) :=
    (congrArg E'.ψ (Bunch.change.const a)).trans (((E'.const _).trans (E.const _).symm).trans (congrArg E.ψ (Bunch.change.const a).symm))
  have same (x) : E'.ψ (Bunch.incl (c'.hom (ofFEmb (FormsAsCovers.Cover.ClassField.sqMap le) x))) = E.ψ (Bunch.incl (c.hom x)) := by
    rw [E.same, E'.same, s, t]; exact turn_sqMap M.σ le _ _ x
  obtain ⟨j, e⟩ := exists_factor (E'.ψ.comp Bunch.incl) (E.ψ.comp Bunch.incl).toRingHom
    (gen.mem_range (E.ψ.comp Bunch.incl) _ (Sum.forall.2 ⟨fun a => ⟨_, first a⟩, fun x => ⟨_, same x⟩⟩)) (E.ψ.comp Bunch.incl).map_smul'
  have keep (a) := (E'.ψ.comp Bunch.incl).injective ((e _).trans (first a).symm)
  have move (J x) : j (QuaternionForms.move J x) = QuaternionForms.move J (j x) := by apply QuaternionForms.map_move; exact j.map_smul'
  refine ⟨j, keep, fun x => (E'.ψ.comp Bunch.incl).injective ((e _).trans (same x).symm), fun J x => ?_⟩
  rw [← move]; generalize QuaternionForms.move J x = x
  obtain ⟨θ, conj⟩ := exists_mover K head (Set.countable_singleton x)
  have a := congrArg (E.ψ <| Bunch.of ·) (conj x rfl); have b := congrArg (E'.ψ <| Bunch.of <| j ·) (conj x rfl)
  simp only [map_mul, keep, const, move] at a b
  exact (((θ.isUnit.map (emb K R)).map Bunch.of).map E.ψ).mul_right_cancel (b.symm.trans ((congrArg _ (e x)).trans a))

end ClosureSquareData.CompositumEmbedding

theorem IsBase.exists_line {𝓣 : F.Two} {S} {H : Marked F W} {B : Diagonal.Base 𝓣 S} {A : W.Atlas} {pull} {f : A.model.Lower X pull} (h : IsBase H B A) {Z : X.Over} (e : Y.flat = Z)
    (U : ConstantCompositum (toFn H f Z)) (two : d + 1 = 2) {K : (convex P).Convex} (big : A.model.IsBig K) (low : ∀ v, poles H v ∈ Deg K) : ∃ (E : (f.under Z).Sheaf K) (r : ℝ),
      E.IsTidy (CategoryTheory.CategoryStruct.id E.M) ∧ HasSectionRanks E r ∧ (∀ {v}, 0 ≤ v → r * A.model.vol (poles H v) = area v) ∧ Nonempty (Flat fun _ => E.M) ∧ Nonempty (Second E.M) := by
  subst e
  obtain ⟨E, fair, tidy, second⟩ := exists_second (f.under Y) K (inv_pos.2 h.big)
  obtain ⟨_, one, -⟩ := exists_second (f.under Y) K one_pos
  refine ⟨E, _, tidy, fair, fun p => ?_, nonempty_flat big (fun a => (ENNReal.exists_nat_gt (E.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick, second⟩
  exact (congrArg _ ((h.lowPencils U Classical.ofNonempty low).vol_eq two one p)).trans ((mul_comm ..).trans (mul_inv_cancel_right₀ h.big.ne' _))

end FormsAsCovers.Summit.Prime.Yoneda
