import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BaseModels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ConjugateConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ClosedConstants

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Model.Over CategoryTheory Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)

variable {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] [NeZero d'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex}

theorem exists_tidy (E : Y.Sheaf K) : ∃ (V : Y.Sheaf K) (f : E.M ⟶ V.M), E.IsTidy f ∧ V.IsTidy (𝟙 V.M) := by
  obtain ⟨N, f, t⟩ := E.exists_tidy
  have s := t.steady (h := (convex P').polar K) K.2
  have reg := E.regular.of_iso f t.iso
  exact ⟨⟨N, s.plain, reg, reg.thick (s.plain.isOver · |>.finite) fun ε p => (eventually_mem_nhdsWithin.and (s.kernels _ ε p)).exists⟩, f, t,
    fun _ _ => IsIso.id _, t.steady, t.thick, id⟩

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {𝓣 : F.Two} {S : Set (Op F.lin)} {W : Counted P} {H : Marked F W} {B : Diagonal.Base 𝓣 S} {A : W.Atlas}
  {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) (dom : ∀ v, pull (poles H v) ∈ Deg K)
  {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} (E : M.CompositumEmbedding U.change) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)

variable (M F) in
def ClosureSquareData.group : Subgroup G where
  carrier := {g | ∀ x : Op M.Ω, square F M.k M.σ x.graph → (M.hosts.banded z).act g x = x}
  one_mem' x _ := (M.hosts.banded z).act_one x
  mul_mem' a b x m := by rw [Banded.act_mul, b x m, a x m]
  inv_mem' {g} a x m := (congrArg _ (a x m).symm).trans (by rw [← Banded.act_mul, inv_mul_cancel, Banded.act_one])

variable (H f Y) in
def baseConstsEmbedding : Op (Far.Const L) →ₒ Y.K := Y.change.j.comp (f.change.j.comp (H.consts.comp (ofFEmb (F.sqConst.codRestrict F.sqConsts fun _ _ => F.sqConst.range_self))))

omit [NeZero d'] [IsCover F] in
theorem toFn_const (a) : (toFn H f Y).hom (ofFEmb F.sqConst a) = emb Y.C _ ((UltraPower.diag late).comp ((UltraPower.diag late).comp (baseConstsEmbedding Y H f)) a) :=
  .trans (congrArg _ (Op.graph_inj.1 (.trans (by simp) (graph_ofFEmb F.sqConsts.incl _).symm)))
    ((toFn H f Y).const (ofFEmb (F.sqConst.codRestrict F.sqConsts fun _ _ => F.sqConst.range_self) a))

omit [NeZero d'] [IsCover F] in
variable (H f) in
theorem exists_closureSquareData : ∃ Y : X.Over, Nonempty (ClosureSquareData ((UltraPower.diag late).comp ((UltraPower.diag late).comp (baseConstsEmbedding Y H f)))) := by
  obtain ⟨E, _, j, large⟩ := exists_isLarge (f.change.j.comp (H.consts.comp (ofFEmb (F.sqConst.codRestrict F.sqConsts fun _ _ => F.sqConst.range_self))))
  let _ : Algebra ℚ E := (j.toRingHom.comp (algebraMap ℚ X.k)).toAlgebra' fun q _ =>
    (Apart.of_fixed fun g => (map_smul j g _).symm.trans (congrArg j (RingHom.map_rat_algebraMap (MulSemiringAction.toRingHom 𝔖 X.k g) q))).commute
  obtain ⟨R, _, _, _, c, rfl⟩ := Summit.exists_change X.F j
  exact ⟨⟨E, R, c⟩, large.ultra.ultra.nonempty_closedConstants_of_isLarge⟩

namespace IsBase

def placing {C : Ground} (inf : C.rows.Infinite) : Placing C (h.baseComparison₂ U Λ dom) := Subtype.val <| Nonempty.some <|
  (fun off => (nonempty_placing (h.baseComparison₂ U Λ dom) (extra := TestsBoundedBy.odd.trans Λ.free) off inf).some.exists_onto off)
  ((Λ.off_free.mono_left (Set.range_comp_subset_range TestsBoundedBy.odd Λ.free)).union_right (Set.disjoint_range_iff.2 fun a b e =>
    disjoint_halves.ne_of_mem ⟨b, rfl⟩ ⟨a, rfl⟩ (Λ.free.injective e).symm))

abbrev sites : Sites (h.baseComparison₂ U Λ dom) (M.tame z count apart) :=
  Host.sites (S := Λ.exchange) (E.host z count apart Λ (M.group F z) fun _ => id) (h.placing U Λ dom inf)

variable {V : Y.Sheaf K} (tidy : V.IsTidy (𝟙 V.M)) (big : X.IsBig K) (flat : Flat fun _ => V.M)

abbrev inner : Inner Y K (M.tame z count apart) := Sites.inner ((h.sites U Λ dom E z count apart inf).rows tidy big flat (h.hasPencils U Λ dom))

theorem isThick : (h.inner U Λ dom E z count apart inf tidy big flat).IsThick := Sites.isThick_rows _ _ _ _ _

theorem isBased : (h.inner U Λ dom E z count apart inf tidy big flat).IsBased ((emb (Bunch Y.C) (Op M.Ω)).comp Bunch.incl) :=
  (congrArg _ (DFunLike.ext _ _ fun _ => E.const _)).mp (Host.isBased ..)

include h dom inf tidy big in
theorem exists_inner (M : ClosureSquareData i) (e : ∀ a, (toFn H f Y).hom (ofFEmb F.sqConst a) = emb Y.C _ (i a)) : ∃ R : Inner Y K (M.tame z count apart), R.IsThick ∧
    R.IsBased ((emb (Bunch Y.C) (Op M.Ω)).comp Bunch.incl) ∧ R.group = M.group F z ∧ ∀ a : Deg K, Grand.Limit.IsConvex a.1 →
      Tendsto (fun n : ℕ => dim V.M (a + ⟨_, dom 1⟩ + ⟨_, dom (n, n)⟩) / n ^ 2) atTop (𝓝 (Mx.rk (R.act a a 1))) := by
  obtain ⟨U⟩ : Nonempty (ConstantCompositum (toFn H f Y)) := inferInstance
  obtain ⟨Λ⟩ : Nonempty (thin U.change B).Layout := inferInstance
  obtain ⟨E, -⟩ := M.exists_guest U.change U.generates (fun a => U.ι.injective ((U.same _).trans ((e a).trans (U.const _).symm))) 0 0
  obtain ⟨flat⟩ := nonempty_flat (M := fun _ => V.M) big (fun a => ⟨_, fun _ => (ENNReal.exists_nat_gt (V.plain.isOver a).finite).choose_spec.le⟩) tidy.thick
  refine ⟨_, h.isThick U Λ dom E z count apart inf tidy big flat, h.isBased .., rfl, fun a c => ?_⟩
  let R := (h.sites U Λ dom E z count apart inf).rows tidy big flat (h.hasPencils U Λ dom)
  exact Sites.rk_one R c ▸ (R a c).generates.tendsto_dim (R a c).1.1

end FormsAsCovers.Summit.Prime.Yoneda.IsBase
