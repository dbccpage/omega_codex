import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.FlatSheafTorsion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ScalarReduction

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Prime.Yoneda
open Model.Over (Flat AreUniformlyThick)
open Grand.Limit (Divisors IsConvex)

section
variable {F P : Type} [OpField F] [Divisors P] {X : Summit.Model P 2} {Y : X.Over} {H : (convex P).Convex}

structure Stage [Consts Y.C F] {S : Exchange Y.C F} (T : NearSectionPair H S) where
  M : Y.Mod H
  L : Flat fun _ => M
  σ : Second M
  R : T.Trivial L
  even : T.IsEven L
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M
  big : X.IsBig H
  vol : 0 < X.vol (T.deg 1)

variable (Y) in
def HasLines : Prop := ∀ H, ∀ r > 0, ∃ E : Y.Sheaf H, Prime.Yoneda.HasSectionRanks E r ∧ E.IsTidy (CategoryTheory.CategoryStruct.id E.M) ∧ Nonempty (Second E.M)

theorem HasLines.nonempty_stage (free : HasLines Y) [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} (h : T.HasPencils) (big : X.IsBig H) (vol : 0 < X.vol (T.deg 1))
    (𝒪 : Order Y.C F) : Nonempty (Stage T) := by
  obtain ⟨⟨_, one, -⟩, E, fair, tidy, ⟨σ⟩⟩ := And.intro (free H 1 one_pos) (free H _ (inv_pos.2 vol))
  obtain ⟨L⟩ : Nonempty (Flat fun _ => E.M) := Model.Over.nonempty_flat big (fun a => (ENNReal.exists_nat_gt (E.finite a)).imp fun _ l _ => l.le) tidy.thick
  obtain ⟨line, even⟩ := h.isLine L big vol tidy fair fun p => by rw [h.vol_eq rfl one p]; field_simp
  exact (line.nonempty_trivial 𝒪).map fun R => ⟨_, L, σ, R, even, tidy.thick, big, vol⟩

end

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {𝓣 : F.Two} {G : Set (Op F.lin)} {P₀ P P' : Type} {d₀ d : ℕ} [FormsAsCovers.Graph.Meets d₀ P₀] [Divisors P] [Divisors P']
  {W : Counted P₀} (H : Marked F W) {B : Diagonal.Base 𝓣 G} {A : W.Atlas} {X : Summit.Model P d} {X' : Summit.Model P' 2} {π π'} (f : A.model.Lower X π)
  (f' : A.model.Lower X' π') (Y : X.Over)

def zerosOf : ℝ × ℝ →ₗ[ℝ] P₀ → ℝ := .coprod (.toSpanSingleton ℝ _ ((W.val · (-H.half 0)) ⊔ 0)) (.toSpanSingleton ℝ _ ((W.val · (-H.half 1)) ⊔ 0))

variable (B A) in
def IsAbsorbedUnit (u : P₀ → ℝ) : Prop := ∃ ψ, (W.val · ψ) = u ∧ (∃ n, ψ ∈ (A.piece n).V) ∧ ∃ x, HasMatrices H B A ψ x

structure Beside where
  F : Type
  [field : OpField F]
  [consts : Consts Y.K F]
  [points : HasPoints Y.K F]
  change : Change X'.k X'.F Y.K F
  same (a) : change.j (f'.change.j a) = Y.change.j (f.change.j a)
  lines : HasLines (X := X') ⟨Y.K, F, change⟩

attribute [instance] Beside.field Beside.consts Beside.points

theorem nonempty_beside (onto : Function.Surjective f'.change.j) : Nonempty (Beside f f' Y.flat) := by
  obtain ⟨i, -, k⟩ := Prime.exists_inverse _ onto
  obtain ⟨G, _, _, _, c, e⟩ := exists_change (F := X'.F) ((Y.change.j.comp f.change.j).comp i)
  let Z : X'.Over := ⟨Y.K, G, c⟩
  exact ⟨@Beside.mk (Y := Y.flat) (F := Z.flat.F) (field := inferInstance) (consts := Z.flat.consts) (points := Z.flat.points) (change := Z.flat.change)
    (same := fun a => congrArg (fun x => UltraPower.diag late (UltraPower.diag late (UltraPower.diag late x))) (show c.j (f'.change.j a) = Y.change.j (f.change.j a) by simp [e, k]))
    (lines := fun H _ => exists_second Z H) ..⟩

namespace Beside
variable {H f f' Y} (β : Beside f f' Y) (U : ConstantCompositum (toFn H f Y))

def model : X'.Over := ⟨Y.K, β.F, β.change⟩

instance : Consts β.model.C U.F := U.consts

instance : Serves β.model.C U.F := U.serves

theorem j_eq (a) : (toFn H f Y).j a = (toFn H f' β.model).j a :=
  congrArg (fun x => UltraPower.diag late (UltraPower.diag late x)) (β.same (H.consts a)).symm

variable [Closed.IsCover F]

theorem exists_emb : ∃ ι : U.F →ₒ β.model.Fn, (∀ a, ι (emb β.model.C _ a) = emb _ _ a) ∧ ∀ s, ι (U.hom s) = (toFn H f' β.model).hom s := by
  obtain ⟨φ, a, b⟩ := Prime.Yoneda.exists_extension U.change U.generates (.of_change (toFn H f' β.model)) ((toOp _).comp (emb β.model.C β.model.Fn))
    (fun a => (OpHom.range_toLin _).2 ⟨a, rfl⟩) fun a => Op.graph_inj.1 <| by
      rw [graph_ofFEmb, OpHom.toFEmb_graph, OpHom.comp_apply, OpHom.comp_apply, Change.const]
      exact congrArg (fun x => (toOp _ (emb β.model.C β.model.Fn x)).graph) ((DFunLike.congr_fun U.j_eq a).symm.trans (β.j_eq a))
  exact ⟨(ofOp _).comp φ, fun x => (congrArg (ofOp _) (a x)).trans (ofOp_toOp _), fun s => .trans (congrArg (ofOp _) ((b s).trans
    (Op.graph_inj.1 (by rw [graph_ofFEmb, OpHom.toFEmb_graph]; rfl)))) (ofOp_toOp _)⟩

abbrev square : ConstantCompositum (toFn H f' β.model) := 
  { U with ι := (β.exists_emb U).choose, const := (β.exists_emb U).choose_spec.1, same := (β.exists_emb U).choose_spec.2
           j_eq := (DFunLike.ext _ _ (β.j_eq (H := H))).symm.trans U.j_eq }

variable {U} (h : IsBase H B A) (Λ : (thin U.change B).Layout) {K' : (convex P').Convex} (dom' : ∀ v, π' (poles H v) ∈ Deg K')

abbrev finerBaseComparison : NearSectionPair (Y := β.model) K' Λ.exchange := h.baseComparison₂ (β.square U) Λ dom'

theorem hasPencils : (β.finerBaseComparison h Λ dom').HasPencils := h.hasPencils (β.square U) Λ dom'

omit dom' in
theorem exists_stage (𝒪 : Order Y.C U.F) (big : 0 < X'.vol (π' (poles H 1))) : ∃ (K' : _) (dom' : ∀ v, π' (poles H v) ∈ Deg K'), Nonempty (Stage (β.finerBaseComparison h Λ dom')) := by
  have c {v} (p : 0 ≤ v) := f'.isPull.convex (h.isConvex p)
  have dom (v : ℝ × ℝ) : π' (poles H v) ∈ Deg ⟨_, c zero_le_one⟩ := by
    obtain ⟨a, b⟩ := And.intro (abs_le.1 (le_max_left |v.1| |v.2|)) (abs_le.1 (le_max_right |v.1| |v.2|))
    generalize max |v.1| |v.2| = m at a b
    refine ⟨m, ?_, ?_⟩
    all_goals first
      | refine Products.Lat.conv (c (v := (m + v.1, m + v.2)) ⟨neg_le_iff_add_nonneg'.1 a.1, neg_le_iff_add_nonneg'.1 b.1⟩) (funext fun p => ?_)
        obtain ⟨_, k⟩ | k := f'.isPull.1 p <;> simp [k, poles]; ring1
      | refine Products.Lat.conv (c (v := (m - v.1, m - v.2)) ⟨sub_nonneg.2 a.2, sub_nonneg.2 b.2⟩) (funext fun p => ?_)
        obtain ⟨_, k⟩ | k := f'.isPull.1 p <;> simp [k, poles]; ring1
  exact ⟨_, dom, HasLines.nonempty_stage (Y := β.model) β.lines (β.hasPencils h Λ dom) ⟨c zero_le_one, (h.degrees f' dom).nonneg zero_le_one, big⟩ big 𝒪⟩

variable {β h Λ dom'} (S : Stage (β.finerBaseComparison h Λ dom')) {K : (convex P).Convex} (dom : ∀ v, π (poles H v) ∈ Deg K)

set_option maxHeartbeats 800000 in
theorem exists_jets {J : Site ↪ Site} (off : Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved) (V : Submodule ℚ (P₀ → ℝ)) (held : ∀ u ∈ V, IsAbsorbedUnit H B A u)
    (half : ∀ j, (W.val · (H.half j)) ∈ V) : ∃ 𝒥 : Jets β.model.Ring Y.flat.Fn Y.all,
      𝒥.near = nearSec (FibreRefinement.left Y J) (jetRing U.ι S.σ S.R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg) ∧ 𝒥.left = FibreRefinement.left Y J ∧
      (∀ {u s z}, S.σ.HasJets S.R u s z → s ∈ 𝒥.ring ∧ 𝒥.right s = Prime.Yoneda.up U.ι z) ∧
      ∀ u ∈ Submodule.span ℚ {u ∈ V | ∃ v, 0 ≤ u + zerosOf H v}, ∀ g ≥ 0, 𝒥.Matches β.model.all (π (u + zerosOf H g)) (π' (u + zerosOf H g)) := by
  let both := f.isPull.linear.prod f'.isPull.linear
  have c (j) : IsConvex ((W.val · (-H.half j)) ⊔ 0) := Divisors.sup_mem (Divisors.unit_mem ((W.mem_units _).2 ⟨_, rfl⟩)) Grand.Limit.IsConvex.zero
  have pos {u} (l : 0 ≤ u) : 0 ≤ both u := ⟨f.isPull.linear.map_zero.ge.trans (f.isPull.monotone l), f'.isPull.linear.map_zero.ge.trans (f'.isPull.monotone l)⟩
  refine (exists_matches (Y₀ := Y) (ι := U.ι) S.σ S.R S.even S.vol (·.lies S.big S.thick) (FibreRefinement.left Y J) (fun m => Model.Over.steady_mem (FibreRefinement.mover_mem J m))
    (fun s => (FibreRefinement.lies_left J s).mono off.subset_compl_right) (((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg).prod ((Deg K').subtype ∘ₗ (h.degrees f' dom').deg)) (both ∘ₗ zerosOf H)
    (fun _ => rfl) (h.baseComparison₂ U Λ dom).poly_mem (fun v p => ⟨f.isPull.convex (Divisors.add_mem (Divisors.smul_mem p.1 (c 0)) (Divisors.smul_mem p.2 (c 1))),
      pos (add_nonneg (smul_nonneg p.1 le_sup_right) (smul_nonneg p.2 le_sup_right))⟩) (V.map (both.restrictScalars ℚ)) ?_ fun p q => ?_).imp fun 𝒥 k =>
        ⟨k.1, k.2.1, k.2.2.1, fun u m g p => ?_⟩
  · rintro _ ⟨u, m, rfl⟩
    obtain ⟨ψ, rfl, ⟨n, m⟩, x, k⟩ := held u m
    have c := Divisors.unit_mem (A.model.unit n ⟨ψ, m⟩)
    exact ⟨⟨n, _, f.val n ⟨ψ, m⟩⟩, ⟨n, _, f'.val n ⟨ψ, m⟩⟩, (U.hom <| x ·), fun l => ⟨(k.isUnit l).map U.hom, k.fixes l U.change Λ Set.subset_union_left⟩,
      ((k.tendsto n m (f.under Y)).congr fun _ => (U.same _).symm).mono_right (nearby_under f Y c),
      ((k.tendsto n m (f'.under β.model)).congr fun _ => ((β.square U).same _).symm).mono_right (nearby_under f' _ c)⟩
  · refine ⟨_, add_mem (V.smul_mem p (half 0)) (V.smul_mem q (half 1)), .trans (congrArg both (funext fun x => ?_)) (both.map_sub (poles H (p, q)) _)⟩
    simp [poles, zerosOf, Rat.smul_def, add_sub_add_comm, ← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  replace k := k.2.2.2 (both u) (Submodule.span_mono (by rintro _ ⟨u, ⟨m, v, l⟩, rfl⟩; exact ⟨⟨u, m, rfl⟩, v, (pos l).trans_eq (both.map_add ..)⟩)
    (Submodule.apply_mem_span_image_of_mem_span (both.restrictScalars ℚ) m)) g p
  rwa [LinearMap.comp_apply, ← both.map_add] at k

end Beside
end FormsAsCovers.Summit.Fibres.Finer
