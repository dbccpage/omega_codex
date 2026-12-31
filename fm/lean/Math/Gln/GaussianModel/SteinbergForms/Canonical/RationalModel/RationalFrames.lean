import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.ChangeOfBasis
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Paths

noncomputable section

namespace SteinbergForms.Canonical.Model

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField RankTwoForms.Integers Filling Sections
open Filling.Divisor (hodge)
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {K : Lin} [Tensor K] [ValuedField K] {k : SubField K} {Y : Fibre n K} {Z : Y.Pt → Bool} {R : Rationals Y}
  {S T V : Set Site} {rel : ∀ D, K.Sub (Fin (Y.dim D))} {w : RationalModelWeight}

theorem Rationals.HasBases.isRational (b : R.HasBases k) (v : IsValued k) (spans : R.Spans T fun w => rel (wt n w)) (A : Acting S q Y Z) [Countable A.scheme.B]
    (rat : ∀ s, ∀ f ∈ Y.ring, ↑f = A.action.φ s → f ∈ R.ring) (ample : (wt n w).Ample) (c : V.Countable) (d : Disjoint Y.sites V) :
    ∃ U : Set Site, U.Countable ∧ Disjoint U V ∧ (A.frames ample).IsRational (.id K) (k ·) U fun _ => rel _ := by
  let J := {x : (Fin 2 → ℕ) × (Fin 2 → ℕ) × A.scheme.B // x.2.2 ∈ A.gauge.A.hom x.1 x.2.1}
  choose f germ off form using fun x : J => A.gauge.exists_form x.2
  obtain ⟨g, h, all⟩ := b.exists_basis v spans (Set.countable_range f)
    (Set.forall_mem_range.2 fun x => have m : f x ∈ Y.ring := ⟨_, (form x 0).1.mem⟩; ⟨rat _ _ m (germ x), m, (form x 0).2.1.off⟩) c d
    (w := fun (a : Fin 2 → ℕ) k => w k + a k) (D := fun a => wt n w + hodge n a)
    (fun a k => add_pos_of_pos_of_nonneg (by simpa [wt_apply] using ample k) (by simp)) fun a => by simp [wt_apply, hodge, ← map_add, Pi.add_def]
  obtain ⟨U, l, u, o⟩ := On.exists_countable_family (X := fun x : _ × Bool => (cond x.2 (g x.1) (h x.1)).graph) (S := Vᶜ)
    fun ⟨a, c⟩ => ((all a).1 _ (by cases c <;> simp)).2
  refine ⟨U, u, Set.subset_compl_iff_disjoint_right.1 l, g, h, fun a f m => ⟨((all a).1 f m).1, ?_⟩, fun a => ?_, fun a b s m => ?_, fun a => (all a).2.2.1⟩
  · obtain rfl | rfl := List.mem_pair.1 m
    exacts [o (a, true), o (a, false)]
  · exact ((all a).2.1.trans (A.gauge.rep_one _ a).symm).trans (Lin.Map.graph_injective (Hom.map_graph (SitedFieldEmbedding.id K).toHom))
  rw [← Lin.Map.graph_injective (Hom.map_graph (SitedFieldEmbedding.id K).toHom (f := (A.frames ample).rep.act a b s))]
  obtain rfl | ⟨e, rfl, -⟩ := Lifting.Forms.hom_cases m
  · rw [show (A.frames ample).rep.act a b 0 = 0 by simpa using (A.frames ample).rep.act_add m m, Lin.Map.comp_zero, Lin.Map.zero_comp]
    exact Class.HasMap.zero
  obtain ⟨int, -, eq⟩ := form ⟨(_, _, s), m⟩ (wt n w)
  exact (congrArg (fun x => k (((g _).comp x).comp (h a)).graph) eq).mpr ((all a).2.2.2 _ (fun k => by simp) _ ⟨_, rfl⟩ int)

end SteinbergForms.Canonical.Model
