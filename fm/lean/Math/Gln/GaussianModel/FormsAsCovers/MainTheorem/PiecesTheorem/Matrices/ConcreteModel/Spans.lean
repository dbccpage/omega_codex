import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Pencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.PoleSpans

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.IsBase
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Model.Over Closed
open Grand.Limit (Divisors)

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex}
  {𝓣 : F.Two} {S : Set (Op F.lin)} {W : Counted P} {H : Marked F W} {B : Diagonal.Base 𝓣 S} {A : W.Atlas} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} (h : IsBase H B A)
  (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) (dom : ∀ v, pull (poles H v) ∈ Deg K)

theorem hasLegs : (h.baseComparison₂ U Λ dom).HasLegs := by
  have k (j) : Fibres.Finer.FibreRefinement.IsLeg X (pull (poles H (axis j (1 : ℚ)))) := by
    obtain ⟨n, φ, -, e, -⟩ := h.exists_pencil U Λ j one_pos
    refine ⟨_, f.exp n φ, funext fun x => (congrArg (max · 0) (congrFun (f.val n φ) x)).trans ?_⟩
    obtain ⟨q, k⟩ | k := f.isPull.apply x <;> simp only [k, e, max_self, max_comm]
  rw [Rat.cast_one] at k; exact ⟨k 0, k 1⟩

variable [IsCover F] {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} (E : M.CompositumEmbedding U.change) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)

theorem lies_Φ {V : Set Site} {x : Up U.F} (few : V.Countable) (l : Lies ((h.baseComparison₂ U Λ dom).free '' Vᶜ) x) :
    Lies ((h.sites U Λ dom E z count apart inf).site '' Vᶜ) ((h.sites U Λ dom E z count apart inf).Φ x) := by
  obtain ⟨u, on, rfl⟩ := exists_rep (J := (exists_avoid few).choose.trans (h.baseComparison₂ U Λ dom).free)
    (by rintro _ ⟨t, rfl⟩; exact ⟨_, (exists_avoid few).choose_spec.notMem_of_mem_left ⟨t, rfl⟩, rfl⟩) l
  let p := h.placing U Λ dom (C := M.ground z count apart) inf
  refine (congrArg (Lies _) (limHom_mk ..)).mpr (UltraPower.lies_mk _ fun q => E.ψ.lies_iff.2 ?_)
  obtain ⟨S, sub, c, on⟩ := (lies_move p.J (on.apply q)).exists_countable
  refine ⟨bunch '' S, Set.image_subset_iff.2 (sub.trans ?_), c.image _, fun _ f => on.fixed fun t m => lift_fix (f _ ⟨t, m, rfl⟩)⟩
  rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩; exact ⟨t, m, (bunch_pair ..).symm.trans (congrArg bunch (p.free t).symm)⟩

end FormsAsCovers.Summit.Prime.Yoneda.IsBase
