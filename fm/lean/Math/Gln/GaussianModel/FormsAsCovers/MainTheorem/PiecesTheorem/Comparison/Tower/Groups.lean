import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.BandCoverGroups
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.Exhaustion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Filter Topology Powers Closed MeasureTheory
open Grand (Arith thetaCode HasField Fld)
open FormsAsCovers.Close (flow)

variable {L L' Ω : Lin} [World L] [Arith L] {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))]
  [FormsAsCovers.Graph.IsGauss (Fld n)] {Λ : LanglandsGroupTheory.Labels W (Fld n)} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω}
  {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {D : ℕ → LieCover Λ} {F : CoverField L} (h : LieCover.Exhausts D F) (p : Weight Λ) (H : ContainsCurveConstants R k σ)
include h

theorem _root_.FormsAsCovers.Summit.LieCover.Exhausts.le_square (j) : square (.of (D j).cover) k σ ≤ square F k σ := sup_le_sup_left ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => by
  rw [← toClosure_finer (h.le j)]; exact (σ.comp (toClosure _)).range_self _) _

theorem _root_.FormsAsCovers.Summit.LieCover.Exhausts.square_le {K : SubField Ω} (all : ∀ j, square (.of (D j).cover) k σ ≤ K) : square F k σ ≤ K := by
  have move (F : CoverField L) (b) {ι : Type} [Finite ι] (A : F.lin.Sub ι) : toClosure F (leg F b A) = leg _ b (intoClosure F A) := by cases b <;> simp [leg]
  have legs (b) {ι : Type} [Finite ι] (A : F.lin.Sub ι) : K (σ (toClosure F (leg F b A))) := by
    obtain ⟨B, m, e⟩ := h.least (K := (K.preimage (σ.comp (leg _ b))).image (CoverField.closure L).incl) (fun j _ _ X m => by
      obtain ⟨X, rfl⟩ := (CoverField.of (D j).cover).field.exists_incl m
      exact ⟨intoClosure _ X, show K (σ _) from move _ b X ▸ all j (le_sup_right (a := k) ((σ.comp (toClosure _)).range_self _)), SubField.incl_inclusion ..⟩) (F.field.incl_mem A)
    rwa [move, ← (CoverField.closure L).incl.isometry.injective (a₂ := intoClosure F A) (e.trans (SubField.incl_inclusion F.le_closure A).symm)]
  exact sup_le (le_sup_left.trans (all 0)) (range_le_of_legs fun b _ _ => legs b)

theorem _root_.FormsAsCovers.Summit.LieCover.Exhausts.mem_fixing {g} : g ∈ (H.action p.zone).fixing (square F k σ) ↔ ∀ j, g ∈ p.group H (D j) :=
  ⟨fun m j _ _ _ x => m (h.le_square j x), fun all _ _ _ x => (Action.fixedBy_apply _).1 (h.square_le (K := (H.action p.zone).fixedBy {g})
    (fun j _ _ _ x => (Action.fixedBy_apply _).2 fun _ m => Set.mem_singleton_iff.1 m ▸ all j x) x) g rfl⟩

theorem _root_.FormsAsCovers.Summit.LieCover.Exhausts.eventually_group {U : Set p.symmetries} (o : IsOpen U) (sub : ↑((H.action p.zone).fixing (square F k σ)) ⊆ U) :
    ∀ᶠ j in atTop, ↑(p.group H (D j)) ⊆ U := by
  have anti (i) : ∀ᶠ j in atTop, p.group H (D j) ≤ p.group H (D i) := (h.nested i).mono fun j l _ m => (p.mem_group H).2 fun b => ((p.mem_group H).1 m b).imp fun z => .imp_right (l z)
  obtain ⟨i, small⟩ := exists_subset_nhds_of_isCompact' (V := fun j => (p.group H (D j) : Set p.symmetries)) (U := U) (fun i j => ((anti i).and (anti j)).exists)
    (fun _ => (p.isClosed_group H).isCompact) (fun _ => p.isClosed_group H) (o.mem_nhdsSet.2 fun _ m => sub ((h.mem_fixing p H).2 (Set.mem_iInter.1 m)))
  exact (anti i).mono fun _ l _ m => small (l m)

end FormsAsCovers.Summit.Prime
