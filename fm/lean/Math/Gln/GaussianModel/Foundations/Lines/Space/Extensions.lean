import Gln.GaussianModel.Foundations.Lines.Space.Subspaces
import Gln.GaussianModel.Foundations.Lines.Space.Elements
import Gln.GaussianModel.Foundations.Statement.Tripods

noncomputable section
namespace GaussianFoundations.Lines
open Galois Function
variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {E F : Space Ω} (j : SitedFieldEmbedding Ω Ω')

variable (E) in
theorem Space.Sub.elements : ∃ (M : Type) (_ : AddCommGroup M) (e : BoundedLatticeHom E.Sub (AddSubgroup M)), Injective e := by
  obtain ⟨M, _, u, i⟩ := Ind.elements Ω E.I
  let f (Z : E.Sub) := (u Z.1).addSubgroupOf (u E.top)
  have m {X Y} (h : X ≤ Y) := OrderHomClass.mono u h
  let q := QuotientAddGroup.mk' (f ⊥)
  have s := QuotientAddGroup.mk'_surjective (f ⊥)
  have c (Z) : ((f Z).map q).comap q = f Z := AddSubgroup.comap_map_eq_self (by rw [QuotientAddGroup.ker_mk']; exact fun _ h => m Z.2.1 h)
  refine ⟨_, _, ⟨⟨⟨fun Z => (f Z).map q, fun X Y => ?_⟩, fun X Y => AddSubgroup.comap_injective s ?_⟩, ?_, QuotientAddGroup.map_mk'_self _⟩,
    fun X Y e => ext (i ?_)⟩
  · rw [← AddSubgroup.map_sup, ← AddSubgroup.addSubgroupOf_sup (m X.2.2) (m Y.2.2), ← SupHomClass.map_sup]; rfl
  · rw [AddSubgroup.comap_inf, c, c, c]; exact congrArg (AddSubgroup.addSubgroupOf · _) (InfHomClass.map_inf u X.1 Y.1)
  · exact (congrArg _ (AddSubgroup.addSubgroupOf_self _)).trans (AddSubgroup.map_top_of_surjective _ s)
  · have := AddSubgroup.addSubgroupOf_inj.1 ((c X).symm.trans ((congrArg _ e).trans (c Y)))
    rwa [inf_eq_left.2 (m X.2.2), inf_eq_left.2 (m Y.2.2)] at this

theorem Space.isFlag_iff {α β : Type*} [CompleteLattice α] [CompleteLattice β] (f : α → β) (l : ∀ {a b}, f a ≤ f b ↔ a ≤ b) (t : f ⊤ = ⊤)
    {u : ℝ → α} : IsFlag (fun c => f (u c)) ↔ IsFlag u :=
  ⟨fun h => ⟨fun _ _ k => l.1 (h.anti k), fun k => top_unique (l.1 (le_top.trans (h.top k).ge))⟩,
    fun h => ⟨fun _ _ k => l.2 (h.anti k), fun k => by rw [h.top k, t]⟩⟩

@[simp] theorem Space.Sub.isFlag_map {u : ℝ → E.Sub} : IsFlag (fun c => (u c).map j) ↔ IsFlag u := isFlag_iff (map · j) (map_le_map j) (map_top j)

namespace Flags
open Space.Sub (map₂ map₂_le_map₂ map₂_tens excess_map₂ val_map)
variable {A A' : Flags Ω} {L : ℝ → (A.space.tens A'.space).Sub}

theorem IsTripod.nontrivial (h : A.IsTripod) : Nontrivial A.space.Sub := ⟨A.deg 1, ⊥, fun e => by simpa [unit, e] using h.unit_pos⟩
instance [A.IsLine] : Nontrivial A.space.Sub := IsLine.tripod.nontrivial

theorem ext_val (e : A.space = A'.space) (h : ∀ t, (A.deg t).1 ≍ (A'.deg t).1 ∧ (A.x t).1 ≍ (A'.x t).1 ∧ (A.m t).1 ≍ (A'.m t).1) : A = A' := by
  cases A; cases A'; cases e; simpa [funext_iff, Space.Sub.ext_iff, forall_and] using h

theorem map_id (A : Flags Ω) : A.map (.id Ω) = A :=
  have h (X : A.space.Sub) := heq_of_eq ((val_map (.id Ω) X).trans (Ind.map_id _))
  ext_val A.space.map_id fun _ => ⟨h _, h _, h _⟩

theorem map_map (A : Flags Ω) (j : SitedFieldEmbedding Ω Ω') (j' : SitedFieldEmbedding Ω' Ω'') : (A.map j).map j' = A.map (j'.comp j) :=
  have h (X : A.space.Sub) : ((X.map j).map j').1 ≍ (X.map (j'.comp j)).1 := heq_of_eq (by simp only [val_map]; exact Ind.map_map ..)
  ext_val (A.space.map_map j j') fun _ => ⟨h _, h _, h _⟩

@[simp] theorem unit_map (A : Flags Ω) : (A.map j).unit = A.unit := by simp [unit]

theorem isTripod_map : (A.map j).IsTripod ↔ A.IsTripod := by
  have m : Monotone (A.map j).deg ↔ Monotone A.deg := by simp [Monotone]
  have u : ⨆ t, (A.map j).deg t = ⊤ ↔ ⨆ t, A.deg t = ⊤ := by rw [← Space.Sub.map_inj (E := A.space) j, Space.Sub.map_iSup, Space.Sub.map_top]
  have r t a c := Space.Sub.rank_map j (A.deg t ⊓ A.x a ⊓ A.m c); simp only [Space.Sub.map_inf] at r
  constructor <;> rintro ⟨a, b, c, d, e, f, g⟩
  · exact ⟨m.1 a, u.1 b, by simpa using c, by simpa using d, by simpa using e, by simpa using f, by simpa [r] using @g⟩
  · exact ⟨m.2 a, u.2 b, by simpa, by simpa, by simpa, by simpa, by simpa [r] using @g⟩

theorem map₂_total (u : ℝ → E.Sub) (v : ℝ → F.Sub) (t) : map₂ j (total u v t) = total (fun c => (u c).map j) (fun c => (v c).map j) t := by
  simp [total]

theorem box_map {L : ℝ → (E.tens F).Sub} {a b} : Box (fun c => map₂ j (L c)) (fun c => (a c).map j) (fun c => (b c).map j) ↔ Box L a b :=
  forall₂_congr fun u v => by rw [← map₂_le_map₂ j (Z := L _)]; simp [-map₂_le_map₂]

theorem homogeneous_map {u u' : ℝ → E.Sub} {v v' : ℝ → F.Sub} {X} :
    Homogeneous (total (fun c => (u c).map j) fun c => (v c).map j) (total (fun c => (u' c).map j) fun c => (v' c).map j) (map₂ j X) ↔
      Homogeneous (total u v) (total u' v') X := forall_congr' fun t => by rw [← map₂_le_map₂ j (Z := X)]; simp [-map₂_le_map₂, map₂_total]

theorem isGraph_map : IsGraph (A.map j) (A'.map j) (fun c => map₂ j (L c)) ↔ IsGraph A A' L := by
  have f := Space.isFlag_iff (map₂ j) (map₂_le_map₂ j) (map_top _) (u := L)
  have r c t := excess_map₂ j (L c ⊓ total A.deg A'.deg t) ⊥; simp only [map_inf, map_bot, map₂_total, ← Space.Sub.rank_eq] at r
  constructor <;> rintro ⟨a, b, c, d⟩
  · exact ⟨f.1 a, fun p => (homogeneous_map j).1 (b p), by simpa [r] using @c, (box_map j).1 d⟩
  · exact ⟨f.2 a, fun p => (homogeneous_map j).2 (b p), by simpa [r] using @c, (box_map j).2 d⟩

theorem isStraightGraph_map : IsStraightGraph (A.map j) (A'.map j) (fun c => map₂ j (L c)) ↔ IsStraightGraph A A' L :=
  ⟨fun h => ⟨(isGraph_map j).1 h.1, fun p => (homogeneous_map j).1 (h.2 p)⟩, fun h => ⟨(isGraph_map j).2 h.1, fun p => (homogeneous_map j).2 (h.2 p)⟩⟩

instance IsLine.map [A.IsLine] : (A.map j).IsLine :=
  ⟨(isTripod_map j).2 IsLine.tripod, (IsLine.diagonal (A := A)).elim fun _ h => ⟨_, (isStraightGraph_map j).2 h⟩⟩

end Flags
end GaussianFoundations.Lines
