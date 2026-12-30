import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

namespace Fibre
variable {F : Lin} [Tensor F] {k : SubField F} (B : Fibre k) {I : Type}

structure IsPartial (A : I → F.Sub Unit) (Y : I → B.κ.Sub Unit) : Prop where
  rk_eq (i) : rk (Y i) = rk (A i)
  le {α : Type} [Finite α] (p : α → Equiv.Perm Site) (g : α → I) {X} : k X →
    rk (.pi (fun a => perm (p a) (A (g a))) ⊓ X) ≤ rk (.pi (fun a => perm (p a) (Y (g a))) ⊓ B.c X)

def Extends : Prop := ∀ {I : Type} [Finite I] {A : I → F.Sub Unit} {Y}, B.IsPartial A Y → ∀ ε > 0, ∃ z : B.Pt, ∀ i, z.type (A i, Y i) < ε

variable {B} in
theorem Extends.exists_pt (e : B.Extends) {A : I → F.Sub Unit} {Y} (h : B.IsPartial A Y) : ∃ z : B.Pt, ∀ i, z.x (A i) = z.j (Y i) := by
  obtain ⟨_, ⟨z, rfl⟩, m⟩ := B.isCompact_types.inter_iInter_nonempty (fun p : I × Set.Ioi (0 : ℝ) => {τ | τ (A p.1, Y p.1) ≤ p.2})
    (fun _ => isClosed_le (continuous_apply _) continuous_const) fun s => by
      obtain ⟨ε, l, p⟩ := ((s.eventually_all.2 fun p _ => (eventually_le_nhds p.2.2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := .Ioi 0))).exists
      obtain ⟨z, n⟩ := e (A := fun i : s => A i.1.1) (Y := fun i => Y i.1.1) ⟨fun _ => h.rk_eq _, fun p g _ => h.le p _⟩ ε p
      exact ⟨_, ⟨z, rfl⟩, Set.mem_iInter₂.2 fun p m => (n ⟨p, m⟩).le.trans (l p m)⟩
  refine ⟨z, fun i => (eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))) (by simp [h.rk_eq])).symm⟩
  exact le_of_forall_gt_imp_ge_of_dense fun ε p => Set.mem_iInter.1 m (i, ⟨ε, p⟩)

end Fibre

class PointsExtend : Prop where
  out {F : Lin} [Tensor F] [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var) [v.Pointed] :
    v.field = ⊤ → ∀ B : Fibre v.const, B.Extends

end SteinbergRankThree.Gauss
