import Gln.GaussianModel.Foundations.Lines.Correspondences.Basic
import Gln.GaussianModel.Foundations.Lines.Graph.Main

namespace GaussianFoundations.Lines.Corr
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j k : Λ} {P : Set Λ} {Y Y' : L} {u u' u'' D D' : ℝ → L}
  {g : Corr L i j P} {f : Corr L j k P} {T : Tripod L i} {T' : Tripod L j} {B : Tripod L k}

theorem Carries.symm (a : g.Carries u u') : g.symm.Carries u' u := a
theorem Carries.trans (a : g.Carries u u') (b : f.Carries u' u'') : (g.trans f).Carries u u'' := fun c => ⟨_, a c, b c⟩
protected theorem Carries.total (a : g.Carries u u') (v : ℝ → L) (hv : ∀ c, Lies P (v c) := by legs) :
    g.Carries (total u v) (total u' v) := fun _ => g.iSup fun s => g.rel_inf_of_lies (a s) (hv _)
theorem Carries.isFlag (a : g.Carries u u') (top : g ⊤ ⊤) (h : IsFlag u) : IsFlag u' :=
  ⟨fun _ _ l => (g.le_iff (a _) (a _)).2 (h.anti l), fun l => (g.eq_iff (a _) top).2 (h.top l)⟩
theorem Carries.box_iff (d : g.Carries D D') (a : g.Carries u u') (top : g ⊤ ⊤) (v : ℝ → L)
    (hv : ∀ c, Lies P (v c) := by legs) : Box D' u' v ↔ Box D u v :=
  forall₂_congr fun _ _ => g.le_iff (d _) (g.sup (a _) (g.passive top _ (hv _)))
theorem Carries.homogeneous_iff (a : g.Carries D D') (b : g.Carries u u') (c : g Y Y') :
    Homogeneous D' u' Y' ↔ Homogeneous D u Y := forall_congr' fun t => g.le_iff c (g.sup (g.inf c (a t)) (g.inf c (b t)))

theorem IsIso.top (h : g.IsIso T T') : g ⊤ ⊤ := by simpa only [Graded.union] using g.iSup h.deg
theorem IsIso.ratio (h : g.IsIso T T') : g.ratio = T'.unit / T.unit := by
  have e : rank {j} _ = _ * rank {i} _ := g.excess_one (h.deg 1) g.bot
  rw [eq_div_iff T.unit_pos.ne']
  simpa [Graded.rank_deg, T.unit_pos.le, T'.unit_pos.le, g.ratio_pos.le] using congrArg ENNReal.toReal e.symm
theorem IsIso.symm (h : g.IsIso T T') : g.symm.IsIso T' T := ⟨h.deg, h.x, h.m⟩
theorem IsIso.trans (a : g.IsIso T T') (b : f.IsIso T' B) : (g.trans f).IsIso T B := ⟨a.deg.trans b.deg, a.x.trans b.x, a.m.trans b.m⟩
theorem IsIso.restrict (h : g.IsIso T T') (S : Set Λ) (hS : S ⊆ P := by legs) : (g.restrict S hS).IsIso T T' :=
  ⟨fun c => ⟨h.deg c, by legs⟩, fun c => ⟨h.x c, by legs⟩, fun c => ⟨h.m c, by legs⟩⟩

theorem IsIso.isGraph (h : g.IsIso T T') (d : T.IsGraph B D) (c : g.Carries D D') (hk : k ∈ P := by legs) : T'.IsGraph B D' where
  ne e := g.right_notMem (e ▸ hk)
  flag := c.isFlag h.top d.flag
  lies s := g.lies_of (c s) (d.lies s)
  homogeneous p := ((h.deg.total B.deg).homogeneous_iff (h.x.total B.x) (c _)).2 (d.homogeneous p)
  density {s} t p := by
    rw [rank, g.excess_eq (g.inf (c s) ((h.deg.total B.deg :) t)) g.bot {k}, ← rank, d.density t p,
      ← ENNReal.ofReal_mul g.ratio_pos.le, h.ratio, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ T.unit_pos.ne']
  box := (c.box_iff h.m h.top B.m).2 d.box

theorem IsIso.exists_graph (h : g.IsIso T T') (d : T.IsGraph B D) (hk : k ∈ P := by legs) :
    ∃ D', T'.IsGraph B D' ∧ g.Carries D D' :=
  have c : g.Carries D (T'.graph B) := d.eq_graph ▸ T.rel_graph B T' B g.iSup' g.iInf' (fun t => ⟨h.deg t, h.x t, h.m t⟩)
    fun _ => ⟨g.passive h.top _, g.passive h.top _, g.passive h.top _⟩
  ⟨_, h.isGraph d c hk, c⟩
theorem IsIso.carries (h : g.IsIso T T') (d : T.IsGraph B D) (d' : T'.IsGraph B D') (hk : k ∈ P := by legs) : g.Carries D D' :=
  have ⟨_, e, c⟩ := h.exists_graph d hk
  e.unique d' ▸ c
theorem IsIso.straight (h : g.IsIso T T') (d : T.Straight B D) (c : g.Carries D D') (hk : k ∈ P := by legs) : T'.Straight B D' :=
  fun s p => ((h.deg.total B.deg).homogeneous_iff (h.m.total B.m) (c s)).2 (d s p)

end GaussianFoundations.Lines.Corr
