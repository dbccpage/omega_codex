import Gln.GaussianModel.Foundations.Lines.Points.BasedLine

noncomputable section
namespace GaussianFoundations.Lines.Line
open Points
variable {N L ι : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' r'' : N} {A : Line L r} {A' : Line L r'} {A'' : Line L r''}
  {k l : Fin 8} {P : Set (N × Fin 8)} {D : ℝ → L} {Y : L} {c u v w : ℝ}

theorem hasGraph_of (d : (A.tripod k).IsGraph (A'.tripod l) D) : A.HasGraph A' := fun h =>
  ((Matches.of d ((1 : A.Point).uniform k) ((1 : A'.Point).uniform l) d.box).move _ _ (by simp [h])).hasGraph

namespace HasGraph
protected theorem refl (A : Line L r) : A.HasGraph A := fun h => ⟨_, A.isGraph h⟩
protected theorem symm (h : A.HasGraph A') : A'.HasGraph A := fun n => (h n.symm).imp fun _ => .symm

theorem graph (h : A.HasGraph A') (k l : Fin 8) (ne : (r, k) ≠ (r', l) := by legs) : (A.tripod k).HasGraph (A'.tripod l) := by
  obtain ⟨D, d⟩ := @h 0 1 (by decide)
  exact ((Matches.of d ((1 : A.Point).uniform _) ((1 : A'.Point).uniform _) d.box).move _ _ ne).hasGraph

theorem exists_iso (h : A.HasGraph A') (k l P) (ne : (r, k) ≠ (r', l) := by legs) (hk : (r, k) ∉ P := by legs)
    (hl : (r', l) ∉ P := by legs) : ∃ g : Corr L (r, k) (r', l) P, g.IsIso (A.tripod k) (A'.tripod l) := by
  obtain ⟨m, mk, ml, -⟩ := exists_column k l l
  exact Corr.exists_iso P (h mk.symm) ⟨_, A'.isGraph ml.symm⟩ ne hk hl

protected theorem trans (h : A.HasGraph A') (h' : A'.HasGraph A'') : A.HasGraph A'' := by
  obtain ⟨g, hg⟩ := exists_iso h 0 1 {(r'', 2)}
  obtain ⟨D, d⟩ := @h' 1 2 (by decide)
  obtain ⟨D, d, -⟩ := hg.symm.exists_graph d
  exact hasGraph_of d

theorem exists_matches (h : A.HasGraph A') (a : A.Point) : ∃ b : A'.Point, ∀ k l, (r, k) ≠ (r', l) →
    Matches (A.tripod k) (A'.tripod l) (a.step k) (b.step l) := by
  obtain ⟨g, hg⟩ := exists_iso h 0 1 {(r, 2)}
  obtain ⟨p, hp⟩ := (a.matching (k := 0) (l := 2) (by decide)).exists_image hg rfl
  obtain ⟨b, rfl, -⟩ := (hp.trans (hp.swap 1 0 (by simp) (by simp) (Equiv.swap_apply_left _ _)) ⟨_, A'.isGraph (by decide)⟩).exists_point
  exact ⟨b, hp.symm.move⟩

theorem choose_choose (h : A.HasGraph A') (a : A.Point) : (exists_matches (HasGraph.symm h) (exists_matches h a).choose).choose = a :=
  Point.step_injective 0 (((exists_matches (HasGraph.symm h) _).choose_spec 1 0 (by simp)).symm.unique
    ((exists_matches h a).choose_spec 0 1 (by simp)))

@[irreducible] def equiv (h : A.HasGraph A') : A.Point ≃ A'.Point :=
  ⟨fun a => (exists_matches h a).choose, fun a => (exists_matches (HasGraph.symm h) a).choose, choose_choose h,
    choose_choose (HasGraph.symm h)⟩

theorem matching (h : A.HasGraph A') (a : A.Point) (ne : (r, k) ≠ (r', l)) :
    Matches (A.tripod k) (A'.tripod l) (a.step k) ((equiv h a).step l) := by
  unfold equiv; exact (exists_matches h a).choose_spec k l ne

theorem equiv_eq (h : A.HasGraph A') {a : A.Point} {b : A'.Point} (m : Matches (A.tripod k) (A'.tripod l) (a.step k) (b.step l)) :
    equiv h a = b :=
  Point.step_injective l ((matching h a m.isGraph.ne).symm.unique m.symm)

theorem box_iff (h : A.HasGraph A') (d : (A.tripod k).IsGraph (A'.tripod l) D) {a : A.Point} {b : A'.Point} :
    Box D (a.step k) (b.step l) ↔ equiv h a = b :=
  ⟨fun box => equiv_eq h (.of d (a.uniform k) (b.uniform l) box), fun e => e ▸ (matching h a d.ne).box_of d⟩

@[simp] theorem equiv_zero (h : A.HasGraph A') : equiv h 0 = 0 := (@h 0 1 (by decide)).elim fun _ d => (box_iff h d).1 d.box_x
@[simp] theorem equiv_one (h : A.HasGraph A') : equiv h 1 = 1 := (@h 0 1 (by decide)).elim fun _ d => (box_iff h d).1 d.box
@[simp] theorem equiv_refl (h : A.HasGraph A) (a) : equiv h a = a := equiv_eq h (a.matching (k := 0) (l := 1) (by decide))

theorem equiv_symm (h : A.HasGraph A') : equiv (HasGraph.symm h) = (equiv h).symm := by unfold equiv; rfl

theorem equiv_trans (h : A.HasGraph A') (h' : A'.HasGraph A'') (a) : equiv (HasGraph.trans h h') a = equiv h' (equiv h a) :=
  equiv_eq (k := 0) (l := 2) _
    ((matching (l := 1) h a (by simp)).trans (matching h' _ (by simp)).symm (HasGraph.trans h h' (by decide)))

end HasGraph

structure Acts (g : Corr L (r, k) (r', l) P) (φ : A.Point → A'.Point) : Prop where
  deg : g.Carries (A.tripod k).deg (A'.tripod l).deg
  step (a : A.Point) : g.Carries (a.step k) ((φ a).step l)

namespace Acts
variable {g : Corr L (r, k) (r', l) P} {φ : A.Point → A'.Point} (h : Acts g φ)
include h

theorem top : g ⊤ ⊤ := by simpa only [(Point.flag _ _).top le_rfl] using h.step 0 0

theorem ratio : g.ratio = A'.unit / A.unit := by
  have := g.excess_one h.top (h.step 0 1) lies_top (Point.lies _ _ _)
  rw [Point.corank _ _ zero_le_one, Point.corank _ _ zero_le_one, ← ENNReal.ofReal_mul g.ratio_pos.le, mul_one, mul_one,
    ENNReal.ofReal_eq_ofReal_iff A'.unit_pos.le (mul_pos g.ratio_pos A.unit_pos).le] at this
  exact eq_div_of_mul_eq A.unit_pos.ne' this.symm

theorem trans {m} {f : Corr L (r', l) (r'', m) P} {ψ : A'.Point → A''.Point} (h' : Acts f ψ) : Acts (g.trans f) fun a => ψ (φ a) :=
  ⟨h.deg.trans h'.deg, fun a => (h.step a).trans (h'.step _)⟩

theorem isIso {a b a' b'} (n : a ≠ b) (n' : a' ≠ b') (ha : φ a = a') (hb : φ b = b') :
    g.IsIso ((A.about a b n).tripod k) ((A'.about a' b' n').tripod l) := by
  subst ha hb; exact ⟨h.deg, h.step a, h.step b⟩

end Acts

theorem HasGraph.exists_acts (h : A.HasGraph A') (k l P) (ne : (r, k) ≠ (r', l) := by legs) (hk : (r, k) ∉ P := by legs)
    (hl : (r', l) ∉ P := by legs) : ∃ g : Corr L (r, k) (r', l) P, Acts g (equiv h) := by
  obtain ⟨m, mk, ml, -⟩ := exists_column k l l
  obtain ⟨g, hg⟩ := exists_iso h k l (insert (r, m) P)
  refine ⟨g.restrict P, (hg.restrict P).deg, fun a c => ⟨?_, by legs⟩⟩
  exact (a.matching mk.symm).carries (matching h a (by simp [ml])).symm hg (by simp) c

theorem homogeneous_of_box (d : (A.tripod k).IsGraph (A'.tripod l) D) {a : A.Point} {a' : A'.Point}
    (ha : Box D (a.step k) (a'.step l)) (hc : 0 < c) :
    Homogeneous (total (A.tripod k).deg (A'.tripod l).deg) (total (a.step k) (a'.step l)) (D c) := by
  obtain ⟨m, mk, ml, -⟩ := exists_column k l l
  have := d.ne
  obtain ⟨g, hg⟩ := HasGraph.exists_acts (hasGraph_of d.symm) m k {(r', l)}
  have iso : g.IsIso (A'.tripod m) (A.tripod k) := hg.isIso zero_ne_one zero_ne_one (by simp) (by simp)
  rw [← (HasGraph.box_iff (hasGraph_of d.symm) d.symm).1 (box_symm ha)]
  exact ((hg.deg.total _).homogeneous_iff ((hg.step a').total _) (iso.carries (A'.isGraph ml) d rfl c)).2 (a'.homogeneous ml hc)

theorem straight_of (d : (A.tripod k).IsGraph (A'.tripod l) D) : (A.tripod k).Straight (A'.tripod l) D := fun _ =>
  homogeneous_of_box (a := 1) (a' := 1) d d.box

theorem isGraph_about (d : (A.tripod k).IsGraph (A'.tripod l) D) {a b : A.Point} {a' b' : A'.Point} (h : a ≠ b) (h' : a' ≠ b')
    (ha : Box D (a.step k) (a'.step l)) (hb : Box D (b.step k) (b'.step l)) :
    ((A.about a b h).tripod k).IsGraph ((A'.about a' b' h').tripod l) D :=
  { d with homogeneous := homogeneous_of_box d ha, box := hb }

def IsInduced (e : A.Point ≃ A'.Point) : Prop := ∀ ⦃a b a' b'⦄ (h : a ≠ b) (h' : a' ≠ b'), e a = a' → e b = b' → ∀ {k l}, k ≠ l →
  ∀ z, Matches ((A.about a b h).tripod k) ((A'.about a' b' h').tripod l) (z.step k) ((e z).step l)

theorem HasGraph.isInduced (h : A.HasGraph A') : IsInduced (equiv h) := fun _ _ _ _ n n' ha hb k l ne z => by
  obtain ⟨D, d⟩ := h ne
  exact .of (isGraph_about d n n' ((box_iff h d).2 ha) ((box_iff h d).2 hb)) (z.uniform k) ((equiv h z).uniform l) ((box_iff h d).2 rfl)

theorem isInduced_about {a b : A.Point} (h : a ≠ b) : IsInduced (A.aboutEquiv a b h) := by
  rintro y y' _ _ n _ rfl rfl k l ne z
  exact (A.aboutEquiv y y' n z).matching ne

namespace IsInduced
variable {e : A.Point ≃ A'.Point} {f : A'.Point ≃ A''.Point}

theorem symm (h : IsInduced e) : IsInduced e.symm := fun _ _ _ _ n n' ha hb k l ne z => by
  simpa using (h n' n (by simp [← ha]) (by simp [← hb]) ne.symm (e.symm z)).symm

theorem trans (h : IsInduced e) (h' : IsInduced f) : IsInduced (e.trans f) := fun _ _ _ _ n n' ha hb k l ne z => by
  obtain ⟨m, mk, ml, -⟩ := exists_column k l l
  have h₁ := h n (e.injective.ne n) rfl rfl mk.symm z
  have h₂ := h' (e.injective.ne n) n' ha hb ml (e z)
  exact h₁.trans h₂.symm (HasGraph.trans (hasGraph_of h₁.isGraph) (hasGraph_of h₂.isGraph) ne)

theorem exists_graph (h : IsInduced e) (ne : k ≠ l) : ∃ D, (∀ z, Box D (z.step k) ((e z).step l)) ∧
    ∀ {a b a' b'} (n : a ≠ b) (n' : a' ≠ b'), e a = a' → e b = b' → ((A.about a b n).tripod k).IsGraph ((A'.about a' b' n').tripod l) D := by
  have n₀ := e.injective.ne zero_ne_one
  have m := h zero_ne_one n₀ rfl rfl ne
  refine ⟨_, fun z => (m z).box, ?_⟩
  rintro a b _ _ n n' rfl rfl
  exact isGraph_about (A := A) (m 0).isGraph n ((A'.aboutEquiv _ _ n₀).injective.ne n') (m a).box (m b).box

theorem ext {f : A.Point ≃ A'.Point} (h : IsInduced e) (h' : IsInduced f) {a b} (n : a ≠ b) (ha : e a = f a) (hb : e b = f b) : e = f :=
  Equiv.ext fun z => Point.step_injective 1
    ((h n (f.injective.ne n) ha hb (k := 0) (by decide) z).symm.unique (h' n _ rfl rfl (by decide) z).symm)

end IsInduced
end GaussianFoundations.Lines.Line
