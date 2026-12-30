import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.NearlyGenericPoints
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.GenericSequences

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Fibre Hodge.Form

variable {F : Lin} [Tensor F] [Complete F] {G : HaarGroup} [SmallTileData G] {P : Type} [MulAction G P] {S : Surface F G P} {v : S.Var}
  {A C X : F.Sub Unit} {ε : ℝ} {r : ℕ} {t t' : Finset (Question v)} {B : Fibre v.const} {Y : B.κ.Sub Unit}

inductive NearlyGenericIntersection (t : Finset (Question v)) (C : F.Sub Unit) (B : Fibre v.const) : ℕ → B.κ.Sub Unit → Prop
  | nil : NearlyGenericIntersection t C B 0 ⊤
  | cons {r : ℕ} {Y : B.κ.Sub Unit} (y : B.Rat) : NearlyGenericIntersection t C B r Y → Answers t y.type Y → NearlyGenericIntersection t C B (r + 1) (y.x C ⊓ Y)

protected theorem NearlyGenericIntersection.on {Z} (h : NearlyGenericIntersection t C B r Y) (o : On Z C) : On Z Y := by
  induction h with
  | nil => exact Class.top _
  | cons y _ _ h => exact Class.inf _ (y.x.on o) h

variable {α : Type} (u : Ultrafilter α) (D : α → F.Sub Unit)

variable (v C) in
structure Tends : Prop where
  const (y) : v.const (D y)
  sites : ∃ Z : Set Site, Z.Countable ∧ On Z C ∧ ∀ y, On Z (D y)
  tendsto {X : F.Sub Unit} : v.const X → Tendsto (fun y => rk (D y ⊓ X)) u (𝓝 (rk (C ⊓ X)))

variable (v C r) in
def Follows : Prop := ∀ X, v.const X → ∀ ε > 0, ∀ᶠ t in atTop, ∀ᶠ B in faithful v.const, ∀ Y, NearlyGenericIntersection t C B r Y →
  ∀ᶠ E in lists u r, |rk (B.c X ⊓ Y) - rk (X ⊓ meet ⊤ D E)| < ε

variable [IsRich F] {u D}

theorem Follows.step (h : Follows v C r u D) (d : Tends v C u D) (a : v.field A) (x : v.const X) (e : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ B in faithful v.const, ∀ Y, NearlyGenericIntersection t C B r Y → ∀ z : B.Pt, Answers t z.type Y →
      ∀ᶠ E in lists u r, |rk (z.x A ⊓ z.j (B.c X ⊓ Y)) - rk (A ⊓ (X ⊓ meet ⊤ D E))| < ε := by
  obtain ⟨Z, c, oC, oD⟩ := d.sites
  obtain ⟨Z', c', oX⟩ := exists_on X
  replace oX : On (Z ∪ Z') X := On.mono oX Set.subset_union_right
  obtain ⟨R, w, i⟩ := exists_imitates a (c.union c') (ε := ε / 4) (by positivity)
  have p := i.pos
  have k := i.const
  filter_upwards [i.new x oX, h (R ⊓ X) (by in_class) (w * (ε / 4)) (by positivity)] with t new h
  filter_upwards [h, (faithful_rk_inf k x).eventually_le_const (lt_add_of_pos_right _ (show 0 < w * (ε / 4) by positivity))] with B h keep Y f z q
  filter_upwards [h Y f] with E h
  have one := new B z Y (f.on (On.mono oC Set.subset_union_left)) q
  have two := i.old (Y := X ⊓ meet ⊤ D E) (Class.inf _ x (meet_mem (Class.top _) d.const E))
    (Class.inf _ oX (meet_mem (Class.top _) (fun y => On.mono (oD y) Set.subset_union_left) E))
  have m : v.const (R ⊓ X) := by in_class
  have three : |rk (B.c (R ⊓ X) ⊓ Y) - rk (B.c R ⊓ B.c X ⊓ Y)| ≤ w * (ε / 4) := by
    grw [abs_rk_sub_le, dist_inf_inf, dist_self, dist_of_le (le_inf (B.c.mono m k inf_le_left) (B.c.mono m x inf_le_right)), keep]
    simp [m]
  simp only [inf_assoc, abs_le, abs_lt] at *
  constructor <;> apply lt_of_mul_lt_mul_left _ p.le <;> linarith

theorem Tends.follows (d : Tends v C u D) (c : v.field C) (r) : Follows v C r u D := by
  induction r with
  | zero => exact fun X x ε e => .of_forall fun t => .of_forall fun B Y f => by cases f; simpa [x]
  | succ r h =>
    refine fun X x ε e => (h.step d c x e).mono fun t h => h.mono fun B h Y f => ?_
    obtain - | ⟨y, f, q⟩ := f
    refine eventually_lists_succ.2 ((h _ f y.toPt q).mono fun E h => ?_)
    simp only [meet_cons, inf_left_comm X, inf_left_comm (B.c X)]
    exact ((d.tendsto (Class.inf _ x (meet_mem (Class.top _) d.const E))).const_sub _).abs.eventually_lt_const h

theorem Tends.le_type (d : Tends v C u D) (c : v.field C) (a : v.field A) (x : v.const X) {b b' : ℝ} (l : b' < b)
    (h : ∀ᶠ E in lists u r, b ≤ exc (X ⊓ meet ⊤ D E) A) :
    ∀ᶠ t in atTop, ∀ᶠ B in faithful v.const, ∀ Y, NearlyGenericIntersection t C B r Y → ∀ z : B.Pt, Answers t z.type Y → b' ≤ z.type (A, B.c X ⊓ Y) := by
  have e := half_pos (sub_pos.2 l)
  filter_upwards [(d.follows c r).step d a x e, d.follows c r X x _ e] with t one two
  filter_upwards [one, two] with B one two Y f z q
  obtain ⟨E, h, one, two⟩ := (h.and ((one Y f z q).and (two Y f))).exists
  rw [inf_comm (z.x A), inf_comm A] at one
  simp only [Pt.type, excess_eq_rank_sub_rank_inf₂, abs_lt, z.j.rk_eq] at h one two ⊢
  linarith

theorem eventually_le_type (a : v.field A) (x : v.const X) {b : ℝ} (l : b < exc X A) :
    ∀ᶠ t : Finset (Question v) in atTop, ∀ᶠ B in faithful v.const, ∀ z : B.Pt, Answers t z.type ⊤ → b ≤ z.type (A, B.c X) := by
  have d : Tends v ⊤ (pure ()) fun _ => ⊤ := ⟨fun _ => Class.top _, ⟨∅, by simp⟩, fun _ => tendsto_const_nhds⟩
  exact (d.le_type (r := 0) (Class.top _) a x l (by simp)).mono fun t h => h.mono fun B h z q => by simpa using h _ .nil z q

end SteinbergRankThree.Gauss.Lists
