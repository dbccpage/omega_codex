import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.RankSpecialisation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.ElementaryDivisors

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {F : Lin} [Tensor F] {k : SubField F} {P : Type} {S : P → Set Site}

variable (k S) in
structure Marked where
  T : Set Site
  (N A : F.Sub Unit)
  I : FibrewiseSubspaceMap k P
  countable : T.Countable
  on_N : On T N
  on_A : On T A
  const : k N
  pos : 0 < exc N A
  poly : Poly S T I

namespace Marked
variable (X Y : Marked k S) (Z : systems k) (g : Equiv.Perm Site)

def sys : systems k := ⟨Maass.sys X.N X.A, Sys.over_sys.2 ⟨X.const, trivial, X.pos⟩⟩

def whole : Marked k S :=
  have h := (Sys.exists_sites Z.1.source Z.1.kernel).choose_spec
  ⟨_, Z.1.source, Z.1.kernel, fun B _ => B.c Z.1.source, h.1, h.2.1, h.2.2, Z.2.1, Z.2.3, .const Z.2.1 h.2.1⟩

def move : Marked k S := ⟨g '' X.T, perm g X.N, perm g X.A, fun B y => perm g (X.I B y), X.countable.image g, On.image X.on_N g, On.image X.on_A g,
  k.perm_mem g X.const, by simpa using X.pos, X.poly.move g⟩

theorem exists_off : ∃ g, Disjoint X.T (Y.move g).T := (exists_perm_disjoint Set.countable_empty Y.countable X.countable (by simp)).imp fun _ h => h.2

def off : Marked k S := Y.move (X.exists_off Y).choose

theorem off_subset : (X.off Y).T ⊆ X.Tᶜ := (X.exists_off Y).choose_spec.subset_compl_left

theorem off_N : On X.Tᶜ (X.off Y).N := On.mono (on_N _) (X.off_subset Y)

theorem off_A : On X.Tᶜ (X.off Y).A := On.mono (on_A _) (X.off_subset Y)

def mul : Marked k S :=
  ⟨X.T ∪ (X.off Y).T, X.N ⊓ (X.off Y).N, X.A ⊔ (X.off Y).A, X.I ⊓ (X.off Y).I, X.countable.union (countable _),
    Class.inf _ (On.inl X.on_N) (On.inr (on_N _)), Class.sup _ (On.inl X.on_A) (On.inr (on_A _)), k.inf X.const (const _),
    (mul_pos X.pos (pos _)).trans_eq (excess_inf_sup_of_on_compl₂ X.on_N X.on_A (X.off_N Y) (X.off_A Y)).symm, .inf X.poly (poly _) (X.exists_off Y).choose_spec le_rfl⟩

theorem sys_mul : (X.mul Y).sys = X.sys * Y.sys :=
  Subtype.ext <| (Maass.sys_mul X.on_N X.on_A (X.off_N Y) (X.off_A Y)).symm.trans (congrArg _ (sys_perm ..))

theorem sys_whole : (whole Z : Marked k S).sys = Z := Subtype.ext Z.1.sys_source

theorem exists_marked_source_kernel : ∃ Y : Marked k S, (Y.N = Z.1.source ∧ Y.A = Z.1.kernel) ∧ ((∃ M g, Y = (X.mul (whole M)).move g) ∨ ¬X.sys ∣ Z ∧ Y = whole Z) := by
  obtain ⟨M, e⟩ | n := em (X.sys ∣ Z)
  · rw [← sys_whole (S := S) M, ← sys_mul] at e
    obtain ⟨g, h⟩ := sys_eq_iff.1 (Z.1.sys_source.trans congr($(e).1)).symm
    exact ⟨(X.mul (whole M)).move g, h, .inl ⟨M, g, rfl⟩⟩
  · exact ⟨whole Z, ⟨rfl, rfl⟩, .inr ⟨n, rfl⟩⟩

def adaptedMarked : Marked k S := (X.exists_marked_source_kernel Z).choose

@[simp] theorem fit_N_eq_source : (X.adaptedMarked Z).N = Z.1.source := (X.exists_marked_source_kernel Z).choose_spec.1.1

@[simp] theorem fit_A_eq_kernel : (X.adaptedMarked Z).A = Z.1.kernel := (X.exists_marked_source_kernel Z).choose_spec.1.2

variable {X Z} in
theorem adaptedMarked_eq_of_dvd (d : X.sys ∣ Z) : ∃ M g, X.adaptedMarked Z = (X.mul (whole M)).move g := (X.exists_marked_source_kernel Z).choose_spec.2.resolve_right fun h => h.1 d

open Classical in
def common : systems k := if X.sys ∣ Z ∧ Y.sys ∣ Z then Z else X.sys * Y.sys

theorem dvd_common : X.sys ∣ X.common Y Z ∧ Y.sys ∣ X.common Y Z := by unfold common; split_ifs <;> simp [*]

def join : Marked k S :=
  let U := X.adaptedMarked (X.common Y Z); let V := Y.adaptedMarked (X.common Y Z)
  ⟨U.T ∪ V.T, U.N, U.A, U.I ⊔ V.I, U.countable.union V.countable, On.inl U.on_N, On.inl U.on_A, U.const, U.pos,
    .sup (U.poly.mono Set.subset_union_left) (V.poly.mono Set.subset_union_right)⟩

variable {X Y Z} in
theorem sys_join (x : X.sys ∣ Z) (y : Y.sys ∣ Z) : (X.join Y Z).sys = Z :=
  Subtype.ext (by simp [sys, join, show X.common Y Z = Z by simp [common, x, y]])

variable {B : Fibre k} (y : P → B.κ.Sub Unit) (w : B.Arc)

def Inside : Prop := X.I B y ≤ B.c X.N

def law : ℝ → ℝ := w.cdf X.N X.A (X.I B y)

theorem inside_whole : (whole Z : Marked k S).Inside y := le_rfl

theorem law_move : (X.move g).law y w = X.law y w := w.cdf_perm g

variable {X Y Z y w} {s t : ℝ}

theorem Inside.move (x : X.Inside y) : (X.move g).Inside y := ((perm g).mono x).trans (B.c.map_perm g X.const).ge

theorem Inside.mul (x : X.Inside y) (z : Y.Inside y) : (X.mul Y).Inside y :=
  (inf_le_inf x (z.move _)).trans (B.c.map_inf_of_indep X.const (const _) ⟨_, X.on_N, X.off_N Y⟩).ge

theorem Inside.adaptedMarked_inside (x : X.Inside y) (Z) : (X.adaptedMarked Z).Inside y := by
  obtain ⟨M, g, e⟩ | ⟨-, e⟩ := (X.exists_marked_source_kernel Z).choose_spec.2 <;> rw [Marked.adaptedMarked, e]
  exacts [(x.mul (inside_whole M y)).move g, inside_whole Z y]

theorem Inside.le (x : X.Inside y) (Z : systems k) : (X.adaptedMarked Z).I B y ≤ B.c Z.1.source := X.fit_N_eq_source Z ▸ x.adaptedMarked_inside Z

theorem Inside.join (x : X.Inside y) (z : Y.Inside y) : (X.join Y Z).Inside y := sup_le (x.adaptedMarked_inside _) ((z.le _).trans (by simp [Marked.join]))

variable (o : ∀ p, On (S p) (y p)) (x : X.Inside y)
include o x

theorem cdf_fit_eq_law (d : X.sys ∣ Z) : w.cdf Z.1.source Z.1.kernel ((X.adaptedMarked Z).I B y) = X.law y w := by
  obtain ⟨M, g, e⟩ := adaptedMarked_eq_of_dvd d
  rw [← X.fit_N_eq_source Z, ← X.fit_A_eq_kernel Z, ← law, e, law_move]
  refine .trans ?_ (w.cdf_multiple X.const x (const _) X.on_N X.on_A (X.poly.on o) (X.off_N (whole M)) (X.off_A (whole M)) (pos _))
  exact congrArg (fun J => w.cdf _ _ (X.I B y ⊓ J)) (B.c.map_perm _ M.2.1).symm

variable (z : Y.Inside y)
include z

theorem law_mul : (X.mul Y).law y w (s + t) ∈ Set.Icc (X.law y w s + Y.law y w t - 1) (X.law y w s + Y.law y w t) := by
  have i := On.mono ((poly _).on o) (X.off_subset Y)
  rw [← Y.law_move (X.exists_off Y).choose]
  exact ⟨w.le_cdf_mul X.const x (const _) X.on_N X.on_A (X.poly.on o) (X.off_N Y) (X.off_A Y) (z.move _) i,
    w.cdf_mul_le X.const x (const _) X.on_N X.on_A (X.poly.on o) (X.off_N Y) (X.off_A Y) (z.move _) i⟩

theorem law_join : (X.join Y Z).law y w t ∈ Set.Icc (max (X.law y w t) (Y.law y w t)) (X.law y w t + Y.law y w t) := by
  rw [← cdf_fit_eq_law o x (X.dvd_common Y Z).1, ← cdf_fit_eq_law o z (X.dvd_common Y Z).2]
  simp only [law, join, fit_N_eq_source, fit_A_eq_kernel]
  exact ⟨max_le (w.cdf_mono le_sup_left le_rfl) (w.cdf_mono le_sup_right le_rfl), w.cdf_sup_le (X.common Y Z).2.1 (x.le _) (z.le _)⟩

end Marked
end SteinbergRankThree.Gauss
