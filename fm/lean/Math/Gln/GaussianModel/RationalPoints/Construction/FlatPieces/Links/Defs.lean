import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Positions
import Gln.GaussianModel.RationalPoints.Construction.Family.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Lin.Sub Recording Fam GaussianFoundations.Flag
variable {k : Type} [Field k] {L : Lin} [World L] [Module k L.M] [Scalars k L]

theorem Setup.isFinite_map {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {F : Flag α}
    (h : F.IsFinite) (f : Flag.Map α β) : (F.map f).IsFinite := (Set.Finite.image f h).subset (Set.range_comp f F).le

def lineVector (u : M k) (a : Bool × Unit) : k := pen u (bif a.1 then 1 else 0)

variable (L) in
def lineAt (u : M k) : L.Sub (Bool × Unit) := scalarMap₂ (.of fun a (_ : Unit) => lineVector u a) ⊤

theorem mem_lineAt {u : M k} {x} : x ∈ lineAt L u ↔ ∃ y, x = fun a => lineVector u a • y := by
  simp only [lineAt, mem_scalarMap, act_eq]
  exact ⟨fun ⟨y, _, e⟩ => ⟨y (), by simp [← e]⟩, fun ⟨y, e⟩ => ⟨fun _ => y, by simp [e]⟩⟩

theorem rk_lineAt [Ground k] (u : M k) : rk (lineAt L u) = 1 := by
  rw [lineAt, rank_scalarMap_eq_of_injOn]; · simp
  refine fun x _ e => funext fun _ => ?_
  cases u using M.cases
  exacts [by simpa [act_eq, lineVector] using congrFun e (true, ()), by simpa [act_eq, lineVector] using congrFun e (false, ())]

theorem lineAt_mem (P : Class L) [P.HasScalars k] (u : M k) : P (lineAt L u) := by unfold lineAt; in_class

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.C.toClass.HasScalars k] {C : ℝ} {n N : ℕ} {b : WeightedConfiguration.Bond c.spectrum}

namespace Setup
variable (s : Setup b C n N)

variable (k) in
abbrev Pt : Type := Bool × Fin s.h.R → M k

@[simps line] def lines (p : s.Pt k) : Lines c s.h.R :=
  ⟨fun i j => lineAt L (p (false, i) - p (true, j)), fun _ _ => lineAt_mem c.C.toClass _, fun _ _ => lineAt_mem _ _⟩

variable (k) [Ground k] [Uncountable k] (π : Equiv.Perm (Fin s.h.R)) (r : Finset (Option (Fin N) × Fin s.h.R)) (ρ : Rec N s.h.R)

omit [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [Ground k] [Uncountable k] in
theorem surjective_sub (i j) : Function.Surjective fun p : s.Pt k => p (false, i) - p (true, j) := fun u => ⟨fun v => bif v.1 then 0 else u, by simp⟩

omit [Sheaves L] [Places L] in
theorem _root_.GaussianFoundations.Points.Construction.GaussianMixingBounds.isFamily_lineAt : IsFamily (lineAt L (k := k)) := by
  have one {u : M k} (z : u ≠ 0) : pen u 0 = 1 := by cases u using M.cases <;> simp_all
  refine ((IsFamily.const (⊤ : L.Sub Unit)).isFamily_scalarMap (A := fun u : M k => .of fun (a : Bool × Unit) _ => bif a.1 then pen u 1 / pen u 0 else 1) ?_).congr ?_ <;>
    filter_upwards [general_ne 0] with u z
  · rintro ⟨_ | _, _⟩ _
    exacts [.const _, regularAt_x z]
  · unfold lineAt; congr; ext ⟨_ | _, _⟩ <;> simp [lineVector, one z]

def line (i j : Fin s.h.R) : (Fam (s.Pt k) L).Sub (Bool × Unit) := of fun p => lineAt L (p (false, i) - p (true, j))

omit [c.C.toClass.HasScalars k] in
theorem fibre_line (i j) : ∀ᶠ p in general _, (s.line k i j).fibre p = lineAt L (p (false, i) - p (true, j)) :=
  fibre_of ((isFamily_lineAt k).comp (by fun_prop) (s.surjective_sub k i j))

def layout : Layout ((Fam (s.Pt k) L).Sub s.ι) (Option (Fin N)) s.h.R where
  H π := Fam.const _ ((s.h.H π).pow _)
  link
    | none, i, j => spread (.refl _) i j (s.line k i j)
    | some ℓ, i, j => Fam.const _ ((s.bond ℓ i j).pow _)

theorem fibre_H : ∀ᶠ p in general _, ((s.layout k).H π).fibre p = (s.fibre (s.lines p)).H π := fibre_const ..

theorem fibre_link : ∀ ℓ i j, ∀ᶠ p in general _, ((s.layout k).link ℓ i j).fibre p = (s.fibre (s.lines p)).link ℓ i j
  | some _, _, _ => fibre_const ..
  | none, i, j => by
    refine (fibre_inter _).mp ((Filter.eventually_all.2 fun u : s.ι => fibre_comap (s.line k i j)
      (.pull fun a => ((Function.update u.1 i a.1, Function.update u.2 j a.2) : s.ι))).mp ((s.fibre_line k i j).mono fun p a b e => e.trans ?_))
    exact congrArg _ (funext fun u => (b u).trans (by rw [a]; rfl))

theorem _root_.GaussianFoundations.Points.Construction.GaussianMixingBounds.fibre_finsetSup_eq {k X ι β : Type} [Field k] [Ground k] [Uncountable k] [Variety k X] [Finite ι] {L : Lin}
    [Ranked L] [Module k L.M] [Linear k L] (t : Finset β) {Y : β → (Fam X L).Sub ι} {F : X → β → L.Sub ι}
    (h : ∀ a, ∀ᶠ p in general X, (Y a).fibre p = F p a) : ∀ᶠ p in general X, (t.sup Y).fibre p = t.sup (F p) := by
  filter_upwards [fibre_finsetSup t Y, (Filter.eventually_all_finset t).2 fun a _ => h a] with p e h using e.trans (sup_congr rfl h)

theorem fibre_word : ∀ᶠ p in general _, ((s.layout k).word π r).fibre p = (s.fibre (s.lines p)).word π r :=
  (fibre_finsetInf ..).mp (((Filter.eventually_all_finset r).2 fun a _ => s.fibre_link k a.1 a.2 (π a.2)).mono fun _ h e => e.trans (inf_congr rfl h))

theorem fibre_rest : ∀ᶠ p in general _, ((s.layout k).rest π r).fibre p = (s.fibre (s.lines p)).rest π r :=
  fibre_finsetSup_eq _ fun _ => s.fibre_word ..

theorem fibre_upper : ∀ᶠ p in general _, ((s.layout k).upper ρ).fibre p = (s.fibre (s.lines p)).upper ρ := fibre_finsetSup_eq _ fun π => by
  filter_upwards [fibre_inf ((s.layout k).word π ρ.left) ((s.layout k).H π), s.fibre_word k π ρ.left, s.fibre_H k π] with p a b e
  rw [a, b, e]

theorem fibre_lower : ∀ᶠ p in general _, ((s.layout k).lower ρ).fibre p = (s.fibre (s.lines p)).lower ρ := fibre_finsetSup_eq _ fun π => by
  filter_upwards [fibre_inf ((s.layout k).rest π ρ.left) ((s.layout k).H π), s.fibre_rest k π ρ.left, s.fibre_H k π] with p a b e
  rw [a, b, e]

theorem fibre_below : ∀ᶠ p in general _, ((s.layout k).below ρ).fibre p = (s.fibre (s.lines p)).below ρ := fibre_finsetSup_eq _ (s.fibre_upper k)

theorem fibre_grade (Y) : ∀ᶠ p in general _, ((s.layout k).grade ρ Y).fibre p = (s.fibre (s.lines p)).grade ρ (Y.fibre p) := by
  filter_upwards [fibre_inf (Y ⊔ (s.layout k).below ρ) ((s.layout k).upper ρ), fibre_sup Y ((s.layout k).below ρ), s.fibre_below k ρ, s.fibre_upper k ρ]
    with p a b e f
  rw [Layout.grade, a, b, e, f]; rfl

theorem below_inf_upper : (s.layout k).below ρ ⊓ (s.layout k).upper ρ = (s.layout k).lower ρ := Fam.eq_iff.2 <| by
  filter_upwards [fibre_inf ((s.layout k).below ρ) ((s.layout k).upper ρ), s.fibre_below k ρ, s.fibre_upper k ρ, s.fibre_lower k ρ] with p a b e f
  rw [a, b, e, f, Fibre.below_inf_upper]

theorem sup_upper : univ.sup (s.layout k).upper = ⊤ := Fam.eq_iff.2 <| by
  filter_upwards [fibre_finsetSup_eq univ (s.fibre_upper k), fibre_top (s.Pt k) s.ι L] with p a b
  rw [a, b, Fibre.sup_upper]

abbrev Graded := Between ((s.layout k).lower ρ) ((s.layout k).upper ρ)

variable {k s ρ} in
theorem rk_eq (Y : s.Graded k ρ) : rk Y = rk Y.1 - rk ((s.layout k).lower ρ) := by rw [Between.rk_def, inf_eq_left.2 (Layout.lower_le_upper ..)]

def gr : Flag.Map ((Fam (s.Pt k) L).Sub s.ι) (s.Graded k ρ) :=
  let D := s.layout k
  .ofQuot (fun X => ⟨D.grade ρ X, inf_le_inf_right _ (le_sup_of_le_right (s.below_inf_upper k ρ ▸ inf_le_left)), inf_le_right⟩)
    (fun _ _ l => inf_le_inf_right _ (sup_le_sup_right l _)) (Between.ext (by simp [Layout.grade, D])) (D.below ρ) (D.below ρ ⊔ D.upper ρ) one_pos fun X => by
      have := rk_sup_add_inf (X ⊔ D.below ρ) (D.upper ρ)
      rw [sup_assoc] at this; rw [rk_eq]; simp only [Layout.grade, ← below_inf_upper]
      linarith [rk_sup_add_inf X (D.below ρ), rk_sup_add_inf X (D.below ρ ⊔ D.upper ρ), rk_sup_add_inf (D.below ρ) (D.upper ρ)]

@[simp] theorem val_gr (X) : (s.gr k ρ X).1 = (s.layout k).grade ρ X := rfl

theorem grades : Grades univ (fun _ => 1) (s.gr k) :=
  ⟨by simp, fun X => by simp only [rk_eq, val_gr, one_mul]; simp only [← below_inf_upper]; exact sum_rk_partial (s.sup_upper k) X⟩

def F₁ : Flag (s.Graded k ρ) := ((s.h.F.map (powMap s.ι)).map (.ofEmb (Fam.const (s.Pt k)))).map (s.gr k ρ)

theorem val_F₁ (u) : (s.F₁ k ρ u).1 = (s.layout k).grade ρ (Fam.const _ ((s.h.F u).pow s.ι)) := rfl

theorem isFinite_F₁ : (s.F₁ k ρ).IsFinite :=
  isFinite_map (isFinite_map (isFinite_map s.h.finite _) _) _

theorem levels_F₁ : (s.F₁ k ρ).LawSupportedIn (.Icc 0 1) := ((s.h.levels.map _).map _).map _

theorem fibre_F₁ : ∀ᶠ p in general _, ∀ u, (s.F₁ k ρ u).1.fibre p = ((s.fibre (s.lines p)).F₁ ρ u).1 := by
  filter_upwards [(Filter.eventually_all_finite s.h.finite).2 fun X _ =>
    (s.fibre_grade k ρ (Fam.const _ (X.pow s.ι))).and (fibre_const (s.Pt k) (X.pow s.ι))] with p h u
  rw [val_F₁, (h _ ⟨u, rfl⟩).1, (h _ ⟨u, rfl⟩).2]; rfl

end Setup
end GaussianFoundations.Points.Construction.GaussianMixingBounds
