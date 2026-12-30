import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Frame
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Defs
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Refinement

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Product

theorem Fills.fibre_prod {J M N α β : Type*} {π : J → M} {m} {i : N} {lo hi : {j // π j = m} → α} {A B} (h : Fills lo hi A B) (f : α → β)
    {lo' hi' : {j : J × N // (π j.1, j.2) = (m, i)} → β} (e : ∀ j (e : π j = m) e', lo' ⟨(j, i), e'⟩ = f (lo ⟨j, e⟩) ∧ hi' ⟨(j, i), e'⟩ = f (hi ⟨j, e⟩)) :
    Fills lo' hi' (f A) (f B) :=
  (h.map f).congr ⟨fun j => ⟨(j, i), congrArg (·, i) j.2⟩, fun j => ⟨j.1.1, congrArg (·.1) j.2⟩, fun _ => rfl,
    fun j => Subtype.ext (Prod.ext rfl (congrArg (·.2) j.2).symm)⟩ (fun j => (e j j.2 _).1) fun j => (e j j.2 _).2

namespace Stages
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U U₁ U₂ I ι : Type} [Finite ι]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] {W₂ : Stages c U₂ I}

variable (U U₁) in
structure Cofactor (W₂ : Stages c U₂ I) where
  frame : W₂.Frame
  f₁ : ShiftEquivariantMap U U₁
  f₂ : ShiftEquivariantMap U U₂
  (first sites : Set Site)
  countable : sites.Countable
  disjoint : Disjoint first W₂.sites
  left : first ⊆ sites
  right : W₂.sites ⊆ sites

variable {W₀ W W' : Stages c U₁ I}

abbrev Within (W : Stages c U₁ I) (V : ∀ n, (W n).J → Piece c U₁) : Prop :=
  ∀ n j x, Inside (W n j).vars ((W n j).probe x) W.sites (V n j).lo (W n j).lo (W n j).hi (V n j).hi

@[reducible] def Degeneration.wholeSheaves (D : Degeneration W₀ W) : Stages c U₁ I :=
  ⟨fun n => ⟨D.M n, D.V n, 0, fun _ => le_rfl⟩, W.sites, W.countable, D.subset, D.on_lo, D.on_hi⟩

namespace Cofactor
variable (M : W₂.Cofactor U U₁)

section
variable (W) (e : W.sites = M.first)

@[reducible] def plain : Stages c U I :=
  have l := Set.union_subset (e.trans_subset M.left) M.right
  let P := prod M.f₁ M.f₂ W W₂ (e ▸ M.disjoint)
  ⟨P.stage, M.sites, M.countable, fun n j => (P.subset n j).trans l, fun n j => On.mono (P.on_lo n j) l, fun n j => On.mono (P.on_hi n j) l⟩

@[reducible] def toProd : (M.plain W e).Prod W W₂ M.f₁ M.f₂ :=
  { Stages.toProd M.f₁ M.f₂ W W₂ (e ▸ M.disjoint) with fst _ := (·.1), snd _ := (·.2), left := e.trans_subset M.left, right := M.right }

theorem isPlain : (M.toProd W e).Plain := fun _ _ => rfl

end

abbrev lex (e : W.sites = M.first) (φ : W.Frame) : Stages c U I := ((M.isPlain W e).frame φ M.frame).stages

def times (V : Piece c U₁) {n} (i : (W₂ n).J) : L.Sub Unit → L.Sub Unit := cell V.lo V.hi (M.frame.lo n i) (M.frame.hi n i) (M.frame.top n i)

variable {V : Piece c U₁} {n : I} {i : (W₂ n).J} {X Y : L.Sub Unit}

theorem times_mono (l : X ≤ Y) : M.times V i X ≤ M.times V i Y := sup_le_sup_right (inf_le_inf_right _ l) _

theorem times_sup (x : On M.first X) (y : On M.first Y) : M.times V i (X ⊔ Y) = M.times V i X ⊔ M.times V i Y := by
  have o := (M.frame.inside n i 0).on_hi
  rw [times, cell, (On.indep x o M.disjoint).sup_inf (On.indep y o M.disjoint), sup_sup_distrib_right]; rfl

variable (e : W.sites = M.first) (D : Degeneration W₀ W) (a₀ : W₀.Within fun n j => D.V n (D.over₀ n j)) (a : W.Within fun n j => D.V n (D.over₁ n j))

include a₀ in
theorem _root_.GaussianFoundations.Points.Construction.Flat.Stages.Degeneration.inside_part (n j x) :
    let V := D.V n (D.over₀ n j); Inside (W₀ n j).vars ((W₀ n j).probe x) W₀.sites V.lo V.lo (D.part n j) V.hi := by
  have f := D.fin_part n j
  refine { a₀ n j x with inner := ?_, bot_le := le_rfl, le_top := by simpa using f.le_top, on_lo := (a₀ n j x).on_bot, on_hi := D.sites ▸ D.on_part n j }
  rw [D.vars₀, D.probe_over_base]; exact (Piece.fin_lo _).isSubbundlePair_of_fin f (by simpa using f.bot_le) x

@[reducible] def degeneration : Degeneration (M.lex (D.sites.trans e) (W₀.frame _ _ a₀)) (M.lex e (W.frame _ _ a)) :=
  let V := M.lex (W := D.wholeSheaves) e (D.wholeSheaves.frame _ _ D.wholeSheaves.inside)
  let p := M.toProd W₀ (D.sites.trans e)
  have joins (n j x) := (p.piece n j).joins (W₀.lies ..) (p.lies ..) x
  have part (n j x) := (D.inside_part a₀ ..).prod (M.frame.inside ..) (joins n j x) p.disjoint.subset_compl_left p.left p.right
  have new (n j x) := ((D.inside_part a₀ ..).slopes (M.frame.inside ..) (joins n j x) p.disjoint.subset_compl_left).2
  have old (n j x) := ((a₀ ..).slopes (M.frame.inside ..) (joins n j x) p.disjoint.subset_compl_left).2
  have rank (n j) : rk (D.part n j) - rk (D.V n (D.over₀ n j)).lo = rk (W₀ n j).hi - rk (W₀ n j).lo := by
    rw [← D.part_inf, ← D.part_sup]; linarith [rk_sup_add_inf (D.part n j) (W₀ n j).lo]
  have sup (n) (j : (W₀ n).J × (W₂ n).J) : let t := M.times (D.V n (D.over₀ n j.1)) j.2; t (D.part n j.1) ⊔ t (W₀ n j.1).lo = t (W₀ n j.1).hi := by
    rw [← D.part_sup]; exact (M.times_sup (e ▸ D.on_part ..) (D.sites.trans e ▸ W₀.on_lo ..)).symm
  { M n := D.M n × (W₂ n).J
    V n := V n
    weight n m := D.weight n m.1 * (W₂ n).weight m.2
    over₀ n j := (D.over₀ n j.1, j.2)
    over₁ n j := (D.over₁ n j.1, j.2)
    part n j := M.times (D.V n (D.over₀ n j.1)) j.2 (D.part n j.1)
    sites := rfl
    subset := V.subset
    on_lo := V.on_lo
    on_hi := V.on_hi
    on_part n j := (part n j 0).on_hi
    vars₀ n j := by simp only [D.vars₀]; rfl
    vars n j := by simp only [D.vars]; rfl
    probe_over_base n j := congr(Vars.keep $(D.vars₀ n j.1) |>.comp (ShiftEquivariantMap.comp $(D.probe_over_base n j.1) M.f₁) |> (· + _))
    probe n j := congr(Vars.keep $(D.vars n j.1) |>.comp (ShiftEquivariantMap.comp $(D.probe n j.1) M.f₁) |> (· + _))
    weight₀ n j := congrArg (· * _) (D.weight₀ n j.1)
    weight_eq n j := congrArg (· * _) (D.weight_eq n j.1)
    fin_part n j := by
      have f (x) : (V n (D.over₀ n j.1, j.2)).vars.Fin ((V n (D.over₀ n j.1, j.2)).probe x) (M.times (D.V n (D.over₀ n j.1)) j.2 (D.part n j.1)) := by
        have := (part n j x).inner.right
        simp only [p, D.vars₀, D.probe_over_base] at this; exact this
      exact ⟨⟨(f 0).1, (pow_unit _).trans_le (M.times_mono (D.inside_part a₀ n j.1 0).inner.le),
        (M.times_mono (D.inside_part a₀ n j.1 0).le_top).trans (pow_unit _).ge⟩, f⟩
    part_inf n j := by
      refine (eq_of_le_of_rk_le (le_inf (M.times_mono (D.inside_part a₀ n j.1 0).inner.le) (M.times_mono (a₀ n j.1 0).bot_le)) ?_).symm
      let t := M.times (D.V n (D.over₀ n j.1)) j.2
      have r : rk (t (D.part n j.1)) - rk (t (D.V n (D.over₀ n j.1)).lo) = rk (t (W₀ n j.1).hi) - rk (t (W₀ n j.1).lo) :=
        (new n j 0).1.trans ((congrArg (· * _) (rank ..)).trans (old n j 0).1.symm)
      have s := rk_sup_add_inf (t (D.part n j.1)) (t (W₀ n j.1).lo)
      rw [sup n j] at s; linarith
    part_sup := sup
    part_deg n j x := (old n j x).2.trans_le <| le_trans (add_le_add (mul_le_mul_of_nonneg_left (D.part_deg n j.1 _) (M.frame.stages n j.2).size_nonneg)
      (congrArg (· * _) (rank ..)).ge) (new n j x).2.ge
    fills₀ n m := (D.fills₀ n m.1).fibre_prod (i := m.2) (M.times (D.V n m.1) m.2) <| by
      obtain ⟨m, i⟩ := m; rintro j (rfl : _ = m) _
      have l := (a₀ n j 0).le_top; have l' := (W₀ n j).lo_le_hi.trans l
      exact ⟨(inf_of_le_left (M.times_mono l')).trans (congrArg _ (left_eq_inf.2 l')), (inf_of_le_left (M.times_mono l)).trans (congrArg _ (left_eq_inf.2 l))⟩
    fills n m := (D.fills n m.1).fibre_prod (i := m.2) (M.times (D.V n m.1) m.2) <| by
      obtain ⟨m, i⟩ := m; rintro j (rfl : _ = m) _
      have l := (a n j 0).le_top; have l' := (W n j).lo_le_hi.trans l
      exact ⟨(inf_of_le_left (M.times_mono l')).trans (congrArg _ (left_eq_inf.2 l')), (inf_of_le_left (M.times_mono l)).trans (congrArg _ (left_eq_inf.2 l))⟩
    hi_le n j := M.times_mono (a n j.1 0).le_top }

@[reducible] def refinement (R : Refinement W W') {V} (a : W.Within V) (a' : W'.Within fun n j => V n (R.over₁ n j)) :
    Refinement (M.lex e (W.frame _ _ a)) (M.lex (R.sites.trans e) (W'.frame _ _ a')) where
  over₁ n j := (R.over₁ n j.1, j.2)
  sites := rfl
  vars n j := by simp only [R.vars]
  probe n j := congr(Vars.keep $(R.vars n j.1) |>.comp (ShiftEquivariantMap.comp $(R.probe n j.1) M.f₁) |> (· + _))
  form n j := congrArg (Form.comap M.f₁ · + _) (R.form n j.1)
  weight n j := congrArg (· * _) (R.weight n j.1)
  fills n m := (R.fills n m.1).fibre_prod (i := m.2) (M.times (V n m.1) m.2) <| by obtain ⟨m, i⟩ := m; rintro j (rfl : _ = m) _; exact ⟨rfl, rfl⟩

end Cofactor
end Stages
end GaussianFoundations.Points.Construction.Flat
