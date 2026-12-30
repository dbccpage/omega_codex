import Gln.Motives.WeilConjectures.Cohomology.Axioms

open Finset Function MvPolynomial Sum Classical

universe u
noncomputable section
namespace Weil
open Point
variable {k : Type u} [CommRing k] {σ τ ρ G : Type} [CommGroup G] {S S' : Set (Point k σ)}

attribute [local simp] _root_.funext_iff comp_def lagrange

namespace System
variable (T : System S) (T' : System S')

abbrev inter : System (S ∩ S') where
  h := Sum.elim T.h T'.h
  line := Sum.elim T.line T'.line
  null := Sum.elim T.null T'.null
  inside := T.inside ∪ T'.inside
  outside := T.outside ∪ T'.outside
  mem := by
    simp [T.mem, T'.mem]
    grind

abbrev comap (e : σ → τ) (D O : Set τ := ∅) :
    System {x ∈ proj e ⁻¹' S | (∀ v ∈ D, x.val v ∈ x.O) ∧ ∀ v ∈ O, x.val v ∉ x.O} :=
  { T with
    h := rename e ∘ T.h, inside := e '' T.inside ∪ D, outside := e '' T.outside ∪ O
    mem := by
      simp [T.mem, Line.null, aeval_rename]
      grind }

abbrev one [Fintype ρ] (a : Line) (h : ρ → MvPolynomial σ k) (null : ρ → Prop := ⊤) :
    System {x | ∀ j, x ∈ a.null ![h j] ↔ null j} where
  h := h
  line _ := a
  null := null
  mem := by simp

end System
open Weil.System

namespace Rules
variable {δ 𝕃 : G} (𝓗 : Rules k δ 𝕃) [Fintype σ] {T : System S} {T' : System S'}
  {f : MvPolynomial σ k}

theorem forms_rename [Fintype τ] (e : σ → τ) (bij : Bijective e := by simp) {W : Box τ}
    {W' : Box σ} {P : MvPolynomial τ k} {t t' : G} (twist : t = t') (box : W ∘ e = W')
    (hP : f.rename e = P) : t • 𝓗.forms W P = t' • 𝓗.forms W' f := by
  simpa [← hP, ← box, twist, bij.2.range_eq] using! 𝓗.residue ⟨e, bij.1⟩ P ∅

variable (T f)

def SystemCohomology : Mult G :=
  ((∏ v, if v ∈ T.inside then 1 else δ) *
    ∏ j, (T.line j).pick (δ / 𝕃) 1 * if T.null j then 1 else (T.line j).pick δ δ⁻¹) •
      𝓗.forms T.levels (lagrange f T.h)

theorem systemCohomology_eq_zero (empty : ∀ x, x ∉ S) : 𝓗.SystemCohomology T f = 0 := by
  obtain rfl := Set.eq_empty_of_forall_notMem empty
  rw [SystemCohomology, 𝓗.empty, smul_zero]

theorem systemCohomology_cut_disc (v : σ) :
    Triangle δ (𝓗.SystemCohomology (T.comap id ∅ {v}) f) (𝓗.SystemCohomology T f) (𝓗.SystemCohomology (T.comap id {v}) f) := by
  by_cases asked : v ∈ T.inside
  ·
    have closed : 𝓗.SystemCohomology (T.comap id {v}) f = 𝓗.SystemCohomology T f := by
      apply 𝓗.forms_rename _ bijective_id <;> simp [Set.insert_eq_of_mem asked]
    rw [closed, 𝓗.systemCohomology_eq_zero _ _ (by grind [T.mem])]
    exact ⟨0, 𝓗.SystemCohomology T f, 0, by simp⟩
  let P := lagrange f T.h
  let W := (T.comap id ∅ {v}).levels
  let C := (T.comap id {v}).levels
  have cut : Triangle δ (𝓗.forms C P) (𝓗.forms W P) (𝓗.forms T.levels P) := by
    convert 𝓗.filtration W P (inl v) (-2) (if v ∈ T.outside then 2 else 0) 2 (by grind) <;>
      grind [levels]
  simpa [SystemCohomology, Fintype.prod_eq_mul_prod_subtype_ne _ v, asked, Subtype.prop (p := (· ≠ v)),
    mul_assoc, mul_smul δ] using! (cut.smul _).rotate.rotate

theorem systemCohomology_cut (a : Line) (h : MvPolynomial σ k) :
    let H null := 𝓗.SystemCohomology (T.inter (one a ![h] null)) f
    Triangle (a.pick δ δ⁻¹) (H ⊥) (𝓗.SystemCohomology T f) (H ⊤) := by
  let W null : Box (σ ⊕ T.ρ ⊕ Fin 1) := (T.inter (one a ![h] null)).levels
  let P := lagrange f (Sum.elim T.h ![h])
  let y : σ ⊕ T.ρ ⊕ Fin 1 := inr (inr 0)
  let O := update (W ⊤) y (a.pick (-1, 0) (0, 1))
  have punctured : W ⊥ = update (W ⊤) y (a.pick (-2, -1) (1, 2)) := by
    cases a <;> simp +zetaDelta <;> grind
  have triangle : Triangle (a.pick δ δ⁻¹) (a.pick δ δ⁻¹ • 𝓗.forms (W ⊥) P) (𝓗.forms O P)
      (𝓗.forms (W ⊤) P) := by
    rw [punctured]
    cases a
    ·
      convert (𝓗.filtration (W ⊤) P y (-2) (-1) 0 (by simp)).rotate
      simp +zetaDelta
    ·
      convert (𝓗.filtration (W ⊤) P y 0 1 2 (by simp)).symm.rotate
      simp +zetaDelta
  let e : σ ⊕ T.ρ ↪ σ ⊕ T.ρ ⊕ Fin 1 := .sumMap (.refl σ) .inl
  have phase : P.killCompl e.injective = lagrange f T.h := by
    rw [← killCompl_rename_app e.injective (lagrange ..)]
    simp [P, e, killCompl]
  have box : O ∘ e = T.levels := by cases a <;> simp +zetaDelta
  let c := a.pick (δ / 𝕃) 1
  have origin : c • 𝓗.forms O P = 𝓗.forms T.levels (lagrange f T.h) := by
    rw [𝓗.residue e P (a.pick {y} ∅), phase, box, smul_smul] <;> cases a <;> simp +zetaDelta
  cases a <;> simpa [SystemCohomology, c, ← origin, mul_smul, -lagrange] using!
    ((triangle.smul c).smul _).smul _

variable {T f}

theorem systemCohomology_part {e : T'.ρ → T.ρ} (inj : Injective e)
    (part : T'.h = T.h ∘ e ∧ T'.line = T.line ∘ e ∧ T'.null = T.null ∘ e ∧
      T'.inside ⊆ T.inside ∧ T'.outside ⊆ T.outside)
    (no_new : S' ⊆ S) : 𝓗.SystemCohomology T f = 𝓗.SystemCohomology T' f := by
  induction asked : (Set.range e, T'.inside, T'.outside) using WellFoundedGT.induction
    generalizing S' with | ind _ larger
  subst asked
  obtain ⟨onto, all⟩ | ⟨v, missing⟩ | ⟨j, missing⟩ :
      Set.range e = .univ ∧ T'.inside = T.inside ∧ T'.outside = T.outside ∨
        (∃ v, v ∈ T.inside ∧ v ∉ T'.inside ∨ v ∈ T.outside ∧ v ∉ T'.outside) ∨
          ∃ j, j ∉ Set.range e := by grind
  ·
    have bij : Bijective e := ⟨inj, Set.range_eq_univ.1 onto⟩
    apply 𝓗.forms_rename _ (bijective_id.sumMap bij) <;>
      simp [*, ← bij.prod_comp, ← bij.sum_comp]
  ·
    have cut := 𝓗.systemCohomology_cut_disc T' f v
    cases missing
    case' inr => replace cut := cut.symm
    all_goals
      rw [cut.eq_right (𝓗.systemCohomology_eq_zero _ _ fun x hx ↦ ?_)]
      ·
        refine larger _ ?_ inj ?_ (fun _ hx ↦ no_new hx.1) rfl <;>
          simp [*, Set.ssubset_insert, Set.insert_subset]
      ·
        have solves : x ∈ S := no_new hx.1
        grind [T.mem]
  have cut := 𝓗.systemCohomology_cut T' f (T.line j) (T.h j)
  have inj' : Injective (Sum.elim e ![j]) :=
    inj.sumElim (injective_of_subsingleton _) (by simpa using missing)
  by_cases null : T.null j
  case' neg => replace cut := cut.symm
  all_goals
    rw [cut.eq_right (𝓗.systemCohomology_eq_zero _ _ ?_)]
    ·
      refine larger _ ?_ inj' ?_ (fun _ hx ↦ no_new hx.1) rfl <;> simp [*, Set.ssubset_insert]
    ·
      simp +contextual [((T.mem _).1 (no_new _)).1 j, null]

theorem systemCohomology_congr (eq : S = S') : 𝓗.SystemCohomology T f = 𝓗.SystemCohomology T' f := by
  rw [← 𝓗.systemCohomology_part (T := T.inter T') inl_injective, 𝓗.systemCohomology_part inr_injective] <;> simp [eq]

end Rules
end Weil
