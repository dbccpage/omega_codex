import Gln.Reciprocity.FontaineMazur.Cover.Defect.Defs

noncomputable section

open Filter MetricLattice

namespace FontaineMazurTheory.Scales

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {E E' T : Bundle Λ} (X : Scales ℕ) [X.IsFar]
  (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (d' : ℝ) (S' : (Pt K → ℝ) → E'.Sub) (t : Tensor E E' T)

structure IsDiagonal (ε : ℝ) (Δ : Pt K → ℝ) (U : T.Sub) : Prop where
  codim_le : d * (1 - val U) ≤ (d + d' + ε) * (deg Δ / d')
  rank_le : ∃ U₀, dist U U₀ ≤ ε * (deg Δ / d') ∧ X.farRank d S t U₀ (X.farSections S' Δ) ≤ ε * (deg Δ / d')
  degGE : U.DegGE (-(ε * (deg Δ / d')))

def diagonals : Filter ((Pt K → ℝ) × T.Sub) where
  sets := {s | ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ᶠ Δ in thin K, ∀ U, X.IsDiagonal d S d' S' t ε Δ U → (Δ, U) ∈ s}
  univ_sets := by simp
  sets_of_superset h le := (Set.mem_setOf.1 h).mono fun _ h => h.mono fun _ h U hU => le (h U hU)
  inter_sets h h' := ((Set.mem_setOf.1 h).and (Set.mem_setOf.1 h')).mono fun _ h =>
    (h.1.and h.2).mono fun _ h U hU => ⟨h.1 U hU, h.2 U hU⟩

variable {X d S d' S' t} {p : (Pt K → ℝ) × T.Sub → Prop}

theorem eventually_diagonals : (∀ᶠ m in X.diagonals d S d' S' t, p m) ↔
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ᶠ Δ in thin K, ∀ U, X.IsDiagonal d S d' S' t ε Δ U → p (Δ, U) := .rfl

theorem exists_of_eventually_diagonals (h : ∀ᶠ m in X.diagonals d S d' S' t, p m) :
    ∃ ε > 0, ∀ᶠ Δ in thin K, ∀ U, X.IsDiagonal d S d' S' t ε Δ U → p (Δ, U) :=
  (eventually_mem_nhdsWithin.and (eventually_diagonals.1 h)).exists

theorem _root_.Filter.Eventually.diagonals {q : (Pt K → ℝ) → Prop} (h : ∀ᶠ Δ in thin K, q Δ) :
    ∀ᶠ m in X.diagonals d S d' S' t, q m.1 :=
  eventually_diagonals.2 (.of_forall fun _ => h.mono fun _ h _ _ => h)

end FontaineMazurTheory.Scales
