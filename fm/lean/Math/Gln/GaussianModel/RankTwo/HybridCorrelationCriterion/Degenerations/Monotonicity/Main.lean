import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.TiltedHeight
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.SurfaceRestriction
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.Main

namespace RankTwoForms.Hybrid.Deg
open GaussianFoundations GaussianFoundations.Galois Maass Filter Falling
variable {A C C' P B B' : Multi} {f : A.Hom C} {f' : A.Hom C'} {R : Set Site} {δ : Deg f.emb f'.emb R} {n : ℕ}

namespace Takes
variable {X : Sys (MultiSurfaceFunctions n C.k)} {X' : Sys (MultiSurfaceFunctions n C'.k)} (t : δ.Takes X X') (x : X.Over (C.var n).const (C.var n).field)
include t x

theorem isOver : X'.Over (C'.var n).const (C'.var n).field := by
  obtain ⟨N, Y, oN, oY, rfl, rfl, e⟩ := t
  simp only [Sys.over_sys, Multi.var_const, Multi.var_field, Sys.rank_sys] at x e ⊢
  obtain ⟨⟨N, -, rfl⟩, y, p⟩ := x
  exact ⟨δ.degenerationUltrapower_diag _ ((SitedFieldEmbedding.on_iff _).1 oN) ▸ SitedFieldEmbedding.range_self .., δ.field oY y, e ▸ p⟩

theorem tilt_le (i) {Λ} (l : 0 ≤ Λ) : ((C'.var n).height i).tilt X' Λ ≤ ((C.var n).height i).tilt X Λ := by
  obtain rfl | l := l.eq_or_lt
  · simp [Height.tilt]
  have x' := t.isOver x
  obtain ⟨N, Y, oN, oY, rfl, rfl, e⟩ := t
  have eq {C : Multi} {N Y} (x : (sys N Y).Over (C.var n).const (C.var n).field) : C.field n (N ⊓ Y) ∧
      ((C.var n).height i).tilt (sys N Y) Λ = tiltHt Λ ((((C.upow _).S i.1).V.height i.2).emb (slice C i.1 (N ⊓ Y))) / (sys N Y).rank := by
    obtain ⟨c, y, -⟩ := Sys.over_sys.1 x
    have m := C.var_field n ▸ (C.var n).field.inf ((C.var n).le c) y
    rw [Height.tilt_sys _ ((C.var n).le c) y, ← PHom.map_inf _ ((C.var n).le c) y, ← Norms.skewHt_self, ← Norms.skewHt_self, (isSlice C i.1).skew i.2 m l l, Sys.rank_sys]
    exact ⟨m, rfl⟩
  have y := (eq x).1; have y' := (isSlice C' i.1).field (eq x').1
  have o := Class.inf _ oN oY
  rw [(eq x).2, (eq x').2, e]
  rw [← Falling.map_inf (δ.upow _) oN oY e, slice_deg δ _ o y] at y' ⊢
  exact div_le_div_of_nonneg_right (surf_tiltHt_le (f := (f.upow _).ground i.1) (f' := (f'.upow _).ground i.1) (δ.upow _)
    ((slice C i.1).toPPoint.on y o) ((isSlice ..).field y) y' l _) x.pos.le

end Takes

variable {u : ℕ → ℕ} {X : ℕ → Sys (MultiSurfaceFunctions n C.k)} {X' : ℕ → Sys (MultiSurfaceFunctions n C'.k)}

theorem rational (_ : Tendsto u (hyperfilter ℕ) atTop) (t : ∀ i, δ.Takes (X i) (X' i)) (x : (C.scaled u n).Rational X) : (C'.scaled u n).Rational X' := by
  have o : (C'.scaled u n).Over X' := Eventually.mono x.over fun i => (t i).isOver
  refine (o.rational fun i Λ => le_trans ?_ (x.tilt_le i Λ)).1
  exact le_of_tendsto_of_tendsto (o.tendsto_tilt i Λ.cast_nonneg) (x.over.tendsto_tilt i Λ.cast_nonneg) <| Eventually.mono x.over fun j h =>
    div_le_div_of_nonneg_right ((t j).tilt_le h i ((C.scaled u n).mul_unit_nonneg_for_price Λ.cast_nonneg j)) ((C.scaled u n).unit_pos j).le

theorem Rises.curve_le [NeZero n] {i : C.Hom B} {i' : C'.Hom B'} {p : P.Hom B} {p' : P.Hom B'} {Γ} (h : δ.Rises i.emb i'.emb p.emb p'.emb)
    (top : Tendsto u (hyperfilter ℕ) atTop) (t : ∀ i, δ.Takes (X i) (X' i)) (x : (C.scaled u n).Rational X) (c : Γ ∈ P.curves u n) :
    Γ ⟨B', p', fun j => i'.sys (X' j)⟩ ≤ Γ ⟨B, p, fun j => i.sys (X j)⟩ := by
  refine curve_le_of_hull top ((i.arrow u n).rational x) ((i'.arrow u n).rational (rational top t x)) (Eventually.mono x.over fun j o M m Λ l => ?_) c
  rw [B.var_const, B'.var_const]
  exact h.hull_mul_le (t j) (C.var_const n ▸ o.top) (P.var_const n ▸ m.top) l

end RankTwoForms.Hybrid.Deg
