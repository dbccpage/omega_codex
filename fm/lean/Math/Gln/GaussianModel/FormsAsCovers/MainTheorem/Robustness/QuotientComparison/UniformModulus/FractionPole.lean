import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.ModelRestriction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedPoleRanks

namespace FormsAsCovers.Summit.Prime.Inner.Folding
variable {B : Ground} {P ρ : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Model P d} {Z Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H}
  {R : Inner Y H A} {h : B.SplitsAt tripleUltrafilter} (F : R.Folding deg) (p : R.Poles h) (𝓞 : Set (Deg H))

def IsFraction (x : GaussianFoundations.Laurent.Op A.L) : Prop := ∃ i l M, p.Fraction (deg l) (deg i) M ∧ Grand.Limit.IsConvex (deg i - deg l).1 ∧ (F.row i * M * F.col l) () () = x ∧
  ∃ u ∈ 𝓞, ∃ y s, p.Mem u y ∧ Joins (deg l) (deg i + u) s ∧ (R.act (deg i) (deg i + u) fun _ => y) * M = R.act (deg l) (deg i + u) s

variable {F p 𝓞}

theorem IsFraction.mem {x} : F.IsFraction p 𝓞 x → x ∈ F.ops p | ⟨i, l, M, f, _, e, _⟩ => .inr ⟨i, l, M, f, e⟩

theorem IsFraction.one (zero : 0 ∈ 𝓞) (i) : F.IsFraction p 𝓞 ((F.row i * F.col i) () ()) :=
  have j : Joins (deg i) (deg i) (1 : ℕ × ℕ × ℕ → Y.Ring) := .one (F.isConvex i); have x := Poles.joins p.one j.1
  ⟨i, i, R.act _ _ 1, ⟨act_mem j, by rw [R.mul j j, mul_one], 0, 1, _, p.one, x.mul j, R.mul j x⟩, by rw [sub_self]; exact .zero, by rw [Matrix.mul_assoc, F.one_col],
    0, zero, 1, _, p.one, x.mul j, R.mul j x⟩

theorem IsFraction.of_under (u : CompatibleModelChange Z Y) {x} : (F.under u).IsFraction (p.under u) 𝓞 x → F.IsFraction p 𝓞 x := by
  rintro ⟨i, l, M, ⟨ring, one, -⟩, cv, rfl, g, m, y, s, ⟨-, z, k, e⟩, j, eq⟩
  exact ⟨i, l, M, ⟨ring, R.under_one u ▸ one, g, z, _, k, u.joins j, e ▸ eq⟩, cv, rfl, g, m, z, _, k, u.joins j, e ▸ eq⟩

end FormsAsCovers.Summit.Prime.Inner.Folding
