import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.MixedDiagonalRanks

namespace SteinbergForms.Filling

open GaussianFoundations Maass RankTwoForms Lifting Sections
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {Y : Fibre n K} {Z : Y.Pt → Bool} {S U : Set Site}

structure _root_.SteinbergForms.Sections.Acting.IsPlain (A : Acting S q Y Z) : Prop where
  countable : Countable A.scheme.B
  scalar : A.action.φ A.cut.ϖ = (pw A.action.δ : Y.Pt → Bop K)

theorem Fibre.HasScheme.hasCut (h : Y.HasScheme Z q) : Y.HasCut Z q := fun S c le => let ⟨C⟩ := h S c; ⟨⟨⟨_, _⟩, C.action le⟩, _, C.cut.isLong_number⟩

abbrev Cutting.acting (C : Cutting q Y Z Uᶜ) (h : Y.HasScheme Z q) (u : U.Countable) (ne : U.Nonempty) (d : Disjoint Y.sites U) : Acting Uᶜ q Y Z :=
  ⟨C.scheme, C.cut, C.action d.subset_compl_right, by simpa, by simpa, h.hasCut⟩

theorem Fibre.HasScheme.exists_acting (h : Y.HasScheme Z q) (c : U.Countable) : ∃ S ⊇ U, ∃ A : Acting S q Y Z, A.IsPlain := by
  obtain ⟨C⟩ := h _ (Y.countable.union c)
  obtain ⟨T, t, ne, d, C, k, -⟩ := C.exists_countable (Y.countable.union c)
  exact ⟨_, (d.mono_left le_sup_right).subset_compl_right, C.acting h t ne (d.mono_left le_sup_left), k, C.scalar⟩

end SteinbergForms.Filling
