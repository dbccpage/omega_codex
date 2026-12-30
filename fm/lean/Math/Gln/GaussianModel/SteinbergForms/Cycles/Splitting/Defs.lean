import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.SplittingOnFrames
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.BundleMultiple

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Cycle

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι κ n : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Finite n]
  {S : Variety Ω G P} {F : S.Ground} {U : Set Site} {v : ℝ}

namespace Cycle
variable {Y : Term Ω G P ι n}

open Classical in
noncomputable def reach (G : DimGroup) (ι : Type) (v : ℝ) : ℝ := if h : Nonempty (Fintype ι) then (@Split.exists_reach G ι h.some v).choose else v

omit [Fintype ι] in
theorem le_reach : v ≤ reach G ι v := by unfold reach; split_ifs with h; exacts [(@Split.exists_reach G ι h.some v).choose_spec.1, le_rfl]

theorem Term.isGood_path (o : Y.Valid F U) (s : Y.IsSlim F v) (e : Y.rel = ⊥) {l} (p : IsPath F v U l) :
    (Y.along l).IsGood F (reach G ι ((l.length + 1) * v)) := (isGood_along o s e p).mono le_reach

theorem Term.IsGood.exists_sheaf [S.Smooth] (h : Y.IsGood F v) (o : Y.Valid F U) : ∃ (R : Ω.Sub Unit) (f : Ω.Map n n),
    (Sheaf.mk Y.toTuple Y.cell R).IsBundle F (reach G ι (max v S.bound)) ∧ F.const f.graph ∧ On Y.sitesᶜ f.graph ∧ f.range = Y.source ∧
      R.pow n = Y.space.pow n ⊓ f.preimage Y.rel := by
  have e : Nonempty (Fintype ι) := ⟨‹_›⟩
  obtain rfl : ‹Fintype ι› = e.some := Subsingleton.elim ..
  let := e.some
  simpa only [reach, e, dite_true] using (Split.exists_reach G ι (max v S.bound)).choose_spec.2 (le_max_right ..) (h.mono (le_max_left ..)) o

end Cycle

namespace Sheaf



variable (G ι) in
theorem exists_splitting (v : ℝ) : ∃ w : ℝ, ∀ t : ℝ, ∃ v', ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P}
    [S.Smooth] {F : S.Ground} {Y : Sheaf Ω G P ι}, Y.IsBundle F v → ∀ M M' : Tuple Ω G P ι, Disjoint M.sites M'.sites →
      Y.LiesOn (M.sites ∪ M'.sites)ᶜ → (∀ i, M.frame i ∈ F.frames ∧ M'.frame i ∈ F.frames ∧
        ∀ a, w ≤ (M.frame i).width a ∧ (M.frame i).width a + w ≤ (M'.frame i).width a ∧ (M'.frame i).width a ≤ t) →
      ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting F v' ε cells, s.M = M ∧ s.M' = M' ∧ min M.unit M'.unit ≤ v' * (rk s.C' * M'.unit) :=
  (Split.exists_given G ι v).imp fun _ h t => (h t).imp fun _ h _ _ _ _ _ _ _ _ _ _ b M M' d o w ε p cells =>
    (h ⟨le_rfl, le_rfl⟩ b M M' d o w ε p cells).imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩

end Sheaf
end SteinbergForms
