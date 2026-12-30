import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.DimensionInduction

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Maass

@[irreducible] def depth : ℕ := 4

theorem exists_exact (h l : ℕ) : ∃ (J : ℕ) (k : Fin J → ℕ), k ≤ 1 ∧ ∑ c, k c = depth ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [IsAddTorsionFree Ω.M] {o : ℕ → Ops Ω h l J} {X μ W ν}, (∀ m, Standard o (X m) (μ m)) → Follows o X μ W ν →
      Almost ν fun n => Exact (o n).own (fun a => (W n).top (a, k)) fun a => (W n).bot (a, k) :=
  ⟨5, ![1, 1, 1, 1, 0], Pi.le_def.2 (by decide), by rw [depth]; rfl, fun x f => (almost_exact_iff f.pos).2 <|
    resolves (k := ![1, 1, 1, 1, 0]) (b := 3) (c := 4) {0, 1, 2} (Pi.le_def.2 (by decide)) rfl rfl zero_le rfl (by decide) (x · |>.coherent)
      (x · |>.grows) (f.obeys (x · |>.pos)) fun _ _ => isNet_own_graded f.acts⟩

end SteinbergRankThree.Picard.Modules.Flat
