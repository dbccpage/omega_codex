import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.RationalSections

namespace SteinbergForms.Canonical
open GaussianFoundations Maass RankTwoForms ValuedField Filling

variable {n : ℕ} [n.AtLeastTwo] {ι : Type}

structure Chart.IsFlat (C : Chart n) (N : ℕ) (D δ : ℝ) (w : Fin 2 → ℝ) (B : C.Pt → C.K.Sub Unit) (κ : C.Fun) : Prop where
  reads : C.Reads B
  base : letI := C.datum; Folding.Base C.Y B (C.weight fun _ => δ) (C.weight w) κ
  rank : (C.mean fun y => |N * exc ⊤ (B y) - 1|) ≤ δ
  lower : N * (C.mean fun y => gens (ball (D + δ)) ((κ y).lattice ⊔ sub (B y))) ≤ δ
  upper : N * (C.mean fun y => gens (κ y).lattice (ball D ⊔ sub (B y))) ≤ δ
  short : N * (C.mean fun y => PairedFactors.dep D (κ y).lattice (sub (B y))) ≤ δ

def Twigs.Flats {C : ι → Chart n} {Q : Common C} (X : Twigs Q) : Prop := ∀ w : Fin 2 → ℝ, (∀ k, 0 < w k) → ∀ δ > 0, ∀ S : Set Site, S.Countable →
  ∃ (N : ℕ) (U : Set Site) (B : Family C Unit), U.Countable ∧ Disjoint S U ∧ X.Line w δ (fun p y => (B p y).pow (Fin N)) ∧
    ∀ p, ∃ (D : ℝ) (κ : (C p).Fun), (∀ y, On U (B p y) ∧ (κ y).On U) ∧ (C p).IsFlat N D δ w (B p) κ

end SteinbergForms.Canonical
