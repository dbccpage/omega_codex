import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Main
import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.Main
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.Main

namespace RamanujanBound.Change
open RamanujanBound.Statement GaussianFoundations.Ideles

variable (beyond : ∀ n, RamanujanBeyondDegreeOne n)
include beyond

theorem ramanujanAt_of_slow {n : ℕ} [NeZero n] (c : ∀ (E : Type) [Field E] [NumberField E] (v : Place E), SlowConstant n v)
    {E : Type} [Field E] [NumberField E] (v : Place E) : RamanujanAt n v :=
  (c E v).ramanujanAt (slowKuznetsov fun L _ _ w p => (c L w).tempered fun φ α f s => beyond n L w φ α f s p)

theorem tempered (n : ℕ) (p : 0 < n) {E : Type} [Field E] [NumberField E] (v : Place E) : Tempered n v := by
  induction n using Nat.strong_induction_on generalizing E with | _ n ih
  have : NeZero n := ⟨p.ne'⟩
  have c (E : Type) [Field E] [NumberField E] (v : Place E) : SlowConstant n v := slowConstant fun m p l => ih m l p
  exact (c E v).tempered (ramanujanAt_of_slow beyond c v)

theorem ramanujan (n : ℕ) : Ramanujan n := fun _ _ _ v φ α f s i =>
  have : NeZero n := ⟨i.pos.ne'⟩
  ramanujanAt_of_slow beyond (fun _ _ _ _ => slowConstant fun m p _ => tempered beyond m p) v φ α f s i

end RamanujanBound.Change
