import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Character.Defs

namespace FontaineMazurTheory.Local

open Character

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace} {G : Ground Λ}
  {ℓ : ℕ} [Fact ℓ.Prime]

structure Tower.Members (T : Tower K Ω G) (σ : PadicAlgCl ℓ →+* ℂ) where
  ι : Type
  [fintype : Fintype ι]
  H : ι → Subgroup Gal(Ω/ℚ)
  w : ι → ℕ
  τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ
  r : ι → ℕ
  U : ∀ m, K → Matrix (Fin (r m)) (Fin (r m)) ℂ
  arithmetic : ∀ m, IsArithmetic T.bad (H m) (w m) (τ m)
  realises : ∀ m, T.Realises σ (H m) (w m) (τ m) (U m)
  trace_rep : ∀ k, (T.rep k).trace = 2 * (∑ m, ind ((H m).comap T.gal) (fun k => (U m k).trace) k).re

attribute [instance] Tower.Members.fintype

end FontaineMazurTheory.Local
