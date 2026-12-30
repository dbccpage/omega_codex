import Mathlib

noncomputable section
namespace Cover.Statement

section
variable (α : ℕ → Multiset ℂ)

def factor (p : ℕ) (s : ℂ) : ℂ := ((α p).map fun z => (1 - z * (p : ℂ) ^ (-s))⁻¹).prod

end

def tensor (s t : Multiset ℂ) : Multiset ℂ := (s ×ˢ t).map fun z => z.1 * z.2

end Cover.Statement
