import Gln.GaussianModel.Ramanujan.Tube.Components.Frame
import Gln.GaussianModel.Ramanujan.Tube.Display.Defs
import Gln.GaussianModel.Ramanujan.Lattice.Defs

namespace RamanujanBound.Tube.Setup
variable (𝔖 : Setup)

noncomputable abbrev r' : ℕ := 𝔖.F.p ^ (𝔖.F.f - 2 + 1)

theorem p_mul_r' : 𝔖.F.p * 𝔖.r' = 𝔖.F.q := by rw [𝔖.F.q_eq, ← pow_succ']; congr 1; have := 𝔖.two_le; omega

abbrev Frames (I : Finset 𝔖.N) (S : Type) [CommRing S] : Type := Frame S 𝔖.F.p 𝔖.r' I

structure Part (I : Finset 𝔖.N) where
  g : GL 𝔖.N 𝔖.F.K
  zero : 0 ∉ I
  level : (g • Lat.std 𝔖.F.O 𝔖.F.K (𝔖.m + 1)).level + I.card = 𝔖.m + 1

end RamanujanBound.Tube.Setup
