import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.FiniteDegree
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Main

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {X : Sys Ω} {v : ℝ}

variable (V) in
@[simps] def Variety.powers : Family V where
  𝒰 := hyperfilter ℕ
  unit n := n + 1
  unit_pos n := n.cast_add_one_pos
  large := (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left Nat.hyperfilter_le_atTop
  le_atTop := Nat.hyperfilter_le_atTop
  one_le := by simp
  scales := inferInstance

namespace Fixed

@[simps] def up : Sys Ω →* ℕ → Sys Ω where
  toFun X n := X ^ (n + 1)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_pow]

variable [Complete Ω]

theorem pure_up_of (x : V.Finite X) (h : V.HasVolume X v) : V.powers.Pure (up X) ∧ V.powers.vol (up X) = v := by
  have := Family.pure_pow (𝓕 := V.powers) (m := (· + 1)) (t := 1) x h (by simp [Nat.cast_add_one_ne_zero])
  rwa [one_pow, one_mul] at this

theorem pure_up (x : V.Finite X) : V.powers.Pure (up X) := (pure_up_of x (V.exists_volume x).choose_spec).1

theorem rational_up (x : V.Finite X) : V.powers.Rational (up X) := (pure_up x).rational

theorem hasVolume_up (x : V.Finite X) : V.HasVolume X (V.powers.vol (up X)) := let ⟨_, h⟩ := V.exists_volume x; (pure_up_of x h).2 ▸ h

end Fixed
end SteinbergRankThree.Hodge
