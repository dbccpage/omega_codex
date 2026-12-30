import Gln.GaussianModel.Foundations.Laurent.Dirichlet.Sheets
import Gln.GaussianModel.Foundations.Laurent.Dirichlet.Exponent
import Gln.GaussianModel.Foundations.Laurent.Dirichlet.SheetsAtOrigin
import Gln.GaussianModel.Foundations.Laurent.Towers.Main

namespace GaussianFoundations.Laurent
open GaussianFoundations.Lie Dirichlet

variable [Gauss] {F : Type} [OpField F] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]

theorem Dirichlet.Disc.exists_towers (𝒟 : Disc F G) [𝒟.HasEquivalentFibres] : ∃ j, Towers G j ∧
    ∀ ρ {F' : Type} [OpField F'] {φ : F →ₒ F'} {p q : Point φ} {ν}, 𝒟.Harmonic p q ν → fourier ρ ν = p.n ^ (-j ρ) * q.n ^ j ρ := by
  choose j pos e using fun ρ => 𝒟.exists_exponent ρ
  refine ⟨j, ⟨pos, fun ρ z => ?_, Solved.exists_boundary_nonpos_of_harmonic (𝒟 := 𝒟) (K := 600 * 𝒟.D) fun {_ _ _ p q} ρ M {_ _ _} l o s => ?_⟩, e⟩
  · obtain ⟨ν, h⟩ := 𝒟.exists_harmonic (φ := .id F) (p := { c := 1, n := 2 }) (q := { c := 1, n := 1 }) one_lt_two
    exact h.eq_one (by simp [e ρ h, z])
  · obtain ⟨ν, h⟩ := 𝒟.exists_harmonic l
    convert h.above o s using 3 with g
    rw [h.mean, e ρ h, ← Complex.re_ofReal_mul]; congr 1
    simp [Irrep.H, Complex.cpow_add]; ring

theorem Cover.Tame.exists_towers [Residue] [IsLie G] {Y : Cover (Ser F) G} (tame : Y.Tame) (strong : Y.StronglyConnected)
    (centre : Subgroup.center G = ⊥) : ∃ j, Towers G j :=
  let ⟨𝒟, _, _, _⟩ := exists_named_disc_expand tame strong centre; 𝒟.exists_towers.imp fun _ => And.left

end GaussianFoundations.Laurent
