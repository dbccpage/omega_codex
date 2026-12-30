import Gln.GaussianModel.RankTwo.GenericSurface.CoordinateHypotheses
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.Lattices.GroupGenerators

namespace RankTwoForms.Points.Separate
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology

theorem rk_block_pair {K : Lin} [Tensor K] {α : Type} (a : α → K.Sub Unit) (m : Fin 2 → α) :
    rk (blockOf a 1 m ⊓ .map (.pull Sigma.snd) ⊤) = rk (a (m 0) ⊓ a (m 1)) := by
  rw [inf_comm, ← Lin.Sub.map_comap_eq, rk_map_eq]
  · congr 1; ext; simp
  · exact fun x _ e => funext fun u => by simpa using congrFun e ⟨0, u⟩

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {Y : Coordinate W} {S : Members Ω}

theorem exists_moved (R : S.Realises Y) (lim : Y.HasLimits) (h : Y.Moves) : ∃ (q : G) (t : Adele), S.member (.translate (q * upper t)) ≠ S.member (.translate q) := by
  by_contra! e
  have u (t : Adele) (q g) : S.member (.translate (q * upper t * g)) = S.member (.translate (q * g)) := by
    rw [map_mul, ← S.act_member, e, S.act_member, map_mul]
  let N : Submonoid G := ⟨⟨{v | ∀ q g, S.member (.translate (q * v * g)) = S.member (.translate (q * g))},
    fun a b q g => by rw [← mul_assoc, b, a]⟩, by simp⟩
  have l : quarter * upper (-1) * quarter⁻¹ ∈ N := fun q g => by convert u (-1) (q * quarter) (quarter⁻¹ * g) using 3 <;> group
  have all := mem_of_upper (S := N) u (by convert N.mul_mem (N.mul_mem (u (-1)) l) (u (-1)) using 1; entries [])
  obtain ⟨c, p, h⟩ := h
  obtain ⟨ξ, z, le⟩ := lim.le (Fin 2) (c / 4) (by positivity)
  obtain ⟨B, B', s, w, o, a, b, d⟩ := h ξ z
  let x : Fin 2 → Letter := ![(none, .translate B), (none, .translate B')]
  have t := R.moving 1 1 x (.map (.pull Sigma.snd) ⊤) (Class.map _ (Class.top _))
  simp only [R.emb.map_map _ (Class.top _), R.emb.map_top] at t
  have := le 1 x _ _ ⟨1, s, w, 0⟩ (Class.map _ (Class.top _)) t rfl (by simp [x, lim.least_moving, Letter.problem, Member.problem, a, b])
  have k (g) : S.member (.translate g) = S.coord := by simpa using all g 1 1
  rw [rk_block_pair, rk_block_pair] at this
  simp [x, Members.letter, k, S.rk_coord, Rules.letter, Letter.problem, Member.problem] at this
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Y.rk_val] at d; linarith

end RankTwoForms.Points.Separate
