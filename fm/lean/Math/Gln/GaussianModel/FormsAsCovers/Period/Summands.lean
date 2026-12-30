import Gln.GaussianModel.FormsAsCovers.Period.FibreDegree
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreAngles

namespace FormsAsCovers.Period

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests Mods Cox
open RamanujanBound.Descent (toCone tri_cone)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [NeZero r] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R]

theorem exists_hasSummands : ∃ ρ, HasSummands (K.sheaves reg R) ρ := by
  obtain ⟨c, pos, h⟩ := exists_mild r n₀
  obtain ⟨σ, -, le⟩ := h reg R
  refine ⟨c * c, by positivity, fun {D M} d k => ?_⟩
  induction M using IsomorphismClass.ind with | _ X =>
  obtain ⟨g, p, rfl⟩ := K.of_eff d
  have k : Kills (K.form g) (𝟙 ((tw (-g)).obj X).obj) := kills_twist_obj.2 ((K.killed_ord p).1 k)
  obtain ⟨v, hv⟩ := (tri_cone _).desc (𝟙 _) ((Category.comp_id _).trans (kills_id.1 k))
  let s : Retract ((tw g).obj ((tw (-g)).obj X)) (res (K.form g) ((tw (-g)).obj X)) :=
    ⟨ObjectProperty.homMk (toCone _), ObjectProperty.homMk v, ObjectProperty.hom_ext _ hv⟩
  rw [cone_eq]
  change (ob X).mass ≤ c * c * (ob _).mass
  grw [mass_isoClass, mass_isoClass, (le X).2, σ.mass_retract ((twAdd X rfl ≪≫ twZero _ (neg_add_cancel g)).symm.retract.trans s), (le _).1, mul_assoc]

end FormsAsCovers.Period
