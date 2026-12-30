import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.ApproximateSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.DegreeShift

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (unit unit_mem)
open Fintype (card)
local notation "I" => ℕ × ℕ × ℕ
variable {F P α β γ ι : Type} [OpField F] [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] {u v w θ : ℝ × ℝ} {μ : ℝ} {x z : Up F} {R : T.Trivial L}
variable {B : Ground} {A A' : B.Tame tripleUltrafilter} {N : Sites T A} (within : N.Within A') {Ω : Type} [OpField Ω] {φ : F →ₒ Ω}

include within in
theorem poly_within (h : S.IsPoly v z) : N.Φ z ∈ Set.range A'.ι := by
  obtain ⟨q, unit, a, b⟩ := h.exists_fraction one_pos
  obtain ⟨⟨y, e⟩, w, k⟩ := And.intro (within.sample a) (within.sample b)
  obtain ⟨y, rfl⟩ : IsUnit y := isUnit_iff_rank.2 ((norm_hom A'.ι.toRingHom y).symm.trans ((congrArg _ e).trans ((N.norm_Φ q).trans (isUnit_iff_rank.1 unit))))
  exact ⟨w * y⁻¹.1, by rw [map_mul, k, map_mul, ← e, mul_assoc, ← map_mul, y.mul_inv, map_one, mul_one]⟩

abbrev Standard.bounded (Γ : Standard S φ T.reserved) : Standard S φ T.reserved := { Γ with
  wide := fun D => Γ.wide D ⊓ ((A'.ι.toRingHom.range.comap N.Φ).map (up φ).toRingHom).toAddSubgroup
  mono := fun _ _ l => inf_le_inf_right _ (Γ.mono l)
  poly := fun p h => ⟨Γ.poly p h, _, poly_within within h, rfl⟩
  act_act := fun a b => Γ.act_act a.1 b.1
  act_add := fun a b => Γ.act_add a.1 b.1
  even := fun a b c => Γ.even a b (c · · |>.1) }

theorem Standard.jets_bounded {Γ : Standard S φ T.reserved} {D} : (Γ.bounded within).Jets D (up φ x) z ↔ Γ.Jets D (up φ x) z ∧ N.Φ x ∈ Set.range A'.ι :=
  ⟨fun h => ⟨⟨h.mem.1, h.lies, h.poly, h.eq⟩, let ⟨_, m, e⟩ := h.mem.2; (up φ).injective e ▸ m⟩, fun ⟨h, m⟩ => ⟨⟨h.mem, x, m, rfl⟩, h.lies, h.poly, h.eq⟩⟩

end FormsAsCovers.Summit.Prime.Yoneda
