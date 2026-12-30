import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.CoverSequence

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}

abbrev sharing : Site ↪ Site := TestsBoundedBy.even.trans (TestsBoundedBy.even.trans (TestsBoundedBy.odd.trans TestsBoundedBy.even))

theorem exists_sites : ∃ J L : Site ↪ Site, (placed Middle.taken)ᶜ ⊆ .range J ∧ Disjoint (Set.range (J.trans third)) (.range L) ∧
    ∀ {K : Type} [OpField K] (f : K), QuaternionForms.move L f = ev^[7] (QuaternionForms.move sharing f) := by
  obtain ⟨e⟩ := Cardinal.eq.1 (((Cardinal.mk_range_eq _ TestsBoundedBy.odd.injective).ge.trans (Cardinal.mk_le_mk_of_subset (t := (placed Middle.taken)ᶜ)
    fun _ m ⟨_, _, e⟩ => disjoint_halves.notMem_of_mem_right m ⟨_, e⟩)).antisymm (Cardinal.mk_set_le _))
  refine ⟨e.toEmbedding.trans (.subtype _), (sharing.trans (TestsBoundedBy.even.trans third)).trans third, fun s m => ⟨e.symm ⟨s, m⟩, by simp⟩,
    Set.disjoint_range_iff.2 fun s t k => (e s).2 ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, (third.injective k).symm⟩, fun f => ?_⟩
  rw [← Transport.move_trans, ← Transport.move_trans sharing, ← Transport.move_trans _ third, move_third, move_third]; rfl

theorem exists_letter {p : Middle.Ratio 𝔠} (h : p.IsShared) : ∃ f : ℕ → 𝔠.M.X.F, ‖p.num - .mk late (QuaternionForms.move sharing <| f ·) * p.den‖ ≤ 1 - ‖p.den‖ := by
  obtain ⟨num, den, x, y⟩ : ∃ num den : 𝔠.M.X.Lim, p.num = moveHom sharing num ∧ p.den = moveHom sharing den :=
    let ⟨den, _, num, _, x, y⟩ := h; ⟨num, den, by simpa only [moveHom_apply, ← Transport.move_trans] using! And.intro y x⟩
  obtain ⟨c, l, u, e⟩ := exists_isUnit_add (UltraPower (Legs 𝔠) late) (F := 𝔠.M.X.Lim) den
  refine (UltraPower.mk_surjective late (num * u⁻¹.1)).imp fun f k => ?_
  rw [x, y, ← Variety.move_mk, k, ← moveHom_apply, ← map_mul, ← map_sub, norm_hom]
  rw [show num - num * u⁻¹.1 * den = num * u⁻¹.1 * (u.1 - den) by simp [mul_sub], e, add_sub_cancel_left]
  exact (rank_mul_le_right ..).trans (by simpa using l)

end FormsAsCovers.Summit.Robustness.Covers
