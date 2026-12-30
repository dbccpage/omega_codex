import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.SectionRank
import Gln.Motives.AbelianVarieties.Model.Matrix.Average
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Theta.Mx.Global
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags
open GaussianFoundations (Lin Sheaves Places)

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : ModelOverPrimes.Zones L} {M : ModelOverPrimes.Mx Zn} {S : ModelOverPrimes.Sites Zn.D} {𝒲 : HeightedPlaceSystem} {I : 𝒲.In S}
  (d : Disjoint M.sites I.sites) {A Ω : Type} [Fintype A] [Finite Ω] [Nonempty Ω]
include d

theorem average {G : Germs A} {g : Grid} {H s δ ε q t : ℝ} (w : Weight) (P : 𝒲.L Ω → A → ℕ → 𝒲.L Ω) (X : AlgebraicPrime → 𝒲.L Ω)
    (ok : g.HasPositiveParameters) (shape : ∀ a j, (∀ Y, P Y a j = P ⊤ a j) ∨ ∃ e : Ω ≃ Ω, ∀ Y, P Y a j = 𝒲.map e Y) (tall : IsSectionHeightBound 𝒲 G g (P ⊤) H)
    (hs : 0 < s) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (ht : 0 < t) (lt : t < 1) (lc : AlgebraicPrime.LocConst X)
    (hX : ∀ v, w.d v ≠ 0 → GaussianFoundations.rk (X v) ≤ q ∧ 𝒲.ht (X v) ≠ ⊤)
    (small : 𝒲.weighted w {ω | loc M I ω (s * w.d (𝒲.pri ω)) G g (fun a j => .var (P (X (𝒲.pri ω)) a j)) + δ <
      loc M I ω (s * w.d (𝒲.pri ω)) G g fun a j => .var (P ⊤ a j)} ≤ .ofReal ε) :
    ∃ Q : 𝒲.L Ω, GaussianFoundations.rk Q ≤ q / t ∧ 𝒲.ht Q ≤ .ofReal (4 * s) ∧
      gen M I G g (P ⊤) ≤ gen M I G g (P Q) + 4 * (δ + ε * (G.D * g.κ) + H / s) / (1 - t) := by
  simp only [gen_eq M I ok]
  refine (eqns M G ok).average I d w (fun Y c => P Y c.1 c.2) X (fun c => shape _ _)
    (fun c => tall.elim fun _ h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.2.1 _ _ c.2.2))
    (cost_equation_loss_le_of_isSectionHeightBound M I ok tall).2 hs hδ hε ht lt lc hX small fun ω b p => ?_
  rwa [Set.mem_setOf_eq, not_lt, loc_eq d ok (mul_pos hs p), loc_eq d ok (mul_pos hs p)] at b

noncomputable example (K : Counts 𝒲 A Ω) (e : K.loc = loc M I) : Counts 𝒲 A Ω :=
  { K with
    gen := gen M I, gen_le := gen_le d, gen_map := gen_map d, gen_le_loc := by rw [e]; exact gen_le_loc d
    liouville := by rw [e]; exact liouville d
    average := by rw [e]; exact average d }

end ShtukaTheory.Theta.Mx.Global
