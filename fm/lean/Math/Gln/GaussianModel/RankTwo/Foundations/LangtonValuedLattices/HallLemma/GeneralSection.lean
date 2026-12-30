import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Defs
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.MeanLength
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LatticeBasis
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma

namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {T R : Set Site} {X M : K.Mod Unit} {r ε : ℝ} (w : Weight P) (A : P → K.Sub Unit) [w.IsMeanExchangeable A]

theorem exists_isSection_mean (a : ∀ z, On T (A z)) (cT : T.Countable) (cR : R.Countable) (hi : r ≤ rk (span X)) (e : 0 < ε) (x : Lies T X := by sites)
    (b : X ≲ ball 0 := by within) (lo : 0 ≤ r := by positivity) : ∃ (G : _) (Q : _) (β : P → ℝ), IsSection T Q X G r ∧ Disjoint R Q ∧ Bdd β ∧ (∀ z, 0 ≤ β z) ∧ w β ≤ ε ∧
      ∀ z θ, 0 ≤ θ → len X (G ⊔ (twist θ X ⊔ sub (A z))) ≤ θ * ((exc (span X) (A z) - r)⁺ + β z) := by
  obtain ⟨B, U, cU, d₁, d₂, oB⟩ := exists_basis_fresh (freeRk_eq X).symm cT cR x (Lies.span x)
  have o z : On (T ∪ U) (B.rel.relPreimage (A z)) := by sites
  have := HasLim.of_on (cT.union cU) o
  have : w.IsMeanExchangeable fun z => B.rel.relPreimage (A z) := by unfold relPreimage; infer_instance
  obtain ⟨l, g⟩ := exists_isGeneral (N := red (span X)) (cT.union cU) (cR.mono Set.sdiff_subset) Set.disjoint_sdiff_right (by sites) lo (by simpa)
  have := g.neBot
  obtain ⟨F, ⟨le, rF, oF⟩, near⟩ := (g.mem.and (g.generates w _ (fun z => red.on (o z)) e)).exists
  obtain ⟨V, v, cV, oF⟩ := On.exists_countable oF
  obtain ⟨H, W, cW, d₃, d₄, oH, i, rfl⟩ := exists_lift_fresh (Y := lat (span X)) (F := F) ((cT.union cU).union cV) cR (by sites) (by sites) (by simpa)
  have i' := lat_le_lat_iff.1 i
  have down : B.down (B.up (lat H)) = lat H := by simpa
  have saturated : X ⊓ sub (span (B.up (lat H))) = B.up (lat H) := by rw [B.span_up, span_lat, lat, B.up_inf, B.up_ball, B.up_sub, twist_zero, inf_comm]
  refine ⟨B.up (lat H), U ∪ V \ T ∪ W, _, ⟨(cU.union (cV.mono Set.sdiff_subset)).union cW, by sites, B.lies_up (by sites) (by sites), saturated.ge.trans inf_le_left,
    saturated, by simpa [B.iso.rk_relImage, core_eq_bot b, rk_bot, i'] using rF⟩, by sites, by fun_prop, fun _ => abs_nonneg _, near.le, fun z θ t => ?_⟩
  have c := B.relPreimage_le (A z)
  rw [sup_comm (twist θ X), ← sup_assoc, ← B.len_down le_rfl ((core_eq_bot b).trans_le bot_le) ⟨θ, le_sup_right⟩, B.down_sup_twist, B.down_sup (B.up_le _), down,
    B.down_self, B.down_sub]
  have same : exc (span X) (B.rel.relPreimage (A z)) = exc (span X) (A z) := by rw [excess_of_ge₂ c, B.rk_relPreimage, core_eq_bot b, excess_bot₂, inf_comm, excess_eq_rank_sub_rank_inf₂]
  generalize B.rel.relPreimage (A z) = C at same c ⊢
  have f : red H ⊔ red C ≤ fib ((lat H ⊔ sub C) ⊓ sub (span X)) :=
    sup_le (red_le_fib (le_inf le_sup_left (by simpa))) (red_le_fib (le_inf (le_sup_of_le_right (lat_le_sub _)) (by simpa)))
  refine (len_sup_twist_le _ _ t).trans (mul_le_mul_of_nonneg_left ?_ t)
  replace f := rk_mono f
  rw [gens_lat, ← same, excess_of_ge₂ c, excess_of_ge₂ (red.mono c), exc, posPart_def]
  simp only [Spec.rk_eq]
  clear * - f; grind

theorem exists_isSection_lenShare (a : ∀ z, On T (A z)) (cT : T.Countable) (cR : R.Countable) (k : ∀ z, exc (span X) (A z) ≤ r) (hi : r ≤ rk (span X)) (e : 0 < ε)
    (x : Lies T X := by sites) (b : X ≲ ball 0 := by within) (lo : 0 ≤ r := by positivity) : ∃ G Q, IsSection T Q X G r ∧ Disjoint R Q ∧
      ∀ M m θ, X ≤ M → 0 ≤ θ → (∀ z, m z ≤ θ) → w.lenShare (vanish M A m) X ≤ w.lenShare (vanish M A m) G + θ * ε := by
  obtain ⟨G, Q, β, g, d, _, -, small, h⟩ := exists_isSection_mean w A a cT cR hi e
  refine ⟨G, Q, g, d, fun M m θ i t l => ?_⟩
  have u : X ≲ᵤ vanish M A m := ⟨θ, fun z => le_sup_of_le_left (twist_le_twist (l z) i)⟩
  grw [← sub_le_iff_le_add', ← w.lenShare_quot g.le _, ← small, ← w.const_mul]
  refine w.mono (fun z => ((h z θ t).trans' (len_mono_right _ ?_)).trans (by simp [posPart_eq_zero.2 (sub_nonpos.2 (k z))])) (bdd_len ..)
  rw [sup_comm G]; exact sup_le_sup_right (sup_le_sup_right (twist_le_twist (l z) i) _) _

end RankTwoForms.ValuedField
