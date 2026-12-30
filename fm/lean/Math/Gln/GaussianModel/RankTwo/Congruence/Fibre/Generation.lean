import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Lin.Sub Hulls
variable {E K : Lin} [Tensor E] [Tensor K] {P : Type} (σ : SitedFieldEmbedding E K) (w : Weight P) (A : P → K.Sub Unit) (T : Set Site)

structure Uniform : Prop where
  countable : T.Countable
  off (z) : On Tᶜ (A z)
  const {Y} : On Tᶜ Y → (w fun z => |exc (σ Y) (A z) - w.share A (σ Y)|) = 0
  swaps (Y R : E.Sub Unit) {g : Equiv.Perm Site} {ε} : (∀ s ∈ T, g s = s) → 0 < ε → ∃ Θ, IsPacking Θ ∧
    dist (turn Θ (perm g Y)) Y + dist (turn Θ (perm g R)) R < ε ∧ ∀ z, dist (turn (σ Θ) (perm g (A z))) (A z) < ε

variable {σ w A T} [Complete E] [IsRich E] {Y R Z J : E.Sub Unit} {ε v : ℝ}

theorem exists_small (t : T.Countable) (y : On Tᶜ Y) (j : On Tᶜ J) (v0 : 0 ≤ v) (e : 0 < ε) :
    ∃ Z ≤ Y, On Tᶜ Z ∧ rk Z ≤ v ∧ exc Y (J ⊔ Z) ≤ max (exc Y J - v) 0 + ε := by
  obtain ⟨S, l, s, y, j⟩ := exists_countable_sites y fun _ : Unit => j
  obtain ⟨f, g⟩ := exists_isGeneral s t (Set.subset_compl_iff_disjoint_right.1 l) y (le_min (rk_nonneg Y) v0) (min_le_left ..)
  have := g.neBot
  obtain ⟨Z, ⟨i, rank, on⟩, near⟩ := (g.mem.and (g.eventually_min_lt_exc_add (j ()) e)).exists
  exact ⟨Z, i, on, rank.trans_le (min_le_right ..), by have := exc_sup_eq_sub_of_le i J; have := excess_le_rk₂ Y J; grind⟩

namespace Uniform
variable [Complete K] [HasLim A] [w.IsMean] (h : Uniform σ w A T)
include h

theorem exists_hall (y : On Tᶜ Y) (r : On Tᶜ R) (lo : 0 ≤ v) (hi : v ≤ rk R) (e : 0 < ε) :
    ∃ G ≤ R, On Tᶜ G ∧ rk G = v ∧ ∀ z, min v (exc (σ R) (A z ⊔ σ Y)) ≤ exc (σ G) (A z ⊔ σ Y) + 3 * ε := by
  obtain ⟨S, l, s, r, a⟩ := exists_countable_sites (σ.on r) fun z => Class.sup _ (h.off z) (σ.on y)
  obtain ⟨g, d, fix⟩ := Hall.exists_exchange s h.countable
  obtain ⟨Θ, p, near, near'⟩ := h.swaps Y R (g := g⁻¹) (fun x m => g.symm_apply_eq.2 (fix x fun o => o.elim (l · m) (d.notMem_of_mem_left (.inr m))).symm) e
  have p' : IsPacking (σ Θ) := p.hom σ.toHom
  obtain ⟨U, -, c, o⟩ := On.exists_countable (on_univ (σ Θ))
  have copy {X : K.Sub Unit} (x : On S X) : On (g ⁻¹' S) (perm g⁻¹ X) := on_perm.1 (by simpa)
  have moved (X : E.Sub Unit) : dist (turn (σ Θ) (perm g⁻¹ (σ X))) (σ X) = dist (turn Θ (perm g⁻¹ X)) X := by
    rw [← σ.map_perm, ← map_turn, Emb.dist_eq]
  obtain ⟨Q, _, C, ⟨G, -, rfl⟩, rank, on, dQ, hall, mem⟩ := exists_isHall_of_turn (T := U \ S ∪ g ⁻¹' S) (ε := ε) σ.rich_range s
    ((c.mono Set.sdiff_subset).union (s.preimage g.injective)) (by sites) h.countable (le_baseConstantPart ⟨Θ, trivial, rfl⟩) p' (On.mono o (by sites)) ⟨R, trivial, rfl⟩ r
    (On.inr (copy r)) (by rw [dist_comm, moved]; exact (le_add_of_nonneg_left dist_nonneg).trans_lt near) lo (by simpa)
  refine ⟨G, by simpa using hall.le, σ.on_iff.1 (On.mono on (by sites)), by simpa using rank, fun z => ?_⟩
  have key := hall.near (X := ⊤) (Class.top _) (mem (On.mono (copy (a z)) (by sites))) (A z ⊔ σ Y)
  have : dist (A z ⊔ σ Y) (turn (σ Θ) (perm g⁻¹ (A z ⊔ σ Y))) ≤ 2 * ε := by
    grw [dist_comm, ← turnEmb_apply p', Hom.map_sup, Hom.map_sup, dist_sup_sup, turnEmb_apply, turnEmb_apply, moved]
    linarith [near' z, dist_nonneg (x := turn Θ (perm g⁻¹ R)) (y := R)]
  rw [top_inf_eq, pow_unit, rank, hallRank, pow_unit, inf_comm _ (σ R), excess_inf_eq_mul_rk₂ r (a z) (hallSub_off (Class.top _))] at key
  generalize hallSub S (σ R) v ⊤ (A z ⊔ σ Y) = F at key
  simp only [rk_top, Nat.card_unique, Nat.cast_one] at key
  nlinarith [min_le_left v (exc (σ R) (A z ⊔ σ Y)), min_le_right v (exc (σ R) (A z ⊔ σ Y)), rk_nonneg F, rk_le_one F]

theorem exists_general (y : On Tᶜ Y) (r : On Tᶜ R) (e : 0 < ε) :
    ∃ G ≤ R, On Tᶜ G ∧ w.share A (σ Y) + rk G = w.share A (σ Y ⊔ σ R) ∧ w.share A (σ Y ⊔ σ R) ≤ w.share A (σ Y ⊔ σ G) + ε := by
  have c := h.const (Class.sup _ r y)
  obtain ⟨G, le, on, rank, near⟩ := h.exists_hall y r (w.share_nonneg (fun z => A z ⊔ σ Y) (σ R)) (by simpa using w.share_le_rk _ (σ R)) (div_pos e three_pos)
  have split := w.share_sup A (σ R) (σ Y)
  have : w.share (fun z => A z ⊔ σ Y) (σ R) ≤ w fun z => exc (σ G) (A z ⊔ σ Y) + ε +
      |exc (σ Y) (A z) - w.share A (σ Y)| + |exc (σ R ⊔ σ Y) (A z) - w.share A (σ R ⊔ σ Y)| := w.mono fun z => by
    have : exc (σ R ⊔ σ Y) (A z) = exc (σ Y) (A z) + exc (σ R) (A z ⊔ σ Y) := by simp only [exc, sup_assoc, sup_comm (σ Y)]; ring
    have := near z; grind
  rw [σ.map_sup] at c
  rw [w.map_add, w.map_add, w.map_add, c, h.const y, ← w.share_def, w.const, Weight.IsMean.mass_eq] at this
  refine ⟨G, le, on, ?_⟩
  rw [sup_comm (σ Y), sup_comm (σ Y), w.share_sup A (σ G)]; constructor <;> linarith

theorem exists_completion (y : On Tᶜ Y) (r : On Tᶜ R) (z : On Tᶜ Z) (le : Z ≤ Y) (all : w.share A (σ Y ⊔ σ R) = v) (e : 0 < ε) :
    ∃ Y' ∈ Set.Icc Z Y, ∃ G ≤ R, On Tᶜ Y' ∧ On Tᶜ G ∧ w.share A (σ Y') + w.share A (σ G) ≤ v ∧ exc (Y' ⊔ G) Z ≤ 2 * v ∧ v ≤ w.share A (σ Y' ⊔ σ G) + ε := by
  obtain ⟨H, i, o, rank, gen⟩ := h.exists_general z y (half_pos e)
  obtain ⟨G, i', o', rank', gen'⟩ := h.exists_general (Class.sup _ z o) r (half_pos e)
  rw [sup_of_le_right (σ.mono le)] at rank gen
  have l := σ.mono (sup_le le i)
  have up := w.share_le_share A (sup_le_sup_right l (σ R))
  have sub := w.share_submodular A (σ Y) (σ (Z ⊔ H) ⊔ σ R)
  rw [← sup_assoc, sup_of_le_left l] at sub
  rw [← σ.map_sup] at gen
  have low := w.share_le_share A (le_inf l (le_sup_left (b := σ R)))
  have : w.share A (σ G) ≤ rk G := by simpa using w.share_le_rk A (σ G)
  refine ⟨Z ⊔ H, ⟨le_sup_left, sup_le le i⟩, G, i', Class.sup _ z o, o', by linarith, ?_, by linarith⟩
  rw [excess_of_ge₂ (le_sup_of_le_left le_sup_left)]
  linarith [rk_sup_le (Z ⊔ H) G, rk_sup_le Z H, w.share_nonneg A (σ Z), w.share_nonneg A (σ (Z ⊔ H)), w.share_le_share A (le_sup_left (a := σ Y) (b := σ R))]

end Uniform
end RankTwoForms.Congruence.Fibre
