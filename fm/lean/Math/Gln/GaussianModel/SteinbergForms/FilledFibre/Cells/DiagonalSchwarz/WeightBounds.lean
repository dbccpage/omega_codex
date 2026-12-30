import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.OrdinaryApproximants
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.Regions

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {T T' : Set Site} {Y Y' V V' : Set (Pt (m + 1))} {Z Z' W : Set G}
  {C θ t ε : ℝ} {κ : Type} {φ : L.Fun}

theorem pw_neg_lg_of_pos {x : ℝ≥0} (p : 0 < x) : pw (-lg x) = x := NNReal.eq (by rw [power_coe, neg_neg]; exact Real.rpow_logb p_pos ell_gt.ne' p)

theorem Low.move {γ} (h : Low φ Z V t) (s : φ.IsSection Y θ) (l : t ≤ θ) (w : Z ⊆ L.window) (a : V ⊆ Y) (b : V' ⊆ Y) (x : Z' ⊆ L.toG γ • Z)
    (y : V' ⊆ L.toSL γ • V) : Low φ Z' V' t := by
  simpa using (Low.of_le (h.act γ) x y le_rfl).sub (Low.of_le (s.invariant γ) (x.trans (smul_set_mono w)) (subset_inter b (y.trans (smul_set_mono a))) l)

theorem Low.biUnion {ι : Type} {I : Set ι} {Z : ι → Set G} (f : I.Finite) (h : ∀ i ∈ I, Low φ (Z i) Y t) : Low φ (⋃ i ∈ I, Z i) Y t := by
  induction I, f using Finite.induction_on with
  | empty => rw [biUnion_empty]; exact .empty_left
  | insert _ _ I => rw [forall_mem_insert] at h; rw [biUnion_insert]; exact h.1.union_left (I h.2)

namespace Weighted
variable {f : κ → L.Fun} {w : κ → Pt (m + 1) → ℝ≥0} (h : Weighted T Y C θ f w)
include h

theorem low (l : V ⊆ Y) (k) : Low (f k) Z V (-C) := (h.le k).mono (subset_univ _) l fun z m => h.bdd k z (l m)

theorem sum [Fintype κ] {x : κ → Bop K} (d : ∀ k, Deep (-C) (x k)) : (∑ k, op (x k) • f k).IsSection Y (θ - C) :=
  .sum fun k _ => (h.isSection k).smul (by simpa using deep_iff_power.1 (d k))

open Potential in
theorem exists_cover [Finite κ] (b : Leaf.Bounded Y) (x : Fixed Y) (n : 0 ≤ θ + C) (p : 0 < ε) : ∃ t : Set (Set (Pt (m + 1))), t.Finite ∧ Y ⊆ ⋃₀ t ∧
    ∀ V ∈ t, Fixed (V ∩ Y) ∧ ∃ u : κ → ℝ, ∀ k, -C - ε ≤ u k ∧ Low (f k) univ (V ∩ Y) (u k) ∧ ∀ z ∈ V ∩ Y, pw (u k + 2 * ε) ≤ max (w k z) (pw θ) := by
  let u (k z) := lg (max (w k z) (pw θ))
  have e (k z) : pw (-u k z) = max (w k z) (pw θ) := pw_neg_lg_of_pos (lt_max_of_lt_right (negPower_pos θ))
  obtain ⟨t, f, a, c, -⟩ := Potential.exists_cover b <| fine_of (R := fun p => ∀ k, |u k p.1 - u k p.2| ≤ ε) <| eventually_all.2 fun k =>
    mem_iff_ultrafilter.2 fun 𝒲 l => let ⟨_, x, y⟩ := slow_log (h.slow k) (negPower_pos θ) 𝒲 l; (x.sub y).abs.eventually_le_const (by simpa)
  refine ⟨t, f, subset_of_around c, fun V m => ?_⟩
  obtain ⟨v, o, i, l⟩ := a V m
  simp only [abs_le] at l
  exact ⟨Fixed.inter v.fixes x, fun k => -u k o - ε, fun k => ⟨sub_le_sub_right (negPower_le_negPower.1 ((e k o).trans_le (max_le (h.bdd k o i) (negPower_anti (by linarith))))) _,
    (h.le k).mono (subset_univ _) inter_subset_right fun z m => (le_max_left ..).trans ((e k z).ge.trans (negPower_anti (by linarith [l z m.1 k]))),
    fun z m => (negPower_anti (by linarith [l z m.1 k])).trans (e k z).le⟩⟩

end Weighted

namespace Pair
variable {Φ : Pair L L' T T'} {w w' : Φ.κ → Pt (m + 1) → ℝ≥0}

theorem eventually_of_cover {ι : Type} [Finite ι] {Z : ι → Set G} {Y Y' : ι → Set (Pt (m + 1))} {t : ι → ℝ}
    (h : ∀ i, Fixed (Y i) ∧ Fixed (Y' i) ∧ MeasurableSet (Z i) ∧ Φ.HasValuationOnProduct (Z i) (Y i) Z' (Y' i) (t i)) :
    ∀ᶠ p in Φ.shadow W Z', ∀ z w b, (∀ k ∈ W, ∃ i, k ∈ Z i ∧ z ∈ Y i ∧ w ∈ Y' i ∧ t i = b) → W.Nonempty → ‖p.2 z w‖ ≤ (ℓ : ℝ) ^ (-(b * p.1)) := by
  have this (I : Set ι) (j) (c : W ⊆ ⋃ i ∈ I, Z i ∧ ∀ i ∈ I, t i = t j) : Φ.HasValuationOnProduct W (⋂ i : I, Y i) Z' (⋂ i : I, Y' i) (t j) := Φ.vanishes_of_low_slice fun _ q =>
    (Low.biUnion I.toFinite fun i m => ((h i).2.2.2.low (h i).1 (h i).2.2.1 (q.mono inter_subset_left (iInter_subset (fun i : I => Y' i) ⟨i, m⟩))).of_le .rfl
      (iInter_subset (fun i : I => Y i) ⟨i, m⟩) (c.2 i m).ge).of_le c.1 .rfl le_rfl
  filter_upwards [eventually_all.2 fun I => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun c =>
    (this I j c).eventually (.iInter (h · |>.1)) (.iInter (h · |>.2.1))] with p H z w b c ⟨k, m⟩
  obtain ⟨j, -, -, -, rfl⟩ := c k m
  exact H {i | z ∈ Y i ∧ w ∈ Y' i ∧ t i = t j} j ⟨fun k m => let ⟨i, a, b⟩ := c k m; mem_biUnion b a, fun _ m => m.2.2⟩ z (mem_iInter.2 (·.2.1)) w (mem_iInter.2 (·.2.2.1))

variable (h : Weighted T Y C θ Φ.fst w) (h' : Weighted T' Y' C θ Φ.snd w') (c : ∀ k, Deep 0 (Φ.coef k)) (n : 0 ≤ θ + C)
include h h' c n

theorem nearOn (a : Affinoid V) (a' : Affinoid V') (l : V ⊆ Y) (l' : V' ⊆ Y') (o : t < θ - C) : Φ.NearOn V V' t :=
  ⟨a.fixes, a'.fixes, -C, -C, _, n, by linarith, ⟨h.low l, h'.low l', c⟩, fun k => by simpa using (h.isSection k).near V l a,
    fun k => by simpa using (h'.isSection k).near V' l' a'⟩

theorem eventually_weights (b : Leaf.Bounded Y) (b' : Leaf.Bounded Y') (x : Fixed Y) (x' : Fixed Y') (p : 0 < ε) :
    ∀ᶠ p in Φ.shadow Z Z', ∀ z ∈ Y, ∀ z' ∈ Y', ∀ b ≤ θ - C, (∀ k, w k z * w' k z' ≤ pw b) → ‖p.2 z z'‖ ≤ (ℓ : ℝ) ^ ((ε - b) * p.1) := by
  obtain ⟨⟨t, f, s, H⟩, t', f', s', H'⟩ := And.intro (h.exists_cover b x n (div_pos p four_pos)) (h'.exists_cover b' x' n (div_pos p four_pos))
  suffices ∀ V ∈ t, ∀ V' ∈ t', ∀ᶠ p in Φ.shadow Z Z', ∀ z ∈ V ∩ Y, ∀ z' ∈ V' ∩ Y', ∀ b ≤ θ - C, (∀ k, w k z * w' k z' ≤ pw b) → ‖p.2 z z'‖ ≤ (ℓ : ℝ) ^ ((ε - b) * p.1) from
    (f.eventually_all.2 fun V m => f'.eventually_all.2 (this V m)).mono fun _ k z m z' m' =>
      let ⟨V, i, j⟩ := s m; let ⟨V', i', j'⟩ := s' m'; k V i V' i' z ⟨j, m⟩ z' ⟨j', m'⟩
  intro V m V' m'
  obtain ⟨⟨x, u, H⟩, x', u', H'⟩ := And.intro (H V m) (H' V' m')
  obtain ⟨j, least⟩ := Finite.exists_min fun j : Option Φ.κ => j.elim (θ - C) (u + u')
  have : Φ.HasValuationOnProduct Z (V ∩ Y) Z' (V' ∩ Y') (j.elim (θ - C) (u + u')) := fun q q' a b => Φ.map_slice q q' ▸ .sum fun k _ =>
    (a.deep ((H k).2.1.of_le (subset_univ _) .rfl le_rfl)).mul ((b.deep ((H' k).2.1.of_le (subset_univ _) .rfl le_rfl)).mul (θ := u' k) (c k)) (least (some k))
  filter_upwards [this.eventually x x', Φ.eventually_pos] with q low pos z m z' m' b l o
  refine (low z m z' m').trans (p_rpow_le.2 ?_)
  rw [← neg_mul]; gcongr
  obtain _ | k := j <;> dsimp; · linarith
  obtain a | a := le_max_iff.1 ((H k).2.2 z m); swap; · linarith [negPower_le_negPower.1 a, (H' k).1]
  obtain d | d := le_max_iff.1 ((H' k).2.2 z' m'); swap; · linarith [negPower_le_negPower.1 d, (H k).1]
  linarith [negPower_le_negPower.1 ((pw_add ..).trans_le ((mul_le_mul' a d).trans (o k)))]

end Pair
end SteinbergForms.Filling.Cells
