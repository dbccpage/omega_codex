import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.FiniteTestSetsSample
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Norms
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.Excess
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.ExponentDistribution

namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

section
variable {L : Lin} [Tensor L] [ValuedField L] {κ N : Type} [Finite κ] [Finite N] {a b δ : ℝ} {G : N → N → Prop}

theorem tendsto_rk_deep (X Y : L.Sub κ) (h : 0 ≤ a) :
    Tendsto (fun s => rk (lead s (sub X ⊓ (sub Y ⊔ ball a)))) (𝓝[<] 0) (𝓝 (rk X - boundedElementaryDivisorRank a X Y)) := by
  convert tendsto_rkLead_left (lat X) (sub Y ⊔ ball a) 0 using 3
  · rw [rkLead_lat, inf_comm]
  · simp [freeRk, core_eq_bot (lat_within_ball X 0)]
  · have := rkLead_ball a 0 (lat X ⊔ sub Y)
    rw [zero_add] at this
    rw [boundedElementaryDivisorRank_eq X Y h, ← this, neg_zero, sup_comm (sub Y)]
    simp only [rkLead, twist_zero, gens_sup_sub]
    rw [freeRk_sup_sub _ _]; simp [exc]

theorem exists_low (X Y : L.Sub κ) (h : 0 ≤ a) : ∃ Z, sub Z ⊓ (sub Y ⊔ ball a) ≤ ball 0 ∧ boundedElementaryDivisorRank a X Y ≤ rk (X ⊓ Z) := by
  let F (s : Set.Iio (0 : ℝ)) := lead s (sub X ⊓ (sub Y ⊔ ball a))
  have r : rk (⨆ s, F s) ≤ rk X - boundedElementaryDivisorRank a X Y := rk_iSup_le (Monotone.directed_le fun s t l => lead_mono l le_rfl) fun s =>
    ge_of_tendsto (tendsto_rk_deep X Y h) (mem_of_superset (Ioo_mem_nhdsLT s.2) fun t l => rk_mono (lead_mono l.1.le le_rfl))
  obtain ⟨C, -, c, d, -, e⟩ := rich_top.exists_compl_in (X := ⨆ s, F s) (N := red X) auxiliaryOperator_top trivial
  obtain ⟨Z, l, rfl⟩ := exists_red_le c
  refine ⟨Z, le_ball_iff_lead.2 fun s p => le_bot_iff.1 (d ▸ le_inf (le_iSup_of_le ⟨s, p⟩ (lead_mono le_rfl (by gcongr))) ?_), ?_⟩
  · exact (lead_mono le_rfl inf_le_left).trans_eq (lead_sub ..)
  · have := rk_le_rk_add_excess (red X) (⨆ s, F s)
    simp only [← e, Spec.rk_eq] at this
    rw [inf_of_le_right l]; linarith

theorem exists_up (X Y : L.Sub κ) (h : 0 ≤ b) : ∃ Z, sub Z ⊓ ball 0 ≤ sub Y ⊔ ball b ∧ exc X Z ≤ boundedElementaryDivisorRank b X Y := by
  obtain ⟨Z, l, e⟩ := exists_lat_le (sub X ⊓ (sub Y ⊔ ball b))
  have r : rk X - boundedElementaryDivisorRank b X Y ≤ rk (red Z) := le_of_tendsto (tendsto_rk_deep X Y h) (eventually_nhdsWithin_of_forall fun s p => by
    rw [e, ← lead_zero]; exact rk_mono (lead_mono (le_of_lt p) le_rfl))
  refine ⟨Z, l.trans inf_le_right, ?_⟩
  rw [excess_of_ge₂ (lat_le_sub_iff.1 (l.trans inf_le_left))]; simp only [Spec.rk_eq] at r; linarith

theorem exists_low_up {X Y : N → L.Sub κ} (p : 0 ≤ a) (q : 0 ≤ b) (h : ∀ i j, G i j → boundedElementaryDivisorRank b (X j) (Y i) + δ < boundedElementaryDivisorRank a (X i) (Y i)) :
    ∃ θ > b, ∀ i, ∃ Z, sub Z ⊓ (sub (Y i) ⊔ ball a) ≤ ball 0 ∧
      ∀ j, G i j → ∃ Z', sub Z' ⊓ ball 0 ≤ sub (Y i) ⊔ ball θ ∧ exc (X j) Z' + δ ≤ rk (X i ⊓ Z) := by
  have e : ∀ᶠ θ in 𝓝[>] b, ∀ i j, G i j → boundedElementaryDivisorRank θ (X j) (Y i) + δ < boundedElementaryDivisorRank a (X i) (Y i) := by
    simp only [eventually_all]
    exact fun i j g => (((tendsto_rk_lead _ b).sub_const _).add_const δ).eventually_lt_const (h i j g)
  obtain ⟨θ, e, l : b < θ⟩ := (e.and self_mem_nhdsWithin).exists
  exact ⟨θ, l, fun i => (exists_low (X i) (Y i) p).imp fun Z z => ⟨z.1, fun j g =>
    (exists_up (X j) (Y i) (q.trans l.le)).imp fun Z' z' => ⟨z'.1, by linarith [e i j g, z.2, z'.2]⟩⟩⟩

theorem SeparatedByTest.of_boundedElementaryDivisorRank {X : N → L.Sub κ} (Y : N → L.Sub κ) (p : 0 ≤ a) (q : 0 ≤ b)
    (h : ∀ i j, G i j → boundedElementaryDivisorRank b (X j) (Y i) + δ < boundedElementaryDivisorRank a (X i) (Y i)) : SeparatedByTest G a b δ X :=
  have ⟨θ, l, h⟩ := exists_low_up p q h
  ⟨_, isNorm_ball, θ, l, fun i _ => ⟨sub (Y i) ⊔ ball 0, le_sup_right, by simpa using h i⟩⟩

theorem SeparatedByTest.of_single {X : N → L.Sub κ} (Y : L.Sub κ) (p : 0 ≤ a) (h : ∀ i j, G i j → boundedElementaryDivisorRank a (X j) Y + δ < boundedElementaryDivisorRank a (X i) Y) :
    SeparatedByTest G 0 0 δ X := by
  have ⟨θ, l, h⟩ := exists_low_up (Y := fun _ => Y) p p h
  refine ⟨_, isNorm_ball.inf (M := sub Y ⊔ ball a) (by simp), θ - a, sub_pos.2 l, fun i _ => ⟨_, inf_le_right, (h i).imp fun Z z =>
    ⟨by rw [twist_zero]; exact le_inf z.1 inf_le_right, fun j g => (z.2 j g).imp fun Z' z' => ⟨?_, z'.2⟩⟩⟩⟩
  exact (inf_le_inf_left _ inf_le_left).trans (by simpa using z'.1)

end

namespace Coords.Gauge.Even
variable [Datum] {K : Lin} [Tensor K] {ι J N : Type} [Finite J] [Finite N] {𝒞 : Coords K} {Γ : 𝒞.Gauge ι J} {P : Val K} {y : ι → CMPoint}
  {u : N → ι → Addr} {G : N → N → Prop} {a b η η' δ δ' : ℝ} (h : Γ.Even y η) (l : η < η') (d : δ' < δ)
include h l d

theorem sampled (t : ∀ i, (∃ j, G i j) → ∃ Y, Continuous Y ∧ ∀ j, G i j → Γ.result P y Y (u j) + δ ≤ Γ.result P y Y (u i)) :
    Γ.Sampled P y η' u G 0 0 δ' := by
  choose! Y c t using fun i => (em (∃ j, G i j)).elim (t i) fun n => ⟨fun _ => ⊥, continuous_const, fun j g => (n ⟨j, g⟩).elim⟩
  obtain ⟨n, w, v, e, s⟩ := h.exists_gaps l d (fun (x : N × N) t v => exc (pi fun j => P.red ((Γ.letter j).val y (u x.2 · + t) v)) (Y x.1 v)) fun x => by fun_prop
  choose Z z using fun i p => red_surjective (Y i (v p))
  refine ⟨n, w, v, e, .of_boundedElementaryDivisorRank (fun i => pi (Z i)) le_rfl le_rfl fun i j g => ?_⟩
  rw [boundedElementaryDivisorRank_pi, boundedElementaryDivisorRank_pi]
  simpa [z] using s (i, j) (i, i) (t i j g)

theorem sampled_single (Y : P.L.Sub (J × Unit)) (p : 0 ≤ a) (t : ∀ i j, G i j →
    (mean Γ.outer fun t => mean Γ.inner fun v => boundedElementaryDivisorRank a (pi fun k => P.emb ((Γ.letter k).val y (u j · + t) v)) Y) + δ ≤
      mean Γ.outer fun t => mean Γ.inner fun v => boundedElementaryDivisorRank a (pi fun k => P.emb ((Γ.letter k).val y (u i · + t) v)) Y) :
    Γ.Sampled P y η' u G 0 0 δ' := by
  obtain ⟨n, w, v, e, s⟩ := h.exists_gaps l d (fun i t v => boundedElementaryDivisorRank a (pi fun j => P.emb ((Γ.letter j).val y (u i · + t) v)) Y) fun x => by fun_prop
  refine ⟨n, w, v, e, .of_single (pi fun _ => Y) p fun i j g => ?_⟩
  rw [boundedElementaryDivisorRank_pi, boundedElementaryDivisorRank_pi]
  exact s j i (t i j g)

theorem sampled_deep (Y : N → Addr → P.L.Sub (J × Unit)) (c : ∀ i, Continuous (Y i)) (p : 0 ≤ a) (q : 0 ≤ b) (t : ∀ i j, G i j →
    (mean Γ.outer fun t => mean Γ.inner fun v => boundedElementaryDivisorRank b (pi fun k => P.emb ((Γ.letter k).val y (u j · + t) v)) (Y i v)) + δ ≤
      mean Γ.outer fun t => mean Γ.inner fun v => boundedElementaryDivisorRank a (pi fun k => P.emb ((Γ.letter k).val y (u i · + t) v)) (Y i v)) :
    Γ.Sampled P y η' u G a b δ' := by
  obtain ⟨n, w, v, e, s⟩ := h.exists_gaps l d (fun (x : Bool × N × N) t v =>
    boundedElementaryDivisorRank (cond x.1 a b) (pi fun j => P.emb ((Γ.letter j).val y (u x.2.2 · + t) v)) (Y x.2.1 v)) fun x => by fun_prop
  refine ⟨n, w, v, e, .of_boundedElementaryDivisorRank (fun i => pi fun p => Y i (v p)) p q fun i j g => ?_⟩
  rw [boundedElementaryDivisorRank_pi, boundedElementaryDivisorRank_pi]
  exact s (false, i, j) (true, i, i) (t i j g)

end Coords.Gauge.Even
end SteinbergRankThree.Separation
