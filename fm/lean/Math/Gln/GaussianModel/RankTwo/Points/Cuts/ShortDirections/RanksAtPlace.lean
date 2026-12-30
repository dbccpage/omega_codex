import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.Defs
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.FullSets
import Gln.GaussianModel.RankTwo.Points.Rows.IntegralMatrixAction
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ReductionDistance

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations GaussianFoundations.Motives Maass Planes Points.Rows Finset Lin.Sub
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Q : Width τ} (Φ : Frame W Q) {α : Type} [Fintype α]
  {A : Qbar → L.Sub Unit} {S T U : Finset Qbar} {ε e θ θ' r : ℝ}

theorem jointRank_le_add (V v) (l : θ ≤ θ') (E E' : α → L.Sub Unit) :
    jointRank (testAt V v) θ E ≤ jointRank (testAt V v) θ' E' + (testAt V v).dist θ (pi E) (pi E') :=
  (testAt_excess_triangle V v θ _ (pi E') _).trans (add_le_add (testAt_excess_mono V v l le_rfl le_rfl) (testAt_excess_swap_le_dist ..))

theorem jointRank_perm (V v g) (E : α → L.Sub Unit) : (jointRank (testAt V v) θ fun j => perm g (E j)) = jointRank (testAt V v) θ E := by
  rw [jointRank, jointRank, ← testAt_excess_perm V v θ _ (pi E) g]; congr 1 <;> simp

variable (D : Depth W)

theorem jointRank_eq (E : α → L.Sub Unit) : jointRank (testAt (power W D.p 1) D.v) D.Θ E = exc ⊤ (univ.inf fun j => D.red (E j)) := by
  have e : D.red (map (.pull Prod.snd) ⊤ : L.Sub (α × Unit)) = map (.pull Prod.snd) ⊤ := by rw [redAt_map _ Neutral.top]; simp
  have h := GaussianFoundations.Reduction.rk_inf_comap (.pull Prod.snd) ⊤ (pi fun j => D.red (E j))
  rw [show comap (.pull Prod.snd) (pi fun j => D.red (E j)) = univ.inf fun j => D.red (E j) by ext; simp] at h
  rw [jointRank, testAt_excess_eq_excess_redAt power_one_nonneg D.lies D.pos, e, Lax.map_pi, excess_eq_rank_sub_rank_inf₂ ⊤, h]; ring

variable [Q.Linear] (on : ∀ z, On Φ.sitesᶜ (A z))
include on

theorem jointRank_eq_zeros {c : α → Qbar} (n : Nodes (IntegralAtPrime W D.p) S) (h : ∀ z, z ∈ S ↔ ∃ j, c j = z) (o : 0 ≤ ε) (l : ε ≤ 1) :
    (jointRank (testAt (power W D.p 1) D.v) D.Θ fun j => Φ.kernel Unit 1 (c j) ε ⊔ A (c j)) = exc ⊤ (zeros (D.acts Φ) Unit (D.red <| A ·) S ε) := by
  have e (j) : D.red (Φ.kernel Unit 1 (c j) ε ⊔ A (c j)) = ((D.acts Φ).jet Unit (c j) ε).preimage (D.red (A (c j))) := by
    have p := n.integral _ ((h _).2 ⟨j, rfl⟩)
    have k := (D.acts Φ).polys_inf_preimage (κ := Unit) p o zero_le_one (D.stable Φ (on_redAt (on (c j))))
    rw [redAt_sup_indep (On.indep_compl Φ.on_kernel (on _))]
    simp only [Acts.kernel, Acts.polys_eq_top _ (show Nat.card Unit ≤ (1 : ℝ) by simp), top_inf_eq, pow_unit] at k ⊢
    rw [k]; exact congrArg (· ⊔ _) (Φ.redAt_ker_jet _ _ _ p o (by simpa))
  rw [jointRank_eq]; congr 1; ext; simp [mem_zeros, h, e]

theorem three_ranks {n : ℕ} {v} (a : Nodes (IntegralAtPrime W D.p) S) (b : Nodes (IntegralAtPrime W D.p) U) (s : T ⊆ U) (d : ∀ z ∈ U, ∀ y ∈ S, Distinct (IntegralAtPrime W D.p) z y) (o : 0 ≤ ε)
    (o' : 0 ≤ e) (l : ε ≤ 1) (rank : ∀ z, rk (A z) = 1 - r) (m : 1 + #S * ε ≤ v) (m' : 1 + #T * e ≤ v) (l' : v ≤ n) [DecidableEq Qbar] :
    let ρ (S ε) := exc ⊤ (zeros (D.acts Φ) Unit (D.red <| A ·) S ε);
    #S * ε * r + ρ T e + ρ (U \ T) e ≤ ρ S ε + Line.rankOn Φ.toActs (Fin n) v ⊤ A (S.disjSum U) (Sum.elim id id) (Sum.elim (fun _ => ε) fun _ => e) := by
  intro ρ
  have st (z) := D.stable Φ (on_redAt (on z))
  have l' : v ≤ Nat.card (Fin n) := by simpa
  have one : (1 : ℝ) ≤ Nat.card (Fin n) := (le_add_of_nonneg_right (by positivity)).trans (m.trans l')
  have eq {S ε} (a : Nodes (IntegralAtPrime W D.p) S) : ρ S ε = exc ((D.acts Φ).polys (Fin n) 1) (zeros (D.acts Φ) _ (D.red <| A ·) S ε) := by
    simp only [ρ]; rw [← (D.acts Φ).polys_eq_top (κ := Unit) (v := 1) (by simp)]
    exact le_antisymm (exc_polys_zeros_le _ st a zero_le_one one) (exc_polys_zeros_le _ st a zero_le_one (by simp))
  rw [eq a, eq (b.mono s), eq (b.mono sdiff_subset)]
  refine (three_sets _ st a (b.mono s) (b.mono sdiff_subset) (fun z m => d z (s m))
    (fun z m y k => b.distinct (mem_sdiff.1 m).1 (s k) (ne_of_mem_of_not_mem k (mem_sdiff.1 m).2).symm) zero_le_one o o' (fun z => ?_) m m' l').trans ?_
  · rw [excess_eq_rank_sub_rank_inf₂, D.rk_polys_inf Φ (on_redAt (on z)) o (l.trans one), Acts.rk_polys _ o (l.trans one), Spec.rk_eq, rank]; linarith
  refine add_le_add le_rfl (le_trans (excess_mono₃ ?_ ?_) (D.red.excess_spec_le ..))
  · simp [← D.red_polys Φ (show 0 ≤ v from le_trans (by positivity) m)]
  have k {j} (m : j ∈ S.disjSum U) (p : Powers (IntegralAtPrime W D.p) (j.elim id id)) :=
    (Φ.reducesAt_jet (κ := Fin n) power_one_nonneg D.lies (mul_pos D.lies D.pos) p).mapsTo fun x h =>
      (Line.mem_conditions Φ.toActs (A := A) (c := Sum.elim id id) (ε := Sum.elim (fun _ => ε) fun _ => e)).1 h j m
  simp only [Lax.map_pow] at k
  intro x h
  simp only [Lin.Sub.mem_inf, mem_zeros]
  have u (z) (m : z ∈ U) := k (inr_mem_disjSum.2 m) (b.integral z m) x h
  exact ⟨fun z m => k (inl_mem_disjSum.2 m) (a.integral z m) x h, fun z m => u z (s m), fun z m => u z (mem_sdiff.1 m).1⟩

end RankTwoForms.Points.Knives.Short
