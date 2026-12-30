import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.IndependentBits

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub GaussianFoundations.Flag Maass MeasureTheory
variable {L : Lin} [World L] {P Λ : Type} [Fintype P] [Fintype Λ] [DecidableEq Λ] {η C : ℝ} {n : ℕ}

section
variable {Q : Partition L P} {S : Set Site} (q : Q.In (On S)) {G : Flag (L.Sub Unit)} {f : P → ℝ}
  (free : ∀ t, ∃ Y : P → L.Sub Unit, (∀ a, On Sᶜ (Y a)) ∧ G t = Q.mix Y) (mean : ∀ a, G.meanOn (Q a) = rk (Q a) * f a)
include q free mean

theorem meanOn_le_label {X : L.Sub Unit} (o : On S X) : G.meanOn X ≤ ((parts Unit Q).label f).meanOn X := by
  classical
  have parts_eq : ⇑(parts Unit Q) = Q := funext fun _ => pow_unit _
  have l : X ≤ univ.sup Q := Q.sup_eq ▸ le_top
  generalize (univ : Finset P) = s at l
  induction s using Finset.induction_on_min_value f generalizing X with
  | empty => simp_all
  | insert a s n least h =>
    let p : L.Map Unit Unit := proj Q a
    have op : (On S).HasMap p := hasMap_proj Q q a
    have h := h ((On S).inf o (op.preimage (On S).bot)) <| (inf_le_inf_right _ l).trans <| by
      rw [← parts_eq, show p.preimage ⊥ = _ from ker_projAlong _, Summands.sup_inter]; exact sup_mono (by intro; simp; tauto)
    have w : rk (p.image X) / rk (Q a) * rk (Q a) = rk (p.image X) := div_mul_cancel_of_imp fun z => by
      rw [rk_eq_zero, ← le_bot_iff] at z ⊢
      exact Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (z (pow_unit (Q := Q a) ▸ proj_mem Q a x))
    have := ((G.integrates_meanOn X).sub (G.integrates_meanOn (X ⊓ p.ker))).le ((G.integrates_meanOn (Q a)).mul (rk (p.image X) / rk (Q a))) fun t => by
      obtain ⟨Y, y, e⟩ := free t
      have k : p.image (G t ⊓ X) ≤ p.image X ⊓ Y a :=
        le_inf (p.image_mono inf_le_right) (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ((mem_mix Q).1 (e ▸ m.1) a))
      have k := (rk_mono k).trans_eq (On.indep_compl (op.image o) (y a)).rk_inf
      have r := p.rk_exact (G t ⊓ X)
      rw [inf_assoc] at r; rw [← w] at k
      rw [show rk (G t ⊓ Q a) = _ from e ▸ Q.mix_inf_event_unit Y a ▸ (q.off (y a) a).rk_inf]
      split <;> linarith [p.rk_exact X]
    rw [mean, ← mul_assoc, w] at this
    have k := ((Flag.const (f a)).integrates_meanOn (p.image X)).le
      ((((parts Unit Q).label f).integrates_meanOn X).sub (((parts Unit Q).label f).integrates_meanOn (X ⊓ p.ker))) fun t => by
        rw [const_apply]; split
        · have : X ≤ (parts Unit Q).label f t := l.trans (by rw [Summands.label_apply, parts_eq]; exact sup_mono (by intro; simp; grind))
          rw [← inf_assoc, inf_eq_right.2 this, top_inf_eq]; split <;> linarith [p.rk_exact X]
        · rw [bot_inf_eq, rk_bot, ← inf_assoc]; split <;> linarith [p.rk_exact X, rk_mono (inf_le_left (a := (parts Unit Q).label f t ⊓ X) (b := p.ker))]
    rw [meanOn_const] at k; linarith

theorem pair_le_label {F : Flag (L.Sub Unit)} (o : ∀ u, On S (F u)) : pair F G ≤ pair F ((parts Unit Q).label f) := by
  have : G.mean = ∑ a, G.meanOn (Q a) := G.integrates_mean.unique (.sum _ fun a => G.integrates_meanOn (Q a)) fun t => by
    obtain ⟨Y, -, e⟩ := free t
    simp [e, rk_mix_eq_sum, Q.sum_rk]
  rw [F.pair_comm, F.pair_comm]
  exact (integrates_pair ..).le (integrates_pair ..) fun u => by simpa [this, mean, Summands.mean_label] using meanOn_le_label q free mean (o u)

end

variable {h : HardFlag L C n} (D : Fibre h Unit Λ)

structure Fibre.Splitting where
  E : Partition L (Record Λ h.R)
  free (ρ) : D.Free (E ρ)
  le (ρ) : E ρ ≤ D.upper ρ
  disjoint (ρ) : D.lower ρ ⊓ E ρ = ⊥

namespace Fibre.Splitting
variable {D} (s : D.Splitting)

theorem sup_eq (ρ) : D.lower ρ ⊔ s.E ρ = D.upper ρ := by
  have l (ρ) := sup_le (D.lower_le_upper ρ) (s.le ρ)
  refine eq_of_le_of_rk_le (l ρ) ((sum_eq_sum_iff_of_le fun ρ _ => rk_mono (l ρ)).1 ?_ ρ (mem_univ _)).ge
  have := D.sum_rk_member
  simp [fun ρ => eq_sub_of_add_eq (rk_sup_add_inf (D.lower ρ) (s.E ρ)), s.disjoint, sum_add_distrib, s.E.sum_rk] at *; linarith

theorem rk_inf {ρ} (Y : D.Member ρ) : rk (Y.1 ⊓ s.E ρ) = rk Y := by
  have a := rk_sup_add_inf (D.lower ρ) (s.E ρ)
  have b := rk_sup_add_inf Y.1 (s.E ρ)
  rw [(sup_le Y.le (s.le ρ)).antisymm ((s.sup_eq ρ).ge.trans (sup_le_sup_right (by simpa [D.lower_le_upper] using Y.ge) _))] at b
  rw [s.sup_eq, s.disjoint, rk_bot] at a; rw [D.rk_eq]; linarith

def lift (Y : ∀ ρ, D.Member ρ) : L.Sub Unit := s.E.mix fun ρ => (Y ρ).1

theorem rk_lift (Y) : rk (s.lift Y) = ∑ ρ, rk (Y ρ) := by simp only [lift, rk_mix_eq_sum, rk_inf]

theorem rk_lift_inf (Y) {X : L.Sub Unit} (e : (s.E.mix fun _ => X) = X) : rk (s.lift Y ⊓ X) = ∑ ρ, rk (Y ρ ⊓ D.gr ρ X) := by
  have : X = s.lift (D.gr · X) := eq_of_le_of_rk_le (e.ge.trans <| s.E.mix_le_iff'.2 fun ρ => le_trans
    (le_inf (inf_le_inf le_sup_left ((pow_unit _).trans_le (s.le ρ))) inf_le_right) (s.E.inf_le_mix (fun ρ => (D.gr ρ X).1) ρ))
    (by simpa [rk_lift] using (D.grades.rk_eq X).le)
  conv_lhs => rw [this]
  rw [← s.rk_lift]; exact congrArg rk (s.E.mix_inf ..).symm

theorem free_lift {Y : ∀ ρ, D.Member ρ} (f : ∀ ρ, D.Free (Y ρ).1) : D.Free (s.lift Y) := by
  choose U u e using f
  choose V v e' using s.free
  refine ⟨fun π => univ.sup fun ρ => U ρ π ⊓ V ρ π, fun π => by in_class, ?_⟩
  rw [Partition.mix_finsetSup _ fun π ρ _ => D.apart (by in_class), lift, s.E.mix_unit]; simp only [e, e', Partition.mix_inf]

theorem recorded {F : Flag (L.Sub Unit)} (split : ∀ u, (s.E.mix fun _ => F u) = F u) (d : d2 F h.F ≤ η) : D.Recorded (2 * η) := by
  intro G f free mean
  have m (T) : (∑ ρ, (G ρ).law).real T = ∑ ρ, (G ρ).law.real T := by simp [measureReal_def, ENNReal.toReal_sum]
  obtain ⟨G', e⟩ : ∃ G' : Flag (L.Sub Unit), ∀ t, G' t = s.lift (G · t) :=
    ⟨⟨_, fun _ _ l => s.E.mix_mono fun ρ => (G ρ).antitone l, ∑ ρ, (G ρ).law, inferInstance, by simpa [m] using D.grades.rk_eq ⊤,
      fun t => .trans (by simp [m]) (s.rk_lift (G · t)).symm,
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_finsetSum_measure.2 fun ρ _ => (G ρ).integrable_sq)⟩, fun _ => rfl⟩
  have norm : pair G' G' = ∑ ρ, 1 * pair (G ρ) (G ρ) := pair_of_ranks (by simp) fun a b => by
    simp only [e, one_mul, ← s.rk_lift]; exact congrArg rk (s.E.mix_inf ..).symm
  have p : pair G' F = ∑ ρ, 1 * pair (G ρ) (F.map (D.gr ρ)) := pair_of_ranks (by simp) fun a b => by simp [e, s.rk_lift_inf _ (split b)]
  have H (π) (Y : ∀ ρ, D.Member ρ) : rk (s.lift Y ⊓ h.H π) = ∑ ρ, rk (Y ρ ⊓ D.summands ρ π) := by
    have l (ρ) : D.summands ρ π ≤ D.gr ρ (h.H π) := by
      rw [Between.le_def, val_summands, val_gr, D.H_eq, pow_unit, ← below_inf_upper]
      exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
    have k (ρ) := eq_of_le_of_rk_le (l ρ) ((sum_eq_sum_iff_of_le fun ρ _ => rk_mono (l ρ)).1
      (by simpa [D.sum_weight] using (D.grades.rk_eq (h.H π)).symm) ρ (mem_univ _)).ge
    simp only [k]; refine s.rk_lift_inf _ ?_
    choose V v e using s.free
    have := congr($(s.E.sup_eq) ⊓ h.partition π)
    rw [funext e, ← Partition.mix_finsetSup _ fun π ρ _ => D.apart (v ρ π), Partition.mix_inf_event_unit,
      isProduct_inf.finsetSup fun ρ _ => D.apart (v ρ π) π, top_inf_eq] at this
    exact (s.E.mix_unit _).trans <| .trans (sup_congr rfl fun ρ _ => by rw [inf_comm, e]; exact h.partition.mix_inf_event_unit ..) this
  have l := pair_le_label (Q := h.partition) (G := G') (f := f) D.on_H (fun t => e t ▸ s.free_lift (free · t)) (fun π =>
    ((G'.integrates_meanOn _).unique (.sum univ fun ρ => (G ρ).integrates_meanOn (D.summands ρ π)) fun t => by
      simp [e, H, D.sum_weight]).trans (by simpa using mean π)) D.on_F
  have a := (le_abs_self _).trans ((abs_pair_sub_le F h.F G').trans (mul_le_mul_of_nonneg_right d (by simp)))
  have b := (sum_le_sum fun ρ (_ : ρ ∈ univ) => (le_abs_self _).trans (abs_pair_sub_le (D.F₁ ρ) (F.map (D.gr ρ)) (G ρ))).trans (Real.sum_mul_le_sqrt_mul_sqrt ..)
  have c : √(∑ ρ, d2 (D.F₁ ρ) (F.map (D.gr ρ)) ^ 2) ≤ η := le_trans (Real.sqrt_le_iff.2 <| by
    simpa [Fibre.F₁, show h.F.map (powMap Unit) = h.F from Flag.ext fun _ => pow_unit _, d2_comm F] using D.grades.d2_sq_le h.F F) d
  simp only [one_mul, pair_self, G'.pair_comm, (G _).pair_comm, Nat.card_unique, Nat.cast_one] at norm p ⊢
  simp only [← norm, Real.sqrt_sq G'.norm_nonneg, sum_sub_distrib] at b ⊢
  linarith [mul_le_mul_of_nonneg_right c G'.norm_nonneg]

end Fibre.Splitting
end GaussianFoundations.Points.Construction.Recording
