import Gln.GaussianModel.RankTwo.Points.Legs.TaylorSeries
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullBound
import Gln.GaussianModel.RankTwo.Descent.Modules.Petridis

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Filter Topology ValuedField
open Maass.Reduction.ValuationRanks.Valuations (ord Numbers)

theorem excMod_le_hull {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Fintype α] [Nonempty α] {T : Set Site} {X} {A : α → K.Sub Unit} {M : K.Sub α} {θ Λ : ℝ}
    (q : α → Prop) [DecidablePred q] (c : T.Countable) (x : On Tᶜ X) (a : ∀ k, On Tᶜ (A k)) (m : On T M) (p : 0 < θ) (o : 0 < Λ) (l : Λ * rk M ≤ Fintype.card α) :
    Λ * excMod θ (X.tens M) (kernels fun k => if q k then A k else ⊤) / Fintype.card α ≤
      ((Weight.uniform α).restrict {k | q k}).hull Λ (redMod θ X) fun k => redMod θ (A k) := by
  refine Descent.le_hull_off c ((redMod θ).on x) (fun k => (redMod θ).on (a k)) o.le fun Z _ z => ?_
  have b := ball_le_raiseMod Z; have b' := raiseMod_le_ball Z; have z := (lies_raiseMod Z).2 z
  have h := len_kernels_le (M := lat X) (J := raiseMod Z) M (fun k => sub (if q k then A k else ⊤) ⊔ ball θ) fun _ => by within
  have e (Y) : len (raiseMod Z) (sub Y ⊔ ball θ) = exc Z (redMod θ Y) * θ := by
    conv_rhs => rw [← fibMod_raiseMod Z, ← fibMod_sub, excess_fibMod _ _ p, inf_of_le_left b', div_mul_cancel₀ _ p.ne']
  have e' : len (lat X) (raiseMod Z) = exc (redMod θ X) Z * θ := by rw [excess_eq_len _ _ p, raiseMod_redMod _ p, len_sup_of_le b, div_mul_cancel₀ _ p.ne']
  simp only [e, e', ← Finset.sum_mul, ← mul_assoc, ← add_mul, ← div_le_iff₀ p] at h
  have k (B : α → K.Sub Unit) : (kernels fun k => sub (B k) ⊔ ball θ) = sub (kernels B) ⊔ ball θ := by simp [kernels, pi_sup, reindex_sup]
  have n : (0 : ℝ) < Fintype.card α := by simp [Fintype.card_pos]
  have := exc_nonneg (redMod θ X) Z
  rw [k, lat_product_lat, lat, ← excess_fibMod _ _ p, fibMod_sub, fibMod_sub, ← excMod_eq_excess _ _ p] at h
  grw [h, mul_add, ← mul_assoc, l, add_div, mul_div_cancel_left₀ _ n.ne', mul_div_assoc, Weight.share, Weight.restrict_apply, Weight.uniform_apply]
  gcongr with k; split_ifs with h <;> simp [h, excess_eq_rank_sub_rank_inf₂]

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] (W : AllFields τ L) (x : PrimePlace L) {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ}

theorem exists_atPlace : ∃ (K : Lin) (_ : Tensor K) (_ : ValuedField K) (ρ : Galois.Point L K), 0 < ord (power W x.1 1) x.2 →
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) (X) {θ}, 0 < θ → test θ m (ρ X) = testAt (power W x.1 1) x.2 θ m X := by
  by_cases h : 0 < ord (power W x.1 1) x.2
  · obtain ⟨V, -⟩ := ValuedLimits.of_places (hyperfilter ℕ) (fun _ => L) (fun _ => Numbers.power W x.1 one_pos) (fun _ => x.2) (θ := fun _ => 1)
      (.of_forall fun _ => ⟨h, one_pos⟩)
    exact ⟨V.K, _, _, V.diagPoint, fun _ _ _ _ _ m X _ p => V.diagPoint_apply X ▸ V.test_lim_eq (by simp) p⟩
  · exact ⟨_, inferInstance, inferInstance, (Classical.arbitrary (Far W)).limit.diagPoint, fun k => (h k).elim⟩

def AtPlace : Lin := (exists_atPlace W x).choose
instance : Tensor (AtPlace W x) := (exists_atPlace W x).choose_spec.choose
instance : ValuedField (AtPlace W x) := (exists_atPlace W x).choose_spec.choose_spec.choose
@[irreducible] def toPlace : Galois.Point L (AtPlace W x) := (exists_atPlace W x).choose_spec.choose_spec.choose_spec.choose

variable {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

def unitAt : ℝ := Q.unit x / ord (power W x.1 1) x.2

variable {W x Q}

theorem test_toPlace (o : 0 < ord (power W x.1 1) x.2) (p : 0 < θ) (m : Mat ι κ) (X) : test θ m (toPlace W x X) = testAt (power W x.1 1) x.2 θ m X := by
  unfold toPlace; exact (exists_atPlace W x).choose_spec.choose_spec.choose_spec.choose_spec o m X p

theorem excMod_toPlace (u : 0 < unitAt W x Q) (p : 0 < θ) (X Y : L.Sub ι) : excMod (θ * unitAt W x Q) (toPlace W x X) (toPlace W x Y) = Q.reductionRankModulo x θ X Y := by
  obtain ⟨a, o⟩ := (div_pos_iff.1 u).resolve_right fun h => h.1.not_ge (Square.Crossings.unit_nonneg x)
  have q := mul_pos p u
  have e : θ * Q.unit x = ord (power W x.1 1) x.2 * (θ * unitAt W x Q) := by unfold unitAt; field
  rw [Square.reductionRankModulo, e, excTo_eq_testAt _ _ q.le, mul_div_cancel_left₀ _ (by positivity), ← Tests.excess_of_ultrapower _ _ q, Tests.exc, Tests.exc, ← Lax.map_prod,
    Spec.rk_eq, ← test_toPlace o q]

end RankTwoForms.Lift.Near
