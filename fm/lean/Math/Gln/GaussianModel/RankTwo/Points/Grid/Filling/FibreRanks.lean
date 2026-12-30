import Gln.GaussianModel.RankTwo.Points.Grid.LengthComparison
import Gln.GaussianModel.RankTwo.Points.Cuts.RowFibreFilling
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Topology
open Finset hiding pi
open Filter hiding pi

variable {K : Lin} [Tensor K] {α β : Type} {s : Finset α} {t : Finset β} {S : Set Site} {X X' Q : K.Sub Unit} {A E : α → K.Sub Unit} {τ Θ x x' : ℝ}

theorem excess_sup_indep₂ (h : Indep X Q := by sites) (h' : Indep X' Q := by sites) : exc (Q ⊔ X) (Q ⊔ X') = exc ⊤ Q * exc X X' := by
  simpa [sup_comm, mul_comm, excess_of_ge₂ (le_top (a := Q))] using excess_sup_pow₂ h h'

theorem top_sup_indep (h : Indep X Q := by sites) : exc ⊤ (Q ⊔ X) = exc ⊤ Q * exc ⊤ X := by simpa using excess_sup_indep₂ (X := ⊤) (by simp) h

theorem finsetInf_sup_indep (q : On S Q) (e : ∀ k, On Sᶜ (E k)) : s.inf (Q ⊔ E ·) = Q ⊔ s.inf E := by
  induction s using cons_induction with
  | empty => simp
  | cons k s _ ih => simp only [inf_cons, ih]; simpa [sup_comm] using (inf_sup_pow (X := E k) (X' := s.inf E) (Q := Q) (by sites) (by sites)).symm

theorem excess_finsetInf_le_card (e : ∀ k, exc ⊤ (E k) = x) : exc X (s.inf E) ≤ #s * x := by
  grw [le_top (a := X)]; simpa [e] using exc_finsetInf_le_sum₂ (s := s) (a := fun _ => ⊤) (b := E)

theorem excess_mul_excess_le {U U' : α → β → K.Sub Unit} (p : On S X) (p' : On Sᶜ X') (u : ∀ r c, On S (U r c)) (u' : ∀ r c, On Sᶜ (U' r c))
    (e : ∀ r c, exc ⊤ (U r c) = x) (e' : ∀ r c, exc ⊤ (U' r c) = x') (s : Finset α) (t : Finset β) (r₀ c₀) :
    exc X (s.inf (U · c₀)) * exc X' (t.inf (U' r₀)) ≤ exc (X ⊓ X') ((s ×ˢ t).inf fun k => U k.1 k.2 ⊔ U' k.1 k.2) +
      ∑ k ∈ s ×ˢ t, (x * exc (U' k.1 k.2) (U' r₀ k.2) + x' * exc (U k.1 k.2) (U k.1 c₀)) := by
  have a : On S (s.inf (U · c₀)) := by sites
  have b : On Sᶜ (t.inf (U' r₀)) := by sites
  have m := excess_inf_sup_pow p a p' b
  have d : s.inf (U · c₀) ⊔ t.inf (U' r₀) = (s ×ˢ t).inf fun k => U k.1 c₀ ⊔ U' r₀ k.2 := by
    simp only [inf_product_left, finsetInf_sup_indep (u _ c₀) (u' r₀), sup_comm _ (t.inf _), finsetInf_sup_indep b (E := (U · c₀)) (by sites)]
  rw [pow_unit, pow_unit, d] at m; rw [← m]
  refine (excess_triangle₄ ..).trans (add_le_add le_rfl ((exc_finsetInf_le_sum₂ ..).trans (sum_le_sum fun ⟨r, c⟩ _ => ?_)))
  grw [excess_triangle₄ _ (U r c ⊔ U' r₀ c)]; dsimp only
  rw [excess_sup_indep₂, sup_comm, sup_comm _ (U' r₀ c), excess_sup_indep₂, e, e']

variable [ValuedField K]

theorem excess_top_red : exc ⊤ (red X) = exc ⊤ X := by simp [exc]

theorem mul_excess_le_lenAt (l : τ < Θ) : (Θ - τ) * exc (red X) (s.inf fun k => red (E k)) ≤ lenAt s Θ (twist τ (lat X)) E := by
  refine le_of_tendsto (x := 𝓝[<] Θ) (tendsto_nhdsWithin_of_tendsto_nhds (((continuous_sub_right τ).tendsto Θ).mul_const _)) ?_
  filter_upwards [Ioo_mem_nhdsLT l] with t m
  refine le_trans ?_ (mul_excess_lead_le _ _ m.1.le (by within [ball_le_inf s Θ E]))
  refine mul_le_mul_of_nonneg_left (excess_mono₃ (by simp) (Finset.le_inf fun k h => (lead_mono le_rfl (inf_le h)).trans ?_)) (sub_nonneg.2 m.1.le)
  rw [sup_comm, lead_sup_ball _ m.2, lead_sub]

theorem exc_leadValues_le_sum_sub (e : ∀ k, On S (E k)) (a : ∀ k, On Sᶜ (A k))
    (h : ∀ Θ > τ, (Θ - τ) * x ≤ lenAt s Θ (ball 0 ⊓ s.inf fun k => ball τ ⊔ sub (E k)) fun k => E k ⊔ A k) :
    exc ⊤ (leadValues τ (fun k : s => E k) ⊔ pi fun k : s => red (A k)) ≤ ∑ k ∈ s, exc ⊤ (E k) * exc ⊤ (A k) - x := by
  let D := pi fun k : s => E k ⊔ A k
  let I : K.Mod (s × Unit) := (ball 0 : K.Mod Unit).map (.pull Prod.snd) ⊔ sub (pi fun k : s => E k)
  have r : red D = red (pi fun k : s => E k) ⊔ pi fun k : s => red (A k) := by
    simp only [D, red.map_pi, ← pi_sup]; congr 1; funext k; exact red.map_sup_of_indep (by sites)
  have : x ≤ exc (fib (twist (-τ) I ⊓ ball 0)) (fib (sub D)) := by
    refine ge_of_tendsto (tendsto_len_sup_div inf_le_right _) (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => (le_div_iff₀' p).2 ?_)
    have c (Θ) (E : α → K.Sub Unit) : (s.inf fun k => ball Θ ⊔ sub (E k)) = (sub (pi fun k : s => E k) ⊔ ball Θ).comap (.pull Prod.snd) := by
      rw [sup_comm, sub.map_pi, ← pi_ball, ← pi_sup]; ext; simp [-pi_ball]
    have h := h (τ + t) (by linarith)
    rw [add_sub_cancel_left, lenAt, c, c, ← len_map _ (ball 0 ⊓ _) (sub D ⊔ ball (τ + t))] at h
    have le : sub (pi fun k : s => E k) ≤ sub D := sub.mono (Lin.Sub.pi_le_pi.2 fun _ => le_sup_left)
    rw [← len_twist τ (twist (-τ) I ⊓ ball 0) (sub D ⊔ ball t), ← len_sup_of_le (le_twist_iff.2 (le_sup_of_le_left (twist_le_sub.2 le)))]
    simp only [Hom.map_inf, (twist τ).map_sup (sub D), twist_twist, add_neg_cancel, twist_zero, twist_ball, twist_sub, add_zero]
    refine h.trans (len_mono_left ?_ _ (by within))
    rw [inf_sup_assoc_of_le _ le_sup_right, sup_comm (ball τ)]
    exact le_inf (le_sup_of_le_left (by gcongr; exact inf_le_left)) (by rintro _ ⟨_, m, rfl⟩; exact m.2)
  rw [fib_inf_ball, fib_sub] at this
  have d : exc ⊤ (red D) = ∑ k ∈ s, exc ⊤ (E k) * exc ⊤ (A k) := by
    rw [← pi_top, red.map_pi, excess_pi₂, ← sum_coe_sort s]; congr 1 with k; rw [excess_top_red, top_sup_indep]
  have l : red (pi fun k : s => E k) ≤ leadValues τ fun k : s => E k := (lead_sub τ _).ge.trans (lead_mono le_rfl le_sup_right)
  grw [this, ← d]; rw [← sup_of_le_left l, sup_assoc, ← r]
  simp only [exc, top_sup_eq, leadValues, lead, I]; linarith

end RankTwoForms.Points.Grid
