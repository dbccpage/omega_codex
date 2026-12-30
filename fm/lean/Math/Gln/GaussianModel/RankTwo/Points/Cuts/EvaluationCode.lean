import Gln.GaussianModel.RankTwo.Points.Cuts.Chains
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace RankTwoForms.Points.Knives
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
open Finset hiding pi
variable {K : Lin} [Tensor K] {α ι : Type} [Fintype α] [Finite ι] {S : Set Site} {C : K.Sub (α × Unit)} {Y Z : K.Sub Unit} {A B E : α → K.Sub Unit} {x μ : ℝ}

theorem exc_eq_exc_sup_add_of_le {X Y : K.Sub ι} (l : Y ≤ X) (Z) : exc X Z = exc X (Y ⊔ Z) + exc Y Z := by simp [exc, ← sup_assoc, sup_eq_left.2 l]

theorem pow_eq_pi {L : Lin} (Y : L.Sub Unit) : Y.pow (α × Unit) = pi fun _ => Y := by ext; simp [Unique.forall_iff]

theorem pi_le_pi {L : Lin} {X Y : α → L.Sub ι} (h : ∀ c, X c ≤ Y c) : pi X ≤ pi Y := fun _ m => Lin.Sub.mem_pi.2 fun c => h c (Lin.Sub.mem_pi.1 m c)

theorem corank_mul_le (y : On S Y) (a : ∀ c, On S (A c)) (o : On Sᶜ C) (p : 0 ≤ x) :
    exc (Y.pow _) (C ⊓ Y.pow _ ⊔ pi A) ≤ x * exc ⊤ C + ∑ c, max (exc Y (A c) - x) 0 := by
  classical
  let W (s : Finset α) : K.Sub (α × Unit) := pi fun c => if c ∈ s then ⊤ else ⊥
  have h : C ⊔ W univ = ⊤ := top_unique (le_sup_of_le_right fun _ _ => by simp [W])
  generalize (univ : Finset α) = s at h ⊢
  induction s using Finset.induction generalizing C with
  | empty =>
    rw [show W ∅ = ⊥ by simp only [W, notMem_empty, ite_false, ← pow_eq_pi]; simp, sup_bot_eq] at h
    simp [h, excess_eq_zero₂.2 le_sup_left]
  | insert c s n ih =>
    have ow : On Sᶜ (W {c}) := (On _).pi fun _ => by split <;> sites
    have o' := (On _).sup o ow
    have next := ih o' <| by
      rw [← h, sup_assoc, ← pi_sup]; congr 2; funext j; by_cases j = c <;> simp [*]
    have one : exc (C ⊔ W {c}) C ≤ 1 := (excess_sup_le₂ ..).trans <| by
      grw [excess_self₃, excess_le_rk₂]; simp [W, apply_ite rk]
    have split := exc_eq_exc_sup_add_of_le (le_top : C ⊔ W {c} ≤ ⊤) C
    rw [sup_eq_left.2 (le_sup_left : C ≤ C ⊔ W {c})] at split
    have ac := a c
    have step : exc ((C ⊔ W {c}) ⊓ Y.pow _) (C ⊓ Y.pow _ ⊔ pi A) ≤ exc (C ⊔ W {c}) C * exc Y (A c) := by
      have i : (C ⊔ W {c}) ⊓ (Y ⊓ A c).pow _ ≤ C ⊓ Y.pow _ ⊔ pi A := by
        rw [sup_inf_pow (by sites) (by sites), pow_eq_pi, pow_eq_pi, ← pi_inf]
        exact sup_le_sup (inf_le_inf_left _ (pi_le_pi fun _ => inf_le_left)) (pi_le_pi fun j => by by_cases j = c <;> simp [*])
      have l : (Y ⊓ A c).pow (α × Unit) ≤ Y.pow _ := by rw [pow_eq_pi, pow_eq_pi]; exact pi_le_pi fun _ => inf_le_left
      have m := RankLattice.rk_sup_add_inf (C ⊓ Y.pow _) ((C ⊔ W {c}) ⊓ (Y ⊓ A c).pow _)
      have k : C ≤ C ⊔ W {c} := le_sup_left
      generalize C ⊔ W {c} = D at *
      rw [show C ⊓ Y.pow _ ⊓ (D ⊓ (Y ⊓ A c).pow _) = C ⊓ (Y ⊓ A c).pow _ by order] at m
      refine (excess_mono₃ le_rfl (sup_le le_sup_left i)).trans ?_
      rw [excess_of_ge₂ (by order), excess_of_ge₂ k, excess_eq_rank_sub_rank_inf₂ Y]
      simp (disch := sites) only [rk_inf_pow] at m ⊢; linarith
    have := exc_eq_exc_sup_add_of_le (inf_le_right : (C ⊔ W {c}) ⊓ Y.pow _ ≤ _) (C ⊓ Y.pow _ ⊔ pi A)
    rw [← sup_assoc, sup_eq_left.2 (inf_le_inf_right (Y.pow _) (le_sup_left : C ≤ C ⊔ W {c}))] at this
    rw [sum_insert n, split]
    nlinarith [exc_nonneg (C ⊔ W {c}) C, le_max_right (exc Y (A c) - x) 0, le_max_left (exc Y (A c) - x) 0]

theorem code_step (l : Z ≤ Y) (y : On S Y) (a : ∀ c, On S (A c)) (o : On Sᶜ C) (b : ∀ c, On Sᶜ (B c)) (p : 0 ≤ x)
    {T} (y' : On T Y) (z : ∀ c, On T (Z ⊔ (A c ⊔ B c))) (e : ∀ c, On Tᶜ (E c)) (jet : ∀ c, exc ⊤ (E c) = μ) :
    μ * ∑ c, exc Y (Z ⊔ (A c ⊔ B c)) ≤ exc (C ⊓ Y.pow _) (pi fun c => E c ⊔ A c) - exc (C ⊓ Z.pow _) (pi fun c => E c ⊔ A c) +
      (x * exc ⊤ (C ⊔ pi B) + ∑ c, max (exc Y (A c) - x) 0) := by
  let D := pi fun c => Z ⊔ (A c ⊔ B c) ⊔ E c
  have whole : exc (Y.pow _) D = μ * ∑ c, exc Y (Z ⊔ (A c ⊔ B c)) := by
    rw [pow_eq_pi, excess_pi₂, mul_sum]
    exact sum_congr rfl fun c _ => by simpa only [pow_unit, inf_top_eq, jet, mul_comm] using excess_inf_sup_pow y' (z c) (On _).top (e c)
  have ob : On Sᶜ (pi B) := (On _).pi b
  have corank := corank_mul_le y a ((On _).sup o ob) p
  rw [sup_inf_pow (by sites) (by sites), sup_assoc] at corank
  have l' : Z.pow (α × Unit) ≤ Y.pow _ := by rw [pow_eq_pi, pow_eq_pi]; exact pi_le_pi fun _ => l
  rw [← whole, exc_eq_exc_sup_add_of_le (inf_le_inf_left C l'), add_sub_cancel_right, exc_eq_exc_sup_add_of_le (inf_le_right : C ⊓ Y.pow _ ≤ _), add_comm]
  refine add_le_add (excess_mono₃ le_rfl (sup_le (inf_le_of_right_le ?_) (pi_le_pi fun _ => by order))) (le_trans (excess_mono₃ le_rfl ?_) corank)
  · rw [pow_eq_pi]; exact pi_le_pi fun _ => by order
  · exact sup_le_sup_left (sup_le (inf_le_of_left_le (pi_le_pi fun _ => by order)) (pi_le_pi fun _ => by order)) _

end RankTwoForms.Points.Knives
