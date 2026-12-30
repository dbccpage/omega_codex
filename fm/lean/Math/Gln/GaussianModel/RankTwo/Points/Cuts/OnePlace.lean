import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestAtPlace
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace RankTwoForms.Points.Knives
open GaussianFoundations GaussianFoundations.Motives Maass Lin.Sub
open Finset hiding pi
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {α : Type} {S T : Set Site} {v : L.Place} {a r ε : ℝ} {X Y : L.Sub Unit}
  {A B C : α → L.Sub Unit} {K M : (Loc v a).Sub Unit}

local notation "ρ" => redAt v a

theorem rk_inf_free (k : On S K) (y : On Sᶜ Y) : rk (K ⊓ ρ Y) = rk K * rk Y := by
  simpa only [pow_unit, inf_comm] using rk_redAt_inf_pow (κ := Unit) k y

theorem rk_sup_free (k : On S K) (y : On Sᶜ Y) : rk (K ⊔ ρ Y) = rk Y + rk K * (1 - rk Y) := by
  linarith [rk_inf_free k y, RankLattice.rk_sup_add_inf K (ρ Y), (ρ).rk_eq Y]

theorem excess_sup_of_on_compl (k : On S K) (m : On S M) (y : On Sᶜ Y) : exc K (M ⊔ ρ Y) = exc K M * (1 - rk Y) := by
  rw [exc, ← sup_assoc, rk_sup_free ((On S).sup k m) y, rk_sup_free m y, exc]; ring

theorem redAt_sup (x : On S X) (y : On Sᶜ Y) : ρ (X ⊔ Y) = ρ X ⊔ ρ Y := by
  refine (eq_of_le_of_rk_le (sup_le ((ρ).mono le_sup_left) ((ρ).mono le_sup_right)) ?_).symm
  have := rk_sup_pow (On.indep x y disjoint_compl_right)
  rw [rk_sup_free (on_redAt x) y]; simp_all

theorem sum_excess_sub_le {E D : α → (Loc v a).Sub Unit} (s : Finset α) (e : ∀ j, On S (E j)) (y : On Sᶜ Y) (o : ∀ j, On Sᶜ (A j))
    (rank : ∀ j, 1 - rk (A j) ≤ r) (l : ∀ j, E j ⊔ ρ (A j) ≤ D j) :
    ∑ j ∈ s, exc (ρ Y) (D j) - exc (ρ Y) (s.inf D) ≤ r * (∑ j ∈ s, exc ⊤ (E j) - exc ⊤ (s.inf E)) := by
  classical
  have split (Y K E : (Loc v a).Sub Unit) : exc Y (E ⊓ K) = exc Y K + exc (Y ⊓ K) E := by simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_comm E]; ring
  induction s using Finset.induction with
  | empty => simp [excess_eq_rank_sub_rank_inf₂]
  | insert j s n ih =>
    have k : On S (s.inf E) := inf_induction (On S).top (fun _ a _ b => (On S).inf a b) fun j _ => e j
    have le : s.inf E ≤ s.inf D := inf_mono_fun fun j _ => le_sup_left.trans (l j)
    rw [sum_insert n, sum_insert n, inf_insert, inf_insert, split, split, top_inf_eq]
    generalize s.inf E = K at *
    have y' := (On _).inf y (o j)
    have k' := (On S).sup k (e j)
    have i : ρ (Y ⊓ A j) ≤ ρ Y := (ρ).mono inf_le_left
    have i' : ρ (Y ⊓ A j) ≤ ρ (A j) := (ρ).mono inf_le_right
    have distrib : K ⊓ ρ Y ⊔ E j ⊓ ρ Y = (K ⊔ E j) ⊓ ρ Y := eq_of_le_of_rk_le (by order) <| by
      have := RankLattice.rk_sup_add_inf (K ⊓ ρ Y) (E j ⊓ ρ Y)
      rw [← inf_inf_distrib_right, rk_inf_free k y, rk_inf_free (e j) y, rk_inf_free ((On S).inf k (e j)) y] at this
      rw [rk_inf_free k' y]; linear_combination rk Y * RankLattice.rk_sup_add_inf K (E j) - this
    have m := RankLattice.rk_sup_add_inf ((K ⊔ E j) ⊓ ρ Y) (ρ (Y ⊓ A j))
    rw [inf_assoc, inf_eq_right.2 i, rk_inf_free k' y, rk_inf_free k' y', ← distrib, (ρ).rk_eq] at m
    have step : exc (ρ Y) (D j) - exc (ρ Y ⊓ s.inf D) (D j) ≤ exc Y (A j) * exc ⊤ (K ⊔ E j) := calc
      _ = exc (ρ Y) (ρ Y ⊓ s.inf D ⊔ D j) := by simp [exc, ← sup_assoc]
      _ ≤ exc (ρ Y) (K ⊓ ρ Y ⊔ E j ⊓ ρ Y ⊔ ρ (Y ⊓ A j)) := excess_mono₃ le_rfl (by have := l j; clear distrib; order)
      _ = _ := by rw [excess_of_ge₂ (by order), excess_of_ge₂ le_top, excess_eq_rank_sub_rank_inf₂]; simp; linarith
    have : exc Y (A j) ≤ r := (excess_mono₃ le_top le_rfl).trans (by simpa [excess_of_ge₂ le_top] using rank j)
    replace step := step.trans (mul_le_mul_of_nonneg_right this (exc_nonneg ..))
    rw [show exc ⊤ (K ⊔ E j) = exc ⊤ (E j) - exc K (E j) by simp [exc]] at step; linarith

variable [Fintype α]

theorem place_step {Z : L.Sub Unit} (y : On (S ∪ T)ᶜ Y) (z : On Sᶜ Z) (o : ∀ j, On (S ∪ T)ᶜ (A j)) (b : ∀ j, On T (B j)) (c : ∀ j, On S (C j))
    (d : Disjoint S T) (rank : ∀ j, 1 - rk (A j) ≤ r) (jet : ∀ j, 1 - rk (C j) = ε) :
    ε * ∑ j, (exc (ρ Y) (ρ (A j ⊔ B j)) - exc (ρ Z) (ρ (A j ⊔ B j))) ≤
      exc (ρ Y) (univ.inf fun j => ρ (C j ⊔ A j)) - exc (ρ Z) (univ.inf fun j => ρ (C j ⊔ A j)) +
        (r * (ε * ∑ j, (1 - rk (B j)) - exc ⊤ (univ.inf fun j => ρ (C j ⊔ B j))) + exc (ρ Z) (ρ Y)) := by
  let D j := ρ (A j ⊔ B j) ⊔ ρ (C j)
  have ia (j) : ρ (A j) ≤ ρ (A j ⊔ B j) := (ρ).mono le_sup_left
  have ib (j) : ρ (B j) ≤ ρ (A j ⊔ B j) := (ρ).mono le_sup_right
  have a' (j) : On Sᶜ (A j) := On.mono (o j) (by simp)
  have b' (j) := On.mono (b j) d.subset_compl_left
  have main := sum_excess_sub_le (E := fun j => ρ (C j ⊔ B j)) (D := fun j => ρ Z ⊔ D j) univ
    (fun j => on_redAt ((On _).sup (On.inl (c j)) (On.inr (b j)))) y o rank fun j => by
      have := ia j; have := ib j; simp only [D]; rw [redAt_sup (c j) (b' j)]; order
  have one {Y : L.Sub Unit} (y : On Sᶜ Y) (j) : exc (ρ Y) (D j) = ε * exc (ρ Y) (ρ (A j ⊔ B j)) := by
    rw [excess_sup_of_on_compl (on_redAt y) (on_redAt ((On _).sup (a' j) (b' j))) (by simpa using c j), jet, mul_comm]
  have gain : ε * ∑ j, (exc (ρ Y) (ρ (A j ⊔ B j)) - exc (ρ Z) (ρ (A j ⊔ B j))) ≤ ∑ j, exc (ρ Y) (ρ Z ⊔ D j) := by
    rw [mul_sum]; refine sum_le_sum fun j _ => ?_
    rw [mul_sub, ← one z, ← one (On.mono y (by simp))]; simp only [exc]
    linarith [rk_mono (show ρ Y ⊔ D j ≤ ρ Y ⊔ (ρ Z ⊔ D j) by order)]
  have block : ∑ j, exc ⊤ (ρ (C j ⊔ B j)) = ε * ∑ j, (1 - rk (B j)) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [redAt_sup (c j) (b' j), excess_sup_of_on_compl (On S).top (on_redAt (c j)) (b' j), ← jet j, excess_of_ge₂ le_top]; simp
  have le : ρ Z ⊔ (univ.inf fun j => ρ (C j ⊔ A j)) ≤ univ.inf fun j => ρ Z ⊔ D j := Finset.le_inf fun j m =>
    sup_le_sup_left ((Finset.inf_le m).trans (by have := ia j; simp only [D]; rw [redAt_sup (c j) (a' j)]; order)) _
  generalize (univ.inf fun j => ρ (C j ⊔ A j)) = K at *
  have drop : exc (ρ Y) (ρ Z ⊔ K) = exc (ρ Y) K - exc (ρ Z) K + exc (ρ Z) (ρ Y ⊔ K) := by simp only [exc, sup_left_comm]; ring
  rw [← block]; linarith [excess_mono₃ (le_refl (ρ Y)) le, excess_mono₃ (le_refl (ρ Z)) (le_sup_left : ρ Y ≤ ρ Y ⊔ K)]

variable {V : L.Div} {θ : ℝ} (nonneg : 0 ≤ V) (lies : 0 < ord V v) (pos : 0 < θ)
include nonneg lies pos

theorem excess_testAt {ι : Type} [Finite ι] (X Y : L.Sub ι) : (testAt V v).exc θ X Y = exc (redAt v (ord V v * θ) X) (redAt v (ord V v * θ) Y) := by
  rw [Tests.exc, testAt_eq_redAt nonneg lies pos, exc, Lin.Sub.sup_eq_map]; simp

theorem jointRank_eq_excess (E : α → L.Sub Unit) : jointRank (testAt V v) θ E = exc ⊤ (univ.inf fun j => redAt v (ord V v * θ) (E j)) := by
  rw [jointRank, excess_testAt nonneg lies pos]
  generalize ord V v * θ = a
  have e : redAt v a (Lin.Sub.map (.pull Prod.snd : Mat Unit (α × Unit)) ⊤) = Lin.Sub.map (.pull Prod.snd) ⊤ := by
    refine (eq_of_le_of_rk_le (by simpa using (redAt v a).map_le ⊤ (.pull Prod.snd : Mat Unit (α × Unit))) ?_).symm
    have := rk_mono (show redAt v a (Lin.Sub.ker (.pull Prod.snd : Mat Unit (α × Unit))) ≥ Lin.Sub.ker (.pull Prod.snd : Mat Unit (α × Unit)) by
      cases isEmpty_or_nonempty α
      · rw [show (Lin.Sub.ker _ : L.Sub Unit) = ⊤ by ext; simp [funext_iff]]; simp
      · exact le_trans (fun x => by simp [funext_iff]) bot_le)
    rw [Spec.rk_eq] at this ⊢
    have a := rk_exact (.pull Prod.snd : Mat Unit (α × Unit)) (⊤ : (Loc v a).Sub Unit)
    have b := rk_exact (.pull Prod.snd : Mat Unit (α × Unit)) (⊤ : L.Sub Unit)
    simp only [top_inf_eq, rk_top] at a b; linarith
  have := rk_comap (.pull Prod.snd) (redAt v a (pi E))
  rw [show (redAt v a (pi E)).comap _ = univ.inf fun j => redAt v a (E j) by ext; simp] at this
  rw [e, excess_of_ge₂ le_top, this]; simp

theorem place_chain {n : ℕ} {Y : ℕ → L.Sub Unit} {U : ℕ → Set Site} {B : ℕ → α → L.Sub Unit} (y : ∀ l, On Sᶜ (Y l)) (y' : ∀ l < n, On (U l)ᶜ (Y l))
    (o : ∀ l < n, ∀ j, On (S ∪ U l)ᶜ (A j)) (b : ∀ l j, On (U l) (B l j)) (c : ∀ j, On S (C j)) (d : ∀ l, Disjoint S (U l))
    (rank : ∀ j, 1 - rk (A j) ≤ r) (jet : ∀ j, 1 - rk (C j) = ε) :
    ε * ∑ j, ∑ l ∈ range n, ((testAt V v).exc θ (Y l) (A j ⊔ B l j) - (testAt V v).exc θ (Y (l + 1)) (A j ⊔ B l j)) ≤
      exc ⊤ (univ.inf fun j => C j ⊔ A j) + ∑ l ∈ range n,
        (r * (ε * ∑ j, (1 - rk (B l j)) - jointRank (testAt V v) θ fun j => C j ⊔ B l j) + (testAt V v).exc θ (Y (l + 1)) (Y l)) := by
  simp only [excess_testAt nonneg lies pos, jointRank_eq_excess nonneg lies pos]
  generalize ord V v * θ = a
  rw [sum_comm, mul_sum]
  refine (sum_le_sum fun l m => place_step (Set.compl_union .. ▸ On.inter (y l) (y' l (mem_range.1 m))) (y _) (o l (mem_range.1 m)) (b l) c (d l) rank jet).trans ?_
  rw [sum_add_distrib, sum_range_sub' fun l => exc (redAt v a (Y l)) _, add_le_add_iff_right]
  exact (sub_le_self _ (exc_nonneg ..)).trans <| le_trans
    (excess_mono₃ ((redAt v a).mono le_top) (Finset.le_inf fun j m => (redAt v a).mono (Finset.inf_le (f := fun j => C j ⊔ A j) m))) ((redAt v a).excess_spec_le ..)

end RankTwoForms.Points.Knives
