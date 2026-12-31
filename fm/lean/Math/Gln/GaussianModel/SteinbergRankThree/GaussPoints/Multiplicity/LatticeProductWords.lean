import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Lattices
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset RankTwoForms RankTwoForms.ValuedField

variable {κ E : Lin} [Tensor κ] [Tensor E] [ValuedField E] {S T : Set Site} {θ : ℝ}

theorem lies_cutLat {N I : E.Sub Unit} (n : On T N) (i : On T I) : Lies T (cutLat θ N I) := by unfold cutLat; sites

theorem len_sup_sub_le {Y Z : E.Mod Unit} (p : 0 ≤ θ) (l : Z ≤ Y) (t : twist θ Y ≤ Z) (b : Y ≤ ball 0) (R R' : E.Sub Unit) :
    len Y (Z ⊔ sub R') ≤ len Y (Z ⊔ sub R) + θ * exc R R' := by
  have w : Y ≲ Z := ⟨θ, t⟩
  rw [len_eq_of_le_right Y (sup_le_sup_left (sub.mono (le_sup_right (a := R))) Z)]
  gcongr ?_ + ?_
  · gcongr; exact le_sup_left
  rw [inf_comm, sup_inf_assoc_of_le _ l, sup_comm Z, len_sup_of_le le_sup_left]
  grw [len_le_mul_excess (A := R') p (by grw [inf_le_right, t, ← le_sup_left]) (by order), inf_le_left]
  simp [exc]

variable (j : SitedFieldEmbedding κ E) {g : ℕ → Equiv.Perm Site} {P N K : κ.Sub Unit} (c : Copies S T g) (p : On S P) (n : On T N) (k : On T K) (z : 0 ≤ θ)
include c p n k z

theorem prod_cutLat_le (s : Finset ℕ) (r : ℕ) :
    lat (j P) * ∏ i ∈ s, move (g i) (cutLat θ (j N) (j K)) ≤ sub (j (atLeast s (fun i => perm (g i) K) r)) ⊔ ball (θ * (#s - r + 1)) := by
  have := j.on p; have n' := j.on n; have k' := j.on k; have := lies_cutLat (θ := θ) n' k'
  induction s using Finset.induction generalizing r with rcases r with _ | r <;> try (simp; done)
  | empty => grw [prod_empty, mul_one, ← le_sup_right, lat_le_ball]; gcongr; simp; positivity
  | insert i s m ih =>
    rw [prod_insert m, mul_comm (move _ _), ← mul_assoc, card_insert_of_notMem m, atLeast_insert_indep m fun a h => c.indep k k (by grind)]
    have : Lies (g i '' T)ᶜ (lat (j P) * ∏ i ∈ s, move (g i) (cutLat θ (j N) (j K))) := by sites
    have o (r) : On (g i '' T)ᶜ (j (atLeast s (fun i => perm (g i) K) r)) := j.on (Class.atLeast _ fun _ _ => by sites)
    generalize lat (j P) * _ = M, atLeast s (fun i => perm (g i) K) = X at *
    have := o r
    simp only [cutLat, Hom.map_sup, move_lat, move_twist]
    rw [mul_sup_eq, mul_twist, mul_lat (Q := perm _ (j N))]
    refine sup_le ((mul_le_mul_of_apart (ih r) le_rfl).trans ?_) ?_
    · rw [sup_mul_eq, sub_mul_eq, ball_mul_eq, span_lat]
      exact sup_le_sup (le_sup_of_le_right (by simp)) (by grw [lat_le_ball]; simp)
    · grw [inf_le_left, ih (r + 1)]
      simp only [Hom.map_sup, twist_sub, twist_ball]
      exact sup_le_sup le_sup_left (le_of_eq (by push_cast; ring_nf))

theorem le_lead_prod_cutLat (t : ∀ X Y : κ.Sub Unit, red (j (X ⊔ Y)) = red (j X) ⊔ red (j Y)) (l : K ≤ N) (s : Finset ℕ) (r : ℕ) :
    red (j (P ⊓ (s.inf fun i => perm (g i) N) ⊓ atLeast s (fun i => perm (g i) K) r)) ≤
      lead (θ * (#s - r)) (lat (j P) * ∏ i ∈ s, move (g i) (cutLat θ (j N) (j K))) := by
  have := j.on p; have := lies_cutLat (θ := θ) (j.on n) (j.on k)
  induction s using Finset.induction generalizing r with
  | empty => cases r <;> simp
  | insert i s m ih =>
    rw [prod_insert m, mul_comm (move _ _), ← mul_assoc, card_insert_of_notMem m, inf_insert, inf_comm (perm _ N), ← inf_assoc]
    have : Lies (g i '' T)ᶜ (lat (j P) * ∏ i ∈ s, move (g i) (cutLat θ (j N) (j K))) := by sites
    have : On (g i '' T)ᶜ (P ⊓ s.inf fun i => perm (g i) N) := by sites
    have o (r) : On (g i '' T)ᶜ (atLeast s (fun i => perm (g i) K) r) := Class.atLeast _ fun _ _ => by sites
    generalize lat (j P) * _ = M, (P ⊓ s.inf _) = Q at *
    have key (r : ℕ) {X u v} (h : twist u (lat (j X)) ≤ cutLat θ (j N) (j K)) (e : θ * (#s - r) + u = v) :
        red (j (Q ⊓ atLeast s (fun i => perm (g i) K) r ⊓ perm (g i) X)) ≤ lead v (M * move (g i) (cutLat θ (j N) (j K))) := by
      refine le_trans (le_inf ?_ ?_) (e ▸ inf_le_lead_mul _ u)
      · grw [inf_le_left, ih]
      · grw [inf_le_right, ← h]; simp
    rcases r with _ | r
    · simpa only [atLeast_zero, inf_top_eq] using key 0 le_sup_right (by push_cast; ring)
    refine le_trans ?_ ((t ..).le.trans (sup_le (key (r + 1) le_sup_right (by push_cast; ring)) (key r (X := K) (u := 0) (by simp [cutLat]) (by simp))))
    have := o r; have := o (r + 1)
    refine red.mono (j.mono (le_of_eq ?_))
    rw [atLeast_insert_indep m fun a h => c.indep k k (by grind)]
    have le := atLeast_antitone s (fun i => perm (g i) K) r.le_succ
    generalize atLeast s (fun i => perm (g i) K) r = X, atLeast s (fun i => perm (g i) K) (r + 1) = Y at *
    have e : Q ⊓ (Y ⊔ X ⊓ perm (g i) K) = Q ⊓ Y ⊔ Q ⊓ X ⊓ perm (g i) K := by
      have e : Q ⊓ Y ⊔ perm (g i) K = (Q ⊔ perm (g i) K) ⊓ (Y ⊔ perm (g i) K) := by
        simpa using inf_sup_pow (X := Q) (X' := Y) (Q := perm (g i) K) (by sites) (by sites)
      rw [inf_comm X, inf_comm (Q ⊓ X), ← sup_inf_assoc_of_le _ le, ← sup_inf_assoc_of_le _ (inf_le_inf_left Q le), e]; order
    rw [inf_right_comm, e, sup_comm, sup_inf_assoc_of_le _ (by grw [inf_le_right, l]), sup_comm]

end SteinbergRankThree.Gauss
