import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Independence
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.MaassForms.Variety.Systems

namespace SteinbergRankThree.Contact
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.ValuedField

variable {L : Lin} [Tensor L] {R : Set Site} {N E N' E' X Y : L.Sub Unit} {s t : ℝ}

theorem excess_finsetInf_eq_prod {I : Type*} {R : I → Set Site} {N E : I → L.Sub Unit} (d : Pairwise fun i j => Disjoint (R i) (R j)) (n : ∀ i, On (R i) (N i))
    (e : ∀ i, On (R i) (E i)) (s : Finset I) : exc (s.inf N) (s.sup E) = ∏ i ∈ s, exc (N i) (E i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s m h =>
    have k j (a : j ∈ s) := d (ne_of_mem_of_not_mem a m).symm
    rw [Finset.inf_cons, Finset.sup_cons, Finset.prod_cons, ← h]
    exact excess_inf_sup_of_on_compl₂ (n i) (e i) ((On _).finsetInf fun j a => On.compl (n j) (k j a)) ((On _).finsetSup fun j a => On.compl (e j) (k j a))

variable [ValuedField L] {A B : L.Mod Unit}

theorem lat_le_of_lead (h : ∀ u < s, lead u (lat N ⊔ lat E) ≤ red E) : lat N ≤ sub E ⊔ ball s := by
  refine le_sup_left.trans ((le_sup_ball_of_lead (t := s) (le_sup_right (a := lat N) (b := lat E)) fun u l => ?_).trans (by gcongr; simp))
  obtain p | p := le_or_gt 0 u
  · rw [lead_lat _ p]; exact h u l
  · rw [lead_eq_bot (by simp) p]; exact bot_le

theorem lead_le_of_mul_le (n : On R N) (e : On R E) (a : Lies Rᶜ A) (b : Lies Rᶜ B) (h : lat N * A ≤ sub E ⊔ B)
    (k : ¬lead s (lat N ⊔ lat E) ≤ red E) (t) : lead t A ≤ lead (s + t) B := by
  have l : (lat N ⊔ lat E) * A ≤ sub E ⊔ B := by rw [sup_mul_eq, lat_mul (Q := E)]; exact sup_le h (inf_le_left.trans le_sup_left)
  have := (inf_le_lead_mul (I := lat N ⊔ lat E) (J := A) s t).trans (lead_mono le_rfl l)
  rw [Apart.lead_sup (I := sub E) (by sites), lead_sub] at this
  have x : On R (lead s (lat N ⊔ lat E)) := by sites
  have y : On R (red E) := by sites
  have x' : On Rᶜ (lead t A) := by sites
  have y' : On Rᶜ (lead (s + t) B) := by sites
  rw [← excess_eq_zero₂, excess_inf_sup_of_on_compl₂ x y x' y', mul_eq_zero, excess_eq_zero₂, excess_eq_zero₂] at this
  exact this.resolve_left k

section
variable (n : On R N) (e : On R E) (n' : On Rᶜ N') (e' : On Rᶜ E')
include n e n' e'

theorem lat_le_of_inf_le (h : lat N ⊓ lat N' ≤ sub E ⊔ (sub E' ⊔ ball t)) (k : ¬lead s (lat N ⊔ lat E) ≤ red E) :
    lat N' ≤ sub E' ⊔ ball (t - s) := lat_le_of_lead fun u l => by
  refine (lead_le_of_mul_le (B := sub E' ⊔ ball t) n e (by sites) (by sites) ?_ k u).trans (by rw [lead_sup_ball _ (by linarith), lead_sub])
  rw [mul_sup_eq, lat_mul_lat, lat_mul_lat, lat_inf]
  exact sup_le h (le_sup_of_le_right (le_sup_of_le_left (by simp)))

theorem lat_le_or (h : lat N ⊓ lat N' ≤ sub E ⊔ (sub E' ⊔ ball t)) : lat N ≤ sub E ⊔ ball (t / 2) ∨ lat N' ≤ sub E' ⊔ ball (t / 2) :=
  or_iff_not_imp_right.2 fun k => lat_le_of_lead fun u l => by_contra fun c => k ((lat_le_of_inf_le n e n' e' h c).trans (by gcongr; linarith))

theorem lat_cancel (l : ¬red N ≤ red E) (h : lat N ⊓ lat N' ≤ sub E ⊔ (sub E' ⊔ ball t)) : lat N' ≤ sub E' ⊔ ball t := by
  simpa using lat_le_of_inf_le (s := 0) n e n' e' h fun k => l (by simpa using (lead_mono le_rfl le_sup_left).trans k)

theorem lat_inf_le (h : lat N ≤ sub E ⊔ ball s) (k : lat N' ≤ sub E' ⊔ ball t) : lat N ⊓ lat N' ≤ sub E ⊔ (sub E' ⊔ ball (s + t)) := by
  rw [← lat_inf, ← lat_mul_lat]
  refine (mul_le_mul_of_apart h k).trans ?_
  rw [sup_mul_eq]; exact sup_le_sup (by simp) (by simp)

end

theorem len_cancel (n : On R N) (e : On R E) (a : Lies Rᶜ A) (b : Lies Rᶜ B) (l : E ≤ N) (w : A ≲ B) (f : span B = ⊤) :
    len (sub N ⊓ A) (sub E ⊔ B) = exc N E * len A B := by
  have := len_mul_right (lat N ⊔ sub E) A B
  rw [lat_sup_sub, sup_mul_eq, sup_mul_eq, lat_mul, lat_mul, sub_mul_eq, sub_mul_eq, f, inf_top_eq,
    len_sup_of_le (le_sup_of_le_right (by simp))] at this
  rw [← this, inf_sup_assoc_of_le _ (sub_le_sub_iff_le.2 l), inf_comm _ (B ⊔ _), len_inf_of_le inf_le_left, sup_comm]

theorem mul_excMod_le {D : L.Sub Unit} (n : On R N) (e : On R E) (x : On Rᶜ X) (y : On Rᶜ Y) (l : E ≤ N) (p : 0 < t) (d : D ≤ E ⊔ N ⊓ X)
    (h : lat D ≤ sub E ⊔ (sub Y ⊔ ball t)) : exc N E * excMod t X Y ≤ exc N E * rk X - exc (red D) (red E) := by
  obtain ⟨Q, q, r⟩ := exists_lat_le (lat D ⊔ lat E)
  have a : Q ≤ E ⊔ N ⊓ X := lat_le_lat_iff.1 (q.trans (sup_le (lat_mono d) (lat_mono le_sup_left)))
  have b : rk Q = rk (red D ⊔ red E) := by rw [← red.rk_eq Q, r, fib_sup (lat_le_ball _)]; simp
  have c : exc (N ⊓ X) E = exc N E * rk X := by simpa using excess_inf_sup_of_on_compl₂ n e x ((On Rᶜ).bot)
  have k := len_le_mul_excess (Y := lat (N ⊓ X)) (Z := sub E ⊔ (sub Y ⊔ ball t)) (A := Q) p.le
    (by rw [twist_lat]; exact inf_le_right.trans (le_sup_right.trans le_sup_right))
    ((le_inf inf_le_right (inf_le_left.trans (lat_le_ball _))).trans (q.trans (sup_le h (le_sup_of_le_left (lat_le_sub _)))))
  rw [span_lat, lat, Hom.map_inf, inf_assoc, ← lat, len_cancel n e (by sites) (by sites) l (by within) (by simp), ← mul_excMod, mul_left_comm] at k
  have m := (excess_mono₃ (le_sup_right (a := E) (b := N ⊓ X)) le_rfl).trans (excess_of_ge₂ a).le
  have f : exc (red D) (red E) = rk Q - rk E := by rw [exc, b, red.rk_eq]
  rw [exc, sup_comm] at c; linarith [le_of_mul_le_mul_left k p]

theorem not_le_lead (l : Y < N) (p : 0 < t) (h : excMod t X Y ≤ exc N Y / 2) : ¬red N ≤ lead (t / 4) (lat X ⊔ lat Y) := fun k => by
  have a := mul_excess_lead_le (s := t / 4) (t := 7 / 8 * t) (lat X ⊔ lat Y) (sub Y ⊔ ball t) (by linarith)
  rw [lead_sup_ball _ (by linarith), lead_sub, len_sup_of_le (le_sup_of_le_left (lat_le_sub _)), ← mul_excMod] at a
  have b := excess_mono₃ k (le_refl (red Y))
  rw [excess_of_ge₂ (red.mono l.le), red.rk_eq, red.rk_eq] at b
  rw [excess_of_ge₂ l.le] at h
  nlinarith [mul_pos p (sub_pos.2 (rk_strictMono l))]

end SteinbergRankThree.Contact
