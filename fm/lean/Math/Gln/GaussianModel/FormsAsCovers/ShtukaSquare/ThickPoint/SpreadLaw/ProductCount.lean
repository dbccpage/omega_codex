import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Schwarz

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Finset Lin.Sub FormsAsCovers.Blur.Gauss

variable {ι : Type} [Finite ι] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} (d : Depth W p) {S : Set Site}

theorem excess_inf_add_le {K : Lin} [Ranked K] (U V A : K.Sub ι) : exc (U ⊓ A) V + exc U A ≤ exc U V + exc V A := by
  have := excess_mono₃ (inf_le_right : U ⊓ V ≤ V) (le_refl A)
  simp only [excess_eq_rank_sub_rank_inf₂, inf_right_comm U A V] at this ⊢; linarith

theorem red_sup_pow' {X : L.Sub ι} {B : L.Sub Unit} (x : On S X) (b : On Sᶜ B) : d.red (X ⊔ B.pow ι) = d.red X ⊔ (d.red B).pow ι := by
  rw [← Lax.map_pow]; exact redAt_sup_iff.2 (by rw [redAt_inf_pow (by sites), Lax.map_pow])

theorem corank_sup_red_pow_of_compl {X} {B : L.Sub Unit} (x : On S X) (b : On Sᶜ B) : Gauss.corank₃ (X ⊔ (d.red B).pow ι) = Gauss.corank₃ B * Gauss.corank₃ X := by
  simp only [Gauss.corank₃]; rw [rk_sup_eq, rk_inf_pow_redAt x b, rk_pow, Spec.rk_eq]; simp; ring

theorem miss_product {X A : L.Sub ι} {P B : L.Sub Unit} (x : On S X) (a : On S A) (o : On Sᶜ P) (b : On Sᶜ B) :
    d.miss (A ⊔ B.pow ι) (X ⊓ P.pow ι) ≤ Gauss.corank₃ B * d.miss A X + Gauss.corank₃ A * d.miss B P := by
  have flat {Y : L.Sub ι} {Z} (y : On S Y) (z : On Sᶜ Z) : rk (d.red Y ⊓ Z.pow ι) = rk Z * rk Y := rk_redAt_inf_pow z (by rwa [compl_compl])
  have o' : On Sᶜ (d.red P) := on_redAt o; have b' : On Sᶜ (d.red B) := on_redAt b
  set D := d.red B ⊔ d.red P with hD
  have on : On Sᶜ D := Class.sup _ b' o'
  have split : d.red X ⊓ D.pow ι ≤ d.red X ⊓ (d.red B).pow ι ⊔ d.red X ⊓ (d.red P).pow ι := excess_eq_zero₂.1 <| by
    rw [excess_of_ge₂ (sup_le (inf_le_inf_left _ (by gcongr; exact le_sup_left)) (inf_le_inf_left _ (by gcongr; exact le_sup_right))), rk_sup_eq,
      ← inf_inf_distrib_left, ← pow_inf, flat x on, flat x b', flat x o', flat x (Class.inf _ b' o'), hD, rk_sup_eq]; ring
  have small : exc (d.red X) (d.red X ⊓ D.pow ι ⊔ d.red (X ⊓ A)) = exc X A * d.miss B P := by
    have l : d.red (X ⊓ A) ≤ d.red X := d.red.mono inf_le_left
    rw [excess_of_ge₂ (sup_le inf_le_left l), rk_sup_eq, inf_right_comm, inf_eq_right.2 l, flat x on, flat (Class.inf _ x a) on, excess_eq_rank_sub_rank_inf₂]
    simp only [Spec.rk_eq, Depth.miss, Gauss.corank₃, ← hD, Nat.card_unique, Nat.cast_one]; ring
  rw [Depth.miss, corank_eq_exc_top, red_sup_pow' d a b, show d.red (X ⊓ P.pow ι) = d.red X ⊓ (d.red P).pow ι from redAt_inf_pow (by sites)]
  refine (excess_triangle₄ _ (d.red A ⊔ d.red X ⊔ (d.red B).pow ι) _).trans (add_le_add ?_ ?_)
  · rw [← corank_eq_exc_top, corank_sup_red_pow_of_compl d (Class.sup _ (on_redAt a) (on_redAt x)) b]; rfl
  refine le_trans ?_ (small.trans_le (mul_le_mul_of_nonneg_right (corank_eq_exc_top A ▸ excess_mono₃ le_top le_rfl) d.miss_nonneg))
  rw [sup_right_comm]
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 le_sup_left, zero_add]
  exact excess_mono₃ le_rfl (sup_le (split.trans (sup_le_sup_right (inf_le_right.trans le_sup_right) _))
    ((d.red.mono inf_le_right).trans (le_sup_left.trans le_sup_left)))

theorem miss_eq (A X : L.Sub ι) : d.miss A X = Gauss.corank₃ A - exc (d.red X) (d.red A) := by
  simp only [Depth.miss, Gauss.corank₃, exc, Spec.rk_eq, sup_comm]; ring

theorem greedy {N : L.Sub ι} {P : L.Sub Unit} {V} {Λ g q : ℝ} (n : On S N) (o : On Sᶜ P) (g0 : 0 ≤ g) (q0 : 0 < q)
    (h : ∀ X, exc N X ≤ Λ → ∃ A B, On S A ∧ On Sᶜ B ∧ Gauss.corank₃ A ≤ q ∧
      exc V (d.red (A ⊔ B.pow ι)) + Gauss.corank₃ B * d.miss A X + Gauss.corank₃ A * d.miss B P + g * q ≤ Gauss.corank₃ B * Gauss.corank₃ A) :
    g * Λ ≤ exc (d.red (N ⊓ P.pow ι)) V := by
  obtain z | z := le_total Λ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos g0 z).trans (exc_nonneg ..)
  have key (j : ℕ) (l : j * q ≤ Λ + q) : ∃ X, On S X ∧ exc N X ≤ j * q ∧ exc (d.red (X ⊓ P.pow ι)) V + g * (j * q) ≤ exc (d.red (N ⊓ P.pow ι)) V := by
    induction j with
    | zero => exact ⟨N, n, by simp, by simp⟩
    | succ j ih =>
      push_cast at l ⊢
      obtain ⟨X, x, few, le⟩ := ih (by linarith)
      obtain ⟨A, B, a, b, c, k⟩ := h X (by linarith)
      refine ⟨X ⊓ A, Class.inf _ x a, by linarith [excess_inf_le₂ N X A, excess_mono₃ (le_top (a := N)) (le_refl A), corank_eq_exc_top A], ?_⟩
      have m := miss_product d x a o b
      rw [miss_eq, corank_sup_pow (by sites), show 1 - rk B = Gauss.corank₃ B by simp [Gauss.corank₃]] at m
      have : d.red (X ⊓ A ⊓ P.pow ι) ≤ d.red (X ⊓ P.pow ι) ⊓ d.red (A ⊔ B.pow ι) := le_inf (d.red.mono (by order)) (d.red.mono (by order))
      linarith [excess_inf_add_le (d.red (X ⊓ P.pow ι)) V (d.red (A ⊔ B.pow ι)), excess_mono₃ this (le_refl V)]
  obtain ⟨X, -, -, le⟩ := key ⌈Λ / q⌉₊ (by grw [Nat.ceil_lt_add_one (by positivity)]; exact le_of_eq (by field_simp))
  grw [← Nat.le_ceil, div_mul_cancel₀ _ q0.ne'] at le
  linarith [exc_nonneg (d.red (X ⊓ P.pow ι)) V]

end FormsAsCovers.Blur.Thick.Slides
