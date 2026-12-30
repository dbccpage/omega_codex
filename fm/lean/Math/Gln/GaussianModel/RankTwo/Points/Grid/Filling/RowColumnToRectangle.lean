import Gln.GaussianModel.RankTwo.Points.Grid.Filling.PolynomialInclusion
import Gln.GaussianModel.RankTwo.Points.Grid.RowLength
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass ValuedField Component Filter Finset Function

variable {K : Lin} [Tensor K] [ValuedField K] {B : Base} {S S' T : Set Site} {Ω : Type} {M n : ℕ} {v v' τ κ m ρ ρ' : ℝ} {y x : Fin n → B.J → ℕ}

namespace Rep
variable {Q : B.J → ℕ} (ψ : Rep K B (fun j => Fin (Q j) → LocalRingAtPrime (B.p j)) S)

abbrev fill (v : ℝ) (y : Fin n → B.J → ℕ) (s : Finset (Fin n)) (A : Fin n → K.Sub Unit) : ℝ :=
  exc (red (ψ.polys v)) (s.inf fun k => red (ψ.zeros (y k ·) n) ⊔ red (A k))

theorem polys_mono (l : v ≤ v') : ψ.polys v ≤ ψ.polys v' := ψ.space_mono <| .of_forall fun j => by
  rintro _ ⟨f, rfl⟩
  have : ⌊v * Q j⌋₊ ≤ ⌊v' * Q j⌋₊ := by gcongr
  exact ⟨cutAt _ _ ⌊v * Q j⌋₊ f, funext fun _ => by simp only [cutAt_apply]; grind⟩

end Rep

theorem Var.excess_zeros_sup (a : Var B M) (ψ : Rep K B a.Block S) (c n) {A : K.Sub Unit} (o : On Sᶜ A := by sites) :
    exc ⊤ (red (ψ.zeros c n) ⊔ red A) = (n : ℝ)⁻¹ * exc ⊤ A := by
  have := ψ.on_zeros c n; rw [top_sup_indep, excess_top_red, excess_top_red, a.exc_top_zeros]

theorem Var.le_fill_one (a : Var B M) (ψ : Rep K B a.Block S) (c : B.J → ℕ) (one : v ≤ 1) (l : (n : ℝ)⁻¹ ≤ v) :
    (n : ℝ)⁻¹ ≤ exc (red (ψ.polys v)) (red (ψ.zeros (c ·) n)) := by
  simpa using a.le_excess_of_small_mass ψ (y := fun _ : Unit => c) (A := ⊥) (n := n) (.of_forall fun _ _ _ _ => rfl) (by simp) (fun _ => excess_bot₂ _) one {()} (by simpa)

theorem Var.le_mean_fill (a : Var B M) (ψ : Rep K B a.Block S) {w : Weight Ω} [w.IsMean] {y : Ω → Fin n → B.J → ℕ} {A : Ω → Fin n → K.Sub Unit} {s}
    (inj : ∀ᶠ ω in w.ae, ∀ᶠ j in B.𝒱, Injective fun r => (y ω r j : ZMod (B.p j))) (o : ∀ ω k, On Sᶜ (A ω k)) (e : ∀ ω k, exc ⊤ (A ω k) = ρ)
    (r : 0 ≤ ρ) (p : 0 < κ) (one : κ ≤ 1) (fine : M / n ≤ κ) (l : #s * (M / n : ℝ) ≤ m ∨ #s ≤ 1)
    (h : #s * (M / n : ℝ) ≤ m → (#s * (M / n) - κ ^ 2) * ρ ≤ M * w fun ω => ψ.fill (κ ^ 2 / M) (y ω) s (A ω)) :
    (1 - κ) * (#s * ((n : ℝ)⁻¹ * ρ)) ≤ w fun ω => ψ.fill (κ / M) (y ω) s (A ω) := by
  have big : (1 : ℝ) ≤ M := mod_cast a.pos
  rcases le_or_gt (#s * (M / n : ℝ)) κ with k | k
  · refine le_trans ?_ (w.mono_ae (inj.mono fun ω i => a.le_excess_of_small_mass ψ (n := n) i (o ω) (e ω) ((div_le_self p.le big).trans one) s
      (by grw [le_div_iff₀ (by positivity), ← k]; apply le_of_eq; ring)))
    rw [Weight.const, Weight.IsMean.mass_eq]; gcongr; linarith
  have h := h (l.resolve_right fun l => k.not_ge (by grw [l]; simpa))
  have mono : (w fun ω => ψ.fill (κ ^ 2 / M) (y ω) s (A ω)) ≤ w fun ω => ψ.fill (κ / M) (y ω) s (A ω) :=
    w.mono (fun _ => excess_mono₃ (red.mono (ψ.polys_mono (by gcongr; nlinarith))) le_rfl) (.exc ..) (.exc ..)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le big)
  grw [← mono, ← h]; linear_combination κ * ρ * k.le

namespace Pair
variable (E : Pair K B S S' M) (P : E.Plot y x)

theorem fill_le_lenAt {A A' : Fin n → Fin n → K.Sub Unit} (o : ∀ r c, On (T \ (S ∪ S')) (A r c)) (o' : ∀ r c, On (Tᶜ \ (S ∪ S')) (A' r c))
    (e : ∀ r c, exc ⊤ (A r c) = ρ) (e' : ∀ r c, exc ⊤ (A' r c) = ρ') (p : 0 < κ) (l : 2 * κ < 1) (s t r₀ c₀) :
    E.fst.fill (κ / M) y s (A · c₀) * (#t * ((n : ℝ)⁻¹ * ρ')) + #s * ((n : ℝ)⁻¹ * ρ) * E.snd.fill (κ / M) x t (A' r₀) ≤
      lenAt (s ×ˢ t) 1 (lat ⊤) (fun k => E.both.space (P.Z k.1 k.2) ⊔ (A k.1 k.2 ⊔ A' k.1 k.2)) + ∑ k ∈ s ×ˢ t, (n : ℝ)⁻¹ ^ 2 *
        ((1 + 2 * κ) * ρ * ρ' + ρ * exc (red (A' k.1 k.2)) (red (A' r₀ k.2)) + ρ' * exc (red (A k.1 k.2)) (red (A k.1 c₀))) := by
  have := E.disjoint; have := E.fst.on_zeros; have := E.snd.on_zeros; have := E.fst.on_polys; have := E.snd.on_polys; have := E.a.pos
  have a (r c) := e r c ▸ E.a.excess_zeros_sup E.fst (y r ·) n (A := A r c)
  have b (r c) := e' r c ▸ E.b.excess_zeros_sup E.snd (x c ·) n (A := A' r c)
  have prod := excess_mul_excess_le (S := S ∪ T \ S') (X := red (E.fst.polys (κ / M))) (X' := red (E.snd.polys (κ / M)))
    (by sites) (by sites) (by sites) (by sites) a b s t r₀ c₀
  have h := (E.mul_exc_le_lenAt₂ P (s ×ˢ t) (·.1) (·.2) (A := fun k => A k.1 k.2 ⊔ A' k.1 k.2) (v := κ / M) (by sites) (by positivity)
    (by field_simp; simp) l).trans (lenAt_mono inf_le_left le_rfl)
  simp (disch := sites) only [red.map_sup_of_indep, sup_sup_sup_comm (red (E.fst.zeros ..)) (red (E.snd.zeros ..))] at h
  have le := excess_finsetInf_le_card (s := s ×ˢ t) (X := red (E.fst.polys (κ / M)) ⊓ red (E.snd.polys (κ / M))) fun k =>
    (top_sup_indep (by sites)).trans (congrArg₂ _ (a k.1 k.2) (b k.1 k.2))
  have low := mul_nonneg (sub_nonneg.2 (excess_finsetInf_le_card (s := s) (X := red (E.fst.polys (κ / M))) (a · c₀)))
    (sub_nonneg.2 (excess_finsetInf_le_card (s := t) (X := red (E.snd.polys (κ / M))) (b r₀)))
  simp (disch := sites) only [excess_sup_indep₂, excess_top_red, Var.exc_top_zeros] at prod
  simp only [lat_top, sum_add_distrib, ← mul_sum, sum_const, card_product, nsmul_eq_mul, Nat.cast_mul] at prod le ⊢
  linear_combination prod + h + 2 * κ * le + low

theorem exc_leadValues_le_inv_mul {Q : B.J → ℕ} (ψ : Rep K B (fun j => Fin (Q j) → LocalRingAtPrime (B.p j)) T) {X Z : K.Res.Sub Unit} {z} (s : Finset (Fin n))
    (r c : Fin n → Fin n) {A} (o : ∀ k, On (S ∪ S')ᶜ (A k)) (p : 0 ≤ v) (l : v * M < τ) (one : (n : ℝ)⁻¹ ≤ exc X Z)
    (oX : On ((S ∪ S') \ T) X) (oZ : On ((S ∪ S') \ T) Z) (e : red (E.fst.polys v) ⊓ red (E.snd.polys v) = X ⊓ red (ψ.polys v))
    (e' : ∀ k, red (E.fst.zeros (y (r k) ·) n) ⊔ red (E.snd.zeros (x (c k) ·) n) = Z ⊔ red (ψ.zeros (fun j => (z k j : ℕ)) n)) :
    exc ⊤ (leadValues τ (fun k : s => E.both.space (P.Z (r k) (c k))) ⊔ .pi fun k : s => red (A k)) ≤
      (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ k ∈ s, exc ⊤ (A k) - ψ.fill v z s A) := by
  have := ψ.on_zeros; have := ψ.on_polys v
  refine (Grid.exc_leadValues_le_sum_sub (E := fun k => E.both.space (P.Z (r k) (c k))) (x := (n : ℝ)⁻¹ * ψ.fill v z s A)
    (fun _ => E.both.on_space _) o fun Θ lt => le_trans ?_ (E.mul_exc_le_lenAt₂ P s r c o p l lt)).trans_eq ?_
  · have m := excess_inf_sup_pow oX oZ (M := red (ψ.polys v)) (M' := s.inf fun k => red (ψ.zeros (z k ·) n) ⊔ red (A k)) (by sites) (by sites)
    simp only [Lin.Sub.pow_unit] at m; simp only [e, e']; simp only [sup_assoc]
    rw [finsetInf_sup_indep oZ (by sites), m]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right one (exc_nonneg ..)) (sub_nonneg.2 lt.le)
  · simp only [Pair.exc_top_space_eq_inv_mul_inv P, ← mul_sum]; ring

end Pair
end RankTwoForms.Points.Grid
