import Gln.GaussianModel.Foundations.Theta.Marks.Bits
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Matrices

noncomputable section
open GaussianFoundations GaussianFoundations.Theta GaussianFoundations.Theta.Marks
namespace LanglandsGroupTheory.AnyScale.Marks
open GaussianFoundations.Flag Equiv Function Finset
open scoped Classical
variable {L : Lin} [World L] {C : ℝ}

theorem exists_bits (H : HasCharges L C) (s : Finset Site) :
    ∃ c > 0, ∃ ε > 0, ∀ δ > 0, ∃ T : ℕ, ∀ (P : Type) [Fintype P], Nonempty (Bits L (s : Set Site)ᶜ (P → Bool) (ZMod (2 ^ T)) c ε δ) := by
  obtain ⟨B, pB, l⟩ : ∃ B > (0 : ℝ), C ≤ B ^ 2 / 16 := ⟨4 * |C| + 4, by positivity, by nlinarith [le_abs_self C, abs_nonneg C]⟩
  obtain ⟨c, pc, level⟩ := exists_level L (a := B⁻¹ / 3) (by positivity)
  obtain ⟨ε, pε, hε⟩ : ∃ ε > 0, (c / 6)⁻¹ * ε = c / 2 := ⟨c / 6 * (c / 2), by positivity, by field_simp⟩
  refine ⟨c / 6, by positivity, ε, pε, fun δ pδ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / 8 * (c / 2) by positivity)
  refine ⟨(N + 1) ^ 2, fun P _ => ?_⟩
  have n : Fintype.card (Fin ((N + 1) ^ 2)) * (1 / (N + 1) : ℝ) ^ 2 = 1 := by simp; field_simp
  generalize (N + 1) ^ 2 = T at n ⊢
  have e : (Fin T → Bool) ≃ ZMod (2 ^ T) := Fintype.equivOfCardEq (by simp)
  obtain ⟨site, inj, new⟩ := Site.exists_new (Fin T ⊕ Fin T ⊕ Option P) s.countable_toSet
  obtain ⟨𝒞⟩ := H _ site inj
  obtain ⟨a, ha, far⟩ := exists_sign e 𝒞 n pB l
  rw [← ha] at n
  obtain ⟨r', near, carry⟩ : ∃ r' : GaussianFoundations.Flag (L.Sub Unit), dist (𝒞.q (vec a 0)) r' ≤ 1 / (N + 1) ∧ ∀ t (f : (P → Bool) → _) (A : Finset _), (∀ ω, f ω ∈ A) →
      cost e (fun x => .addLeft (f fun p => x (.inr (some p)))) 𝒞 a t ≤ #A * (8 * dist (𝒞.q (vec a 0) t) (r' t)) := by
    refine ⟨_, ?_, fun t f A m => le_trans (by simp [m])
      (cost_carry_le_card_mul_eight_mul_dist e 𝒞 a t (.inr none) (f := fun x => f fun p => x (.inr (some p))) (by simp) A)⟩
    refine le_of_sq_le_sq ((dist_sq_le ..).trans ?_) (by positivity)
    rw [← ha]; simp [d2_sq, norm_q, 𝒞.pair_q, Pi.single_apply]; linarith
  set r := 𝒞.q (vec a 0)
  have nr : ‖r‖ ^ 2 = 1 := by simpa [r, norm_q] using n
  have anti t : 0 ≤ rk (r t) - rk (r.shift (-ε) t) := sub_nonneg.2 (rk_mono (by simpa using r.step_le (by linarith)))
  obtain ⟨t, far, g⟩ := level _ r (by simpa only [norm_move]) nr far _ _
    (((integrates_rk_sub r (r.shift (-ε))).mul (c / 6)⁻¹).add ((integrates_dist r r').mul (δ / 8)⁻¹)) (fun t => by have := anti t; positivity)
    ((add_le_add (hε.le.trans' (by simp)) ((inv_mul_le_iff₀ (by positivity)).2 (near.trans hN.le))).trans (by simp))
  have thin := (inv_mul_le_one₀ (by positivity)).1 (le_of_add_le_of_nonneg_left g (by positivity))
  have cheap := (inv_mul_le_one₀ (by positivity)).1 (le_of_add_le_of_nonneg_right g (by have := anti t; positivity))
  let γ (f : (P → Bool) → ZMod (2 ^ T)) := act e fun x : Fin T ⊕ Option P → Bool => .addLeft (f fun p => x (.inr (some p)))
  have add f g : 𝒞.gate (γ (f + g)) (r t) = 𝒞.gate (γ f) (𝒞.gate (γ g) (r t)) := by
    rw [← 𝒞.gate_mul]; simp only [γ, ← map_mul, Pi.add_apply, Equiv.addLeft_add]; rfl
  have res := uniform_restrict (j := fun p : P => (.inr (some p) : Fin T ⊕ _)) fun _ _ => by simp
  have sub I : site '' I ⊆ (s : Set Site)ᶜ := Set.image_subset_iff.2 fun b _ => new b
  have off γ ξ t : On (s : Set Site)ᶜ (𝒞.gate γ (𝒞.q ξ t)) :=
    𝒞.on_gate (I := .univ) ⟨by simp, fun x y h => by simp [show x = y from funext fun b => h b trivial]⟩ (sub _) (On.mono (𝒞.on_q ..) (sub _))
  refine ⟨fun f => 𝒞.gate (γ f) (r t), rk (r t), fun _ => off .., fun _ => ⟨𝒞.isBundle_gate _ (𝒞.isBundle_family ..), (𝒞.height_gate _ (𝒞.isBundle_family ..)).trans (𝒞.ht_q ..)⟩,
    by simp, ?_, fun {f g} A m => ?_, fun f g u => ?_, fun {κ} _ f g u => ?_⟩
  · refine (rk_strictMono (lt_top_iff_ne_top.2 fun h => ?_)).trans_eq (by simp)
    simp [h] at far; linarith
  · rw [← add_sub_cancel g f, add, Emb.dist_eq]; exact (carry t (f - g) A m).trans (by gcongr; linarith)
  · obtain ⟨σ, h⟩ := (u.comp res).exists_perm ((uniform_equiv (e.trans (.neg _))).comp (uniform_restrict Sum.inl_injective))
    rw [add, Emb.dist_eq]; refine le_trans ?_ (cost_functional_comp_eq e _ σ 𝒞 a t).le
    simp only [h]; exact le_trans (by linarith) far
  obtain ⟨σ, η, hη, h⟩ := exists_split e 𝒞 inj n t (u.comp res)
  let q ξ := move 𝒞 (γ f * side σ) (𝒞.q ξ)
  have hq τ : q (vec a 0) τ = 𝒞.gate (γ f * side σ) (r τ) := rfl
  have tangent V τ : (q (vec a η)).meanOn V + (q (vec 0 (-η))).meanOn V ≤ r.meanOn (r τ) + τ * (rk V - rk (r τ)) := by
    refine (le_meanOn_add ..).trans ?_
    rw [← move_add, ← q_add, show vec (R := Fin T) a η + vec 0 (-η) = vec a 0 by ext (_ | _) <;> simp]
    exact (meanOn_le_step _ V τ).trans (by simp [r])
  refine ⟨⟨q (vec a η), q (vec 0 (-η)), r.meanOn (r t), t, off _ _, off _ _, by simp [q, 𝒞.mean_q], by simp [q, 𝒞.mean_q], ?_, ?_, ?_,
    fun V => tangent V t, fun V => ?_⟩, fun k => ?_⟩
  · rw [norm_move, norm_q, Fintype.sum_sum_type]; exact add_le_add (by simpa using n.le) hη.le
  · rw [norm_move, norm_q, Fintype.sum_sum_type, ← hη]; simp
  · exact (r.abs_meanOn_le _).trans (mul_le_one₀ (by nlinarith) (by positivity) (Real.sqrt_le_one.2 (rk_le_one _)))
  · rw [shift_apply, sub_neg_eq_add] at thin
    linarith [tangent V (t + ε), meanOn_le_step r (r (t + ε)) t, mul_le_mul_of_nonneg_left thin pε.le]
  · simp only [add, q, move_mul, meanOn_move]; exact h fun x => .addLeft (k x)

end LanglandsGroupTheory.AnyScale.Marks
