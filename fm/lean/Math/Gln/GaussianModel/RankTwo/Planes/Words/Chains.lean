import Gln.GaussianModel.RankTwo.Planes.Words.Weights

noncomputable section
namespace RankTwoForms.Planes.WordFlags
open GaussianFoundations Maass Letters Lin.Sub Finset MeasureTheory
open scoped BigOperators
variable {K Ω : Lin} [Tensor K] [Tensor Ω] {S R : Set Site} {T T' H : Type} [Fintype T] [Fintype T'] [Fintype H] {μ μ' ε : ℝ}

theorem Chain.exists_lift {β : ℝ → K.Sub Unit} (h : Chain S β) (p : Spec K Ω)
    (lift : ∀ {X Z : K.Sub Unit} {Y}, X ≤ Z → p X ≤ Y → Y ≤ p Z → ∃ M, X ≤ M ∧ M ≤ Z ∧ p M = Y) (E) (e : 0 < ε) :
    ∃ M, p M ≤ E ∧ weight (p <| β ·) E ≤ weight β M + ε := by
  have key (n : ℕ) (a) : ∃ M ≤ β a, p M ≤ E ∧ ∀ r, a ≤ r + ε → r + ε < a + n * ε → rk (p (β (r + ε)) ⊓ E) ≤ rk (β r ⊓ M) := by
    induction n generalizing a with
    | zero => exact ⟨⊥, bot_le, by simp, fun r l k => by simp [l.not_gt] at k⟩
    | succ n ih =>
      obtain ⟨N, l, k, ih⟩ := ih (a + ε)
      replace l : N ≤ β a := l.trans (h.anti (by linarith))
      obtain ⟨M, u, v, m⟩ := lift l (le_inf (p.mono l) k) inf_le_left
      refine ⟨M, v, by simp [m], fun r b c => ?_⟩
      rcases le_total r a with d | d
      · grw [h.anti b, ← m, p.rk_eq, inf_of_le_right (v.trans (h.anti d))]
      · grw [ih r (by linarith) (by push_cast at c; linarith), u]
  obtain ⟨n, big⟩ := exists_nat_gt ((1 + ε) / ε)
  obtain ⟨M, -, m, l⟩ := key n 0
  have i (a b) : IntervalIntegrable (fun r => rk (p (β r) ⊓ E)) volume a b :=
    Antitone.intervalIntegrable fun _ _ l => rk_mono (inf_le_inf_right _ (p.mono (h.anti l)))
  have a := intervalIntegral.integral_mono_on zero_le_one (by simpa using (i ε (1 + ε)).comp_add_right ε) (h.integrable M)
    fun r m => l r (by linarith [m.1]) (by linarith [m.2, (div_lt_iff₀ e).1 big])
  have b := intervalIntegral.integral_mono e.le (i ..) intervalIntegrable_const fun _ => rk_le_one _
  have c := intervalIntegral.integral_mono_interval le_rfl zero_le_one (le_add_of_nonneg_right e.le) (.of_forall fun _ => rk_nonneg _) (i ..)
  rw [intervalIntegral.integral_comp_add_right fun r => rk (p (β r) ⊓ E), ← intervalIntegral.integral_interval_sub_left (i 0 _) (i 0 _), zero_add] at a
  rw [intervalIntegral.integral_const, smul_eq_mul] at b
  exact ⟨M, m, by unfold weight; linarith⟩

theorem exists_apart (c : S.Countable) (c' : R.Countable) (d : Disjoint S R) (X : T → K.Sub Unit) (Y : T' → K.Sub Unit) :
    ∃ (g k : Equiv.Perm Site) (U V : Set Site), (∀ s ∈ S, g s = s) ∧ (∀ s ∈ R, k s = s) ∧ S ⊆ U ∧ R ⊆ V ∧ U.Countable ∧ V.Countable ∧
      Disjoint U V ∧ (∀ t, On U (perm g (X t))) ∧ ∀ t, On V (perm k (Y t)) := by
  obtain ⟨U, u, x⟩ := exists_on_family X
  obtain ⟨V, v, y⟩ := exists_on_family Y
  obtain ⟨g, a, e⟩ := exists_perm_disjoint c u c' d.symm
  obtain ⟨k, b, f⟩ := exists_perm_disjoint c' v (c.union (u.image g)) (d.union_left e.symm)
  exact ⟨g, k, _, _, a, b, Set.subset_union_left, Set.subset_union_left, c.union (u.image g), c'.union (v.image k),
    (d.union_left e.symm).union_right f, fun t => On.inr (on_image_perm.2 (x t)), fun t => On.inr (on_image_perm.2 (y t))⟩

def meanWeight₂ (β : T → ℝ → K.Sub Unit) (E : T → K.Sub Unit) : ℝ := 𝔼 t, weight (β t) (E t)

structure Chains (S : Set Site) (μ : ℝ) (β : T → ℝ → K.Sub Unit) : Prop where
  chain (t) : Chain S (β t)
  mass : 𝔼 t, weight (β t) ⊤ = μ

variable {β b : T → ℝ → K.Sub Unit} {E : T → K.Sub Unit}

theorem flagWeight_perm (g) : meanWeight₂ (perm g <| β · ·) (perm g <| E ·) = meanWeight₂ β E := by
  simp only [meanWeight₂, weight, ← Hom.map_inf, Emb.rk_eq]

theorem meanWeight_comp_equiv (e : T' ≃ T) (E) : meanWeight₂ (β <| e ·) E = meanWeight₂ β (E <| e.symm ·) := Fintype.expect_equiv e _ _ (by simp)

namespace Chains
variable (h : Chains S μ β)
include h

theorem subset (l : S ⊆ R) : Chains R μ β := ⟨fun t => (h.chain t).subset l, h.mass⟩

theorem comp (e : T' ≃ T) : Chains S μ (β <| e ·) := ⟨fun _ => h.chain _, (meanWeight_comp_equiv e ⊤).trans h.mass⟩

theorem map (p : Spec K Ω) (o : ∀ X : K.Sub Unit, On S X → On R (p X)) : Chains R μ (p <| β · ·) :=
  ⟨fun t => ⟨fun _ _ l => p.mono ((h.chain t).anti l), by simp [(h.chain t).zero], fun r => o _ ((h.chain t).on r)⟩, by simpa [weight] using h.mass⟩

theorem flagWeight_perm_of_fixed {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) : meanWeight₂ β (perm g <| E ·) = meanWeight₂ β E := by
  simpa only [On.fixed ((h.chain _).on _) f] using flagWeight_perm (β := β) (E := E) g

theorem flagWeight_mem_Icc (E) : meanWeight₂ β E ∈ Set.Icc 0 μ :=
  ⟨expect_nonneg fun t _ => weight_bot.ge.trans ((h.chain t).weight_mono bot_le), h.mass ▸ expect_le_expect fun t _ => (h.chain t).weight_mono le_top⟩

theorem meanWeight_le_meanWeight_point (p : Galois.Point K Ω) {X} (l : ∀ t, p (E t) ≤ X t) : meanWeight₂ β E ≤ meanWeight₂ (p <| β · ·) X := expect_le_expect fun t _ =>
  intervalIntegral.integral_mono zero_le_one ((h.chain t).integrable _) (((h.map p.toSpec fun _ => p.on).chain t).integrable _)
    fun _ => (p.le_rk_inf ..).trans (rk_mono (inf_le_inf_left _ (l t)))

theorem flagWeight_inf_and_sup {β' : T' → ℝ → K.Sub Unit} {γ : T × T' → _} {E' : T' → K.Sub Unit} (h' : Chains Sᶜ μ' β') (g : Chains R (μ * μ') γ)
    (k : ∀ u, ∀ r > 0, ∀ r' > 0, β u.1 r ⊓ β' u.2 r' ≤ γ u (r * r')) (e : ∀ t, On S (E t)) (e' : ∀ t, On Sᶜ (E' t)) :
    meanWeight₂ γ (fun u => E u.1 ⊓ E' u.2) = meanWeight₂ β E * meanWeight₂ β' E' ∧
      meanWeight₂ γ (fun u => E u.1 ⊔ E' u.2) = meanWeight₂ β E * μ' + μ * meanWeight₂ β' E' - meanWeight₂ β E * meanWeight₂ β' E' := by
  have p (f : T → ℝ) (f' : T' → ℝ) : (𝔼 t, f t) * 𝔼 t, f' t = 𝔼 u : T × T', f u.1 * f' u.2 := by
    rw [expect_mul_expect, ← univ_product_univ, expect_product]
  have m := (expect_eq_zero_iff_of_nonneg (s := univ) fun u _ => sub_nonneg.2 ((h.chain _).mass_le (h'.chain _) (g.chain u) (k u))).1
    (by rw [expect_sub_distrib, g.mass, ← h.mass, ← h'.mass, p, sub_self])
  have w (u) := (h.chain _).weight_mul (h'.chain _) (g.chain u) (k u) (sub_eq_zero.1 (m u (mem_univ _))) (e u.1) (e' u.2)
  simp only [meanWeight₂, w, ← h.mass, ← h'.mass, p, expect_sub_distrib, expect_add_distrib, and_self]

theorem antitone (E : T → K.Sub Unit) : Antitone fun r => 𝔼 t, exc (β t r) (E t) :=
  fun _ _ l => expect_le_expect fun t _ => excess_mono₃ ((h.chain t).anti l) le_rfl

theorem integral_exc_eq_sub_meanWeight (E : T → K.Sub Unit) : ∫ r in 0..1, 𝔼 t, exc (β t r) (E t) = μ - meanWeight₂ β E := by
  simp only [← h.mass, meanWeight₂, ← expect_sub_distrib, (h.chain _).weight_sub, inf_top_eq, ← excess_eq_rank_sub_rank_inf₂]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun t _ => Antitone.intervalIntegrable fun _ _ l => excess_mono₃ ((h.chain t).anti l) (le_refl (E t))]

theorem integral_le (E : T → K.Sub Unit) (e : ε ∈ Set.Icc 0 1) : ε * ∫ r in 0..1, 𝔼 t, exc (β t (ε * r)) (E t) ≤ μ - meanWeight₂ β E := by
  rw [intervalIntegral.mul_integral_comp_mul_left (f := fun r => 𝔼 t, exc (β t r) (E t)), mul_zero, mul_one, ← h.integral_exc_eq_sub_meanWeight]
  exact intervalIntegral.integral_mono_interval le_rfl e.1 e.2 (.of_forall fun _ => expect_nonneg fun _ _ => exc_nonneg ..) (h.antitone E).intervalIntegrable

theorem le_mean (g : Chains R μ b) (e : ε ∈ Set.Icc 0 1) (l : ∀ t, ∀ r > 0, β t r ≤ b t (ε * r)) : ε * (μ - meanWeight₂ β E) ≤ μ - meanWeight₂ b E := by
  refine (mul_le_mul_of_nonneg_left ?_ e.1).trans (g.integral_le E e)
  exact h.integral_exc_eq_sub_meanWeight E ▸ intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (h.antitone E).intervalIntegrable
    ((g.antitone E).comp_monotone (monotone_mul_left_of_nonneg e.1)).intervalIntegrable fun r m => expect_le_expect fun t _ => excess_mono₃ (l t r m.1) le_rfl

theorem mean_le {γ : H → T → ℝ → K.Sub Unit} (g : ∀ σ, Chains R μ (γ σ)) (e : ε ∈ Set.Icc 0 1)
    (l : ∀ r > 0, 𝔼 t, exc (β t r) (univ.sup (γ · t (ε * r))) ≤ ε * 𝔼 t, rk (β t r)) :
    ε * (μ - meanWeight₂ β E) ≤ ε * (ε * μ) + ∑ σ, (μ - meanWeight₂ (γ σ) E) := by
  have a (σ) : Antitone fun r => 𝔼 t, exc (γ σ t (ε * r)) (E t) := ((g σ).antitone E).comp_monotone (monotone_mul_left_of_nonneg e.1)
  have i := ((h.antitone ⊥).intervalIntegrable (μ := volume) (a := 0) (b := 1)).const_mul ε
  have j := Antitone.intervalIntegrable (μ := volume) (a := 0) (b := 1) fun _ _ l => sum_le_sum (s := univ) fun σ _ => a σ l
  have := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (h.antitone E).intervalIntegrable (i.add j) fun r m => by
    simp only [Pi.bot_apply, excess_bot₂]
    grw [← l r m.1, ← expect_sum_comm, ← expect_add_distrib]
    exact expect_le_expect fun t _ => (excess_triangle₄ ..).trans (add_le_add le_rfl ((excess_mono₃ le_rfl sup_const_le).trans (exc_finsetSup_le_sum ..)))
  rw [intervalIntegral.integral_add i j, intervalIntegral.integral_const_mul, h.integral_exc_eq_sub_meanWeight, h.integral_exc_eq_sub_meanWeight,
    intervalIntegral.integral_finsetSum fun σ _ => (a σ).intervalIntegrable, show meanWeight₂ β ⊥ = 0 by simp [meanWeight₂], sub_zero] at this
  grw [mul_le_mul_of_nonneg_left this e.1, mul_add, mul_sum, sum_le_sum fun σ _ => (g σ).integral_le E e]

end Chains
end RankTwoForms.Planes.WordFlags
