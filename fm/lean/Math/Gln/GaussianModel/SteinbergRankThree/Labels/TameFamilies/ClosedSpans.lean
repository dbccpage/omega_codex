import Gln.GaussianModel.SteinbergRankThree.Labels.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.SupportDisjointness

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix IsUltrametricDist

variable [Datum] {σ : Scale} {ι : σ → Type} [∀ i, Fintype (ι i)] {α β : Type} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {R : Chart ι} {Λ Λ' : ∀ i, Set (α → ι i → Cl)} {s s' : α → Bop K} {x : Bop K} {𝕜 : Coef}

namespace Spanned

theorem norm_le_of_span {V W : Type*} [AddCommGroup V] [Module Cl V] [SeminormedAddCommGroup W] [NormedSpace Cl W] [IsUltrametricDist W] {Λ : Set V}
    (f : V → W) (l : IsLinearMap Cl f) (h : ∀ v ∈ Λ, ‖f v‖ ≤ 1) {v} (m : v ∈ Submodule.span 𝕜.int Λ) : ‖f v‖ ≤ 1 := by
  induction m using Submodule.span_induction with
  | mem v m => exact h v m
  | zero => simp [l.map_zero]
  | add v w _ _ a b => exact l.1 v w ▸ (norm_add_le_max ..).trans (max_le a b)
  | smul c v _ a => rw [Subring.smul_def, l.2, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans a

theorem zero : Spanned R Λ (0 : α → Bop K) := fun _ _ _ _ => by simp

theorem add (h : Spanned R Λ s) (k : Spanned R Λ s') : Spanned R Λ (s + s') := fun A q o t => by
  simpa only [Pi.add_apply, mul_add, Finset.sum_add_distrib] using (norm_add_le_max ..).trans (max_le (h A q o t) (k A q o t))

theorem neg (h : Spanned R Λ s) : Spanned R Λ (-s) := fun A q o t => by simpa using h A q o t

theorem sub (h : Spanned R Λ s) (k : Spanned R Λ s') : Spanned R Λ (s - s') := sub_eq_add_neg s s' ▸ h.add k.neg

theorem sum {γ : Type*} {F : Finset γ} {s : γ → α → Bop K} (h : ∀ b ∈ F, Spanned R Λ (s b)) : Spanned R Λ fun a => ∑ b ∈ F, s b a :=
  Finset.sum_fn F s ▸ Finset.sum_induction s (Spanned R Λ) (fun _ _ => add) zero h

theorem mul_right (h : Spanned R Λ s) (n : ‖x‖ ≤ 1) : Spanned R Λ fun a => s a * x := fun A q o t => by
  simpa [Finset.sum_mul, mul_assoc] using norm_mul_le_of_le (h A q o t) n

theorem mul_left (h : Spanned R Λ s) (n : ‖x‖ ≤ 1) (o : x.On (↑R.sites)ᶜ) : Spanned R Λ fun a => x * s a := fun A q k t => by
  simpa [Finset.mul_sum, (o.commute_ordOp R disjoint_compl_left _).left_comm] using norm_mul_le_of_le n (h A q k t)

theorem isClosed : IsClosed {s : α → Bop K | Spanned R Λ s} := by
  simp only [Spanned, Set.ofPred_forall]
  iterate 4 refine isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) continuous_const

theorem perm (h : Spanned R Λ s) (g : Equiv.Perm Site) : Spanned (R.move g) Λ fun a => g • s a := fun A q o t => by
  simpa only [Finset.smul_sum, smul_mul', perm_ordOp] using (Bop.norm_perm g _).trans_le (h A q o t)

theorem mono (h : Spanned R Λ s) (l : ∀ᶠ i in σ.𝒰, Λ i ⊆ Λ' i) : Spanned R Λ' s := fun A q o t =>
  h A q o (t.mp (l.mono fun _ l t v m => t v (l m)))

theorem of_near (h : Spanned R Λ s) (l : ∀ (A : Finset α) (C : ℝ), ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ∃ w ∈ Submodule.span 𝕜.int (Λ' i),
    ∀ a ∈ A, ∀ u, ‖v a u - w a u‖ ≤ Real.exp (C * σ.N i)) : Spanned R Λ' s := fun A q o t => h A q o <| by
  obtain ⟨C, b⟩ := ((eventually_all_finset A).2 fun a m => (o a m).1.eventually).exists
  obtain ⟨𝕜, l⟩ := l A (-C)
  filter_upwards [t, l, (eventually_all_finset A).2 b] with i t l b v m
  obtain ⟨w, m, l⟩ := l v m
  have := norm_le_of_span (fun v : α → ι i → Cl => ∑ a ∈ A, q a i *ᵥ v a)
    ⟨by simp [mulVec_add, Finset.sum_add_distrib], by simp [mulVec_smul, Finset.smul_sum]⟩ t m
  rw [← add_sub_cancel (∑ a ∈ A, q a i *ᵥ w a) (∑ a ∈ A, _), ← Finset.sum_sub_distrib]
  refine (norm_add_le_max ..).trans (max_le this (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a m => ?_))
  rw [← mulVec_sub, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun u => (Adic.norm_dotProduct_le (Real.exp_nonneg _) (Real.exp_nonneg _) (b a m u) (l a m)).trans (by simp [← Real.exp_add])

theorem of_span (h : Spanned R (fun i => Submodule.span 𝕜.int (Λ i)) s) : Spanned R Λ s :=
  h.of_near fun _ _ => ⟨𝕜, .of_forall fun _ v m => ⟨v, m, by simp [Real.exp_nonneg]⟩⟩

theorem of_ordinary {y : α → ∀ i, Matrix (ι i) (ι i) Cl} (o : ∀ a, Ordinary (y a)) (h : ∀ᶠ i in σ.𝒰, ∀ w, (fun a u => y a i u w) ∈ Λ i) :
    Spanned R Λ fun a => ordOp K R (y a) := fun A q k t => by
  rw [← Finset.sum_congr rfl fun a m => ordOp_mul R (k a m) (o a), ← ordOp_sum R fun a m => (k a m).mul (o a)]
  refine norm_ordOp_le_one (C := 1) R (t.mp (h.mono fun i h t u w => ?_))
  simpa [Matrix.sum_apply, mul_apply, mulVec, dotProduct] using (norm_le_pi_norm _ u).trans (t _ (h w))

theorem test {γ : Type*} (h : Spanned R Λ s) (F : Finset γ) (e : γ → α) (q : γ → ∀ i, Matrix (ι i) (ι i) Cl) (o : ∀ b ∈ F, Ordinary (q b))
    (t : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ‖∑ b ∈ F, q b i *ᵥ v (e b)‖ ≤ 1) : ‖∑ b ∈ F, ordOp K R (q b) * s (e b)‖ ≤ 1 := by
  classical
  have f {M : Type} [AddCommMonoid M] (f : γ → α → M) : ∑ a ∈ F.image e, ∑ b ∈ F with e b = a, f b a = ∑ b ∈ F, f b (e b) :=
    Finset.sum_image' _ fun b _ => Finset.sum_congr rfl (by simp +contextual)
  have o' (a) : ∀ b ∈ F.filter (e · = a), Ordinary (q b) := fun b m => o b (Finset.mem_filter.1 m).1
  simpa only [ordOp_sum R (o' _), Finset.sum_mul, f] using
    h (F.image e) (fun a i => ∑ b ∈ F with e b = a, q b i) (fun a _ => .sum (o' a)) (by simpa only [sum_mulVec, f] using t)

theorem comp {Λ' : ∀ i, Set (β → ι i → Cl)} (h : Spanned R Λ s) (e : β → α) (l : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, (fun b => v (e b)) ∈ Λ' i) :
    Spanned R Λ' fun b => s (e b) := fun A q o t => h.test A e q o (t.mp (l.mono fun _ l t v m => t _ (l v m)))

theorem map {Λ' : ∀ i, Set (β → ι i → Cl)} (h : Spanned R Λ s) (A : β → Finset α) {q : β → α → ∀ i, Matrix (ι i) (ι i) Cl}
    (o : ∀ b, ∀ a ∈ A b, Ordinary (q b a)) (l : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, (fun b => ∑ a ∈ A b, q b a i *ᵥ v a) ∈ Λ' i) :
    Spanned R Λ' fun b => ∑ a ∈ A b, ordOp K R (q b a) * s a := fun B p k t => by
  convert h.test (B.sigma A) (·.2) (fun x i => p x.1 i * q x.1 x.2 i) (fun x m => ?_) (t.mp (l.mono fun i l t v m => ?_)) using 2
  · simp only [Finset.sum_sigma, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b m => Finset.sum_congr rfl fun a n => by rw [ordOp_mul R (k b m) (o b a n), mul_assoc]
  · rw [Finset.mem_sigma] at m; exact (k _ m.1).mul (o _ _ m.2)
  · simpa [Finset.sum_sigma, mulVec_sum] using t _ (l v m)

theorem norm_le (h : Spanned R Λ s) {A : Finset α} {q : α → ∀ i, Matrix (ι i) (ι i) Cl} (o : ∀ a ∈ A, Ordinary (q a)) {r : ℝ} (p : 0 ≤ r)
    (l : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ‖∑ a ∈ A, q a i *ᵥ v a‖ ≤ r ^ σ.N i) : ‖∑ a ∈ A, ordOp K R (q a) * s a‖ ≤ r := by
  refine le_of_forall_gt_imp_ge_of_dense fun r' g => ?_
  have one : (1 : ℝ) < ℓ := mod_cast one_lt_ell
  have p' := p.trans_lt g
  obtain ⟨t, e⟩ : ∃ t : ℝ, (ℓ : ℝ) ^ t = r'⁻¹ := ⟨_, Real.rpow_logb (by linarith) one.ne' (by positivity)⟩
  have := h A (fun a i => (ellPow t i)⁻¹ • q a i) (fun a m => (o a m).smul (.ellPow_inv t)) <| l.mono fun i l v m => by
    have b : ‖(ellPow t i)⁻¹‖ ≤ r'⁻¹ ^ σ.N i := by
      rw [← e, ← Real.rpow_mul_natCast (by positivity)]
      simpa [ellPow] using Real.rpow_le_rpow_of_exponent_le one.le (Int.floor_le (t * σ.N i))
    simp only [smul_mulVec, ← Finset.smul_sum]
    grw [norm_smul, b, l v m, g, ← mul_pow, inv_mul_cancel₀ p'.ne', one_pow]
  rwa [Finset.sum_congr rfl fun a m => by rw [ordOp_smul R (.ellPow_inv t) (o a m), mul_assoc], ← Finset.mul_sum, norm_scalarOp_mul,
    norm_scalarOp_ellPow_inv, e, inv_mul_le_one₀ p'] at this

end Spanned
end SteinbergRankThree
