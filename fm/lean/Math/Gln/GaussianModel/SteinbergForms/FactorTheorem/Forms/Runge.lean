import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.IntegralGenerators
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Chamber

namespace SteinbergForms.Factor.Forms

open Maass SteinbergRankThree.Half SteinbergRankThree.Lam Filter Finset
open scoped NNReal

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {P : Type} [Leaf P] {𝕜 : Coef} {m : ℕ}

theorem exists_ratio {g} (h : g ∈ generators (Hs m)) : ∃ a b, ‖a‖₊ = 1 ∧ ‖b‖₊ = 1 ∧ ∀ z, g z = z.form a / z.form b := by
  obtain ⟨i, rfl⟩ | ⟨_, ⟨a, e, rfl⟩, rfl⟩ := h
  · exact ⟨Pi.single i.castSucc 1, Pi.single (.last m) 1, by simp [Pi.nnnorm_single, Hs.coord_eq]⟩
  · exact ⟨Pi.single (.last m) 1, a, by simp [Pi.nnnorm_single], NNReal.eq e, by simp⟩

section
variable {ι : Type} [Fintype ι] {Q : ι → Type} [∀ a, Leaf (Q a)]

theorem mem_generators_pi {g} : g ∈ generators (∀ a, Q a) ↔ ∃ a, ∃ f ∈ generators (Q a), g = fun z => f (z a) := by
  constructor
  · rintro (⟨v, rfl⟩ | ⟨_, ⟨_, ⟨a, rfl⟩, w, m, rfl⟩, rfl⟩)
    exacts [⟨v.1, _, .inl ⟨v.2, rfl⟩, rfl⟩, ⟨a, _, .inr ⟨w, m, rfl⟩, rfl⟩]
  · rintro ⟨a, _, ⟨v, rfl⟩ | ⟨w, m, rfl⟩, rfl⟩
    exacts [.inl ⟨⟨a, v⟩, rfl⟩, .inr ⟨_, ⟨_, ⟨a, rfl⟩, w, m, rfl⟩, rfl⟩]

theorem height_apply_le (z : ∀ a, Q a) (a) : height (z a) ≤ height z :=
  height_le.2 ⟨by simp, fun g m => le_height (mem_generators_pi.2 ⟨a, g, m, rfl⟩) z⟩

variable (P) in
class Pencils : Prop where
  out {g} : g ∈ generators P → ∀ n : ℕ, IsInv ⊥ (fun z => 1 - ℓ ^ (n + 1) * g z) ∧ ∀ z, 1 ≤ ‖1 - ℓ ^ (n + 1) * g z‖₊ * height z ^ 2

instance [∀ a, Pencils (Q a)] : Pencils (∀ a, Q a) where
  out h n := by
    obtain ⟨a, f, m, rfl⟩ := mem_generators_pi.1 h
    have ⟨x, y⟩ := Pencils.out m n
    exact ⟨x.isFn.comp (isFn_apply a), fun z => (y (z a)).trans (by grw [height_apply_le z a])⟩

end

instance : Pencils (Hs m) where
  out {g} h n := by
    obtain ⟨a, b, x, y, e⟩ := exists_ratio h
    let c := b - (ℓ : ℚ_[ℓ]) ^ (n + 1) • a
    have z (z : Hs m) : z.form b ≠ 0 := by rw [Ne, Hs.form_eq_zero]; rintro rfl; simp at y
    have k (w : Hs m) : 1 - ℓ ^ (n + 1) * g w = w.form c / w.form b := by simp [c, e, Algebra.smul_def (A := Cl), field, z]
    have l : ‖c‖₊ = 1 := by
      have : ‖-((ℓ : ℚ_[ℓ]) ^ (n + 1) • a)‖₊ < ‖b‖₊ := by
        rw [nnnorm_neg, nnnorm_smul, x, y, mul_one, nnnorm_pow, Hs.nnnorm_ell_padic]
        exact pow_lt_one₀ zero_le (inv_lt_one_of_one_lt₀ one_lt_ell) n.succ_ne_zero
      rw [show c = _ from sub_eq_add_neg .., IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm this.ne', max_eq_left this.le, y]
    simp only [k]
    refine ⟨(Hs.isInv_form isFn_id _).div (Hs.isFn_form isFn_id _), fun w => ?_⟩
    rw [nnnorm_div, div_mul_eq_mul_div, one_le_div (nnnorm_pos.2 (z w))]
    grw [w.form_le_height b, y, ← l, w.le_height_mul_form c]; exact le_of_eq (by ring)

theorem pencil_le {H : ℝ≥0} (o : 1 ≤ H) (b : ℕ) {x : Cl} (h : ∀ a : ℕ, 1 ≤ ‖1 - ℓ ^ a * x‖₊ * H) :
    ∏ a ∈ range b, (1 ⊔ ‖ℓ ^ a * x‖₊) ≤ (∏ a ∈ range b, ‖1 - ℓ ^ a * x‖₊) * H := by
  induction b generalizing x with
  | zero => simpa
  | succ b ih =>
    rw [prod_range_succ', prod_range_succ']
    obtain l | l := le_or_gt ‖x‖₊ 1
    · have s (a : ℕ) : ‖ℓ ^ a * x‖₊ ≤ 1 := by simpa using mul_le_one' (inv_le_one_of_one_le₀ (one_le_pow₀ one_lt_ell.le)) l
      have e (a : ℕ) : ‖1 - ℓ ^ (a + 1) * x‖₊ = 1 := by rw [pow_succ', mul_assoc, Rees.nnnorm_one_sub (s a)]
      simpa only [sup_of_le_left (s _), e, prod_const_one, one_mul] using h 0
    · rw [pow_zero, one_mul, nnnorm_eq_of_sub_lt (a := 1 - x) (b := -x) (by simpa), nnnorm_neg, sup_of_le_right l.le, mul_right_comm]
      simp only [pow_succ, mul_assoc _ (ℓ : Cl)]
      exact mul_le_mul_left (ih fun a => by simpa only [pow_succ, mul_assoc] using h (a + 1)) _

open Polynomial in
theorem exists_near_pow {u : P → Cl} (f : IsFn ⊥ u) (h : ∀ a : ℕ, IsInv ⊥ (fun z => 1 - ℓ ^ a * u z) ∧ ∀ z, 1 ≤ ‖1 - ℓ ^ a * u z‖₊ * height z ^ 2)
    (b k j : ℕ) : ∃ g ∈ Sec ⊥ .univ fun z : P => ((ℓ ^ b) ^ b * height z ^ 2) ^ k,
      ∀ z, ‖u z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ → ‖u z ^ j - g z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (b * k) := by
  let Q : ℤ[X] := X ^ j * (∏ a ∈ range b, (1 - (ℓ : ℤ[X]) ^ a * X)) ^ k
  have bd (p : ℤ[X]) (x : Cl) : ‖aeval x p‖₊ ≤ (1 ⊔ ‖x‖₊) ^ p.natDegree := by
    rw [aeval_eq_sum_range]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i m => (IsUltrametricDist.nnnorm_zsmul_le ..).trans ?_
    rw [nnnorm_pow]; exact pow_le_pow le_sup_right le_sup_left (mem_range_succ_iff.1 m)
  refine ⟨fun z => aeval (u z) (Q %ₘ X ^ (b * k)) / (∏ a ∈ range b, (1 - ℓ ^ a * u z)) ^ k, ⟨.div ?_ ((IsInv.prod fun a _ => (h a).1).pow k), fun z _ => ?_⟩,
    fun z l => ?_⟩
  · simp only [aeval_eq_sum_range, zsmul_eq_mul]; exact .sum fun i _ => (isFn_intCast _).mul (f.pow _)
  · rw [nnnorm_div]
    refine div_le_of_le_mul₀ zero_le zero_le ((bd ..).trans ((pow_le_pow_right₀ le_sup_left (natDegree_modByMonic_le _ (monic_X_pow _))).trans ?_))
    rw [natDegree_X_pow, pow_mul, nnnorm_pow, ← mul_pow, nnnorm_prod, mul_assoc, mul_comm (_ ^ 2)]
    grw [← pencil_le (one_le_pow₀ (one_le_height z)) b fun a => (h a).2 z]
    rw [pow_eq_prod_const _ b, pow_eq_prod_const (_ ^ b) b, ← prod_mul_distrib]
    gcongr 2 with a m
    rw [mul_max, mul_one]; gcongr
    · exact one_le_pow₀ one_lt_ell.le
    · rw [nnnorm_mul, ← mul_assoc]
      exact le_mul_of_one_le_left' (by simpa [le_mul_inv_iff₀ (pow_pos ell_pos a)] using pow_le_pow_right₀ one_lt_ell.le (mem_range.1 m).le)
  · have s := l.trans_lt (inv_lt_one_of_one_lt₀ one_lt_ell)
    have e : ‖(∏ a ∈ range b, (1 - ℓ ^ a * u z)) ^ k‖₊ = 1 := by
      rw [nnnorm_pow, nnnorm_prod, prod_eq_one, one_pow]
      exact fun a _ => (nnnorm_eq_of_sub_lt (by simpa using mul_lt_of_le_one_of_lt (inv_le_one_of_one_le₀ (one_le_pow₀ one_lt_ell.le)) s)).trans nnnorm_one
    have q := congrArg (aeval (u z)) (modByMonic_add_div Q (X ^ (b * k)))
    rw [show aeval (u z) Q = u z ^ j * (∏ a ∈ range b, (1 - ℓ ^ a * u z)) ^ k by simp [Q]] at q
    rw [sub_div' (nnnorm_pos.1 (e ▸ one_pos)), nnnorm_div, e, ← q, map_add, add_sub_cancel_left, div_one, map_mul, nnnorm_mul, map_pow, aeval_X, nnnorm_pow]
    grw [bd, sup_of_le_left s.le, l]; simp

theorem nnnorm_prod_sub_le {α : Type*} {s : Finset α} {x y : α → Cl} {δ : ℝ≥0} (o : δ ≤ 1) (h : ∀ a ∈ s, ‖x a‖₊ ≤ 1 ∧ ‖x a - y a‖₊ ≤ δ) :
    ‖∏ a ∈ s, x a - ∏ a ∈ s, y a‖₊ ≤ δ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    obtain ⟨⟨p, q⟩, h⟩ := (forall_mem_cons ..).1 h
    rw [prod_cons, prod_cons, show ∀ a b c d : Cl, a * b - c * d = (a - c) * b + (a - (a - c)) * (b - d) by intros; ring]
    refine nnnorm_add_le_of_le ?_ ?_ <;> rw [nnnorm_mul]
    · exact mul_le_of_le_of_le_one q ((nnnorm_prod ..).trans_le (prod_le_one fun a m => (h a m).1))
    · exact mul_le_of_le_one_of_le (nnnorm_sub_le_of_le p (q.trans o)) (ih h)

theorem generator_le {g} (h : g ∈ generators P) {R z} (r : z ∈ region P R) : ‖ℓ ^ (R + 1) * g z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := by
  grw [nnnorm_mul, mem_region.1 r g h]; exact le_of_eq (by simp [field, pow_succ, ell_pos.ne'])

theorem inv_ell_le : (ℓ : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_lt_ell.le

variable (P) in
theorem runge [Pencils P] (𝕜 R) (t u : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ c, ∀ᶠ i : σ in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P (R + 1)) fun _ => size t i,
    ∃ g ∈ Sec 𝕜 .univ fun z : P => size c i * height z ^ expo ε i, ∀ z ∈ region P R, ‖f z - g z‖₊ ≤ size u i := by
  obtain ⟨T, sub, h⟩ := exists_monomials P (R + 1)
  obtain ⟨C, h⟩ := h 𝕜
  obtain ⟨δ, pδ, l⟩ := exists_pos_mul_lt p ((2 * #T : ℕ) : ℝ)
  obtain ⟨b, deep⟩ := exists_lt_nsmul pδ (t + 1 - u)
  obtain ⟨c, big⟩ := (IsCount.expo (σ := σ) δ).pow_le_size ((((ℓ : ℝ≥0) ^ b) ^ b) ^ #T)
  refine ⟨t + 1 + c, ?_⟩
  filter_upwards [big, mul_size_le C (lt_add_one t), scaledExponent_mono l.le, eventually_exponent_nat_mul (2 * #T) δ, eventually_exponent_nat_mul b δ,
    inv_pow_exponent_le_size (s := b * δ) (t := u - (t + 1)) (by rw [nsmul_eq_mul] at deep; linarith)] with i big const l e e' deep f m
  have (g) (m : g ∈ T) := exists_near_pow (u := fun z => ℓ ^ (R + 1) * g z) (((isFn_natCast ℓ).pow _).mul (isFn_of_mem (sub m)))
    (fun a => by simpa only [← mul_assoc, ← pow_add, ← add_assoc] using Pencils.out (sub m) (a + R)) b (expo δ i)
  choose! v slow near using this
  obtain ⟨a, k, l', _, n, rfl⟩ := h ((Sec 𝕜 .univ fun z : P => size c i * height z ^ expo ε i) ⊔ Sec 𝕜 (region P R) fun _ => size (u - (t + 1)) i)
    (fun d => by
      have o : IsFn 𝕜 fun z => ∏ g ∈ T, v g (d g) z := .prod fun g m => (slow g m _).1.mono bot_le
      refine Submodule.mem_sup.2 ⟨_, ⟨o, fun z _ => ?_⟩, _, ⟨.sub ?_ o, fun z r => le_trans ?_ deep⟩, add_sub_cancel ..⟩
      · rw [nnnorm_prod]; refine (prod_le_pow_card _ _ _ fun g m => (slow g m _).2 z trivial).trans ?_
        dsimp only; grw [← big, ← pow_le_pow_right₀ (one_le_height z) l, e]; exact le_of_eq (by ring)
      · exact .prod fun g m => (((isFn_natCast ℓ).pow _).mul (isFn_of_mem (sub m))).pow _
      · exact nnnorm_prod_sub_le (pow_le_one' inv_ell_le _) fun g m =>
          ⟨(nnnorm_pow ..).trans_le (pow_le_one' ((generator_le (sub m) r).trans inv_ell_le) _), e' ▸ near g m _ z (generator_le (sub m) r)⟩)
    ⟨_, size_pos .., le_sup_of_le_right (Sec_mono (region_mono R.le_succ) fun _ _ => le_rfl)⟩ _ (size_pos ..) f m
  obtain ⟨g, x, w, y, rfl⟩ := Submodule.mem_sup.1 n
  replace l' := l'.trans const
  refine ⟨a • g, smul_mem_sec k x fun z _ => by grw [l', size_add _ c, mul_assoc], fun z r => ?_⟩
  simpa [mul_add, ← size_add] using mul_le_mul' l' (y.2 z r)

end

end SteinbergForms.Factor.Forms
