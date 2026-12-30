import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Extension.WeightExchange
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Extension.DecayingWeights

namespace SteinbergRankThree.Lam.Extension

open Maass Half Filter Function
open scoped NNReal

theorem trades_le {x y s J A L : ℝ≥0} {e : ℕ} (k) (p : 1 ≤ s) (q : 1 ≤ L) (j : J ≤ 1) (l : x ≤ s ^ 3 * y) (h : A ≤ L * (x * y) ^ e / s * J) :
    y ^ (2 * e) * (x * (y ⊔ x)) * A ^ (k + 3 * e + 3) * (x ^ (2 * e) * (A ⊔ x ^ (2 * e))) ≤
      L ^ (k + 3 * e + 4) * (x * y) ^ (e * (k + 3 * e + 6) + 1) * (J / s ^ k) := by
  have a : y ⊔ x ≤ s ^ 3 * y := sup_le (le_mul_of_one_le_left' (one_le_pow₀ p)) l
  have b : A ⊔ x ^ (2 * e) ≤ L * (x * (s ^ 3 * y)) ^ e := sup_le (by grw [h, j, mul_one, div_le_self zero_le p, ← le_sup_left.trans a])
    (by grw [← q, ← l, one_mul, pow_mul, sq])
  have c : A ^ (k + 3 * e + 3) ≤ (L * (x * y) ^ e) ^ (k + 3 * e + 3) / s ^ (k + 3 * e + 3) * J := by
    grw [h, mul_pow _ J, pow_le_of_le_one zero_le j (by simp), div_pow]
  have := one_pos.trans_le p
  grw [a, b, c]; apply le_of_eq; field_simp; ring

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef} {a : ι} {B : Finset ι} {t u : ℝ} {v : ι → ℝ} {k : ℕ}
  {S : Set (GL (Fin 3) ℚ_[ℓ])} {ρ : σ → (ι → Hs) → ℝ≥0}

theorem nef_eval (𝕜) (a : ι) : Nef 𝕜 fun z : ι → Hs => canon (z a) := (nef_canon 𝕜).comp (isFn_apply a)

theorem extends_twice {b} {α ω β η : (ι → Hs) → ℝ≥0} {m : σ → ℕ} (n : a ≠ b) (p : 0 < t) (q : IsCount m) (r : ∀ R, NefSeq 𝕜 (region _ R) ρ)
    (h : Nef 𝕜 α) (k : Nef 𝕜 β) (e : ∀ z, α (update z b (z a)) = ω z) (f : ∀ z, β (update z b (z a)) = η z) (M : ℕ) :
    Extends 𝕜 a {b} t (fun i z => ρ i z * (ω z ^ m i * (ω z ^ 2 * η z ^ (M + 2)) ^ expo t i))
      fun i z => ρ i z * (α z ^ m i * (ω z * (α z ⊔ ω z) * β z ^ M * (η z * (β z ⊔ η z))) ^ expo t i) := by
  have x : Nef 𝕜 ω := funext e ▸ h.comp (isFn_update isFn_id (isFn_apply a))
  have y : Nef 𝕜 η := funext f ▸ k.comp (isFn_update isFn_id (isFn_apply a))
  have one := extends_move n p (fun R => (r R).mul (.power (y R) (.const_mul (.expo t) (M + 2)))) h e m
  have two := extends_move n p (fun R => ((r R).mul (.power (h R) q)).mul (.power (x.mul (h.sup x) R) (.expo t))) k f fun i => M * expo t i
  rw [← Finset.union_self {b}]
  refine (one.trans two ?_).congr ?_ ?_ <;> intro i z <;> simp -failIfUnchanged only [Pi.mul_apply, Pi.sup_apply] <;> ring

theorem Distant.exists_leaf (h : Distant S) (p : 0 < t) (𝕜 k) (a b : ι) : ∃ W : (ι → Hs) → ℝ≥0, Nef 𝕜 W ∧
    (∃ c < extensionWidthCost k, ∀ z, W z ≤ ℓ ^ c * (canon (z a) * canon (z b)) ^ extensionWidthCost k * (otherGap S (z a) (z b) / spread (z a) (z b) ^ k)) ∧
    ∀ {ρ : σ → (ι → Hs) → ℝ≥0} {m : σ → ℕ}, a ≠ b → IsCount m → (∀ R, NefSeq 𝕜 (region _ R) ρ) → Extends 𝕜 a {b} t
      (fun i z => ρ i z * canon (z a) ^ (m i + 2 * extensionWidthCost k * expo t i)) fun i z => ρ i z * (canon (z b) ^ m i * W z ^ expo t i) := by
  obtain ⟨α, n, d, l⟩ := h.exists_weight
  have large := Nat.le_add_left 12 graphCostWidth
  rw [extensionWidthCost]; generalize graphCostWidth + 12 = e at *
  have c := nef_eval (ι := ι) 𝕜
  replace n : Nef 𝕜 fun z : ι → Hs => α (z a, z b) := (n.mono bot_le).comp (by is_fn)
  have x : Nef 𝕜 fun z : ι → Hs => canon (z a) ^ (2 * e) := (c a).pow _
  refine ⟨_, ((c b).pow (2 * e)).mul ((((c a).mul ((c b).sup (c a))).mul (n.pow (k + 3 * e + 3))).mul (x.mul (n.sup x))),
    ⟨4 * (k + 3 * e + 4), by nlinarith, fun z => ?_⟩, fun {ρ m} ne q r => ?_⟩ <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.sup_apply]
  · simpa only [pow_mul (ℓ : ℝ≥0), mul_assoc] using
      trades_le k (one_le_spread ..) (one_le_pow₀ one_lt_ell.le) (otherGap_le_one ..) (canon_le_spread ..) (l (z a) (z b))
  refine (extends_twice (ω := fun z => canon (z a)) (η := fun z => canon (z a) ^ (2 * e)) ne p (q.add (.const_mul (.expo t) (2 * e))) r (c b) n
    (by simp) (by simp [ne, d]) (k + 3 * e + 3)).congr (fun i z => by ring) fun i z => ?_
  rw [mul_pow (canon (z b) ^ _), pow_add (canon (z b)), pow_mul (canon (z b)) (2 * e), mul_assoc (canon (z b) ^ m i)]

theorem extends_star (h : Distant S) (n : a ∉ B) (p : 0 < t) (hu : B.card * (extensionWidthCost k * t) ≤ u) (hv : ∀ b ∈ B, extensionWidthCost k * t ≤ v b)
    (e : ∀ R, NefSeq 𝕜 (region _ R) ρ) :
    Extends 𝕜 a B t (fun i z => ρ i z * canon (z a) ^ expo (u + ∑ b ∈ B, v b) i) fun i z => ρ i z * moved k S a B t u v i z := by
  choose W w l x using h.exists_leaf (σ := σ) p 𝕜 k a
  have c (b : ι) : Nef 𝕜 fun z : ι → Hs => canon (z b) := (nef_canon 𝕜).comp (isFn_apply b)
  let m (b) := expo (σ := σ) (v b - extensionWidthCost k * t)
  have key {ρ} (r : ∀ R, NefSeq 𝕜 (region _ R) ρ) : Extends 𝕜 a B t (fun i z => ρ i z * ∏ b ∈ B, canon (z a) ^ (m b i + 2 * extensionWidthCost k * expo t i))
      fun i z => ρ i z * ∏ b ∈ B, canon (z b) ^ m b i * W b z ^ expo t i := by
    clear hu hv
    induction B using Finset.induction generalizing ρ with
    | empty => exact .refl
    | insert b B o h =>
      rw [Finset.mem_insert, not_or] at n
      simp only [Finset.prod_insert o]
      have one := x b (m := m b) n.1 (.expo _) fun R => (r R).mul (.prod (s := B) fun b _ =>
        .power (c a R) (.add (m := m b) (.expo _) (.const_mul (.expo t) (2 * extensionWidthCost k))))
      have two := h n.2 fun R => (r R).mul (.mul (.power (n := m b) (c b R) (.expo _)) (.power (w b R) (.expo t)))
      rw [Finset.insert_eq]
      refine (one.trans two ?_).congr ?_ ?_ <;> intro i z <;> ac_rfl
  have q : 0 < extensionWidthCost k * t := by have := cost_decayConstant_pos k; positivity
  have eu : ∀ᶠ i : σ in σ.𝒰, expo u i = expo (u - B.card * (extensionWidthCost k * t)) i + ∑ _ ∈ B, extensionWidthCost k * expo t i := by
    filter_upwards [eventually_exponent_eq_add_sub (by positivity) hu, eventually_exponent_nat_mul B.card (extensionWidthCost k * t), eventually_exponent_nat_mul (extensionWidthCost k) t] with i a b c
    simp [a, b, c, add_comm]
  have ev : ∀ᶠ i : σ in σ.𝒰, ∀ b ∈ B, expo (v b) i = extensionWidthCost k * expo t i + m b i := B.eventually_all.2 fun b o => by
    filter_upwards [eventually_exponent_eq_add_sub q.le (hv b o), eventually_exponent_nat_mul (extensionWidthCost k) t] with i a b using b ▸ a
  have v₀ (b o) := q.le.trans (hv b o)
  refine (key fun R => (e R).mul (.power (c a R) (.expo (u - B.card * (extensionWidthCost k * t))))).mono ?_ ?_
  · filter_upwards [eu, ev, scaledExponent_add (le_trans (by positivity) hu) (B.sum_nonneg v₀), scaledExponent_sum v₀] with i eu ev a b z
    rw [a, b, eu, Finset.prod_pow_eq_pow_sum, mul_assoc (ρ i z), ← pow_add, add_assoc, ← Finset.sum_add_distrib]
    apply le_of_eq; congr! 4 with b o; rw [ev b o]; ring
  choose d lt l using l
  filter_upwards [eu, ev, eventually_all.2 fun b => (eventually_exponent_nat_mul (d b) t).and
    (pow_exponent_le_size q (mul_lt_mul_of_pos_right (Nat.cast_lt.2 (lt b)) p))] with i eu ev s z
  rw [moved, eu, pow_add, ← Finset.prod_pow_eq_pow_sum, mul_assoc (ρ i z), mul_assoc (canon _ ^ _), ← Finset.prod_mul_distrib]
  gcongr _ * (_ * ∏ b ∈ B, ?_) with b o
  grw [l, ev b o, ← (s b).2, (s b).1]
  generalize otherGap S _ _ / _ = J; exact le_of_eq (by ring)

end SteinbergRankThree.Lam.Extension
