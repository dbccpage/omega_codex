import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Sublattices

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}
  {ψ : AddChar (Adele k) Circle} {F : G k n → ℂ} {t : Fin n → (Adele k)ˣ} {l : Fin n → ℤ} {g : G k n}

open Hermite

local notation "𝕜" => v.adicCompletion k

namespace Hermite

theorem singleAt_add (x y : 𝕜) : singleAt v (x + y) = singleAt v x + singleAt v y :=
  adele_ext (by simp) fun w => by rcases eq_or_ne w v with rfl | h <;> simp [*]

theorem singleAt_mul (x : 𝕜) (y : Adele k) : singleAt v x * y = singleAt v (x * y.2 v) :=
  adele_ext (by simp) fun w => by rcases eq_or_ne w v with rfl | h <;> simp [*]

theorem char_iff (hψ : IsUnramChar v ψ) (x : 𝕜) : Valued.v x ≤ 1 ↔ ∀ y : 𝕜, Valued.v y ≤ 1 → ψ (singleAt v (x * y)) = 1 := by
  have := hψ (singleAt v x) (by simp) fun w h => by simp [h]
  simp only [divides_zero, singleAt_self, singleAt_mul] at this
  exact this.trans ⟨fun h y hy => by simpa using h (singleAt v y) (by simpa), fun h y hy => h _ hy⟩

theorem char_eq_one (hψ : IsUnramChar v ψ) {x : 𝕜} (h : Valued.v x ≤ 1) : ψ (singleAt v x) = 1 := by
  simpa using (char_iff hψ x).1 h 1 (by simp)

theorem sum_char (hψ : IsUnramChar v ψ) {z : 𝕜} {m : ℤ} (hz : Valued.v z = WithZero.exp m) (le : m ≤ j) :
    ∑ c ∈ res v j, (ψ (singleAt v (z * c)) : ℂ) = if m ≤ 0 then (ResidueFieldSize v : ℂ) ^ j else 0 := by
  have iff : Valued.v z ≤ 1 ↔ m ≤ 0 := by rw [hz, ← WithZero.exp_zero, WithZero.exp_le_exp]
  split_ifs with h
  · rw [Finset.sum_congr rfl fun c hc => by rw [char_eq_one hψ (by rw [map_mul]; exact mul_le_one' (iff.2 h) (res_le hc))]]
    simp [card_res]
  rw [← iff, char_iff hψ] at h
  push Not at h
  obtain ⟨y, hy, ne⟩ := h
  refine eq_zero_of_mul_eq_self_right (b := (ψ (singleAt v (z * y)) : ℂ)) (mt Circle.coe_eq_one.1 ne) ?_
  choose f mem near using fun c (hc : c ∈ res v j) => res_surj (Valuation.map_add_le (Valued.v (R := 𝕜)) (res_le hc) hy) j
  have inj (c hc c' hc') (e : f c hc = f c' hc') : c = c' := res_inj hc hc' <| by
    rw [show c - c' = (c + y - f c hc) - (c' + y - f c' hc') by rw [e]; ring]
    exact Valuation.map_sub_le (Valued.v (R := 𝕜)) (near _ _) (near _ _)
  rw [Finset.sum_mul]
  refine Finset.sum_bij f mem inj (fun b hb => ?_) fun c hc => ?_
  · obtain ⟨c, hc, e⟩ := Finset.surj_on_of_inj_on_of_card_le f mem (fun c c' hc hc' => inj c hc c' hc') le_rfl b hb
    exact ⟨c, hc, e.symm⟩
  · rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← singleAt_add, show z * c + z * y = z * (c + y - f c hc) + z * f c hc by ring,
      singleAt_add, AddChar.map_add_eq_mul, char_eq_one hψ, one_mul]
    rw [map_mul, hz]
    refine (mul_le_mul' le_rfl (near c hc)).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem generic_upper (x : Fin n × Fin n → 𝕜) :
    generic ψ (upper x) = ∏ p : Fin n × Fin n, if p.1.1 + 1 = p.2 then (ψ (singleAt v (x p)) : ℂ) else 1 := by
  have map (s : Finset (Fin n)) (f : Fin n → Adele k) : (ψ (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ψ (f i) : ℂ) := by
    induction s using Finset.induction <;> simp [*, AddChar.map_add_eq_mul]
  rw [generic, map, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map, Finset.prod_filter]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [upper_apply, ite_eq_left (by omega)]
  · rfl

theorem torus_mul_upper (t : Fin n → (Adele k)ˣ) (x : Fin n × Fin n → 𝕜) :
    torus t * upper x = upper (fun p => (t p.1).1.2 v / (t p.2).1.2 v * x p) * torus t := by
  refine Units.ext (Matrix.ext fun i l => ?_)
  rw [torus_mul_apply, mul_torus_apply, upper_apply, upper_apply]
  split_ifs with h h
  · rw [mul_comm, singleAt_mul, singleAt_mul, mul_right_comm, div_mul_cancel₀ _ (unit_ne_zero _ _), mul_comm]
  · simp [h]
  · simp

theorem commute_at {a : G k n} (ha : a ∈ SubgroupAtPlaces k n {some v}) (hg : Agree g 1 (some v)) : Commute a g :=
  commute_of_At disjoint_compl_right ha fun w hw => by rwa [show w = some v by simpa using hw]

theorem apply_upper (hF : IsWhittakerAt v ψ F) (t : Fin n → (Adele k)ˣ) (x : Fin n × Fin n → 𝕜) (g) :
    F (torus t * (upper x * g)) = generic ψ (upper fun p => (t p.1).1.2 v / (t p.2).1.2 v * x p) * F (torus t * g) := by
  rw [← mul_assoc, torus_mul_upper, mul_assoc, hF.left _ ⟨upper_mem_Uni _, upper_mem_At _⟩]

theorem step_le (hF : IsWhittakerAt v ψ F) (ht : ∀ i, Valued.v ((t i).1.2 v) = WithZero.exp (-l i))
    (hg : Agree g 1 (some v)) (h : F (torus t * g) ≠ 0) {i i' : Fin n} (e : i.1 + 1 = i') : l i' ≤ l i := by
  suffices Valued.v ((t i).1.2 v / (t i').1.2 v) ≤ 1 by
    rw [map_div₀, ht, ht, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp] at this; omega
  refine (char_iff hF.char _).2 fun y hy => ?_
  let x (p : Fin n × Fin n) : 𝕜 := if p = (i, i') then y else 0
  have mem : upper x ∈ congruence n {v} 0 := mem_cong.2 ⟨upper_mem_At _, fun a b => by
    rw [upper_apply]; dsimp only [x]; split_ifs <;> simp [divides_zero, hy], by simp [det_of_mem_Uni (upper_mem_Uni x)]⟩
  have := hF.fixed _ mem (torus t * g)
  rw [mul_assoc, ← (commute_at (upper_mem_At x) hg).eq, apply_upper hF, mul_eq_right₀ h, generic_upper,
    Fintype.prod_eq_single (i, i') fun p hp => by simp [x, hp, char_eq_one hF.char]] at this
  exact Circle.coe_eq_one.1 (by simpa [x, e] using this)

end Hermite

theorem IsWhittakerAt.antitone (hF : IsWhittakerAt v ψ F) (ht : ∀ i, Valued.v ((t i).1.2 v) = WithZero.exp (-l i))
    (hg : Agree g 1 (some v)) (h : F (torus t * g) ≠ 0) : Antitone l := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n => exact Fin.antitone_iff_succ_le.2 fun i => step_le hF ht hg h rfl

theorem Hermite.sum_box (hF : IsWhittakerAt v ψ F) {ϖ : (Adele k)ˣ} (hϖ : IsPrimeIdele v ϖ)
    (ht : ∀ i, Valued.v ((t i).1.2 v) = WithZero.exp (-l i)) (hg : Agree g 1 (some v)) (d : Fin n → ℕ) :
    ∑ c ∈ box v d, F (torus t * g * (herm ϖ d c)⁻¹) = (if ∀ i i' : Fin n, i.1 + 1 = i' → l i' ≤ l i - d i then
      (ResidueFieldSize v : ℂ) ^ ∑ i, d i * i.1 else 0) * F (torus (fun i => t i * (ϖ ^ d i)⁻¹) * g) := by
  set t' := fun i => t i * (ϖ ^ d i)⁻¹
  have ht' (i) : Valued.v ((t' i).1.2 v) = WithZero.exp (-(l i - d i)) := by
    have := ht i
    rw [← inv_mul_cancel_right (t i) (ϖ ^ d i), Units.val_mul, Prod.snd_mul, fin_mul_apply, map_mul, Units.val_pow_eq_pow_val,
      Prod.pow_snd, fin_pow_apply, hϖ.val_pow] at this
    exact mul_right_cancel₀ WithZero.exp_ne_zero (this.trans (by rw [← WithZero.exp_add]; congr 1; ring))
  let z (p : Fin n × Fin n) : 𝕜 := (t' p.1).1.2 v / (t' p.2).1.2 v / ϖ.1.2 v ^ d p.2
  let f (p : Fin n × Fin n) (c : 𝕜) : ℂ := if p.1.1 + 1 = p.2 then (ψ (singleAt v (z p * c)) : ℂ) else 1
  have term (c) (hc : c ∈ box v d) : F (torus t * g * (herm ϖ d c)⁻¹) = starRingEnd ℂ (∏ p, f p (c p)) * F (torus t' * g) := by
    have e : torus t * g * (herm ϖ d c)⁻¹ = torus t' * ((upper fun p => c p / ϖ.1.2 v ^ d p.2)⁻¹ * g) := by
      rw [mul_assoc, ← (commute_at (herm_mem hϖ hc).1 hg).inv_left.eq, herm, show t' = t * (ϖ ^ d ·)⁻¹ from rfl, map_mul, map_inv]
      simp only [mul_inv_rev, mul_assoc]
    have := apply_upper hF t' (fun p => c p / ϖ.1.2 v ^ d p.2) ((upper fun p => c p / ϖ.1.2 v ^ d p.2)⁻¹ * g)
    rw [mul_inv_cancel_left, show (fun p => (t' p.1).1.2 v / (t' p.2).1.2 v * (c p / ϖ.1.2 v ^ d p.2)) = fun p => z p * c p from
      funext fun p => (mul_comm_div _ _ _).symm] at this
    rw [e, this, show ∏ p, f p (c p) = _ from (generic_upper (ψ := ψ) fun p => z p * c p).symm, ← mul_assoc (starRingEnd ℂ _),
      Complex.conj_mul']
    simp
  rw [Finset.sum_congr rfl term, ← Finset.sum_mul, ← map_sum, box, ← Finset.prod_univ_sum]
  by_cases h0 : F (torus t' * g) = 0
  · simp [h0]
  have factor (p : Fin n × Fin n) : ∑ c ∈ if p.1 < p.2 then res v (d p.2) else {0}, f p c =
      if p.1.1 + 1 = p.2 → l p.2 ≤ l p.1 - d p.1 then (if p.1 < p.2 then (ResidueFieldSize v : ℂ) ^ d p.2 else 1) else 0 := by
    by_cases h : p.1.1 + 1 = p.2
    · have := step_le hF ht' hg h0 h
      simp only [f, h, show p.1 < p.2 by omega, ite_true, true_implies]
      rw [sum_char hF.char (m := l p.2 - (l p.1 - d p.1)) _ (by omega)]
      · simp only [sub_nonpos]
      · rw [map_div₀, map_div₀, ht', ht', hϖ.val_pow, ← WithZero.exp_sub, ← WithZero.exp_sub]; congr 1; ring
    · by_cases lt : p.1 < p.2 <;> simp [f, h, lt, card_res]
  congr 1
  simp only [factor]
  rw [Fintype.prod_ite_zero]
  simp only [Prod.forall]
  split_ifs
  · rw [Fintype.prod_prod_type_right, ← Finset.prod_pow_eq_pow_sum, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [← Finset.prod_filter, Finset.filter_gt_eq_Iio, pow_mul]
  · simp

theorem IsWhittakerAt.pieri (hF : IsWhittakerAt v ψ F) {ϖ : (Adele k)ˣ} (hϖ : IsPrimeIdele v ϖ)
    (ht : ∀ i, Valued.v ((t i).1.2 v) = WithZero.exp (-l i)) (hg : Agree g 1 (some v)) (j : ℕ) :
    heckeT v j F (torus t * g) = ∑ d ∈ Finset.piAntidiag Finset.univ j with ∀ i i' : Fin n, i.1 + 1 = i' → l i' ≤ l i - d i,
      ((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (∑ i : Fin n, d i * (2 * i.1 + 1 - n) : ℤ) * F (torus (fun i => t i * (ϖ ^ d i)⁻¹) * g) := by
  rw [(lists_herm hϖ n j).heckeT_eq hF.fixed, Finset.sum_sigma, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  dsimp only
  rw [sum_box hF hϖ ht hg]
  split_ifs
  swap; simp
  have sq : (ResidueFieldSize v : ℂ) = ((√(ResidueFieldSize v) : ℝ) : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have two : 1 < ResidueFieldSize v := NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [← mul_assoc, sq, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by simp; omega),
    ← (Finset.mem_piAntidiag.1 hd).1]
  congr 2
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sub i.pos]; push_cast; ring

end AutomorphicGLn.Family
