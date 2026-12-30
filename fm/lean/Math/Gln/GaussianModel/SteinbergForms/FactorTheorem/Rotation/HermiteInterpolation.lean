import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.LeafFunctionRing
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.TaylorPolynomials
import Gln.GaussianModel.SteinbergForms.HalfSpace.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteInterpolation
import Mathlib.Algebra.MvPolynomial.Coeff

namespace SteinbergForms.Rotation
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam.Lists Filter Finset IsUltrametricDist
open SteinbergRankThree (ℓ)
open scoped NNReal

noncomputable section
variable [SteinbergRankThree.Datum] {σ : Scale} {m n : ℕ}

open Polynomial in
theorem hermite_line (p : 0 < n) : ∃ K : ℝ≥0, ∀ k d, ∃ u : Fin n → Fin k → ℚ, (∀ j a, ‖(u j a : Cl)‖₊ ≤ K ^ k) ∧
    ∀ e < n * k, ∑ j, ∑ a, (u j a : Cl) * ((j.1 : Cl) ^ (e - a) * e.choose a) = if d = e then 1 else 0 := by
  obtain ⟨N, z, H⟩ := SteinbergRankThree.Hermite.exists_combination (s := univ) ⟨⟨0, p⟩, mem_univ _⟩ (x := fun j : Fin n => (j.1 : ℤ))
    (Nat.cast_injective.comp Fin.val_injective)
  refine ⟨‖(N : Cl)‖₊⁻¹, fun k d => ?_⟩
  let g := (∏ j : Fin n, (X - C (j.1 : ℤ))) ^ k
  have m : g.Monic := (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).pow k
  obtain ⟨u, -, H⟩ := H k (lcoeff _ d ∘ₗ modByMonicHom g) fun p d => by simp [(modByMonic_eq_zero_iff_dvd m).2 d]
  refine ⟨fun j a => (N ^ k : ℚ)⁻¹ * u j a, fun j a => by simpa using mul_le_of_le_one_right' (nnnorm_intCast_le_one Cl _), fun e l => ?_⟩
  have low : X ^ e %ₘ g = X ^ e := (modByMonic_eq_self_iff m).2 <| degree_lt_degree <| by
    simp only [g, natDegree_pow, natDegree_X, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]; linarith
  have := congrArg (Int.cast (R := Cl)) (H (X ^ e))
  simp only [LinearMap.comp_apply, modByMonicHom_apply, low, lcoeff_apply, coeff_X_pow, taylor_X_pow, coeff_X_add_C_pow] at this
  push_cast at this ⊢
  simp only [mul_assoc, ← mul_sum]
  rw [← this, inv_mul_cancel_left₀ (by simp [z])]

def binom (c : Fin m → Cl) (a e : Fin m →₀ ℕ) : Cl := ∏ v, c v ^ (e v - a v) * (e v).choose (a v)

variable (m) in
def low (n : ℕ) : Finset (Fin m →₀ ℕ) := lowJets (Hs m) n

@[simp] theorem mem_low {d} : d ∈ low m n ↔ d.degree < n := mem_lowJets (P := Hs m)

def IsHermite (b D : ℕ) (H : (Fin m →₀ ℕ) → (Fin m → Fin n) → (Fin m →₀ ℕ) → ℚ) : Prop :=
  ∀ d e, e.degree < D → ∑ ζ, ∑ a ∈ low m b, H d ζ a * binom (ζ · |>.1) a e = if d = e then 1 else 0

theorem exists_hermite {b D : ℝ} (p : 0 < b) (z : 0 < n) (l : (m + 1) * D ≤ n * b) : ∃ (K : ℝ≥0) (H : σ → _), ∀ᶠ i in σ.𝒰,
    IsHermite (m := m) (n := n) (expo b i) (expo D i) (H i) ∧ ∀ d ζ a, ‖(H i d ζ a : Cl)‖₊ ≤ K ^ expo b i := by
  classical
  obtain ⟨K, h⟩ := hermite_line z
  choose u le eq using h
  let idx {k} (a : Fin m → Fin k) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (a · |>.1)
  refine ⟨K ⊔ 1, fun i d ζ a => ∑ c with idx c = a, ∏ v, u (expo (b / (m + 1)) i) (d v) (ζ v) (c v), ?_⟩
  filter_upwards [eventually_exponent_nat_mul (m + 1) (b / (m + 1)), eventually_exponent_nat_mul n (b / (m + 1)), scaledExponent_pos (t := b / (m + 1)) (by positivity),
    scaledExponent_mono (s := D) (t := n * (b / (m + 1))) (by rwa [← mul_div_assoc, le_div_iff₀' (by positivity)])] with i e₁ e₂ pos big
  rw [Nat.cast_succ, mul_div_cancel₀ _ (by positivity)] at e₁
  generalize expo (b / (m + 1)) i = k at *
  refine ⟨fun d e l => ?_, fun d ζ a => ?_⟩
  · have := sum_fiberwise_of_maps_to (s := univ) (t := low m (expo b i)) (g := idx (k := k)) (M := Cl) fun a _ => by
      rw [mem_low, Finsupp.degree_eq_sum]; exact (sum_le_card_nsmul _ _ k fun v _ => (a v).2.le).trans_lt (by simp [e₁, pos])
    calc _ = ∑ ζ : Fin m → Fin n, ∑ c, (∏ v, (u k (d v) (ζ v) (c v) : Cl)) * binom (ζ · |>.1) (idx c) e := sum_congr rfl fun ζ _ => by
          rw [← this]; push_cast; simp only [sum_mul]; exact sum_congr rfl fun a _ => sum_congr rfl fun c h => by rw [(mem_filter.1 h).2]
      _ = ∏ v, if d v = e v then 1 else 0 := by
          simp only [← eq k _ _ ((e.le_degree _).trans_lt (l.trans_le (big.trans e₂.le))), Fintype.prod_sum, binom, ← prod_mul_distrib]; rfl
      _ = _ := by simp [prod_ite_zero, Finsupp.ext_iff]
  push_cast
  refine nnnorm_sum_le_of_forall_le fun c _ => ?_
  grw [nnnorm_prod, prod_le_pow_card _ _ _ fun v _ => le .., ← pow_mul]
  exact pow_le_pow le_sup_left le_sup_right (by simp [e₁]; linarith)

open MvPolynomial

theorem coeff_binom (c : Fin m → Cl) (a e : Fin m →₀ ℕ) : (∏ v, (X v + C (c v)) ^ e v).coeff a = binom c a e := by
  have t (v) : (X v + C (c v)) ^ e v = ∑ k ∈ range (e v + 1), monomial (.single v k) (c v ^ (e v - k) * (e v).choose k) := by
    rw [add_pow]; exact sum_congr rfl fun k _ => by simp [← C_mul_X_pow_eq_monomial]; ring
  simp only [t, prod_univ_sum, ← monomial_sum_prod, coeff_sum, coeff_monomial]
  rw [sum_eq_single ⇑a]
  · simp [binom]
  · exact fun k _ n => ite_eq_right fun h => n (by ext j; simp [← h, Finsupp.single_apply])
  · simp only [Fintype.mem_piFinset, mem_range_succ_iff, not_forall, not_le]
    exact fun ⟨v, l⟩ => ite_eq_right_iff.2 fun _ => prod_eq_zero (mem_univ v) (by simp [Nat.choose_eq_zero_of_lt l])

theorem binom_eq_zero {c : Fin m → Cl} {a e} (h : ¬a ≤ e) : binom c a e = 0 :=
  let ⟨v, l⟩ := not_forall.1 h; prod_eq_zero (mem_univ v) (by simp [Nat.choose_eq_zero_of_lt (not_le.1 l)])

theorem sum_binom (c x : Fin m → Cl) {e} (l : e.degree < n) : ∑ a ∈ low m n, binom c a e * ∏ v, x v ^ a v = ∏ v, (x v + c v) ^ e v := by
  have := eval_eq' x (∏ v, (X v + C (c v)) ^ e v)
  rw [sum_subset (s₂ := low m n) (fun a h => mem_low.2 ((Finsupp.degree_mono (not_imp_comm.1 binom_eq_zero (coeff_binom c a e ▸ mem_support_iff.1 h))).trans_lt l))
    fun _ _ h => by rw [notMem_support_iff.1 h, zero_mul]] at this
  simpa [coeff_binom] using this.symm

theorem binom_mul (l : Cl) (c : Fin m → Cl) (a e) : binom (l * c ·) a e * l ^ a.degree = binom c a e * l ^ e.degree := by
  by_cases h : a ≤ e; swap; · simp [binom_eq_zero h]
  simp only [binom, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun v _ => by rw [← pow_sub_mul_pow l (h v)]; ring

namespace IsHermite
variable {b D s : ℕ} {H} (h : IsHermite (m := m) (n := n) b D H) {e : Fin m →₀ ℕ} (lt : e.degree < D)
include h lt

theorem rod (l : Cl) (x : (Fin m →₀ ℕ) → Cl) : ∑ ζ, ∑ a ∈ low m b, binom (fun v => l * (ζ v).1) a e * ∑ d ∈ low m s, H d ζ a * l ^ (s - d.degree + a.degree) * x d =
    if e.degree < s then l ^ s * x e else 0 := by
  calc _ = ∑ d ∈ low m s, (∑ ζ, ∑ a ∈ low m b, H d ζ a * binom (ζ · |>.1) a e) * (l ^ (s - d.degree) * l ^ e.degree * x d) := by
        simp only [mul_sum, sum_mul, sum_comm (t := low m s)]
        congr! 3 with d _ ζ _ a
        linear_combination H d ζ a * l ^ (s - d.degree) * x d * binom_mul l (ζ · |>.1) a e
    _ = _ := by simp +contextual [h _ _ lt, pow_sub_mul_pow, le_of_lt]

theorem powers (big : s + b ≤ e.degree) (x : Fin m → Cl) : ∑ ξ : Fin m → Fin n, (∑ v, x v * (ξ v).1) ^ s * ∑ a ∈ low m b,
    (H e ξ a * (e.degree.choose a.degree * a.multinomial : ℕ) / e.multinomial : ℚ) * (∑ v, x v * (ξ v).1) ^ (e.degree - a.degree - s) * ∏ v, x v ^ a v =
      ∏ v, x v ^ e v := by
  have lin (a : Fin m →₀ ℕ) (k) : ((∑ v, x v • X v : MvPolynomial _ Cl) ^ k).coeff a = if a.degree = k then a.multinomial * ∏ v, x v ^ a v else 0 := by
    rw [coeff_linearCombination_X_pow_of_fintype, Finsupp.prod_pow]; rfl
  have key (G : MvPolynomial (Fin m) Cl) (l : ∀ d ∈ G.support, d.degree < D) :
      ∑ ξ, ∑ a ∈ low m b, (H e ξ a : Cl) * (aeval (fun v => X v + C ((ξ v).1 : Cl)) G).coeff a = G.coeff e := by
    simp only [aeval_def, eval₂_eq', coeff_sum, algebraMap_eq, coeff_C_mul, coeff_binom, mul_sum, sum_comm (t := G.support), mul_left_comm _ (G.coeff _)]
    simp only [← mul_sum]
    rw [sum_congr rfl fun d k => congrArg _ (h e d (l d k))]; simp +contextual
  have ne : (e.multinomial : Cl) ≠ 0 := Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
  replace key := key ((∑ v, x v • X v) ^ e.degree) fun d k => by rw [mem_support_iff, lin, ite_ne_right_iff] at k; rwa [k.1]
  rw [lin, ite_eq_left rfl] at key
  rw [← mul_right_inj' ne, ← key]; simp only [mul_sum]
  refine sum_congr rfl fun ξ _ => sum_congr rfl fun a k => ?_
  rw [mem_low] at k
  rw [map_pow, show aeval (fun v => X v + C ((ξ v).1 : Cl)) (∑ v, x v • X v : MvPolynomial _ Cl) = ∑ v, x v • X v + C (∑ v, x v * (ξ v).1) by
    simp [sum_add_distrib, smul_eq_C_mul, mul_add], add_pow]
  generalize ∑ v, x v * (ξ v).1 = l
  simp only [coeff_sum, ← map_pow C, ← map_natCast (C : Cl →+* MvPolynomial (Fin m) Cl), mul_assoc, ← map_mul C, mul_comm _ (C _), coeff_C_mul, lin, mul_ite, mul_zero]
  rw [sum_ite_eq, ite_eq_left (mem_range_succ_iff.2 (by omega)), ← pow_sub_mul_pow l (by omega : s ≤ e.degree - a.degree)]
  push_cast; field

end IsHermite

theorem inv_multinomial_le (e : Fin m →₀ ℕ) : ‖(e.multinomial : Cl)‖₊⁻¹ ≤ ℓ ^ e.degree := by
  rw [nnnorm_natCast_inv (n := e.multinomial) (Nat.multinomial_pos _ _).ne']
  exact pow_le_pow_right₀ one_lt_ell.le (((padicValNat_dvd_iff_le e.degree.factorial_ne_zero).1
    (pow_padicValNat_dvd.trans (Dvd.intro_left _ (Nat.multinomial_spec e.support e)))).trans (padicValNat_factorial_le ..))

end
end SteinbergForms.Rotation
