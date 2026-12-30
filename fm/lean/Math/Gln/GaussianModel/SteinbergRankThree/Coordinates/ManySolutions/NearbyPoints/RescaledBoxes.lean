import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.GaussSeminorm

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Near
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real Matrix
open MvPolynomial (monomial coeff_monomial_mul')

section
variable {ν : Type} [Fintype ν] {n q : ℕ}

@[simp] theorem boxExponent_apply₃ (e : ν → Fin n) (k) : expo e k = e k := rfl

theorem boxExponent_injective₄ : Function.Injective (expo (ν := ν) (n := n)) := fun _ _ h => funext fun k => Fin.ext (DFunLike.congr_fun h k)

theorem degree_exponent_le_card_mul (e : ν → Fin n) : (expo e).degree ≤ Fintype.card ν * n := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.sum_le_card_nsmul _ _ _ fun k _ => (e k).2.le

theorem sum_lt_of_le {j j' : ν → Fin q} {e e' : ν → Fin n} (h : n • expo j' + expo e' ≤ n • expo j + expo e) (d : j' ≠ j) :
    ∑ k, (j' k : ℕ) < ∑ k, (j k : ℕ) := by
  have l (k) : (j' k : ℕ) ≤ j k := by
    have a : n * j' k + e' k ≤ n * j k + e k := h k
    have := (e k).2
    by_contra! c
    nlinarith
  obtain ⟨k, d⟩ := Function.ne_iff.1 d
  exact Finset.sum_lt_sum (fun k _ => l k) ⟨k, Finset.mem_univ _, (l k).lt_of_ne (Fin.val_ne_of_ne d)⟩

theorem sum_monomial {R : Type} [CommRing R] {f : Pol R} (h : f ∈ below R n) : ∑ e : Fin 3 → Fin n, f.coeff (expo e) • monomial (expo e) 1 = f := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
  by_cases z : f.coeff d = 0
  · rw [z]
    exact Finset.sum_eq_zero fun e _ => by split_ifs with c <;> simp [*]
  obtain ⟨e, rfl⟩ : ∃ e : Fin 3 → Fin n, expo e = d := ⟨fun k => ⟨d k, mod_cast mem_below.1 h d z k⟩, by ext; rfl⟩
  simp [boxExponent_injective₄.eq_iff]

end

variable [Datum] {σ : Scale} {α : Type} [Finite α] {ι κ : σ → Type} [∀ i, Fintype (ι i)]
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 𝕜' : Coef} (Y : α → K.Sub Unit) {b b' : Tests α κ ι (Pol Cl)} {T t q : ℕ} {M : ℝ}

theorem passing_le {ρ : Cl} (z : ρ ≠ 0) (l : ‖ρ‖ ≤ 1) (k : ρ ∈ 𝕜') (e : ∀ a i r u d, (b' a i r u).coeff d = ρ ^ d.degree * (b a i r u).coeff d)
    (h₀ : Over 𝕜 (box (fun i => T * σ.N i) b)) (h : Over 𝕜' (box (fun i => T * σ.N i) b)) (h' : Over 𝕜' (box (fun i => T * σ.N i) b')) :
    passing 𝕜 Y (box (fun i => T * σ.N i) b) ≤ passing 𝕜' Y (box (fun i => T * σ.N i) b') := by
  classical
  have o : 1 ≤ ‖ρ⁻¹‖ := by rw [norm_inv]; exact one_le_inv_iff₀.2 ⟨norm_pos_iff.2 z, l⟩
  set C := 3 * T * log ‖ρ⁻¹‖ with hC
  have c : 0 ≤ C := mul_nonneg (by positivity) (log_nonneg o)
  have L (M) : 1 * length Y M (box (fun i => T * σ.N i) b') ≤ length Y M (box (fun i => T * σ.N i) b) + 2 * C := by
    refine length_le Y h' h (tendsto_const_nhds.congr' (h.nonempty.mono fun i _ => (div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).symm)) c
      (.of_forall fun i => ⟨diagonal fun u => ρ⁻¹ ^ (expo u.1).degree, fun u v => ?_, fun a x _ s r => ?_⟩)
    · rw [diagonal_apply]
      split_ifs
      · refine ⟨pow_mem (inv_mem k) _, ?_⟩
        rw [norm_pow]
        refine (pow_le_pow_right₀ o (degree_exponent_le_card_mul u.1)).trans_eq ?_
        rw [← exp_log (one_pos.trans_le o), ← exp_nat_mul, hC, Fintype.card_fin]
        congr 1
        push_cast
        ring
      · exact ⟨zero_mem _, by simpa using exp_nonneg _⟩
    have E : (box (fun i => T * σ.N i) b' a i *ᵥ x) r =
        ρ ^ (expo r.1).degree * (box (fun i => T * σ.N i) b a i *ᵥ (diagonal fun u => ρ⁻¹ ^ (expo u.1).degree) *ᵥ x) r := by
      rw [mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [mulVec_diagonal, box, of_apply, coeff_monomial_mul', e]
      split_ifs with d
      · obtain ⟨d, w⟩ := exists_add_of_le d
        rw [w, add_tsub_cancel_left, map_add, pow_add, inv_pow]
        field_simp
      · simp
    rw [E, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l)).trans ((s r).trans (by gcongr; linarith))
  have := le_of_tendsto_of_tendsto (tendsto_length Y h') ((tendsto_length Y h₀).add (tendsto_const_nhds (x := 2 * C).div_atTop tendsto_id))
    ((eventually_ge_atTop 0).mono fun M p => by simp only [id, ← add_div]; gcongr; linarith [L M])
  linarith

theorem gauss_le_of_box {ι : Type} [Fintype ι] {Q y : ι → Pol Cl} {δ : ℝ} (p : 0 ≤ δ) (d : ∀ u, y u ∈ below Cl T) (l : ∀ u, gauss 1 (y u) ≤ 1)
    (h : ∀ u d, t ≤ d.degree → ‖(Q u).coeff d‖ ≤ δ) {n : ℕ} (c : T + t ≤ n) (s : ∀ e : Fin 3 → Fin n, ‖(∑ u, y u * Q u).coeff (expo e)‖ ≤ δ) :
    gauss 1 (∑ u, y u * Q u) ≤ δ := by
  simp only [gauss_le_iff zero_le_one, Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at l ⊢
  intro e
  by_cases! a : ∀ k, e k < n
  · convert s fun k => ⟨_, a k⟩
    ext
    rfl
  obtain ⟨k, a⟩ := a
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun u _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun f m => ?_
  by_cases z : (y u).coeff f.1 = 0
  · simpa [z]
  have _ : f.1 k < T := mod_cast mem_below.1 (d u) _ z k
  have _ : f.1 k + f.2 k = e k := DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.1 m) k
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (l ..)).trans (h _ _ (le_trans (by omega) (Finsupp.le_degree k _)))

theorem length_thin_le {s : Fin 3 → Cl} (k : ∀ j, s j ∈ 𝕜) (l : ∀ j, ‖s j‖ ≤ 1) (e : ∀ a i r u, b' a i r u = shifted s (b a i r u))
    (high : ∀ᶠ i in σ.𝒰, ∀ a r u d, t * σ.N i ≤ d.degree → ‖(b a i r u).coeff d‖ ≤ exp (-M * σ.N i)) (pT : 0 < T) (pq : 0 < q) {n : σ → ℕ}
    (hn : ∀ᶠ i in σ.𝒰, σ.N i = q * n i) (h : Over 𝕜 (box (fun i => (T + t) * σ.N i) b)) (h' : Over 𝕜 (box n b')) :
    length Y M (box n b') ≤ ((T + t) / T) ^ 3 * length Y M (box (fun i => (T + t) * σ.N i) b) := by
  classical
  have := sum_length_le Y (M := M) (β := Fin 3 → Fin (T * q)) (γ := Unit) (p := (((T + t) * q) ^ 3)⁻¹) (fun j => ∑ k, j k) (fun _ => h') (fun _ => h) ?_ le_rfl ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_one, one_mul] at this
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity))
    push_cast
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn, h'.nonempty] with i hn ⟨e, u⟩
    have := (e 0).pos
    have := Fintype.card_pos_iff.2 ⟨u⟩
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hn]
    push_cast
    field_simp
  filter_upwards [hn, high] with i hn high
  let f (j : Fin 3 → Fin (T * q)) (e : Fin 3 → Fin (n i)) : Pol Cl := shifted (-s) (monomial (n i • expo j + expo e) 1)
  have fb (j e) : f j e ∈ below Cl (T * σ.N i : ℕ) := by
    refine shifted_mem_below (mem_below.2 fun d z k => ?_) _
    obtain rfl : n i • expo j + expo e = d := by simpa [MvPolynomial.coeff_monomial] using z
    refine Nat.cast_lt.2 (show n i * j k + e k < _ from ?_)
    rw [hn]
    nlinarith [(j k).2, (e k).2]
  have fl (j e) : gauss 1 (f j e) = 1 := by rw [gauss_shifted (by simpa), gauss_monomial]; simp
  have fk (j e d) : (f j e).coeff d ∈ 𝕜 := by
    have := map_shifted (algebraMap 𝕜.field Cl) (fun j => -⟨s j, k j⟩) (monomial (n i • expo j + expo e) 1)
    rw [MvPolynomial.map_monomial, RingHom.map_one] at this
    rw [show f j e = _ from this.symm, MvPolynomial.coeff_map]
    exact Subtype.prop _
  refine ⟨of fun u v => if v.2.2 = u.2.2 then (f v.1 v.2.1).coeff (expo u.2.1) else 0, fun u v => ?_, fun a j x hx first small ⟨d, r⟩ => ?_⟩
  · rw [of_apply]
    split_ifs
    · exact ⟨fk .., by simpa [fl] using le_gauss 1 (f v.1 v.2.1) _⟩
    · simp
  let y (u : ι i) := ∑ j, ∑ e, x (j, e, u) • f j e
  have yb (u) : y u ∈ below Cl (T * σ.N i : ℕ) := sum_mem fun j _ => sum_mem fun e _ => Submodule.smul_mem _ _ (fb j e)
  have G : gauss 1 (∑ u, y u * b a i r u) ≤ exp (-M * σ.N i) := by
    refine gauss_le_of_box (exp_nonneg _) yb (fun u => gauss_sum_le zero_le_one fun j _ => gauss_sum_le zero_le_one fun e _ => ?_) (high a r)
      (add_mul ..).ge fun d => ?_
    · simpa [gauss_smul, fl] using (hx _).2
    convert small () (d, r) using 2
    · rw [mulVec, dotProduct, Fintype.sum_prod_type_right, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← sum_monomial (n := (T + t) * σ.N i) (below_mono (by gcongr; omega) (yb u)), Finset.sum_mul, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
      congr 1
      simp [y, mulVec, dotProduct, Fintype.sum_prod_type, MvPolynomial.coeff_sum, mul_comm]
    · simp
  rw [← gauss_shifted (ρ := 1) l] at G
  refine le_trans (le_of_eq ?_) ((le_gauss 1 _ (n i • expo j + expo d)).trans G)
  simp only [Pi.one_apply, abs_one, one_pow, Finset.prod_const_one, mul_one, y, f, map_sum, map_mul, map_smul, shifted_shifted, add_neg_cancel, shifted_zero,
    ← e, Finset.sum_mul, MvPolynomial.coeff_sum, smul_mul_assoc, MvPolynomial.coeff_smul, mulVec, dotProduct, Fintype.sum_prod_type_right, box, of_apply]
  refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
  rw [Fintype.sum_eq_single j fun j' c => Finset.sum_eq_zero fun e _ => ?_]
  · simp [coeff_monomial_mul', add_tsub_add_eq_tsub_left, mul_comm (x _)]
  rw [coeff_monomial_mul']
  split_ifs with w
  · rw [first (j', e, u) (sum_lt_of_le w c), zero_smul]
  · simp

end SteinbergRankThree.Coordinates.Many.Near
