import Gln.GaussianModel.MaassForms.Descent.Counting.Yomdin
import Gln.GaussianModel.MaassForms.Descent.CompleteSystems.FactorRemoval

noncomputable section
namespace Maass.Descent.Counting
open GaussianFoundations Lin.Sub Sheaf Places Finset Filter Real

section
variable {L : Lin} [Tensor L] {B : ℕ → L.Sub Unit} {e z : ℝ} (i : Pairwise fun a b => Indep (B a) (B b))
include i

theorem target_finsetSup (r : ∀ a, 1 - rk (B a) = e) (s : Finset ℕ) : 1 - rk (s.sup B) = e ^ #s := by
  induction s using Finset.cons_induction with
  | empty => simp [rk_bot]
  | cons a s n ih =>
    rw [sup_cons, target_sup (Indep.symm ((GaussianFoundations.Apart (B a)).finsetSup fun b m => i (ne_of_mem_of_not_mem m n))), ih, r, card_cons, pow_succ']

theorem corank_sorted (hz : 0 ≤ z) (z1 : z ≤ 1) : ∀ j k, (∀ a < j, 1 - rk (B a) = e) → (1 - rk (sorted B j k)) * z ^ k ≤ z * (e + z) ^ j
  | 0, 0, _ => by simpa
  | 0, k + 1, _ => by simpa [rk_bot] using pow_le_of_le_one hz z1 k.succ_ne_zero
  | j + 1, 0, r => by have := r j (by simp) ▸ sub_nonneg.2 (rk_le_one (B j)); simp; positivity
  | j + 1, k + 1, r => by
    have d (k) : Indep (B j) (sorted B j k) :=
      sorted_induction (Indep (B j)) (by simp) (by simp) Indep.sup_right Indep.inf_right (fun a l => i l.ne') k
    have ih (k) := corank_sorted hz z1 j k fun a l => r a (by omega)
    have a := rk_sup_inf_pow (d k).symm (d (k + 1)).symm (sorted_antitone B j k.le_succ)
    rw [show (B j).pow Unit = B j by simp] at a
    obtain rfl := r j (by simp)
    have p := sub_nonneg.2 (rk_le_one (B j))
    rw [sorted_succ, a]
    linear_combination mul_le_mul_of_nonneg_left (ih (k + 1)) p + mul_le_mul_of_nonneg_left (ih k) hz +
      mul_nonneg (mul_nonneg p (sub_nonneg.2 (rk_le_one (sorted B j k)))) (pow_nonneg hz (k + 1))
end

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {J : Ω.Place → ℝ} {e δ : ℝ}

theorem van_sorted (h : IsIdeal J) {b : ℕ → Ω.Sub Unit} (n : ∀ a, Neutral (b a)) (A) {j k : ℕ} (l : k < j) :
    (k + 1) * van J (sorted b j (k + 1)) A ≤ ∑ a ∈ range j, van J (b a) A := by
  have s (k) : Neutral (sorted b j k) := sorted_induction (Neutral ·) Neutral.top Neutral.bot Neutral.sup Neutral.inf (fun a _ => n a) k
  calc _ = ∑ _ ∈ range (k + 1), van J (sorted b j (k + 1)) A := by simp
    _ ≤ ∑ r ∈ range (k + 1), van J (sorted b j (r + 1)) A := sum_le_sum fun r m => van_mono h (s _).1 (sorted_antitone b j (mem_range.1 m)) A
    _ ≤ ∑ r ∈ range j, van J (sorted b j (r + 1)) A := sum_le_sum_of_subset_of_nonneg (range_mono l) fun _ _ _ => van_nonneg h ..
    _ ≤ _ := sum_sorted_le (Neutral ·) (van J · A) Neutral.sup Neutral.inf (fun {X Y} x y => by
      have u := lenMod_sup_add_inf h.1 (sheaf X ⊔ sheaf A) (sheaf Y ⊔ sheaf A)
      have v := lenMod_mono h.1 (show sheaf X ⊓ sheaf Y ⊔ sheaf A ≤ (sheaf X ⊔ sheaf A) ⊓ (sheaf Y ⊔ sheaf A) by order)
      rw [← sup_sup_distrib_right] at u
      simp only [van, sheaf_sup x y, sheaf_inf x.1 y.1]; linarith) fun a _ => n a

theorem exists_cell (he : 0 < e) (e1 : e ≤ 1) (hδ : 0 < δ) (δ1 : δ ≤ 1) : ∃ ε > 0, ∀ (A : ℕ → Ω.Sub Unit) (J) (μ : ℝ) (j : ℕ), 0 < j → IsIdeal J →
    (∀ a, Bdl (A a)) → (∀ a, 1 - rk (A a) = e) → (Pairwise fun a b => Indep (A a) (A b)) →
    (∀ a ∈ range j, ∃ b, Neutral b ∧ rk b = rk (A a) ∧ (∀ S, On S (A a) → On S b) ∧ van J b (A a) ≤ ε * μ) →
    ∃ K, Neutral K ∧ 1 - rk K ≤ exp (2 * δ * j) * e ^ j ∧ van J K ((range j).sup A) ≤ δ * μ * e ^ j := by
  have z1 : δ * e ≤ 1 := by nlinarith
  have lz := log_nonpos (by positivity) z1
  obtain ⟨θ, hθ, l⟩ := exists_pos_mul_lt hδ (1 - log (δ * e))
  refine ⟨θ * δ * e, by positivity, fun A J μ j hj h bA r i H => ?_⟩
  have H' (a) : ∃ b, Neutral b ∧ (∀ S, On S (A a) → On S b) ∧ (a < j → rk b = rk (A a) ∧ van J b (A a) ≤ θ * δ * e * μ) := by
    by_cases m : a < j
    · exact (H a (mem_range.2 m)).imp (by tauto)
    · exact ⟨⊥, Neutral.bot, fun S _ => (On S).bot, (absurd · m)⟩
  choose b n o H using H'
  have j0 : (0 : ℝ) < j := by positivity
  have fl := Nat.floor_le (mul_pos hθ j0).le
  refine ⟨sorted b j (⌊θ * j⌋₊ + 1), sorted_induction (Neutral ·) Neutral.top Neutral.bot Neutral.sup Neutral.inf (fun a _ => n a) _, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ((corank_sorted (e := e) (fun a b d => indep_of_on (indep_of_on (i d).symm (o a)).symm (o b))
      (mul_pos hδ he).le z1 j _ fun a m => (H a m).1 ▸ r a).trans ?_) (by positivity)
    calc _ ≤ δ * e * (e * exp δ) ^ j := by gcongr; nlinarith [add_one_le_exp δ]
      _ = δ * e * e ^ j * exp (j * δ) := by rw [exp_nat_mul]; ring
      _ ≤ δ * e * e ^ j * exp (2 * δ * j + ⌊θ * j⌋₊ * log (δ * e)) := by
        gcongr; nlinarith [mul_le_mul_of_nonpos_right fl lz, mul_lt_mul_of_pos_right l j0]
      _ = _ := by rw [exp_add, exp_nat_mul, exp_log (by positivity)]; ring
  · have u := van_sorted h n ((range j).sup A) ((Nat.floor_lt (mul_pos hθ j0).le).2 (mul_lt_of_lt_one_left j0 (by nlinarith)))
    have v := sum_le_card_nsmul (range j) (fun a => van J (b a) ((range j).sup A)) (θ * δ * μ * e ^ j) fun a m => by
      have d : Indep (((range j).erase a).sup A) (A a) := (GaussianFoundations.Apart (A a)).finsetSup fun b m => i (ne_of_mem_erase m)
      have c : e ^ j = e ^ #((range j).erase a) * e := by rw [← pow_succ, card_erase_add_one m, card_range]
      rw [← insert_erase m, sup_insert, sup_comm, Systems.van_sup_left (n a).1 (Bdl.finsetSup fun a _ => bA a) (bA a) (indep_of_on d (o a)) d h,
        target_finsetSup i r, c]
      exact (mul_le_mul_of_nonneg_left (H a (mem_range.1 m)).2 (by positivity)).trans_eq (by ring)
    rw [card_range, nsmul_eq_mul] at v
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (van_nonneg h ..)).trans (by linarith)) (mul_pos hθ j0)

theorem growth {B : ℕ → Ω.Sub Unit} (h : Steady B) (b : ∀ n, Bdl (B n)) (r : ∀ n, 1 - rk (B n) = e) (he : 0 < e) {η : ℝ} (hη : 0 < η) :
    ∃ C, ∀ A : ℕ → Ω.Sub Unit, (∀ a, ∃ n g, A a = perm g (B n)) → (Pairwise fun a b => Indep (A a) (A b)) → ∀ j > 0, ∀ s ≥ 1,
      degree ((range j).sup A) ≤ s → entropy ((range j).sup A) ≤ C + log s + η * j := by
  have e1 : e ≤ 1 := by linarith [r 0, rk_nonneg (B 0)]
  have le := log_nonpos he.le e1
  obtain ⟨δ, hδ, l⟩ := exists_pos_mul_lt (lt_min hη one_pos) (2 - 2 * log e)
  rw [lt_min_iff] at l
  have δ1 : 2 * δ ≤ 1 := by nlinarith
  obtain ⟨ε, hε, cell⟩ := exists_cell (Ω := Ω) he e1 hδ (by linarith)
  obtain ⟨μ, hμ, J, hJ, d, far⟩ := h ε hε
  refine ⟨1 + log ((δ * μ)⁻¹ + 1), fun A copy i j hj s hs deg => ?_⟩
  choose m g copy using copy
  have bA (a) : Bdl (A a) := by simpa [copy] using b _
  have rA (a) : 1 - rk (A a) = e := by simpa [copy] using r _
  have t := target_finsetSup i rA (range j)
  rw [card_range] at t
  obtain ⟨x₀, H⟩ := eventually_atTop.1 ((eventually_all_finset (range j)).2 fun a _ => far (m a))
  choose K k c v using fun x => cell A (J (x₀ + x)) μ j hj (hJ _).1 bA rA i fun a ha => by
    obtain ⟨b, n, r, o, v⟩ := H (x₀ + x) (by simp) a ha
    rw [copy]
    exact ⟨perm (g a) b, by simpa, by simpa, fun S h => on_perm.2 (o _ (on_perm.1 h)), by simpa⟩
  have s0 : 0 < s := by linarith
  obtain ⟨n, n1, lo, hi⟩ : ∃ n : ℕ, 0 < n ∧ s / (δ * μ) ≤ n ∧ n < s / (δ * μ) + 1 :=
    ⟨_, Nat.ceil_pos.2 (by positivity), Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have N : Neutral ((range n).inf K) := Neutral.finsetInf fun x _ => k x
  have cor (n : ℕ) : 1 - rk ((range n).inf K) ≤ n * exp (2 * δ * j) * e ^ j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [range_add_one, inf_insert]; push_cast
      linarith [c n, rk_sup_add_inf (K n) ((range n).inf K), rk_le_one (K n ⊔ (range n).inf K)]
  have share : exc ((range n).inf K) ((range j).sup A) ≤ 2 * δ * e ^ j := by
    have u := excess_mul_integral_le (IsIdeal.sum (s := range n) fun x _ => (hJ (x₀ + x)).1) N (Bdl.finsetSup (s := range j) fun a _ => bA a)
    rw [van_sum (fun x _ => (hJ _).1) fun x _ y _ n => d (by simpa)] at u
    simp only [Finset.sum_apply, MeasureTheory.integral_finsetSum _ fun x _ => (hJ (x₀ + x)).1.1, (hJ _).2] at u
    have w := sum_le_sum (s := range n) fun x m => (van_mono (hJ (x₀ + x)).1 (k x).1 (inf_le m) _).trans (v x)
    simp only [sum_const, card_range, nsmul_eq_mul] at u w
    rw [degree, t, div_le_iff₀ (by positivity)] at deg
    rw [div_le_iff₀ (by positivity)] at lo
    exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right lo (pow_pos he j).le]) (show 0 < n * μ by positivity)
  have u := entropy_le (target_pos.1 (t ▸ pow_pos he j)) N (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 n1) (one_le_exp (by positivity)))
    (by positivity) δ1 (t ▸ cor n) (t ▸ share)
  have w : log n ≤ log (((δ * μ)⁻¹ + 1) * s) := log_le_log (by positivity) (by linear_combination hi + hs)
  rw [log_mul (by positivity) (by positivity)] at u w
  rw [t, log_exp, log_pow] at u
  linarith [mul_le_mul_of_nonneg_right l.1.le j.cast_nonneg]

end Maass.Descent.Counting
