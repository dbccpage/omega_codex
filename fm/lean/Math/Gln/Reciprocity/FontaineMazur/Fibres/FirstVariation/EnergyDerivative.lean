import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Grid
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.MixedEnergy
import Gln.Reciprocity.FontaineMazur.Fibres.Continuity

open Finset Real RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.Fibres.Block

theorem sum_primesIn_le {f : ℕ → ℝ} {a d e : ℝ} (hd : 0 ≤ d) (h : ∀ c ≥ a, ∑ p ∈ primesIn c (c + d), f p ≤ e) (m : ℕ) :
    ∑ p ∈ primesIn a (a + m * d), f p ≤ m * e := by
  induction m with
  | zero => simp [primesIn]
  | succ m ih =>
    have le : a ≤ a + m * d := le_add_of_nonneg_right (by positivity)
    have := add_le_add ih (h _ le)
    simp only [primesIn, sum_filter] at this ⊢
    rw [sum_Ico_consecutive _ (Nat.ceil_mono (exp_le_exp.2 le)) (Nat.ceil_mono (exp_le_exp.2 (by linarith)))] at this
    rwa [Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc]

theorem sum_sum_inter {f : ℕ → ℝ} {a h : ℝ} {m n : ℕ} (pos : 0 < h) {A : Finset ℕ}
    (sub : A ⊆ primesIn (a + m * h) (a + n * h)) :
    ∑ k ∈ range n, ∑ p ∈ A ∩ primesIn (a + k * h) (a + k * h + m * h), f p = m * ∑ p ∈ A, f p := by
  simp only [← sum_ite_mem]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨prime, l, r⟩ := mem_primesIn.1 (sub hp)
  obtain ⟨j, iff⟩ : ∃ j : ℕ, ∀ k : ℕ, a + k * h ≤ log p ↔ k ≤ j := ⟨⌊(log p - a) / h⌋₊, fun k => by
    rw [Nat.le_floor_iff (div_nonneg (by nlinarith [m.cast_nonneg (α := ℝ)]) pos.le), le_div_iff₀ pos, le_sub_iff_add_le']⟩
  rw [iff] at l
  rw [← not_le, iff] at r
  have : (range n).filter (fun k : ℕ => p ∈ primesIn (a + k * h) (a + k * h + m * h)) = Ioc (j - m) j := by
    ext k
    rw [mem_filter, mem_primesIn, add_assoc, ← add_mul, ← Nat.cast_add, ← not_le, iff, iff, mem_range, mem_Ioc,
      and_iff_right prime]
    omega
  rw [← sum_filter, this, sum_const, Nat.card_Ioc, Nat.sub_sub_self l, nsmul_eq_mul]

theorem primesIn_subset {a c a' c' : ℝ} (l : a' ≤ a) (r : c ≤ c') : primesIn a c ⊆ primesIn a' c' := fun p hp => by
  rw [mem_primesIn] at hp ⊢
  exact ⟨hp.1, l.trans hp.2.1, hp.2.2.trans_le r⟩

theorem sum_log_mem {a c : ℝ} {A : Finset ℕ} (sub : A ⊆ primesIn a c) :
    ∑ p ∈ A, log p ∈ Set.Icc (exp a * ∑ p ∈ A, log p / p) (exp c * ∑ p ∈ A, log p / p) := by
  have eq : ∑ p ∈ A, log p = ∑ p ∈ A, exp (log p) * (log p / p) := sum_congr rfl fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (mem_primesIn.1 (sub hp)).1.pos
    rw [exp_log this]; field_simp
  rw [eq, mul_sum, mul_sum]
  constructor <;> refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)
  exacts [(mem_primesIn.1 (sub hp)).2.1, (mem_primesIn.1 (sub hp)).2.2.le]

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} {C : ℕ}
  {γ b ε Γ x₀ y v v' : ℝ} {z z' : Marking K W} {w : K → RealFiltration W.Sub} {G : ℕ → ℝ}
  (H : Block V S C γ b ε Γ x₀ y v v' z z' w G)
include H

theorem one_le_cast : (1 : ℝ) ≤ C := by exact_mod_cast H.one_le

theorem pow_succ_le (k : ℕ) : ε ^ (k + 1) ≤ ε ^ k / 100 := by
  have : ε ≤ 1 / 100 := by nlinarith [H.one_le_cast, H.small, H.pos]
  linear_combination mul_le_mul_of_nonneg_left this (pow_pos H.pos k).le

theorem exists_mul_pow (j k : ℕ) : ∃ n : ℕ, n * ε ^ (j + k) = ε ^ k := by
  obtain ⟨q, hq⟩ := H.exists_nat
  exact ⟨q ^ j, by rw [Nat.cast_pow, pow_add, ← mul_assoc, ← mul_pow, hq, one_pow, one_mul]⟩

theorem exists_pair {x : ℝ} (hx : x₀ + 1 ≤ x) : ∃ (J : Jets V S b (ε ^ 5) Γ 1) (centres new : Finset ℝ) (n : ℕ),
    Pair J z z' centres new x₀ y (ε ^ 2) ∧ n * (ε ^ 5) ^ 2 = ε ∧ (∀ u ∈ J.cells, x₀ ≤ u) ∧
      Nonempty (Window J x n (ε ^ 4) (C * ε ^ 4 * ε)) := by
  have pos := H.pos
  obtain ⟨n, hn⟩ := H.exists_mul_pow 9 1
  replace hn : n * (ε ^ 5) ^ 2 = ε := by linear_combination hn
  have le : ε ^ 4 ≤ ε := by linarith [H.pow_succ_le 1, H.pow_succ_le 2, H.pow_succ_le 3]
  obtain ⟨J, far, F⟩ := H.windows (n := n) (s := ε ^ 4) H.scale_pos (pow_pos pos 5)
    (by linarith [mul_le_mul_of_nonneg_left H.small (pow_pos pos 4).le]) (by rw [hn]; linarith [H.small]) H.le_conductor
    ⟨by linarith [H.pow_succ_le 4, pow_pos pos 4], by linarith [H.pow_succ_le 0]⟩ x
  replace far : ∀ u ∈ J.cells, x₀ ≤ u := fun u hu => by linarith [far u hu]
  obtain ⟨centres, new, old, mem, card, setup⟩ := H.setup
  rw [hn] at F
  refine ⟨J, centres, new, n, ⟨(setup J far).1, (setup J far).2, fun c hc => H.eq_original c (old c hc), fun u => ?_,
    fun c hc => Set.Ioc_subset_Icc_self (mem c hc), card⟩, hn, far, F⟩
  by_cases h : u ∈ Set.Ioc (y - ε ^ 2) y
  exacts [.inr ⟨H.eq_zero u h, h.2⟩, .inl (H.eq_original u h).symm]

theorem top_mem : y ∈ Set.Ioc (y - ε ^ 2) y := ⟨sub_lt_self _ (pow_pos H.pos 2), le_rfl⟩

theorem norm_mark_le (κ : K) : ‖w κ‖ ≤ 1 := by
  obtain ⟨J, _, _, _, HP, -⟩ := H.exists_pair le_rfl
  rw [← H.eq_mark y H.top_mem]
  exact norm_le_of_isBounded HP.old.dim_eq ((HP.both.isBounded y κ).mono (by linarith [HP.old.inv_le])) zero_le_one

theorem abs_sum_block_le {a e : ℝ} (ha : x₀ ≤ a + y) (he : 0 ≤ e) {A : Finset ℕ} (sub : A ⊆ primesIn a (a + ε ^ 2))
    {f : ℕ → ℝ} (h : ∀ p ∈ A, |f p| ≤ e) : |∑ p ∈ A, log p / p * f p| ≤ (ε ^ 2 + ε ^ 3) * e := by
  have le : ∑ p ∈ A, log p / p ≤ ε ^ 2 + ε ^ 3 := (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans (by
    linarith [(abs_le.1 (H.primes a (by linarith [H.nonpos]) (a + ε ^ 2) (by linarith [sq_nonneg ε]))).2])
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right le he))
  rw [sum_mul]
  exact sum_le_sum fun p hp => by grw [abs_mul, abs_of_nonneg (by positivity), h p hp]

variable [W.IsNeutral]

theorem abs_gain_le {a c : ℝ} (ha : x₀ ≤ a + y) {p : ℕ} (hp : p ∈ primesIn a c) : |G p| ≤ 2 := by
  obtain ⟨J, _, _, _, HP, -⟩ := H.exists_pair le_rfl
  obtain ⟨prime, l, -⟩ := mem_primesIn.1 hp
  have far : x₀ ≤ y + log p := by linarith
  have near := H.gain _ far p prime (by rw [add_sub_cancel_right]; exact H.top_mem)
  have hδ : 0 ≤ b * exp (y + log p) / p := by have := H.scale_pos; positivity
  generalize b * exp (y + log p) / p = δ at near hδ
  have : |meanPairing V p δ (fun κ => (eta V b z (y + log p) κ).translate 1) w| ≤ 1 := by
    rw [meanPairing, abs_div]
    refine div_le_one_of_le₀ ((abs_expect_le _ _).trans (expect_le univ_nonempty fun κ _ => ?_)) (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      ((mul_le_mul_of_nonneg_left (sum_size_places_le V p) hδ).trans (le_abs_self _)))
    rw [mul_sum]
    refine sum_le_sum fun g _ => (abs_pairing_le (smul_nonneg hδ (V.nonneg p g)) _ _).trans ?_
    have := size_nonneg (smul_nonneg hδ (V.nonneg p g))
    have one : ‖(eta V b z (y + log p) κ).translate 1‖ ≤ 1 := norm_le_of_isBounded HP.old.dim_eq
      ⟨(HP.old.const_le_eta far κ).trans (le_translate_of_nonneg _ zero_le_one),
        translate_le_translate ((HP.old.eta_le_zero _ κ).trans const_zero.le) le_rfl⟩ zero_le_one
    rw [← size_smul]
    exact (mul_le_mul (mul_le_of_le_one_right this (H.norm_mark_le _)) one (EuclideanCone.norm_nonneg _) this).trans (mul_one _).le
  rw [abs_le] at near this ⊢
  constructor <;> linarith [H.pow_succ_le 0, near.1, near.2, this.1, this.2]

omit H [W.IsNeutral] in
theorem mem_block {a : ℝ} {p : ℕ} (hp : p.Prime) :
    p ∈ primesIn a (a + ε ^ 2) ↔ a + y - log p ∈ Set.Ioc (y - ε ^ 2) y := by
  rw [mem_primesIn, and_iff_right hp]
  constructor <;> exact fun h => ⟨by linarith [h.2], by linarith [h.1]⟩

theorem abs_energy_sub_le {a : ℝ} (ha : x₀ ≤ a + y) (A : Finset ℕ) {m : Marking K W}
    (hm : ∀ p : ℕ, p.Prime → m (a + y - log p) = if p ∈ A then z' (a + y - log p) else z (a + y - log p)) :
    |𝔼 κ, energy (eta V b m (a + y) κ) - v - ∑ p ∈ A ∩ primesIn a (a + ε ^ 2), log p / p * G p| ≤ 4 * ε ^ 3 := by
  obtain ⟨J, _, _, _, HP, -⟩ := H.exists_pair le_rfl
  have pos := H.pos; have hb := H.scale_pos; have hl := HP.old.mul_exp_pos₂ (a + y)
  have sub := inter_subset_right (s₁ := A) (s₂ := primesIn a (a + ε ^ 2))
  have prime {p} (hp : p ∈ A ∩ primesIn a (a + ε ^ 2)) := (mem_primesIn.1 (sub hp)).1
  have block {p} (hp : p ∈ A ∩ primesIn a (a + ε ^ 2)) := (mem_block (y := y) (prime hp)).1 (sub hp)
  have new {p} (hp : p ∈ A ∩ primesIn a (a + ε ^ 2)) : m (a + y - log p) = w := by
    rw [hm p (prime hp), if_pos (mem_inter.1 hp).1, H.eq_mark _ (block hp)]
  have old {p : ℕ} (hp : p.Prime) (not : p ∉ A ∩ primesIn a (a + ε ^ 2)) : m (a + y - log p) = z (a + y - log p) := by
    rw [hm p hp, ite_eq_right_iff]
    exact fun h => H.eq_original _ fun h' => not (mem_inter.2 ⟨h, (mem_block hp).2 h'⟩)
  generalize A ∩ primesIn a (a + ε ^ 2) = B at *
  have c := HP.old.carries (a + y)
  have primes : ∀ p ∈ marked z (a + y) ∪ B, p.Prime := forall_mem_union.2 ⟨c.prime, fun _ => prime⟩
  have small : ((∑ i ∈ B ×ˢ (univ : Finset K), size ((b * exp (a + y) / i.1) • V i.1 i.2)) / (b * exp (a + y))) ^ 2 / 2 ≤ ε ^ 3 := by
    have e := sum_size_depth_mul V (s := B) (b * exp (a + y)) fun _ => 1
    simp only [mul_one] at e
    have le := ((placeSum_le V (s := B) (fun _ _ _ => le_rfl) fun _ _ => zero_le_one).trans (le_abs_self _)).trans
      (H.abs_sum_block_le ha zero_le_one sub fun _ _ => abs_one.le)
    rw [e, mul_div_cancel_left₀ _ hl.ne']
    linarith [pow_le_pow_left₀ (placeSum_nonneg V fun _ _ _ => zero_le_one) le 2, H.pow_succ_le 3, H.pow_succ_le 4,
      H.pow_succ_le 5, pow_pos pos 3]
  have key (κ : K) : |energy (eta V b m (a + y) κ) - energy (eta V b z (a + y) κ) - (∑ p ∈ B, ∑ g,
      pairing ((b * exp (a + y) / p) • V p g) ((eta V b z (a + y) κ).translate 1) (w (g⁻¹ * κ))) / (b * exp (a + y))| ≤ ε ^ 3 := by
    have := energy_barycentre_sub_mem HP.old.dim_eq (x := fun i : ℕ × K => z (a + y - log i.1) (i.2⁻¹ * κ))
      (x' := fun i => m (a + y - log i.1) (i.2⁻¹ * κ)) (HP.old.apart (a + y) ((marked z (a + y) ∪ B) ×ˢ univ))
      (product_subset_product_left subset_union_right)
      (fun i hi not => congrFun (old (primes _ (mem_product.1 hi).1) (by simpa using not)) _)
      (fun i hi => congrFun (H.eq_zero _ (block (mem_product.1 hi).1)) _)
      (fun i hi => by simpa only [new (mem_product.1 hi).1] using H.norm_mark_le _) hl
    rw [← eta_eq V hb.le (z := z) (fun p hp ne => mem_union_left _ (c.mem p hp ne)) primes,
      ← eta_eq V hb.le (z := m) (fun p hp ne => mem_union.2 (or_iff_not_imp_right.2 fun not =>
        c.mem p hp (old hp not ▸ ne))) primes] at this
    refine le_trans (le_of_eq ?_) (((abs_of_nonneg this.1).trans_le this.2).trans small)
    rw [sum_product]
    congr 3
    exact sum_congr rfl fun p hp => by simp only [new hp]
  have h₁ := (abs_expect_le _ _).trans (expect_le univ_nonempty fun κ _ => key κ)
  have h₂ := H.abs_sum_block_le ha pos.le sub fun p hp => H.gain _ ha p (prime hp) (block hp)
  rw [expect_sub_distrib, expect_sub_distrib, ← expect_div, expect_sum_comm, sum_div,
    sum_congr rfl (g := fun p : ℕ => log p / p *
      meanPairing V p (b * exp (a + y) / p) (fun κ => (eta V b z (a + y) κ).translate 1) w) fun p hp => by
    have : (1 : ℝ) < p := by exact_mod_cast (prime hp).one_lt
    have := log_pos this
    rw [meanPairing]
    generalize Finset.expect (ι := K) (M := ℝ) univ _ = e
    field_simp] at h₁
  simp only [mul_sub, sum_sub_distrib] at h₂
  have h₃ := H.abs_mean_energy_sub_le _ ha
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, H.pow_succ_le 3, pow_pos pos 3]

variable {g : ℝ} (hg : v' = v + ε ^ 2 * g)
include hg

theorem abs_sub_sum_le {a : ℝ} (ha : x₀ ≤ a + y) :
    |ε ^ 2 * g - ∑ p ∈ primesIn a (a + ε ^ 2), log p / p * G p| ≤ 5 * ε ^ 3 := by
  have h₁ := H.abs_energy_sub_le ha (primesIn a (a + ε ^ 2)) (m := z') fun p hp => by
    split_ifs with h
    exacts [rfl, H.eq_original _ (mt (mem_block hp).2 h)]
  have h₂ := H.energy_new _ ha
  rw [inter_self] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem abs_derivative_le : |g| ≤ 3 := by
  have ha : x₀ ≤ x₀ - y + y := by linarith
  have h₁ := H.abs_sub_sum_le hg ha
  have h₂ := H.abs_sum_block_le ha zero_le_two subset_rfl fun p => H.abs_gain_le ha
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> refine le_of_mul_le_mul_left ?_ (pow_pos H.pos 2) <;>
    linarith [h₁.1, h₁.2, h₂.1, h₂.2, H.pow_succ_le 2, pow_pos H.pos 2]

theorem sum_sub_le (τ : Tensor S W Q) {a : ℝ} (ha : x₀ + 1 ≤ a + y) {A : Finset ℕ}
    (sub : A ⊆ primesIn (a + 2 * ε ^ 2) (a + ε - ε ^ 2)) : ∑ p ∈ A, log p / p * (g - G p) ≤ 70 * C * ε ^ 2 := by
  obtain ⟨J, _, _, n, HP, hn, far, ⟨F⟩⟩ := H.exists_pair ha
  obtain ⟨m, hm⟩ := H.exists_mul_pow 8 2
  replace hm : m * (ε ^ 5) ^ 2 = ε ^ 2 := by linear_combination hm
  have pos := H.pos; have pos₂ := pow_pos pos 2; have pos₃ := pow_pos pos 3; have hC := H.one_le_cast
  have e₀ := H.pow_succ_le 0; have e₁ := H.pow_succ_le 1; have e₂ := H.pow_succ_le 2
  have e₃ := H.pow_succ_le 3; have e₄ := H.pow_succ_le 4
  obtain ⟨g₁, g₂⟩ := abs_le.1 (H.abs_derivative_le hg)
  obtain ⟨w₁, w₂⟩ := abs_le.1 (H.primes (a + 2 * ε ^ 2) (by linarith [H.nonpos]) (a + ε - ε ^ 2) (by linarith))
  rw [← sum_sdiff sub] at w₁ w₂
  have subB := sdiff_subset (s := primesIn (a + 2 * ε ^ 2) (a + ε - ε ^ 2)) (t := A)
  have disj := disjoint_sdiff (s := A) (t := primesIn (a + 2 * ε ^ 2) (a + ε - ε ^ 2))
  generalize primesIn (a + 2 * ε ^ 2) (a + ε - ε ^ 2) \ A = B at w₁ w₂ subB disj
  have wA : 0 ≤ ∑ p ∈ A, log p / p := by positivity
  have wB : 0 ≤ ∑ p ∈ B, log p / p := by positivity
  have wB' := mul_nonneg pos.le wB
  obtain ⟨r, hr⟩ : ∃ r, r * ε = (1 - 6 * ε) * ∑ p ∈ B, log p / p := ⟨_, div_mul_cancel₀ _ pos.ne'⟩
  have r₀ : 0 ≤ r := nonneg_of_mul_nonneg_left (hr ▸ mul_nonneg (by linarith) wB) pos
  have r₁ : r ≤ 1 := le_of_mul_le_mul_right (by linarith) pos
  have exp_le : exp ε ≤ 1 + 2 * ε := by
    have := (abs_le.1 (abs_exp_sub_one_le (x := ε) (by rw [abs_of_pos pos]; linarith))).2
    rw [abs_of_pos pos] at this; linarith
  have cell {k : ℕ} (hk : k ∈ range n) : exp (k * (ε ^ 5) ^ 2) ≤ 1 + 2 * ε := (exp_le_exp.2
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mem_range.1 hk).le) (sq_nonneg _)).trans hn.le)).trans exp_le
  have key := HP.le_sum_energy A τ F far (by linarith) (by linarith [pow_pos pos 4]) (by positivity)
    (Nat.pos_of_ne_zero fun h => pos.ne (by simpa [h] using hn)) (v := v - ε ^ 3) (v' := v' - ε ^ 3)
    (fun u hu => by linarith [(abs_le.1 (H.abs_mean_energy_sub_le u hu)).1]) (fun u hu => by linarith [(abs_le.1 (H.energy_new u hu)).1])
    disj (fun p hp => (mem_primesIn.1 (sub hp)).1) (fun p hp => by
      obtain ⟨prime, l, r⟩ := mem_primesIn.1 (subB hp)
      exact ⟨prime, fun h => by linarith [H.good p h, H.nonpos], by linarith, by linarith⟩) ⟨r₀, r₁⟩ (by
      have h₁ := sum_le_sum fun k hk => (exp_add (a + y) _).trans_le (mul_le_mul_of_nonneg_left (cell hk) (exp_pos _).le)
      have h₂ := (sum_log_mem (subB.trans (primesIn_subset (a' := a + ε ^ 2) (by linarith) le_rfl))).1
      have e : exp (y - ε ^ 2) * exp (a + ε ^ 2) = exp (a + y) := by rw [← exp_add]; ring_nf
      have : 0 ≤ ε ^ 4 - 3 * ε ^ 5 := by linarith [pow_pos pos 4]
      rw [sum_const, card_range, nsmul_eq_mul] at h₁
      linear_combination (r * (ε ^ 4 * (ε ^ 5) ^ 2)) * h₁ + ((ε ^ 4 - 3 * ε ^ 5) * exp (y - ε ^ 2)) * h₂ +
        ε ^ 4 * exp (a + y) * (1 + 2 * ε) * (r * hn + hr) - ((ε ^ 4 - 3 * ε ^ 5) * ∑ p ∈ B, log p / p) * e +
        (ε ^ 4 * exp (a + y) * (1 + 12 * ε)) * wB')
  have low := sum_le_sum (s := range n) (f := fun k : ℕ => exp (a + y) * ((1 - r) * ε ^ 2 * g - 32 * ε ^ 3 -
      ∑ p ∈ A ∩ primesIn (a + k * (ε ^ 5) ^ 2) (a + k * (ε ^ 5) ^ 2 + m * (ε ^ 5) ^ 2), log p / p * G p))
    (g := fun k : ℕ => exp (a + y + k * (ε ^ 5) ^ 2) * ((1 - r) * (v' - ε ^ 3) + r * (v - ε ^ 3) -
      (4 * (C * ε ^ 4 * ε) + 14 * (Γ * ε ^ 4)) -
      𝔼 κ, energy (eta V b (mix A z z' (a + y + k * (ε ^ 5) ^ 2)) (a + y + k * (ε ^ 5) ^ 2) κ))) fun k hk => by
    clear key
    have hk₀ : 0 ≤ k * (ε ^ 5) ^ 2 := by positivity
    have ha' : x₀ ≤ a + k * (ε ^ 5) ^ 2 + y := by linarith
    have h₁ := (abs_le.1 (H.abs_energy_sub_le ha' A fun p => mix_apply A _)).2
    have h₂ := (abs_le.1 (H.abs_sum_block_le ha' zero_le_two (inter_subset_right (s₁ := A))
      fun p hp => H.abs_gain_le ha' (inter_subset_right hp))).2
    rw [add_right_comm a _ y] at h₁
    rw [exp_add (a + y), mul_assoc (exp _), hm, hg]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    generalize ∑ p ∈ A ∩ primesIn (a + k * (ε ^ 5) ^ 2) (a + k * (ε ^ 5) ^ 2 + ε ^ 2), log p / p * G p = s at h₁ h₂ ⊢
    generalize Finset.expect (ι := K) (M := ℝ) univ _ = e at h₁ ⊢
    have h₃ : 0 ≤ (1 - r) * ε ^ 2 * g - 20 * ε ^ 3 - s + 6 * ε ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left g₁ (mul_nonneg (sub_nonneg.2 r₁) pos₂.le), mul_nonneg r₀ pos₂.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b := (1 - r) * ε ^ 2 * g - 20 * ε ^ 3 - s) ?_ (exp_pos _).le)
    · linarith [mul_le_mul_of_nonneg_left (one_le_exp hk₀) h₃, mul_le_mul_of_nonneg_left (cell hk) pos₂.le]
    · linarith [mul_le_mul_of_nonneg_left H.small (pow_pos pos 4).le, mul_le_mul_of_nonneg_left H.conductor_le pos₃.le]
  replace key := (mul_le_mul_of_nonneg_left low (by positivity)).trans key
  clear low
  rw [← mul_sum, sum_sub_distrib, sum_sum_inter (by positivity) (sub.trans (primesIn_subset (by linarith) (by linarith))),
    sum_const, card_range, nsmul_eq_mul, exp_add] at key
  have logs : ∑ p ∈ A, log p ≤ exp a * 2 * ε := (sum_log_mem (sub.trans
    (primesIn_subset le_rfl (by linarith : _ ≤ a + ε)))).2.trans (by rw [exp_add]; gcongr <;> linarith)
  have main : (1 - r) * ε * g - 32 * ε ^ 2 - ∑ p ∈ A, log p / p * G p ≤ 6 * C * ε ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < exp a * exp y * ε ^ 6)
    linear_combination key + (3 * C * ε ^ 7 * exp y) * logs +
      exp a * exp y * ε ^ 4 * ((∑ p ∈ A, log p / p * G p) * hm - ((1 - r) * ε ^ 2 * g - 32 * ε ^ 3) * hn)
  clear key
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith [mul_le_mul_of_nonneg_left g₁ (by linarith : 0 ≤ (1 - r) * ε - ∑ p ∈ A, log p / p),
    mul_le_mul_of_nonneg_left (by linarith : ∑ p ∈ B, log p / p ≤ ε) pos.le, mul_le_mul_of_nonneg_left hC pos₂.le]

theorem sum_max_le (τ : Tensor S W Q) {a : ℝ} (ha : x₀ + 1 ≤ a + y) :
    ∑ p ∈ primesIn a (a + ε), log p / p * max (g - G p) 0 ≤ 90 * C * ε ^ 2 := by
  have pos := H.pos; have pos₂ := pow_pos pos 2; have hy := H.nonpos
  have sub : primesIn (a + 2 * ε ^ 2) (a + ε - ε ^ 2) ⊆ primesIn a (a + ε) := primesIn_subset (by linarith) (by linarith)
  have w₁ := (abs_le.1 (H.primes (a + 2 * ε ^ 2) (by linarith) (a + ε - ε ^ 2) (by linarith [H.pow_succ_le 1]))).1
  have w₂ := (abs_le.1 (H.primes a (by linarith) (a + ε) (by linarith))).2
  have inner := H.sum_sub_le hg τ ha (filter_subset (fun p => 0 ≤ g - G p) _)
  rw [sum_filter, sum_congr rfl (g := fun p : ℕ => log p / p * max (g - G p) 0) fun p _ => by
    rw [max_def', mul_ite, mul_zero]] at inner
  have outer := sum_le_sum (s := primesIn a (a + ε) \ primesIn (a + 2 * ε ^ 2) (a + ε - ε ^ 2)) fun p hp =>
    mul_le_mul_of_nonneg_left (max_le (a := g - G p) (b := 0) (c := 5) (by
      linarith [(abs_le.1 (H.abs_derivative_le hg)).2, (abs_le.1 (H.abs_gain_le (by linarith) (sdiff_subset hp))).1])
      (by norm_num)) (by positivity : 0 ≤ log p / p)
  rw [← sum_mul] at outer
  rw [← sum_sdiff sub] at w₂ ⊢
  linarith [H.pow_succ_le 2, mul_le_mul_of_nonneg_left H.one_le_cast pos₂.le]

omit hg in
theorem sum_abs_le (τ : Tensor S W Q) {a : ℝ} (ha : x₀ + 1 ≤ a + y) :
    ∑ p ∈ primesIn a (a + 2), log p / p * |G p - (v' - v) / ε ^ 2| ≤ 10000 * C * ε := by
  have pos := H.pos; have pos₂ := pow_pos pos 2
  have hg : v' = v + ε ^ 2 * ((v' - v) / ε ^ 2) := by field_simp; ring
  generalize (v' - v) / ε ^ 2 = g at hg ⊢
  obtain ⟨m, hm⟩ := H.exists_nat
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n * ε ^ 2 = 1 := by simpa using H.exists_mul_pow 2 0
  have h₁ := sum_primesIn_le (a := a) pos.le (fun c hc => H.sum_max_le hg τ (a := c) (by linarith)) (2 * m)
  have h₂ := sum_primesIn_le (a := a) (f := fun p : ℕ => log p / p * (G p - g)) (e := 8 * ε ^ 3) pos₂.le (fun c hc => by
    have h := mul_le_mul (H.abs_derivative_le hg) (H.primes c (by linarith [H.nonpos]) (c + ε ^ 2) (by linarith))
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    linarith [(abs_le.1 h).1, (abs_le.1 (H.abs_sub_sum_le hg (a := c) (by linarith))).1]) (2 * n)
  push_cast at h₁ h₂
  rw [mul_assoc 2 _ ε, hm, mul_one] at h₁
  rw [mul_assoc 2 _ (ε ^ 2), hn, mul_one] at h₂
  rw [sum_congr rfl (g := fun p : ℕ => log p / p * (G p - g) + 2 * (log p / p * max (g - G p) 0)) fun p _ => by
    rw [show |G p - g| = G p - g + 2 * max (g - G p) 0 by grind]; ring, sum_add_distrib, ← mul_sum]
  linear_combination 2 * h₁ + h₂ + 360 * C * ε * hm + 16 * ε * hn + (9640 * ε) * H.one_le_cast + 9624 * pos.le

end FontaineMazurTheory.Fibres.Block
