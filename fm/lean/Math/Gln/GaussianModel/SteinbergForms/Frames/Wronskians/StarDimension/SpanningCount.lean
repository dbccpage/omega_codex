import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.StarDimension.TaylorPolynomial

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open SteinbergRankThree.Half SteinbergRankThree.Lam Function Finset Filter SteinbergForms.Lam.Casimir SteinbergForms.Lam.Lists
open SteinbergRankThree (Jet monomialAt)
open scoped NNReal

theorem mean_pow_le {α : Type} [Fintype α] {b : α → ℝ} {y Λ c : ℝ} {n : ℕ} (z : n ≠ 0) (p : 0 < y) (o : 0 ≤ Λ) (q : 0 ≤ c) (l : ∀ i, b i ∈ Set.Icc 0 (Λ * y))
    (s : ∑ i, b i ≤ c * Fintype.card α) : ∑ i, (y + b i) ^ n ≤ (y + (2 + Λ) ^ n * c) ^ n * Fintype.card α := by
  have k (i) (n : ℕ) : (y + b i) ^ n ≤ y ^ n * (1 + (2 + Λ) ^ n * (b i / y)) := by
    have u := div_nonneg (l i).1 p.le; have v := (div_le_iff₀ p).2 (l i).2
    rw [show y + b i = y * (1 + b i / y) by field_simp, mul_pow]; gcongr
    induction n with
    | zero => simpa
    | succ n h =>
      grw [pow_succ, h, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left v (show 0 ≤ (2 + Λ) ^ n * (b i / y) by positivity), one_le_pow₀ (n := n) (show 1 ≤ 2 + Λ by linarith)]
  grw [sum_le_sum fun i _ => k i n, show y + (2 + Λ) ^ n * c = y * (1 + (2 + Λ) ^ n * (c / y)) by field_simp, mul_pow y,
    ← le_self_pow₀ (a := 1 + _) (le_add_of_nonneg_right (by positivity)) z, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div, s]
  apply le_of_eq; simp; ring

theorem count_le {α : Type} [Fintype α] [DecidableEq α] {B : Finset α} {n C R x y q : ℕ} {D h c : ℝ} (z : n ≠ 0) (one : 1 ≤ D) (big : C * (R + 1) ≤ D)
    (few : #B ≤ h * Fintype.card α) (S : h * x ≤ q) (o : (1 : ℝ) ≤ q) (p : 0 ≤ c := by positivity) :
    ∑ i, c * ((y + x / (n + 1) : ℕ) + C * ((R + 1) * (q + if i ∈ B then 2 * x else 0) : ℕ)) ^ n ≤
      c * (y + x / (n + 1) + (D + (2 + 2 * D * (n + 1)) ^ n * (2 * D)) * q) ^ n * Fintype.card α := by
  rw [← mul_sum, mul_assoc c, add_mul D, ← add_assoc, mul_assoc (_ ^ n)]; gcongr _ * ?_
  refine le_trans ?_ (mean_pow_le (b := fun i => if i ∈ B then 2 * D * x else 0) z (by positivity) (by positivity) (by positivity) (fun i => ?_) ?_)
  · gcongr ∑ i, ?_ ^ _ with i; push_cast
    grw [Nat.cast_div_le, ← mul_assoc, big]; apply le_of_eq; push_cast; split_ifs <;> ring
  · split_ifs; swap; exact ⟨le_rfl, by positivity⟩
    refine ⟨by positivity, ?_⟩
    rw [mul_assoc (2 * D)]; gcongr; rw [← div_le_iff₀' (by positivity)]; linarith [show 0 ≤ y + D * q by positivity]
  · simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; grw [few, ← S]; exact le_of_eq (by ring)

variable [SteinbergRankThree.Datum] {𝔪 : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef}

theorem exists_coordinates {d : ι → ℕ} {A : Echelon (Mono 𝔪 d)} {t : ℝ} {q : ℕ} (s : SlowDuals A t) (z : 0 ≤ t) (l : t + (𝔪 + 1) ≤ q) :
    ∃ (M : Mono 𝔪 d → Mono 𝔪 d → ℚ_[ℓ]) (u : Mono 𝔪 d → (ι → Hs 𝔪) → Cl), (∀ i, u i ∈ Integral 𝕜 (region _ 0)) ∧
      (∀ (P : _ → Cl) y, ∑ e, P e * mono e y = ∑ i, (∑ e, M i e • P e) * u i y) ∧
      ∀ {P : _ → Cl} {x B}, (∀ y : ι → Hs 𝔪, (∀ j, spread x (y j) = 1) → ‖∑ e, P e * mono e y‖₊ ≤ B) → ∀ i,
        ‖∑ e, M i e • P e‖₊ ≤ B * (canon x ^ ((∑ j, d j) / (𝔪 + 1)) * height x ^ (q + if i ∈ A.bad then 2 * ∑ j, d j else 0)) := by
  have int (e : Mono 𝔪 d) : mono e ∈ Integral 𝕜 (region _ 0) := ⟨.prod fun j _ => .prod fun a _ => ((Hs.isFn_vec a).comp (isFn_apply j)).pow _,
    fun z r => by simp [mono, Hs.nnnorm_vec_eq_one (mem_region_pi.1 r _)]⟩
  refine ⟨fun i => if i ∈ A.bad then Pi.single i 1 else A.row i, fun e => mono e - if e ∈ A.bad then ∑ i, A.row i e • mono i else 0,
    fun e => sub_mem (int e) ?_, fun P y => ?_, fun {P x B} h i => ?_⟩
  · refine ite_mem.2 ⟨fun _ => sum_mem fun i _ => ?_, fun _ => zero_mem _⟩
    rw [← algebraMap_smul Cl]
    exact (Integral 𝕜 _).smul_mem (int i) ⟨_, 𝕜.algebraMap_mem (A.row i e), by simpa using A.integral i e⟩
  · have k (i) : ∑ e, (if i ∈ A.bad then Pi.single i 1 else A.row i) e • P e = P i + ∑ e ∈ A.bad, A.row i e • P e := by
      split_ifs with b
      · simp [A.row_bad i b, Pi.single_apply]
      · rw [← sum_compl_add_sum A.bad, sum_congr rfl fun e m => by rw [A.row_good i e (mem_compl.1 m)]]; simp [b]
    have b (i) (b : i ∈ A.bad) : ∑ e ∈ A.bad, A.row i e • P e = 0 := by simp [A.row_bad i b]
    simp only [k]
    simp +contextual only [Pi.sub_apply, mul_sub, sum_sub_distrib, ite_apply, Pi.zero_apply, mul_ite, mul_zero, sum_ite_mem, univ_inter, b]
    simp [add_mul, sum_add_distrib, sum_mul, mul_sum, sum_comm (t := A.bad)]
  have S : SmallAt P x (B ^ (𝔪 + 1) * canon x ^ ∑ j, d j) := fun y s => by grw [h y s]; simp only [← fun j => canon_congr (s j), prod_pow_eq_pow_sum, le_rfl]
  have k : ‖∑ e, (if i ∈ A.bad then Pi.single i 1 else A.row i) e • P e‖₊ ^ (𝔪 + 1) ≤
      B ^ (𝔪 + 1) * (canon x ^ ∑ j, d j) * height x ^ t * height x ^ ((𝔪 + 1) * if i ∈ A.bad then 2 * ∑ j, d j else 0) := by
    split_ifs
    · grw [← NNReal.one_le_rpow (one_le_height x) z]; simpa [Pi.single_apply, mul_assoc, mul_left_comm 2] using S.coeff_le i
    · simpa using s _ _ _ S i
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 𝔪 + 1 ≤ q from mod_cast (le_add_of_nonneg_left z).trans l)
  refine le_of_pow_le_pow_left₀ 𝔪.add_one_ne_zero zero_le (k.trans ?_)
  generalize (if i ∈ A.bad then 2 * ∑ j, d j else 0) = b
  nth_rw 1 [← Nat.div_add_mod (∑ j, d j) (𝔪 + 1)]
  grw [pow_add (canon x), (pow_le_pow_left' (canon_le x) _).trans (pow_le_pow_right' (one_le_pow₀ (one_le_height x)) (Nat.mod_lt (∑ j, d j) 𝔪.add_one_pos).le),
    NNReal.rpow_le_rpow_of_exponent_le (one_le_height x) (show t ≤ ((𝔪 + 1) * q : ℕ) by push_cast at l ⊢; nlinarith), NNReal.rpow_natCast]
  exact le_of_eq (by ring)

theorem card_mono_le (d : Fin 2 → ι → ℕ) : ∏ e, Fintype.card (Mono 𝔪 (d e)) ≤ #(boxJets 𝔪 d) := by
  simp only [boxJets, card_piJets, Fintype.card_pi]; rw [Finset.prod_comm]; gcongr; exact (card_exponent_le_card_jet _).trans (card_map _).ge

theorem exists_span_sharp {χ : ℝ} (z : 𝔪 ≠ 0) (pχ : 0 < χ) (s : Spans 𝔪 χ) : ∃ C ≥ (0 : ℝ), ∃ R, ∀ h > (0 : ℝ), ∃ M, ∀ ε > 0, ∀ᶠ 𝕜 : Coef in atTop, ∃ n₀,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], M ≤ Fintype.card ι → ∀ (n : ι → Fin 2 → ℕ) (o) (d : Fin 2 → ι → ℕ) (k q : Fin 2 → ℕ) (μ : ℕ),
      IsRooted o (boxJets 𝔪 d) → (∀ e, n₀ ≤ ∑ b, n b e) → (∀ e, μ ≤ q e) → (∀ e b, d e b ≤ k e) → (∀ e, h * Fintype.card ι * k e + (𝔪 + 1) ≤ q e) →
      ∃ t : Finset ((ι → Pair 𝔪) → Cl), (∀ f ∈ t, IsFn 𝕜 f) ∧
        #t ≤ (∏ e, (χ + ε) * ((∑ b, n b e : ℕ) + (∑ b, d e b : ℕ) / (𝔪 + 1) + C * q e) ^ 𝔪) * #(boxJets 𝔪 d) ∧ ∀ f, IsFn 𝕜 f →
        (∀ x ∈ region (Pair 𝔪) R, (∀ e, IsVertex (x e)) →
          ∃ k : Mats 𝔪, k • x ∈ region _ 0 ∧ ∀ z ∈ region _ 0, ‖star (boxJets 𝔪 d) o (pull n (fun _ => k⁻¹) f) z‖₊ ≤ 1) →
        star (boxJets 𝔪 d) o f ∈ Submodule.span 𝕜.int t ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ μ := by
  classical
  obtain ⟨R, C, s⟩ := exists_spans s
  obtain ⟨D, one, big⟩ := exists_ge_ge (1 : ℝ) (C * (R + 1))
  refine ⟨D + (2 + 2 * D * (𝔪 + 1)) ^ 𝔪 * (2 * D), by positivity, R, fun h p => (hasDuals 𝔪 h p).imp fun M H ε pε => (s ε pε).mono fun 𝕜 => .imp
    fun n₀ s ι _ _ many n o d k q μ r large deep le slack => ?_⟩
  choose A few slow using fun e => H ι many (k e) (d e) (le e)
  choose M u int eq bd using fun e => exists_coordinates (𝕜 := 𝕜) (slow e) (by positivity) (slack e)
  let Q (e) (i) := q e + if i ∈ (A e).bad then 2 * ∑ j, d e j else 0
  choose T fn card span using fun i : ∀ e, Mono 𝔪 (d e) => s (fun e => ∑ b, n b e + (∑ b, d e b) / (𝔪 + 1)) (fun e => (R + 1) * Q e (i e)) μ
    (fun e => le_add_right (large e)) fun e => le_mul_of_one_le_of_le R.succ_pos (le_add_right (deep e))
  let U (i : ∀ e, Mono 𝔪 (d e)) (z : ι → Pair 𝔪) := ∏ e, u e (i e) (z · e)
  have I (i) : U i ∈ Sec 𝕜 (region _ 0) 1 := ⟨.prod fun e _ => (int e _).1.comp (by is_fn), fun z r => (nnnorm_prod ..).trans_le
    (prod_le_one fun e _ => (int e _).2 _ (mem_region_pi.2 fun b => mem_region_pi.1 (mem_region_pi.1 r b) e))⟩
  refine ⟨univ.biUnion fun i => (T i).image fun g z => g (z o) * U i z, ?_, ?_, fun f F b => ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_image]; rintro _ ⟨i, -, g, m, rfl⟩; exact ((fn i g m).comp (isFn_apply o)).mul (I i).1
  · grw [card_biUnion_le, Nat.cast_sum, sum_le_sum fun i _ => (Nat.cast_le.2 card_image_le).trans (card i), ← card_mono_le, Nat.cast_prod, ← prod_mul_distrib,
      ← Fintype.prod_sum fun e i => (χ + ε) * ((∑ b, n b e + (∑ b, d e b) / (𝔪 + 1) : ℕ) + C * ((R + 1) * Q e i : ℕ)) ^ 𝔪]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun e _ => ?_
    refine count_le z one big (few e) ?_ ((le_add_of_nonneg_of_le (by positivity) (by simp)).trans (slack e))
    grw [sum_le_card_nsmul _ _ _ fun b _ => le e b, ← slack e]; simp [mul_assoc]; positivity
  obtain ⟨P, N, E⟩ := exists_mono F d
  let g (i j) (x : Pair 𝔪) := ∑ b, M 1 j b • ∑ a, M 0 i a • P a b x
  have swap (i x y) : ∑ a, M 0 i a • ∑ b, P a b x * mono b y = ∑ b, (∑ a, M 0 i a • P a b x) * mono b y := by
    simp only [smul_sum, sum_mul, smul_mul_assoc]; exact sum_comm
  have G (i : ∀ e, Mono 𝔪 (d e)) {x} (a : x ∈ region (Pair 𝔪) R) (v : ∀ e, IsVertex (x e)) : ‖g (i 0) (i 1) x‖₊ ≤
      ∏ e, height (x e) ^ Q e (i e) * canon (x e) ^ (∑ b, n b e + (∑ b, d e b) / (𝔪 + 1)) := by
    obtain ⟨k, v, l⟩ := b x a v
    refine (bd 1 (x := x 1) (B := (wt n fun _ => x) * (canon (x 0) ^ ((∑ b, d 0 b) / (𝔪 + 1)) * height (x 0) ^ Q 0 (i 0))) (fun y s => ?_) (i 1)).trans_eq ?_
    · rw [← swap]
      refine bd 0 (fun z t => ?_) (i 0)
      simpa only [E, Matrix.cons_val] using expand_le_of_pull (y := fun b => ![z b, y b]) r F v l (by simp [s, t])
    · simp only [wt, Fin.prod_univ_two, prod_mul_distrib, prod_pow_eq_pow_sum, Q]; ring
  convert sum_mem (t := univ) fun i _ => comp_mul_mem (span i (g (i 0) (i 1)) ⟨.sum fun b _ => (IsFn.sum fun a _ => (N a b).smul _).smul _, fun x a => ?_⟩
    fun e z a x c v => ?_) (I i) (isFn_apply o) (fun z r => mem_region_pi.1 r o)
      (T := univ.biUnion fun i => (T i).image fun g z => g (z o) * U i z) (fun g m => mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ m⟩) le_rfl
  · ext z
    rw [Lists.star, E, eq 0, Finset.sum_apply, ← (piFinTwoEquiv _).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [swap, eq 1, sum_mul]
    exact sum_congr rfl fun j _ => by simp only [U, Fin.prod_univ_two]; exact (mul_right_comm ..).trans (mul_assoc ..)
  · refine (G i (region_mono R.zero_le a) fun e => Hs.isVertex_of_mem (mem_region_pi.1 a e)).trans (prod_le_one fun e _ => ?_)
    grw [mem_region_iff_height.1 (mem_region_pi.1 a e), canon_of_mem_region (mem_region_pi.1 a e)]; simp
  rw [mem_region_pi] at a
  grw [G i (mem_region_pi.2 ((forall_update_iff z fun _ y => y ∈ region _ R).2 ⟨c, fun j _ => region_mono R.zero_le (a j)⟩))
    ((forall_update_iff z fun _ => IsVertex).2 ⟨v, fun j _ => Hs.isVertex_of_mem (a j)⟩), Fintype.prod_eq_single e fun j c => by
      simp [c, canon_of_mem_region (a j), show height (z j) = 1 from (mem_region_iff_height.1 (a j)).antisymm (one_le_height _)],
    update_self, mem_region_iff_height.1 (region_mono R.le_succ c), pow_mul]

end SteinbergForms.Lam.Wronskian
