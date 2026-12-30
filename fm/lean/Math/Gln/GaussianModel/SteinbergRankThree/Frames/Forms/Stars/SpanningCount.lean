import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Stars.Fibre
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Main

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open Half Function Finset Filter Casimir
open scoped NNReal

variable [Datum] {ι α : Type} [Fintype ι] {𝕜 : Coef}

theorem mem_of_vertices {g : Hs → Cl} (k : IsFn 𝕜 g) {R N D q m : ℕ}
    (h : ∀ x ∈ region Hs (R + 1), x.IsVertex → ‖g x‖₊ ^ 3 ≤ canon x ^ (3 * N + D) * height x ^ q) (l : q + 6 ≤ 3 * m) :
    g ∈ Sec 𝕜 (region Hs R) ((ℓ : ℝ≥0) ^ ((R + 1) * m) • canon ^ (N + D / 3)) ⊓ Sec 𝕜 (region Hs 0) 1 := by
  replace h (x) (r : x ∈ region Hs (R + 1)) (v : x.IsVertex) : ‖g x‖₊ ≤ height x ^ m * canon x ^ (N + D / 3) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero zero_le ((h x r v).trans ?_)
    rw [show 3 * N + D = D % 3 + (N + D / 3) * 3 by omega, pow_add, mul_right_comm, mul_pow, pow_mul]
    grw [pow_le_pow_left' (canon_le x) (D % 3), ← pow_mul (height x), ← pow_mul (height x), ← pow_add]
    exact mul_le_mul_left (pow_le_pow_right₀ (by simp) (by omega)) _
  refine ⟨⟨k, fun x r => ?_⟩, k, fun x r => ?_⟩
  · obtain ⟨y, w, q, z⟩ := k.exists_isVertex (N + D / 3 : ℕ) x
    have r : height y ≤ ℓ ^ (R + 1) := (height_le_spread x y).trans ((mul_le_mul' q (mem_region_iff_height.1 r)).trans (pow_succ' ..).ge)
    simp only [NNReal.rpow_natCast] at z
    exact (div_le_iff₀ (by simp)).1 (z.trans (((div_le_iff₀ (by simp)).2 (h y (mem_region_iff_height.2 r) w)).trans (by grw [r, pow_mul])))
  · grw [h x (region_mono zero_le r) ⟨1, by simpa⟩, mem_region_iff_height.1 r]; simp [canon_eq_one r]

theorem exists_products (o : ι) (s : Finset α) {u : α → (ι → Hs) → Cl} (i : ∀ k, u k ∈ Integral 𝕜 (region _ 0)) {t : Finset (Hs → Cl)}
    (h : ∀ g ∈ t, IsFn 𝕜 g) {m m' : ℕ} (l : m ≤ m') : ∃ T : Finset ((ι → Hs) → Cl), (∀ f ∈ T, IsFn 𝕜 f) ∧ (#T : ℝ) ≤ #t * #s ∧
      ∀ g : α → Hs → Cl, (∀ k, g k ∈ Submodule.span 𝕜.int t ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ m') →
        ∑ k ∈ s, (fun z => g k (z o) * u k z) ∈ Submodule.span 𝕜.int T ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ m := by
  classical
  let φ (k : α) : (Hs → Cl) →ₗ[𝕜.int] (ι → Hs) → Cl :=
    ⟨⟨fun g z => g (z o) * u k z, fun _ _ => funext fun _ => add_mul ..⟩, fun c g => funext fun z => mul_assoc c.1 (g (z o)) _⟩
  have a (k) {g} (h : IsFn 𝕜 g) : IsFn 𝕜 (φ k g) := (h.comp (isFn_apply o)).mul (i k).1
  refine ⟨image₂ (fun g k => φ k g) t s, forall_mem_image₂.2 fun g m k _ => a k (h g m), mod_cast card_image₂_le .., fun g b => sum_mem fun k n => ?_⟩
  obtain ⟨x, r, y, m, e⟩ := Submodule.mem_sup.1 (b k)
  change φ k (g k) ∈ _
  rw [← e, map_add]
  have q : φ k '' t ⊆ image₂ (fun g k => φ k g) t s := by rintro _ ⟨g, m, rfl⟩; exact mem_image₂_of_mem (f := fun g k => φ k g) m n
  refine Submodule.add_mem_sup (Submodule.span_mono q (Submodule.apply_mem_span_image_of_mem_span (φ k) r)) (mem_Sec.2 ⟨a k m.1, fun z r => ?_⟩)
  exact (nnnorm_mul ..).trans_le ((mul_le_of_le_of_le_one (m.2 _ (mem_region_pi.1 r o)) ((i k).2 z r)).trans
    (pow_le_pow_right_of_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) l))

omit [Datum] in
theorem mean_sq_le {x s C m c b h : ℝ} (ps : 0 ≤ s) (pC : 0 ≤ C) (pc : 0 ≤ c) (ph : 0 ≤ h) (l : s ≤ 3 * x) (k : h * s ≤ m) (e : b ≤ h * c) :
    x ^ 2 * (c - b) + (x + 2 * C * s) ^ 2 * b ≤ (x + 2 * C * (1 + 3 * C) * m) ^ 2 * c := by
  have : 0 ≤ x := by linarith
  calc _ = x ^ 2 * c + 4 * C * s * (x + C * s) * b := by ring
    _ ≤ x ^ 2 * c + 4 * C * s * (x + C * (3 * x)) * (h * c) := by grw [e]; gcongr
    _ = (x ^ 2 + 4 * C * (1 + 3 * C) * x * (h * s)) * c := by ring
    _ ≤ _ := by grw [k]; gcongr; linarith [sq_nonneg (2 * C * (1 + 3 * C) * m)]

theorem Echelon.sum_eq [Fintype α] [DecidableEq α] (A : Echelon α) (P u : α → Cl) :
    ∑ e, P e * u e = ∑ i ∈ A.badᶜ, (∑ e, A.row i e • P e) * u i + ∑ e ∈ A.bad, P e * (u e - ∑ i, A.row i e • u i) := by
  rw [sum_subset (subset_univ A.badᶜ) fun i _ n => by simp [A.row_bad i (by simpa using n)],
    sum_subset (subset_univ A.bad) fun e _ n => by simp [A.row_good _ e n]]
  simp only [mul_sub, sum_sub_distrib, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [sum_comm, add_sub_cancel]

theorem exists_smallAt (R) : ∃ Δ : Finset Dˣ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 f} {n d : ι → ℕ} {o}, d o = 0 → IsFn 𝕜 f →
    (∀ δ ∈ Δ, ∀ z ∈ region _ 0, ‖star (d · + 1) o (pull n (fun _ => unitMat δ) f) z‖₊ ≤ 1) → ∃ P : Mono d → Hs → Cl, (∀ e, IsFn 𝕜 (P e)) ∧
      (∀ z, star (d · + 1) o f z = ∑ e, P e (z o) * mono e z) ∧
        ∀ x ∈ region Hs R, x.IsVertex → SmallAt (P · x) x (canon x ^ (3 * ∑ b, n b + ∑ b, d b)) := by
  classical
  obtain ⟨Δ, v⟩ := exists_finset_vertices R
  refine ⟨Δ.image (·⁻¹), fun {ι} _ _ 𝕜 f n d o e h l => (exists_mono h d).imp fun P p => ⟨p.1, fun z => p.2 _ z, fun x r w z s => ?_⟩⟩
  obtain ⟨δ, j, w⟩ := v x r w
  grw [← p.2, box_le_of_pull (n := n) e h w (by simpa only [map_inv] using l δ⁻¹ (by simp [j])) s]
  simp only [← canon_congr (s _), prod_pow_eq_pow_sum, pow_add, pow_mul', le_rfl]

theorem mono_mem {d : ι → ℕ} (e : Mono d) : mono e ∈ Integral 𝕜 (region _ 0) :=
  ⟨by unfold mono; is_fn, fun z m => by simp [mono, Hs.nnnorm_vec_eq_one (mem_region_pi.1 m _)]⟩

theorem exists_span_sharp {χ : ℝ} (pχ : 0 < χ) (s : Spans χ) (H : HasDuals) : ∃ (C : ℕ) (Δ : Finset Dˣ), ∀ h > (0 : ℝ), ∃ M, ∀ ε > 0, ∀ 𝕜 : Coef,
    ∀ᶠ N : ℕ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], M ≤ Fintype.card ι → ∀ (n a : ι → ℕ) (o : ι) (k m S : ℕ), ∑ b, n b = N → a o = 1 →
      ∑ b, (a b - 1) ≤ S → (∀ b, 0 < a b ∧ a b ≤ k + 1) → h * Fintype.card ι * k ≤ m → 3 ≤ m → ∃ t : Finset ((ι → Hs) → Cl), (∀ f ∈ t, IsFn 𝕜 f) ∧
        #t ≤ (χ + ε) * (N + S / 3 + C * m) ^ 2 * ∏ b, (Fintype.card (Jet Hs (a b)) : ℝ) ∧ ∀ f, IsFn 𝕜 f →
          (∀ δ ∈ Δ, ∀ z ∈ region _ 0, ‖star a o (pull n (fun _ => unitMat δ) f) z‖₊ ≤ 1) →
            star a o f ∈ Submodule.span 𝕜.int t ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ m := by
  obtain ⟨R, C, s⟩ := s
  obtain ⟨Δ, v⟩ := exists_smallAt (R + 1)
  obtain ⟨C', eC⟩ := exists_eq (a' := C * (R + 1))
  refine ⟨C' + 2 * C' * (1 + 3 * C'), Δ, fun h ph => (H h ph).imp fun M H ε pε 𝕜 => (eventually_forall_ge_atTop.2 (s ε pε 𝕜)).mono ?_⟩
  intro N s ι _ _ big n a o k m S eN root le ak km three
  obtain ⟨d, rfl⟩ : ∃ d : ι → ℕ, a = (d · + 1) := ⟨(a · - 1), funext fun b => (Nat.sub_add_cancel (ak b).1).symm⟩
  replace ak (b) : d b ≤ k := Nat.le_of_succ_le_succ (ak b).2
  obtain ⟨A, few, slow⟩ := H ι big k d ak
  have sd : ((∑ b, d b : ℕ) : ℝ) ≤ Fintype.card ι * k := mod_cast sum_le_card_nsmul _ _ _ fun b _ => ak b
  specialize @v ι _ _ 𝕜
  specialize s (N + (∑ b, d b) / 3) le_self_add
  obtain ⟨t, i, c, u⟩ := s ((R + 1) * m)
  obtain ⟨t', i', c', u'⟩ := s ((R + 1) * (m + 2 * ∑ b, d b))
  obtain ⟨T, F, card, U⟩ := exists_products o A.badᶜ mono_mem (fun g m => (i g m).1.1) (Nat.le_mul_of_pos_left m R.succ_pos)
  obtain ⟨T', F', card', U'⟩ := exists_products o A.bad (u := fun e => mono e - ∑ i, A.row i e • mono i) (fun e => sub_mem (mono_mem e)
    (sum_mem fun i _ => ⟨(mono_mem i).1.smul _, fun z r => (nnnorm_smul ..).trans_le (mul_le_one' (A.integral i e) ((mono_mem (𝕜 := 𝕜) i).2 z r))⟩))
    (fun g m => (i' g m).1.1) (le_self_add.trans (Nat.le_mul_of_pos_left (m + 2 * ∑ b, d b) R.succ_pos))
  have := Classical.decEq ((ι → Hs) → Cl)
  refine ⟨T ∪ T', forall_mem_union.2 ⟨F, F'⟩, ?_, fun f k b => ?_⟩
  · replace le : ((∑ b, d b : ℕ) : ℝ) ≤ S := Nat.cast_le.2 le
    generalize ∑ b, d b = D at c c' sd le
    let x : ℝ := N + S / 3 + C' * m
    have q : ((D / 3 : ℕ) : ℝ) ≤ S / 3 := Nat.cast_div_le.trans (by push_cast; linarith)
    replace c : #t ≤ (χ + ε) * x ^ 2 := c.trans (by push_cast; grw [q]; simp [x, eC, mul_assoc])
    replace c' : #t' ≤ (χ + ε) * (x + 2 * C' * D) ^ 2 := c'.trans <| by
      push_cast; grw [q]; apply le_of_eq; push_cast [x, eC]; ring
    have e : Fintype.card (Mono d) ≤ ∏ b, (Fintype.card (Jet Hs (d b + 1)) : ℝ) :=
      mod_cast Fintype.card_pi.trans_le (prod_le_prod fun b _ => card_exponent_le_card_jet (d b))
    have := mean_sq_le (x := x) (by positivity) C'.cast_nonneg (by positivity) ph.le
      (by simp only [x]; linarith [show (0 : ℝ) ≤ N + C' * m by positivity]) (show h * D ≤ m by grw [sd, ← mul_assoc, km]) few
    grw [card_union_le, Nat.cast_add, card, card', c, c', ← e, card_compl, Nat.cast_sub (card_le_univ _)]
    push_cast; linear_combination (χ + ε) * this
  obtain ⟨P, p, e, small⟩ := v (Nat.succ_injective root) k b
  rw [eN] at small
  rw [coe_union, Submodule.span_union, sup_sup_distrib_right]
  convert Submodule.add_mem_sup (U (fun i x => ∑ e, A.row i e • P e x) fun i => u ?_) (U' P fun e => u' ?_) using 1
  · ext z; simp only [e, Echelon.sum_eq A, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply]
  · refine mem_of_vertices (q := m) (.sum fun e _ => (p e).smul _) (fun x r w => (slow _ _ _ (small x r w) i).trans ?_) (by omega)
    grw [NNReal.rpow_le_rpow_of_exponent_le (one_le_height x) km, NNReal.rpow_natCast]
  · exact mem_of_vertices (p e) (fun x r w => (small x r w).coeff_le e) (by omega)

end SteinbergRankThree.Lam.Upper
