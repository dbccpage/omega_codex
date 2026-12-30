import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Petridis
import Gln.GaussianModel.AllRanks.Variety.Cover.GradedFamilies

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F J J' : Type} [OpField K] [OpField F] [Consts K F] {U : Ultrafilter J} {A A' B B' C : Set F} {δ δ' r r' ε μ : ℝ} {σ : Type} [Fintype σ] {d : ℕ}

def Pos {σ α : Type} [Zero α] [LT α] (t : σ → α) : Prop := ∀ j, 0 < t j
omit [Fintype σ] in
theorem Pos.add {a t : σ → ℚ} (p : Pos a) (q : Pos t) : Pos (a + t) := fun j => add_pos (p j) (q j)
def monomial (d : ℕ) (t : σ → ℚ) : ℝ := ∏ j, (t j : ℝ) ^ d
theorem Pos.monomial {t : σ → ℚ} (p : Pos t) (d) : 0 < monomial d t := Finset.prod_pos fun j _ => pow_pos (Rat.cast_pos.2 (p j)) d
theorem monomial_smul (c : ℚ) (t : σ → ℚ) : monomial d (c • t) = (c : ℝ) ^ (d * Fintype.card σ) * monomial d t := by
  simp [monomial, mul_pow, Finset.prod_mul_distrib, pow_mul]

variable (K F U σ d) in
structure Tower where
  pad : (σ → ℚ) → J → Set F
  finite (t i) : (pad t i).Finite
  empty {t} : ¬Pos t → ∀ i, pad t i = ∅
  κ : J → ℕ
  κ_pos (i) : 0 < κ i
  v : ℝ
  v_pos : 0 < v
  stable {t} : Pos t → IsStable K U κ (pad t) (v * monomial d t)
  mul {a t : σ → ℚ} {ε : ℝ} : Pos a → Pos t → 0 < ε → ∀ᶠ n in U, ∀ᶠ i in U, excess K (κ i) (tens (pad a n) (pad t i)) (od '' pad (a + t) i) ≤ ε
  scalars : (σ → ℚ) → Set F
  scalar {a c} : c ∈ scalars a → IsScalar c
  smul {a t c} : Pos t → c ∈ scalars a → ∀ᶠ i in U, (c * ·) '' pad t i ⊆ pad (a + t) i
  generate {a t : σ → ℚ} {u : ℝ} : Pos a → Pos t → 0 < u → u < v * monomial d (a + t) → ∃ C ⊆ scalars a, C.Finite ∧ ∀ c < 1, ∀ᶠ i in U, c ≤ excess K (κ i * u) (C * pad t i) ∅

def Tower.Terms (X : Tower K F U σ d) (l : Filter J') (a : σ → ℚ) (N : J' → Set F) : Prop :=
  ∀ ⦃t : σ → ℚ⦄ ⦃ε : ℝ⦄, Pos t → 0 < ε → ∀ᶠ n in l, ∀ᶠ i in U, excess K (X.κ i) (tens (N n) (X.pad t i)) (od '' X.pad (a + t) i) ≤ ε

structure Tower.Above {U' : Ultrafilter J'} (X : Tower K F U σ d) (X' : Tower K F U' σ d) : Prop where
  terms {a : σ → ℚ} : Pos a → X.Terms U' a (X'.pad a)
  scalars {a : σ → ℚ} : Pos a → X.scalars a ⊆ X'.scalars a

theorem Tower.above_self (X : Tower K F U σ d) : X.Above X := ⟨fun p _ _ => X.mul p, fun _ => subset_rfl⟩

theorem Tower.nonempty_of {X : Tower K F U σ d} {u : ℝ} {t} (h : ∀ c < 1, ∀ᶠ i in U, c ≤ excess K (X.κ i * u) (C * X.pad t i) ∅) : C.Nonempty := by
  obtain ⟨i, l⟩ := (h _ one_half_lt_one).exists
  refine nonempty_iff_ne_empty.2 fun e => ?_
  rw [e, excess_eq_zero (by simp)] at l; linarith

theorem Tower.nonempty (X : Tower K F U σ d) {a : σ → ℚ} (p : Pos a) : (X.scalars a).Nonempty := by
  have q := mul_pos X.v_pos ((p.add p).monomial d)
  obtain ⟨C, s, -, h⟩ := X.generate p p (half_pos q) (half_lt_self q)
  exact (Tower.nonempty_of h).mono s

variable (K) in
def Close (δ r : ℝ) (A B : Set F) : Prop := 0 ≤ r ∧ ∃ y : F, ‖y‖ ≤ δ ∧ Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ B ⊔ ideal K y) ≤ .ofReal r

namespace Close
theorem weaken (h : Close K δ r A B) (a : δ ≤ δ') (b : r ≤ r') : Close K δ' r' A B :=
  ⟨h.1.trans b, h.2.imp fun _ h => ⟨h.1.trans a, h.2.trans (ENNReal.ofReal_le_ofReal b)⟩⟩
theorem of_excess (z : 0 ≤ μ) (h : excess K μ A B < ε) : Close K ε (μ * ε) A B := by
  obtain ⟨y, r, p, l, k⟩ := exists_of_excess_lt h
  exact weaken ⟨mul_nonneg z p, y, le_rfl, l⟩ (by linarith) (by gcongr; linarith [norm_nonneg y])
theorem trans : Close K δ r A B → Close K δ' r' B C → Close K (δ + δ') (r + r') A C := by
  rintro ⟨p, y, n, l⟩ ⟨p', y', n', l'⟩
  obtain ⟨u, a, b, k⟩ := exists_ideal_sup K y y'
  refine ⟨by positivity, u, by linarith, (Rk.triangle _ (span Kᵐᵒᵖ B ⊔ ideal K y) _).trans ?_⟩
  rw [ENNReal.ofReal_add p p']
  refine add_le_add l ((Rk.sup_le_add ..).trans ?_)
  rw [Rk.eq_zero (a.trans le_sup_right), add_zero]; exact (Rk.anti_right (sup_le_sup_left b _)).trans l'
theorem union (h : Close K δ r A B) : Close K δ r (B ∪ A) B := ⟨h.1, h.2.imp fun y h => ⟨h.1, by
  rw [Submodule.span_union]; exact (Rk.sup_le_add ..).trans (by rw [Rk.eq_zero le_sup_left, zero_add]; exact h.2)⟩⟩
theorem copy (g : 𝔖) (h : Close K δ r A B) : Close K δ r ((g • ·) '' A) ((g • ·) '' B) := by
  obtain ⟨p, y, n, l⟩ := h
  refine ⟨p, g • y, by rwa [rank_smul], le_trans ?_ l⟩
  refine Rk_image_le (MulSemiringAction.toRingHom 𝔖 K g) (DistribSMul.toAddMonoidHom F g) (by simp) A fun x m => ?_
  obtain ⟨a, i, b, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add]; exact Submodule.add_mem_sup (copy_mem_span g i) ⟨g • c, smul_mul' ..⟩
end Close

variable {κ : J → ℕ} {S T : J → Set F} {v w : ℝ}
theorem isStable_odd_image (h : IsStable K U κ S v) (f : ∀ i, (S i).Finite) : IsStable K U κ (fun i => od '' S i) v := fun Λ p =>
  (h Λ p).congr fun i => by simpa using (excess_image_oddEmbedding (K := K) (f i) finite_empty).symm
theorem stable_close (h : IsStable K U κ S v) (z : 0 ≤ v) (p : 0 < ε) : ∀ᶠ i in U, Close K ε (κ i * (v + ε)) (S i) ∅ :=
  (h.dimLe.near p).mono fun _ h => ⟨by positivity, h⟩
theorem stable_lower (h : IsStable K U κ S v) (p : 0 < w) (l : w ≤ v) {c : ℝ} (k : c < 1) : ∀ᶠ i in U, c ≤ excess K (κ i * w) (S i) ∅ :=
  (h w p).eventually_const_le (k.trans_le (le_min le_rfl ((one_le_div p).2 l)))

theorem eventually_excess_le (pos : ∀ i, 0 < κ i) (h : IsStable K U κ T v) {c : ℝ} (p : 0 < c) (l : v ≤ c)
    (k : ∀ᶠ i in U, (c + 1) * excess K (κ i * c) (T i ∪ S i) ∅ ≤ w) (lt : w - v < ε) : ∀ᶠ i in U, excess K (κ i) (S i) (T i) ≤ ε := by
  filter_upwards [k, ((h c p).const_mul c).eventually_const_le (u := w - ε) (by rw [min_eq_right ((div_le_one p).2 l), mul_div_cancel₀ _ p.ne']; linarith)] with i a b
  linarith [excess_add_le (K := K) (Nat.cast_pos.2 (pos i)) p (S i) (T i)]

theorem eventually_excess_of_dimLe (pos : ∀ i, 0 < κ i) (h : IsStable K U κ T v) (k : DimLe K U κ (fun i => T i ∪ S i) (fun _ => ∅) w) (lt : w - v < ε) :
    ∀ᶠ i in U, excess K (κ i) (S i) (T i) ≤ ε := by
  obtain ⟨w', a, b⟩ := exists_between (sub_lt_iff_lt_add.1 lt)
  obtain ⟨c, p, l, small⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop v).and
    (((tendsto_inv_atTop_zero.const_add 1).mul_const w').eventually_lt_const (u := ε + v) (by simpa)))).exists
  refine eventually_excess_le pos h p l (w := (1 + c⁻¹) * w') ((k c p _ (sub_pos.2 a)).mono fun i k => ?_) (by linarith)
  rw [add_sub_cancel] at k
  exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left k (by positivity))

end FormsAsCovers.Blur.True
