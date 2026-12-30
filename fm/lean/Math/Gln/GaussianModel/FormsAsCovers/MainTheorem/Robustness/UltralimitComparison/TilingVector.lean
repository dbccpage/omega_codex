import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.GeneralVectorIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LosTheorem

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule MulOpposite Grand Grand.Variety FormsAsCovers.Blur.True Filter Topology
open scoped ENNReal Pointwise
variable {K F I ι : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I}

theorem exists_diagonal [Countable ι] {W : I → Type*} [∀ q, Nonempty (W q)] {κ : I → ℕ} {l : Filter I} (top : Tendsto κ l atTop) {Q : ι → ∀ q, W q → Prop}
    (h : ∀ s : Finset ι, ∀ᶠ q in l, ∃ w, ∀ i ∈ s, Q i q w) : ∃ w : ∀ q, W q, ∀ i, ∀ᶠ q in l, Q i q (w q) := by
  classical
  obtain ⟨f, inj⟩ := exists_injective_nat ι
  let R (q k) := ∃ w, ∀ i, f i < k → Q i q w
  choose w spec using fun q => Nat.findGreatest_spec (P := R q) (Nat.zero_le (κ q)) ⟨Classical.ofNonempty, by simp⟩
  refine ⟨w, fun i => ?_⟩
  filter_upwards [h ((Finset.range (f i + 1)).preimage f inj.injOn), top.eventually_gt_atTop (f i)] with q m k
  exact spec q i (Nat.le_findGreatest (P := R q) k (by simpa [R] using m))

namespace Bimodule
variable (B : Bimodule K F) {Γ : Submodule B.Φᵐᵒᵖ B.U}

def IsEven (Γ : Submodule B.Φᵐᵒᵖ B.U) : Prop := ∀ y : F, Rk (Γ ⊓ (B.x (ev y)).range) ⊥ ≤ .ofReal ‖y‖ * Rk Γ ⊥

variable {B}

theorem IsEven.le (h : B.IsEven Γ) (Z Y : Submodule B.Φᵐᵒᵖ B.U) (y : F) : Rk Z Y ≤ Rk Z (Y ⊔ (B.x (ev y)).range) + (Rk (Z ⊔ Y) Γ + .ofReal ‖y‖ * Rk Γ ⊥) := by
  let R := (B.x (ev y)).range
  refine (Rk.triangle _ (Z ⊓ (Y ⊔ R)) _).trans (add_le_add (Rk.self_inf ..).le (le_trans (b := Rk ((Z ⊔ Y) ⊓ R) ⊥) ?_
    ((Rk.triangle _ (Γ ⊓ R) _).trans (add_le_add (by simpa using Rk.inf_inf (Z ⊔ Y) R Γ R) (h y)))))
  refine (Rk.mono_left (X' := (Z ⊔ Y) ⊓ R ⊔ Y) ?_).trans ((Rk.sup_self ..).trans_le (Rk.anti_right bot_le))
  rw [inf_sup_assoc_of_le _ le_sup_right, sup_comm R]; exact inf_le_inf_right _ le_sup_left

theorem Low.mono {Y r s} (h : B.Low Y r) (p : 0 ≤ s) (l : s ≤ r) : B.Low Y s := h.imp fun _ h A _ Z _ _ a b => (h A Z a b).imp fun _ => le_trans <| by
  rw [ENNReal.ofReal_mul' p, ENNReal.ofReal_mul' (p.trans l)]; gcongr
end Bimodule

variable (𝒰) in
structure Tiles (B : I → Bimodule K F) (Γ : ℚ → ∀ q, Submodule (B q).Φᵐᵒᵖ (B q).U) (A : ℚ → I → Set F) (κ : I → ℝ) (d : ℕ) (v m : ℝ) : Prop where
  pos : 0 < v ∧ 0 < m
  finite (t q) : (A t q).Finite
  top : Tendsto κ 𝒰 atTop
  stable {t : ℚ} : 0 < t → ∀ ε > 0, ∀ᶠ q in 𝒰, Close K ε (κ q * (v * t ^ d + ε)) (A t q) ∅ ∧ 1 - ε ≤ (B q).hull (κ q * (v * t ^ d)) (A t q)
  size (t) : ulim 𝒰 (fun q => Rk (Γ t q) ⊥) ≠ ∞
  even (t q) : (B q).IsEven (Γ t q)
  near {t} : 0 < t → ulim 𝒰 (fun q => Rk (⨆ u ∈ (B q).L, (B q).span (A t q) u) (Γ t q)) = 0
  low {a : ℚ} {r : ℝ} : 0 < a → 0 < r → r < m * a ^ d → 
    ∃ Y : I → Set F, (∀ q, ∀ c ∈ Y q, IsScalar c) ∧ (∀ t > 0, ∀ᶠ q in 𝒰, Y q * A t q ⊆ A (a + t) q) ∧ ∀ᶠ q in 𝒰, (B q).Low (Y q) r

namespace Tiles
variable {B : I → Bimodule K F} {Γ A κ d v m} (h : Tiles 𝒰 B Γ A κ d v m) {t : ℚ} {ε : ℝ}
include h

theorem upper (p : 0 < t) (z : 0 < ε) : ∀ᶠ q in 𝒰, ∀ e : K, ‖e‖ * κ q * v ≤ m → ∀ u ∈ (B q).source e,
    Rk ((B q).span (A t q) u) ⊥ ≤ .ofReal (‖e‖ * κ q * v * t ^ d + ε) := by
  obtain ⟨pv, pm⟩ := h.pos
  obtain ⟨n, big⟩ := ENNReal.exists_nat_gt (h.size t)
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt z (m / v + 1 + n)
  filter_upwards [h.stable p η pη, (tendsto_ultralimit₂ ..).eventually_le_const big, ultralimit_eq_zero_iff.1 (h.near p) _ (ENNReal.ofReal_pos.2 pη),
    h.top.eventually_ge_atTop 0] with q close size near _ e l u mem
  obtain ⟨y, a, b⟩ := (B q).of_close close.1 mem.1 mem.2
  rw [show (B q).span ∅ u = ⊥ by simp [Bimodule.span]] at b
  refine ((h.even t q).le _ ⊥ y).trans ((add_le_add b (add_le_add ((Rk.mono_left (sup_le (le_iSup₂_of_le u mem.1 le_rfl) bot_le)).trans near)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal a) size))).trans ?_)
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul pη.le, ← ENNReal.ofReal_add pη.le (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [(le_div_iff₀ pv).2 l])

theorem eventually_exists [Fintype ι] {t : ι → ℚ} (pt : ∀ i, 0 < t i) {c : ℝ} (lt : c < 1) : ∀ᶠ q in 𝒰, ∃ (N : ℕ) (e : K) (_ : {P : Mx.Packing e (Fin N) // (B q).Fills P}), ‖e‖ = (N : ℝ)⁻¹ ∧
    N * m ∈ Set.Icc (κ q * v) (2 * (κ q * v)) ∧ ∃ u ∈ (B q).source e, ∀ i, .ofReal (c * (m * t i ^ d)) ≤ Rk ((B q).span (A (t i) q) u) ⊥ := by
  obtain ⟨pv, pm⟩ := h.pos
  obtain ⟨η, pη, lη, two, near⟩ : ∃ η > (0 : ℝ), η < 1 ∧ (1 + η) ^ 3 < 2 ∧ c * (1 + η) ^ 3 + η < 1 := ((eventually_lt_nhds one_pos).and
    (((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simp)).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)))).exists_gt
  obtain ⟨s, ps, ratio⟩ : ∃ s > (0 : ℚ), (1 + s : ℝ) ^ d < 1 + η := ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).exists_gt
  obtain ⟨ε, pε, gap⟩ := exists_pos_mul_lt (mul_pos pη pη) (2 * (1 + η) + 4)
  obtain ⟨n, long⟩ := exists_lt_nsmul pε 1
  let T (i) (k : ℕ) := t i * ((1 + s) / s) ^ k
  have pT (i k) : 0 < T i k := by have := pt i; positivity
  have next (i k) : T i k / s + T i k = T i (k + 1) := by simp only [T, pow_succ]; field_simp
  choose Y scalar sub low using fun i k => h.low (a := T i k / s) (r := m / (1 + η) * T i (k + 1) ^ d) (div_pos (pT i k) ps) (by have := pT i (k + 1); positivity) <| by
    have := pT i k
    rw [← next, show T i k / s + T i k = (1 + s) * (T i k / s) by field_simp, Rat.cast_mul, mul_pow, ← mul_assoc]
    gcongr; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; push_cast; gcongr
  filter_upwards [eventually_all.2 fun i => (Set.finite_Iic n).eventually_all.2 fun k _ => have p := pT i k; (sub i k _ p).and <| (low i k).and <|
    (h.stable p ε pε).and (h.upper (ε := ε * (m / 2 * T i k ^ d)) p (by positivity)), h.top.eventually_gt_atTop 0,
    (h.top.atTop_mul_const (show 0 < v * η * (1 + η) ^ 2 by positivity)).eventually_ge_atTop m] with q all pκ big
  let N := ⌈(1 + η) ^ 2 * (κ q * v) / m⌉₊
  have pN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have pw : 0 < κ q * v := by positivity
  have lo : (1 + η) ^ 2 * (κ q * v) ≤ N * m := (div_le_iff₀ pm).1 (Nat.le_ceil _)
  have lo' : κ q * v ≤ N * m := (le_mul_of_one_le_left pw.le (one_le_pow₀ (by linarith))).trans lo
  have hi : N * m ≤ (1 + η) ^ 3 * (κ q * v) := by
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ pm.ne']; linarith
  have hi' : N * m ≤ 2 * (κ q * v) := by grw [hi, two]
  have := NeZero.of_pos pN
  obtain ⟨e, P, rank, full⟩ : ∃ (e : K) (P : Mx.Packing e (Fin N)), ‖e‖ = (N : ℝ)⁻¹ ∧ (B q).Fills P :=
    let ⟨_, P, _, rank, full, _⟩ := Mx.exists_full (k := (B q).k) (ι := Fin N) (0 : K)
    ⟨_, P.map (B q).small, by simpa using rank, full.map _, fun _ _ m => ⟨(B q).smul_mem _ m, (B q).smul_mem _ m⟩⟩
  obtain ⟨u, mem, l⟩ := (B q).exists_independent P full (A := fun i k => A (T i k) q) (Y := (Y · · q)) (Λ := fun i k => κ q * v / N * T i k ^ d) (θ := 1 + η) (η := η) (n := n)
    (fun _ _ => h.finite ..) pN (fun i k => by have := pT i k; positivity) pε (by linarith) (by linarith) (by rw [nsmul_eq_mul] at long; linarith) fun i k le => by
      obtain ⟨a, b, c, up⟩ := all i k le
      have := pT i k; have := pT i (k + 1)
      refine ⟨scalar i k q, next i k ▸ a, c.2.trans_eq (by congr 1; field_simp), b.mono (by positivity) ?_, fun u mem => (up e ?_ u mem).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · rw [← mul_assoc]; gcongr; field_simp; linarith
      · rw [rank]; field_simp; linarith
      · grw [rank, show m / 2 ≤ κ q * v / N by field_simp; linarith]; exact le_of_eq (by ring)
  refine ⟨N, e, ⟨P, full⟩, rank, ⟨lo', hi'⟩, u, mem, fun i => ?_⟩
  specialize l i; simp only [T, pow_zero, mul_one, ← mul_assoc] at l ⊢
  have := pt i
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))) l
  grw [show c ≤ (1 - η) / (1 + η) ^ 3 by rw [le_div_iff₀ (by positivity)]; linarith, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by field_simp; linarith) (by linarith)

theorem exists_vector : ∃ (N : I → ℕ) (e : I → K) (_ : ∀ q, {P : Mx.Packing (e q) (Fin (N q)) // (B q).Fills P}) (u : ∀ q, (B q).source (e q)),
    (∀ᶠ q in 𝒰, ‖e q‖ = (N q : ℝ)⁻¹ ∧ N q * m ∈ Set.Icc (κ q * v) (2 * (κ q * v))) ∧
    ∀ t > (0 : ℚ), .ofReal (m * t ^ d) ≤ ulim 𝒰 fun q => Rk ((B q).span (A t q) (u q)) ⊥ := by
  let W (q) := Σ (N : ℕ) (e : K), {P : Mx.Packing e (Fin N) // (B q).Fills P} × (B q).source e
  have _ (q) : Nonempty (W q) := ⟨1, 1, ⟨⟨1, 1, by simp, by simp, by simp, by simp⟩, by simp [Mx.Packing.Full], by simp⟩, 0⟩
  obtain ⟨w, spec⟩ := exists_diagonal (W := W) (ι := Set.Ioi (0 : ℚ) × Set.Iio (1 : ℚ)) (tendsto_nat_floor_atTop.comp h.top)
    (Q := fun p q w => (‖w.2.1‖ = (w.1 : ℝ)⁻¹ ∧
      w.1 * m ∈ Set.Icc (κ q * v) (2 * (κ q * v))) ∧ .ofReal (p.2.1 * (m * p.1.1 ^ d)) ≤ Rk ((B q).span (A p.1 q) w.2.2.2) ⊥) fun s => by
    obtain ⟨c, lt, big⟩ := (s.eventually_all.2 fun p _ => eventually_ge_nhds (show (p.2.1 : ℝ) < 1 from mod_cast p.2.2)).exists_lt
    refine (h.eventually_exists (t := fun p : s => p.1.1) (·.1.1.2) lt).mono fun q ⟨N, e, P, a, b, u, mem, l⟩ => ⟨⟨N, e, P, u, mem⟩, fun p i => ⟨⟨a, b⟩, le_trans ?_ (l ⟨p, i⟩)⟩⟩
    have : 0 < p.1.1 := p.1.2; have := h.pos.2; gcongr; exact big p i
  refine ⟨(w · |>.1), (w · |>.2.1), (w · |>.2.2.1), (w · |>.2.2.2), (spec (⟨1, by simp⟩, ⟨0, by simp⟩)).mono fun _ => And.left, fun t p => ?_⟩
  exact le_of_tendsto (f := fun c : ℚ => ENNReal.ofReal (c * (m * t ^ d))) (x := 𝓝[<] 1)
    (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))))
    (eventually_nhdsWithin_of_forall fun c l => le_ultralimit ((spec (⟨t, p⟩, ⟨c, l⟩)).mono fun _ => And.right))
end Tiles
end FormsAsCovers.Summit.Robustness.Bridge
