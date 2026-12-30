import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.LargeSieve.Basic

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement MvPolynomial Filter Finset Real Topology Narrow

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {K b : ℕ}

namespace Sieve

variable (F K b) in
def Duals : Prop :=
  ∀ ex, ∀ᶠ Y : ℝ in atTop, (∃ S : Finset F.Form, (∀ τ, τ ∈ S ↔ τ ∈ F.small K Y) ∧ #S ≤ Y ^ b) ∧
    ∀ x ∈ Set.Icc (b * log Y) Y, ∃ U, IsDual F K ex b Y x U

theorem exists_duals (h : HasDualSums F) (hK : 1 ≤ K) : ∃ b, Duals F K b := by
  obtain ⟨B, -, h⟩ := h K hK
  obtain ⟨b, hb⟩ := exists_nat_ge B
  refine ⟨b, fun ex => ?_⟩
  filter_upwards [h ex, eventually_ge_atTop 1] with Y ⟨fin, card, h⟩ hY
  have le := rpow_le_rpow_of_exponent_le hY hb
  refine ⟨⟨fin.toFinset, by simp, by simpa [Set.ncard_eq_toFinset_card _ fin] using card.trans le⟩, fun x hx => ?_⟩
  obtain ⟨U, h⟩ := h x ⟨(mul_le_mul_of_nonneg_right hb (log_nonneg hY)).trans hx.1, hx.2⟩
  exact ⟨U, h.moments, fun τ hτ ξ hξ => (h.norm τ hτ ξ hξ).trans le, h.poly⟩

theorem eventually_linear_le {β : ℝ} (hβ : 0 < β) (c : ℝ) : ∀ᶠ D in atTop, c * D + 1 ≤ exp (β * D) := by
  filter_upwards [((isLittleO_pow_exp_pos_mul_atTop 1 hβ).const_mul_left (c + 1)).eventuallyLE, eventually_ge_atTop 1] with D h _
  rw [norm_of_nonneg (exp_pos _).le] at h
  linarith [(le_norm_self _).trans h]

variable [IsImaginaryQuadratic k]

variable (k) in
theorem peel (J : ℕ) {l : ℕ} (hl : l ≤ K) : ∃ e : ℕ, ∀ᶠ Z : ℝ in atTop, ∀ a (g : ℝ → Poly k) (x : ℝ),
    (∀ i ∈ Icc 1 K, IsLin J Z (g (i * x)) ∧ ‖eval a (normal (Fr g (range i) fun _ => x))‖ ≤ Z) →
    ∀ i ∈ Icc 1 l, ‖eval a (normal (g (i * x)))‖ ≤ Z ^ e := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨e, ih⟩ := ih (by omega)
    set s := range (l + 1)
    have ne : s.Nonempty := nonempty_range_add_one
    have hs : #s = l + 1 := card_range _
    refine ⟨(e + 3) * K + 2, ?_⟩
    filter_upwards [ih, eventually_ge_atTop 1, eventually_ge_atTop (1 + 2 ^ K : ℝ), eventually_ge_atTop (K * J : ℝ),
      eventually_ge_atTop (∑ P ∈ (partitions s).erase [s], ‖(frCoef s P : ℂ)‖)] with Z ih Z1 Z2 ZJ ZA a g x h i hi
    have ih := ih a g x h
    rcases (mem_Icc.1 hi).2.lt_or_eq with lt | rfl
    · exact (ih i (by grind)).trans (pow_le_pow_right₀ Z1 (by nlinarith))
    have W1 : 1 ≤ Z ^ (e + 3) := one_le_pow₀ Z1
    have comb : IsCombination (fun f => IsLin J Z f ∧ ‖eval a (normal f)‖ ≤ Z ^ (e + 3)) K Z
        (Fr g s (fun _ => x) - C (frCoef s [s] : ℂ) * g ((l + 1 : ℕ) * x)) := by
      refine ⟨_, _, _, fun P => P.map fun c => g (#c * x), ZA, fun P hP => ?_, ?_⟩
      · have part := isPartition (mem_of_mem_erase hP)
        refine ⟨by have := part.length_le; rw [List.length_map]; omega, List.forall_mem_map.2 fun c hc => ?_⟩
        have := (part.two_le ne (ne_of_mem_erase hP)).2 c hc
        have := (part.nonempty c hc).card_pos
        exact ⟨(h _ (mem_Icc.2 (by omega))).1, (ih _ (mem_Icc.2 (by omega))).trans (pow_le_pow_right₀ Z1 (by omega))⟩
      · rw [sum_erase_eq_sub (singleton_mem_partitions ne), Fr_eq_sum]; simp [hs]
    have rest := comb.norm_le (R := (2 * Z ^ (e + 3)) ^ K) (fun B => eval a (normal B)) (by simp) (by simp [normal_C_mul])
      (by positivity) fun ι t f ht hf => le_trans (normal_prod_le (μ := Unit) W1
        (by grw [← mul_assoc, ZJ, ← pow_succ']; exact pow_le_pow_right₀ Z1 (by omega)) ht (fun i hi => (hf i hi).1)
        (fun _ => (aeval a).toLinearMap) (by simp)
        (fun i hi B R hB _ => by simpa using norm_mul_le_of_le (hf i hi).2 (hB ())) ()) (pow_le_pow_right₀ (by linarith) ht)
    have := norm_sub_le_of_le (h (l + 1) (by simpa)).2 rest
    rw [map_sub, map_sub, sub_sub_cancel, normal_C_mul, map_mul, eval_C, norm_mul, mul_pow] at this
    have one : 1 ≤ ‖(frCoef s [s] : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact mod_cast Int.one_le_abs (frCoef_ne_zero (singleton_mem_partitions ne))
    refine ((le_mul_of_one_le_left (norm_nonneg _) one).trans this).trans ?_
    rw [pow_add Z ((e + 3) * K), pow_mul]
    have W1 := one_le_pow₀ (n := K) W1
    generalize (Z ^ (e + 3)) ^ K = W at *
    nlinarith [mul_le_mul_of_nonneg_left Z2 (show 0 ≤ Z * W by positivity)]

variable (P : F.ImaginaryQuadraticCuspFormHypotheses) (hM : HasMeanSquares F) (hK : 1 ≤ K) (hb : Duals F K b)
include P hM hK hb

theorem point (e : ℕ) : ∃ d : ℕ, ∀ᶠ β in 𝓝[>] 0, ∀ᶠ θ in 𝓝[>] 0, ∀ N ex, ∀ᶠ D in atTop, ∀ Y, exp (β * D) = Y →
    ∀ c w, IsFamily F K N ex θ c D w → 4 * K ^ 2 ≤ c → ∀ τ ∈ F.small K Y, ∀ ξ ∈ Set.Icc (D / 10) (K * D / 4 + 1), ∀ f,
    IsDualSum F K ex b Y (Y ^ b) τ ξ f → Likely w (Y ^ e)⁻¹ fun σ => ‖eval (F.seq σ) (normal f)‖ ≤ Y ^ d := by
  obtain ⟨d, peel⟩ := peel k (j₀ K) (le_refl K)
  have K1 : (1 : ℝ) ≤ K := mod_cast hK
  refine ⟨(e + (b * K + 1)) * d, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_mul_le one_pos (10 * K * (b + 1))] with β (hβ : 0 < β) βle
  filter_upwards [(eventually_all_finset (Icc 1 K)).2 fun i hi =>
    narrow_Fr P hM hK (s := range i) (by simpa using (mem_Icc.1 hi).2) hβ] with θ narrow N ex
  have T := tendsto_exp_mul hβ
  filter_upwards [(eventually_all_finset _).2 fun i hi => narrow i hi N, T.eventually (hb ex), eventually_ge_atTop 28,
    T.eventually ((tendsto_pow_atTop (n := e + (b * K + 1)) (by omega)).eventually peel), T.eventually_ge_atTop 1,
    (eventually_all_finset (Icc 1 K)).2 fun i _ => T.eventually_ge_atTop (frSize (range i) * (K * j₀ K) ^ K * 2 * K),
    eventually_linear_le hβ (K / 4)] with D narrow ⟨_, dual⟩ hD peel Y1 big lin Y hY c w hw hc τ hτ ξ hξ f hf
  obtain ⟨x, rfl⟩ : ∃ x, ξ = K * x := ⟨ξ / K, by field_simp⟩
  have D0 : 0 ≤ D := by linarith
  have βD : 0 ≤ β * D := by positivity
  have bβD : 0 ≤ b * (β * D) := by positivity
  have lower : (b + 1) * (β * D) ≤ x := le_of_mul_le_mul_left (a := (K : ℝ)) (by nlinarith [hξ.1]) (by positivity)
  have upper : x ≤ 2 * D / 7 := le_of_mul_le_mul_left (a := (K : ℝ)) (by nlinarith [hξ.2]) (by positivity)
  have Yb : Y ^ b ≤ exp (K * D) := by rw [← hY, ← exp_nat_mul, exp_le_exp]; nlinarith
  rw [log_exp] at dual
  rw [hY] at narrow dual peel Y1 big lin
  obtain ⟨g, rfl, hg⟩ : ∃ g : ℝ → Poly k, g (K * x) = f ∧ ∀ ξ ∈ Set.Icc x (K * x), IsDualSum F K ex b Y (Y ^ b) τ ξ (g ξ) := by
    choose! U hU using dual
    refine ⟨fun ξ => if ξ = K * x then f else Converse.lin (bin k K ex ξ) (U ξ τ ξ), by simp, fun ξ h => ?_⟩
    dsimp only; split_ifs with e
    · rwa [e]
    · exact ⟨Y, ξ, _, hU ξ ⟨by linarith [h.1], by linarith [h.2, hξ.2]⟩, le_rfl, by simp, hτ,
        ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩, rfl⟩
  have hg (i : ℕ) (hi : i ∈ Icc 1 K) := hg (i * x) ⟨le_mul_of_one_le_left (by linarith) (mod_cast (mem_Icc.1 hi).1),
    mul_le_mul_of_nonneg_right (mod_cast (mem_Icc.1 hi).2) (by linarith)⟩
  refine (likely_all (s := Icc 1 K) (ε := (Y ^ e)⁻¹ / K) fun i hi =>
    likely_le (f := fun σ => eval (F.seq σ) (normal (Fr g (range i) fun _ => x))) (T := Y ^ (e + (b * K + 1)))
      (by positivity) ?_).mono (le_of_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel]; field_simp)) fun σ h => ?_
  · refine ((narrow i hi ex b τ (fun _ => x) g (Y ^ b) ⟨one_le_pow₀ Y1, Yb⟩ (fun _ _ => ⟨by linarith, upper⟩)
      fun s hs ne => ?_).mean_le hw hc D0).trans ?_
    · rw [sum_const, nsmul_eq_mul]
      exact hg _ (mem_Icc.2 ⟨ne.card_pos, (card_le_card hs).trans (by simpa using (mem_Icc.1 hi).2)⟩)
    · rw [div_mul_eq_mul_div, pow_add, inv_mul_cancel_left₀ (by positivity), le_div_iff₀ (by positivity), pow_succ]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (big i hi) (by positivity))
  · rw [pow_mul]
    refine peel _ g x (fun i hi => ⟨?_, h i hi⟩) K (by simpa)
    obtain ⟨Y', z, U, h, -, hB, hτ, hz, eq⟩ := hg i hi
    exact ⟨_, _, fun _ hn => (mem_bin.1 hn).2.2, ((h.norm τ hτ _ hz).trans hB).trans (pow_le_pow_right₀ Y1 (by nlinarith)), eq⟩

theorem long_le : ∃ d : ℕ, ∀ᶠ β in 𝓝[>] 0, ∀ᶠ θ in 𝓝[>] 0, ∀ N ex, ∀ᶠ D in atTop,
    ∀ c w, IsFamily F K N ex θ c D w → 4 * K ^ 2 ≤ c → ∀ x ∈ Set.Icc (D / 10) (K * D / 4),
    ∃ p, Likely w (exp (β * D) ^ 2)⁻¹ p ∧ ∀ G ⊆ w.support, (∀ σ ∈ G, p σ) → ∀ u,
      ∑ σ ∈ G, w σ * ‖eval (F.seq σ) (normal (lin (bin k K ex x) u))‖ ≤ exp (β * D) ^ d * len (bin k K ex x) u := by
  obtain ⟨d, point⟩ := point P hM hK hb (b + 5)
  obtain ⟨A, A1, hA⟩ := hM.len_le K
  refine ⟨b + b + d + 1, ?_⟩
  filter_upwards [point, self_mem_nhdsWithin, eventually_mul_le one_pos (10 * (b + 1))] with β point (hβ : 0 < β) βle
  filter_upwards [point, narrow_orthogonal P hM hK hβ] with θ point narrow N ex
  have T := tendsto_exp_mul hβ
  filter_upwards [point N ex, narrow N, T.eventually (hb ex), T.eventually hA, T.eventually_ge_atTop 9, eventually_ge_atTop 0,
    T.eventually_ge_atTop (4 * (K * j₀ K) ^ K * A + 2 * A), eventually_linear_le hβ (K / 4)]
    with D point narrow ⟨⟨S, hS, card⟩, dual⟩ hA Y9 D0 big linear c w hw hc x hx
  rw [log_exp] at dual hA
  generalize exp (β * D) = Y at *
  have Y1 : 1 ≤ Y := by linarith
  have βD : 0 ≤ β * D := by positivity
  have bβD : 0 ≤ b * (β * D) := by positivity
  have lower : (b + 1) * (β * D) ≤ x := by nlinarith [hx.1]
  obtain ⟨U, hU⟩ := dual x ⟨by linarith, by linarith [hx.2]⟩
  have hA := hA ex x (by linarith)
  obtain ⟨M, M0, M1, M2⟩ : ∃ M : ℕ, 0 < M ∧ 8 * Y ^ 2 ≤ M ∧ M ≤ Y ^ 3 :=
    ⟨_, Nat.ceil_pos.2 (by positivity), Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith)⟩
  have grid (j : ℕ) (hj : j ∈ range M) : x + j * (1 / (4 * K) / M) ∈ Set.Icc x (x + 1 / (4 * K)) :=
    ⟨le_add_of_nonneg_right (by positivity), by grw [(mem_range.1 hj).le, mul_div_cancel₀ _ (by positivity)]⟩
  refine ⟨_, (likely_all fun τ hτ => likely_all fun j hj => point Y rfl c w hw hc τ ((hS τ).1 hτ) _
    ⟨hx.1.trans (grid j hj).1, by linarith [(grid j hj).2, hx.2, bin_width_le K]⟩ _
    ⟨Y, x, U, hU, le_rfl, by simp, (hS τ).1 hτ, grid j hj, rfl⟩).mono
    (by grw [card, card_range, M2]; exact le_of_eq (by field_simp; ring)) fun _ => id, fun G hG good u => ?_⟩
  have l0 := len_nonneg (bin k K ex x) u
  have split (σ) (hσ : σ ∈ G) : ‖eval (F.seq σ) (normal (lin (bin k K ex x) u))‖ ≤
      ‖eval (F.seq σ) (normal (lin (bin k K ex x) (perp F S (bin k K ex x) U u)))‖ +
        #S * A * (2 * Y ^ d) * len (bin k K ex x) u := by
    simp only [eval_normal_lin] at good ⊢
    rw [sub_eq_iff_eq_add.1 (eval_perp (S := S) (U := U) (u := u) _ _).symm]
    refine norm_add_le_of_le le_rfl (le_trans (norm_sum_le_of_le _ fun τ _ => norm_sum_le_of_le _ fun n _ => (norm_mul _ _).le)
      (sum_perp_le (by positivity) (fun τ hτ => hA τ ((hS τ).1 hτ)) fun τ hτ n hn => ?_))
    obtain ⟨φ, hφ, e⟩ : ∃ φ : Polynomial ℂ, φ.natDegree ≤ Y ∧
        ∀ ξ : ℝ, eval (F.seq σ - drift) (lin (bin k K ex x) (U τ ξ)) = φ.eval (ξ : ℂ) := by
      choose φ hφ e using hU.poly τ
      refine ⟨∑ n ∈ bin k K ex x, φ n * .C (F.seq σ n - drift n), ?_, fun ξ => by simp [e, Polynomial.eval_finsetSum]⟩
      exact (Nat.le_floor_iff (by linarith)).1 (Polynomial.natDegree_sum_le_of_forall_le _ _ fun n _ =>
        (Polynomial.natDegree_mul_C_le _ _).trans (Nat.le_floor (hφ n)))
    rw [e]
    exact norm_eval_le_of_grid (by positivity) hφ M0 M1 (fun j hj => e _ ▸ good σ hσ τ hτ j hj) _ (deg_mem_of_mem_bin hn)
  refine (sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (split σ hσ) (hw.nonneg σ)).trans
    ((sum_le_sum_of_subset_of_nonneg hG fun σ _ _ => mul_nonneg (hw.nonneg σ) (by positivity)).trans ?_)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hw.total]
  grw [(narrow ex Y x _ le_rfl ⟨by linarith, by linarith [hx.1, hx.2]⟩ (hU.isOrthogonal_perp hS u)).mean_le hw hc D0,
    hU.len_perp_le (by linarith) hS hA, card, rpow_natCast]
  calc _ ≤ (K * j₀ K) ^ K * ((Y ^ b * A * Y ^ b * Y ^ d + Y ^ b * A * Y ^ b * Y ^ d) * len (bin k K ex x) u) * 2 +
        Y ^ b * (Y ^ b * A * (2 * Y ^ d) * len (bin k K ex x) u) := by
        have p (n) := one_le_pow₀ (n := n) Y1
        gcongr _ * ((?_ + ?_) * _) * _ + ?_ * _
        · apply_rules [one_le_mul_of_one_le_of_one_le]
        · exact le_mul_of_one_le_right (by positivity) (p d)
        · exact p b
    _ = Y ^ (b + b + d) * (4 * (K * j₀ K) ^ K * A + 2 * A) * len (bin k K ex x) u := by ring
    _ ≤ _ := by grw [big, pow_succ]

end Sieve

open Sieve in
theorem hasSieves [IsImaginaryQuadratic k] (P : F.ImaginaryQuadraticCuspFormHypotheses) (hM : HasMeanSquares F) (hD : HasDualSums F)
    (hF : HasFamilies F) : HasSieves F := by
  intro K hK η hη
  obtain ⟨b, hb⟩ := exists_duals hD (one_le_two.trans hK)
  obtain ⟨d, long⟩ := long_le P hM (one_le_two.trans hK) hb
  obtain ⟨β, long, βle, (hβ : 0 < β)⟩ := (long.and ((eventually_mul_le hη (10 * d)).and self_mem_nhdsWithin)).exists
  obtain ⟨θ, long, hθ⟩ := (long.and self_mem_nhdsWithin).exists
  filter_upwards [hF K hK θ hθ, eventually_ge_atTop (2 * j₀ K)] with N hF hN odd p hp unr
  obtain ⟨ex, hex, hF⟩ := hF odd p hp unr
  refine ⟨ex, hex, θ, √(j₀ K + 6), fun c hc ε hε => ?_⟩
  have hc' : 1 ≤ max c (4 * K ^ 2) := le_max_of_le_left hc
  filter_upwards [hF _ hc', long N ex, eventually_ge_atTop 2, eventually_linear_le hβ (K ^ 2),
    (tendsto_exp_mul hβ).inv_tendsto_atTop.eventually_le_const hε] with D ⟨w, hw⟩ long D2 linear (small : (exp (β * D))⁻¹ ≤ ε)
  have D0 : 0 ≤ D := by linarith
  have all (i : ℕ) : ∃ p, Likely w (exp (β * D) ^ 2)⁻¹ p ∧ ∀ G ⊆ w.support, (∀ σ ∈ G, p σ) →
      ∀ x : ℝ, x = i / (4 * K) → x ≤ K * D / 4 → ∀ u,
      ∑ σ ∈ G, w σ * ‖eval (F.seq σ) (normal (lin (bin k K ex x) u))‖ ≤ √(j₀ K + 6) * exp (η * x) * len (bin k K ex x) u := by
    simp only [forall_eq]
    have x0 : (0 : ℝ) ≤ i / (4 * K) := by positivity
    generalize (i / (4 * K) : ℝ) = x at *
    by_cases hx : x ∈ Set.Icc (D / 10) (K * D / 4)
    · obtain ⟨p, likely, h⟩ := long _ w hw (le_max_right _ _) x hx
      refine ⟨p, likely, fun G hG good _ u => (h G hG good u).trans (mul_le_mul_of_nonneg_right ?_ (len_nonneg _ _))⟩
      refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (one_le_sqrt.2 (by linarith [one_le_j₀ K])))
      rw [← exp_nat_mul, exp_le_exp]; nlinarith [hx.1]
    · refine ⟨fun _ => True, ⟨0, by simp, by simp; positivity, by simp⟩, fun G hG _ le u => ?_⟩
      refine (sum_le_sum_of_subset_of_nonneg hG fun σ _ _ => mul_nonneg (hw.nonneg σ) (norm_nonneg _)).trans
        ((short_le hw hc' D2 hN (le_of_not_ge fun h => hx ⟨h, le⟩) u).trans (mul_le_mul_of_nonneg_right ?_ (len_nonneg _ _)))
      exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
  choose p likely all using all
  obtain ⟨G, hG, big, good⟩ := (likely_all (s := range (⌊K ^ 2 * D⌋₊ + 1)) fun i _ => likely i).exists_finset hw.nonneg hw.total
  refine ⟨w, isFamily_mono hw (by linarith) (le_max_left _ _) D0, G, hG, le_trans (sub_le_sub_left ?_ _) big, fun i x e le u => ?_⟩
  · grw [card_range, Nat.cast_add_one, Nat.floor_le (by positivity), linear, ← small]
    exact le_of_eq (by field_simp)
  · have hi : i ∈ range (⌊K ^ 2 * D⌋₊ + 1) := mem_range_succ_iff.2 (Nat.le_floor (by
      rw [e, div_le_iff₀ (by positivity)] at le; linarith))
    simpa only [eval_normal_lin, eval_lin, Pi.sub_apply, len] using all i G hG (fun σ hσ => good σ hσ i hi) x e le u

end AutomorphicGLn.Converse
