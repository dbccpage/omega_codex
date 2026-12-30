import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Combinations
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.SmallSequenceValues
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.MeanSquare
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Expansion

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement MvPolynomial Filter Finset Real Topology Narrow

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {K N : ℕ} {ex : Finset ℕ} {B Y T ξ β θ D y R : ℝ}
  {τ : F.Form} {f : Poly k} {ι : Type} [LinearOrder ι] {s : Finset ι} {x : ι → ℝ} {g : ℝ → Poly k}

namespace Narrow

omit [NumberField k] in
theorem translate_lin (a : Power k → ℂ) (I u) : translate a (lin I u) = lin I u + C (eval a (lin I u)) := by
  rw [eval_lin]; simp [lin, mul_add, sum_add_distrib]

def frSize (s : Finset ι) : ℝ := max 1 (∑ P ∈ partitions s, ‖(frCoef s P : ℂ)‖)

omit [NumberField k] in
theorem isCombination_Fr {G : Poly k → Prop} (hs : #s ≤ K) (h : ∀ c ⊆ s, c.Nonempty → G (g (∑ i ∈ c, x i))) :
    IsCombination G K (frSize s) (Fr g s x) :=
  ⟨_, partitions s, fun P => frCoef s P, fun P => P.map fun c => g (∑ i ∈ c, x i), le_max_right _ _, fun P hP =>
    have hP := isPartition hP
    ⟨by simpa using hP.length_le.trans hs, List.forall_mem_map.2 fun c hc => h c (hP.subset c hc) (hP.nonempty c hc)⟩,
    by simp only [Fr_eq_sum, map_intCast]⟩

theorem within_Fr {p : Power k → Prop} (hs : #s ≤ K)
    (h : ∀ c ⊆ s, c.Nonempty → Within p (∑ i ∈ c, x i) (1 / (4 * K)) (g (∑ i ∈ c, x i))) :
    Within p (∑ i ∈ s, x i) (1 / 4) (Fr g s x) := by
  have (P : List (Finset ι)) (hP : ∀ c ∈ P, c ⊆ s ∧ c.Nonempty) :
      Within p (P.map fun c => ∑ i ∈ c, x i).sum (P.length * (1 / (4 * K))) (P.map fun c => g (∑ i ∈ c, x i)).prod := by
    induction P with
    | nil => simpa using within_C (p := p) 1
    | cons c P ih =>
      rw [List.forall_mem_cons] at hP
      exact ((h c hP.1.1 hP.1.2).mul (ih hP.2)).mono (le_of_eq (by rw [List.length_cons]; push_cast; ring))
  rw [Fr_eq_sum]
  refine .sum fun P hP => ?_
  have hP := isPartition hP
  rw [← map_intCast (C : ℂ →+* Poly k), ← hP.sum x]
  refine ((this P fun c hc => ⟨hP.subset c hc, hP.nonempty c hc⟩).mono ?_).C_mul _
  grw [hP.length_le, hs, mul_one_div, mul_comm, ← div_div, div_self_le_one]

theorem norm_Fr_le_of_seen {r : ℕ} {a : Power k → ℂ} (h : Seen F K N r β D a) (hr : r < #s) (hs : #s ≤ K) (hD : 0 ≤ D)
    (hβ : 0 ≤ β) (hT : T ≤ exp (K * D)) (hg : ∀ c ⊆ s, c.Nonempty → ∑ i ∈ c, x i ∈ Set.Icc (β * D) (K * D) ∧
      IsDualSum F K ex B (exp (β * D)) T τ (∑ i ∈ c, x i) (g (∑ i ∈ c, x i))) :
    ‖Fr (fun ξ => eval a (g ξ)) s x‖ ≤ K * K.factorial * (2 * K * exp (N * (K * D))) ^ K * (K * exp (-2 * D ^ 2)) := by
  obtain ⟨Z, card, re, h⟩ := h.dual τ
  have K1 : (1 : ℝ) ≤ K := by norm_cast; omega
  have E1 : 1 ≤ exp (N * (K * D)) := one_le_exp (by positivity)
  have E2 : exp (-2 * D ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have B1 : 1 ≤ 2 * K * exp (N * (K * D)) := by nlinarith
  have zero := Fr_eq_zero s x (χ := fun (z : ℂ) (ξ : ℝ) => Complex.exp (-z * ξ)) (by simp)
    (fun z a b => by rw [← Complex.exp_add]; push_cast; ring_nf) Z (by omega)
  have := norm_Fr_sub_le (s := s) (x := x) (g := fun ξ => eval a (g ξ))
    (g' := fun ξ : ℝ => (Z.map fun z => Complex.exp (-z * ξ)).sum) (δ := K * exp (-2 * D ^ 2)) B1 (by positivity) fun c hc ne => by
    obtain ⟨hξ, hg⟩ := hg c hc ne
    generalize ∑ i ∈ c, x i = ξ at *
    have near := h ex B T ξ _ hg hT hξ
    grw [hr.le.trans hs] at near
    have : ‖(Z.map fun z => Complex.exp (-z * ξ)).sum‖ ≤ K * exp (N * (K * D)) := by
      refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (exp (N * (K * D))) ?_).trans ?_)
      · simp only [Multiset.forall_mem_map_iff, Complex.norm_exp, exp_le_exp, Complex.re_mul_ofReal, Complex.neg_re]
        exact fun z hz => mul_le_mul ((neg_le_abs _).trans (re z hz)) hξ.2 (le_trans (by positivity) hξ.1) N.cast_nonneg
      · simp only [Multiset.card_map, nsmul_eq_mul]; gcongr; omega
    exact ⟨by nlinarith [norm_sub_norm_le (eval a (g ξ)) (Z.map fun z => Complex.exp (-z * ξ)).sum], by nlinarith, near⟩
  rw [zero, sub_zero] at this
  grw [this]; gcongr

variable [IsImaginaryQuadratic k]

theorem within_bin (hβ : 0 < β) (K : ℕ) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ D in atTop, ∀ ex x u, ∀ ξ ∈ Set.Icc x (x + 1 / (4 * K : ℝ)),
    β * D ≤ ξ → Within (fun n => exp (θ * D) < below n.1 ∧ below n.1 ∉ ex) ξ (1 / (4 * K)) (lin (bin k K ex x) u) := by
  filter_upwards [eventually_mul_le (half_pos hβ) (2 * j₀ K)] with θ hθ
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.const_mul_atTop hβ).eventually_ge_atTop 1]
    with D D0 (hD : 1 ≤ β * D) ex x u ξ hξ le
  refine within_lin (fun n hn => ?_) u
  obtain ⟨⟨a, b⟩, c, d⟩ := mem_bin.1 hn
  refine ⟨abs_le.2 ⟨by linarith [hξ.2], by linarith [hξ.1]⟩, ?_, c⟩
  have l0 := log_natCast_nonneg (ResidueFieldSize n.1)
  have : log (ResidueFieldSize n.1) ≤ 2 * log (below n.1) := by
    simpa [Real.log_pow] using log_le_log (placeNorm_pos₈ n.1) (Nat.cast_le.2 (norm_le_below_sq n.1))
  have : deg n ≤ j₀ K * (2 * log (below n.1)) := by grw [deg_eq, d, this]
  rw [← lt_log_iff_exp_lt (mod_cast (prime_below _).pos)]
  by_contra! h
  grw [h] at this
  nlinarith [hξ.2, bin_width_le K]

end Narrow

variable [IsImaginaryQuadratic k] (P : F.ImaginaryQuadraticCuspFormHypotheses) (hM : HasMeanSquares F) (hK : 1 ≤ K)
include P hM hK

theorem narrow_orthogonal (hβ : 0 < β) : ∀ᶠ θ in 𝓝[>] 0, ∀ N, ∀ᶠ D in atTop, ∀ ex Y x u, exp (β * D) ≤ Y →
    x ∈ Set.Icc (β * D) (K * D / 3) → IsOrthogonal F K ex Y x u →
    IsNarrowOfSize F K N ex θ D x ((K * j₀ K) ^ K * len (bin k K ex x) u) (lin (bin k K ex x) u) := by
  filter_upwards [seen_small P hM hβ K, within_bin (k := k) hβ K] with θ seen within N
  filter_upwards [seen N, within, eventually_ge_atTop 1, eventually_negligible K 0] with D seen within hD neg ex Y x u hY hx h
  have xK : x ≤ K * D := hx.2.trans (div_le_self (by positivity) (by norm_num))
  have key (u) (h : IsOrthogonal F K ex Y x u) (hu : len (bin k K ex x) u ≤ 1) :
      IsNarrowOfSize F K N ex θ D x (1 * (K * j₀ K * 1) ^ K) (lin (bin k K ex x) u) := by
    have W := (within ex x u x ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩ hx.1).mono (bin_width_le K)
    refine IsCombination.isNarrowOfSize ⟨Unit, univ, 1, fun _ => [lin (bin k K ex x) u], by simp,
      fun _ _ => ⟨hK, List.forall_mem_singleton.2 ⟨x, u, xK, hu, rfl⟩⟩, by simp⟩ hK le_rfl le_rfl hD
      (one_le_exp (by positivity)) hx.2 W fun l r e hr hl m hm one => ?_
    have r1 : (1 : ℝ) ≤ r := mod_cast one
    classical
    rw [translate_lin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      notMem_support_iff.1 fun h => by nlinarith [(abs_le.1 (W m h).1).1], zero_add, coeff_C]
    split_ifs
    · grw [(seen l (e ▸ hr) hl).orthogonal ex Y x u h hY ⟨hx.1, xK⟩ hu, ← e, hr]; simpa using neg
    · simpa using (exp_pos _).le
  have l0 := len_nonneg (bin k K ex x) u
  obtain ⟨-, b, hb, e⟩ := key ((len (bin k K ex x) u : ℂ)⁻¹ • u)
    (fun τ hτ φ hφ => by
      simpa only [mul_sum, mul_zero, Pi.smul_apply, smul_eq_mul, mul_assoc] using
        congrArg ((len (bin k K ex x) u : ℂ)⁻¹ * ·) (h τ hτ φ hφ))
    (by rw [len_smul, norm_inv, Complex.norm_of_nonneg l0]; exact inv_mul_le_one)
  refine ⟨by positivity, b, hb, ?_⟩
  rw [one_mul, mul_one] at e
  rw [mul_comm _ (len _ _), Complex.ofReal_mul, C_mul, mul_assoc, ← e, ← lin_smul]
  refine sum_congr rfl fun n hn => ?_
  by_cases z : len (bin k K ex x) u = 0
  · simp [norm_le_zero_iff.1 (z ▸ norm_le_len u hn)]
  · rw [smul_inv_smul₀ (mod_cast z)]

theorem narrow_Fr (hs : #s ≤ K) (hβ : 0 < β) : ∀ᶠ θ in 𝓝[>] 0, ∀ N, ∀ᶠ D in atTop, ∀ ex B τ (x : ι → ℝ) (g : ℝ → Poly k),
    ∀ T ∈ Set.Icc 1 (exp (K * D)), (∀ i ∈ s, x i ∈ Set.Icc (β * D) (2 * D / 7)) →
    (∀ c ⊆ s, c.Nonempty → IsDualSum F K ex B (exp (β * D)) T τ (∑ i ∈ c, x i) (g (∑ i ∈ c, x i))) →
    IsNarrowOfSize F K N ex θ D (∑ i ∈ s, x i) (frSize s * (K * j₀ K * T) ^ K) (Fr g s x) := by
  filter_upwards [seen_small P hM hβ K, within_bin (k := k) hβ K] with θ seen within N
  filter_upwards [seen N, within, eventually_ge_atTop 6, eventually_negligible
    (∑ J ∈ s.powerset, frSize (s \ J) * (K * j₀ K) ^ K * (K * K.factorial * (2 * K) ^ K * K)) (K * K + K * N * K)]
    with D seen within hD neg ex B τ x g T hT hx hg
  have D0 : 0 ≤ D := by linarith
  have upper (c) (hc : c ⊆ s) : ∑ i ∈ c, x i ≤ #c * (2 * D / 7) := by
    simpa using sum_le_card_nsmul c x _ fun i hi => (hx i (hc hi)).2
  have upper' (c) (hc : c ⊆ s) : ∑ i ∈ c, x i ≤ K * D / 3 := by
    grw [upper c hc, (card_le_card hc).trans hs, mul_div_assoc _ D 3]; gcongr _ * ?_; linarith
  have mem (c : Finset ι) (hc : c ⊆ s) (ne : c.Nonempty) : ∑ i ∈ c, x i ∈ Set.Icc (β * D) (K * D) :=
    have ⟨i, hi⟩ := ne
    ⟨(hx i (hc hi)).1.trans (single_le_sum (fun j hj => le_trans (by positivity) (hx j (hc hj)).1) hi),
      (upper' c hc).trans (div_le_self (by positivity) (by norm_num))⟩
  have comb (t) (ht : t ⊆ s) : IsCombination (IsPrimeSum K ex D T) K (frSize t) (Fr g t x) :=
    isCombination_Fr ((card_le_card ht).trans hs) fun c hc ne =>
      have ⟨Y, z, U, h, _, hB, hτ, hz, e⟩ := hg c (hc.trans ht) ne
      ⟨z, _, hz.1.trans (mem c (hc.trans ht) ne).2, (h.norm τ hτ _ hz).trans hB, e⟩
  have W (t) (ht : t ⊆ s) : Within (fun n => exp (θ * D) < below n.1 ∧ below n.1 ∉ ex) (∑ i ∈ t, x i) (1 / 4) (Fr g t x) :=
    within_Fr ((card_le_card ht).trans hs) fun c hc ne =>
      have ⟨Y, z, U, _, _, _, _, hz, e⟩ := hg c (hc.trans ht) ne
      e ▸ within ex z _ _ hz (mem c (hc.trans ht) ne).1
  refine (comb s Subset.rfl).isNarrowOfSize hK hT.1 (le_max_left _ _) (by linarith) hT.2 (upper' s Subset.rfl) (W s Subset.rfl)
    fun l r e hr hl m hm one => ?_
  have seen := seen l (e ▸ hr) hl
  rw [← e] at seen
  generalize (l.map fun x => shift (F.seq x.1) (x.2 + 1 / 2)).sum = a at *
  have : translate a (Fr g s x) = Fr (fun ξ => g ξ + C (eval a (g ξ))) s x := by
    rw [map_Fr]
    refine Fr_congr fun c hc ne => ?_
    obtain ⟨Y, z, U, -, -, -, -, -, e⟩ := hg c hc ne
    rw [e, translate_lin]
  grw [this, Fr_add, coeff_sum, ← neg, sum_mul, sum_mul]
  refine norm_sum_le_of_le _ fun J hJ => ?_
  have hJ := mem_powerset.1 hJ
  have A0 : 0 ≤ frSize (s \ J) := zero_le_one.trans (le_max_left _ _)
  rw [← map_Fr (fun ξ => eval a (g ξ)) J x C, mul_comm, coeff_C_mul, norm_mul]
  rcases le_or_gt #J r with le | lt
  · have r1 : (1 : ℝ) ≤ r := mod_cast one
    have := upper J hJ
    grw [le] at this
    rw [notMem_support_iff.1 fun h => by nlinarith [(abs_le.1 (W (s \ J) sdiff_subset m h).1).1, sum_sdiff (f := x) hJ],
      norm_zero, mul_zero]
    positivity
  have T0 : 0 ≤ T := zero_le_one.trans hT.1
  grw [norm_Fr_le_of_seen seen lt ((card_le_card hJ).trans hs) D0 hβ.le hT.2
    fun c hc ne => ⟨mem c (hc.trans hJ) ne, hg c (hc.trans hJ) ne⟩, (comb _ sdiff_subset).coeff_le hK hT.1, hT.2,
    show exp ((K * K + K * N * K) * D) = exp (K * D) ^ K * exp (N * (K * D)) ^ K by
      simp only [← exp_nat_mul, ← exp_add]; ring_nf]
  exact le_of_eq (by ring)

end AutomorphicGLn.Converse
