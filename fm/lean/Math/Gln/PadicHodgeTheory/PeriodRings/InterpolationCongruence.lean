import Gln.PadicHodgeTheory.PeriodRings.ExtensionSplitting
import Gln.PadicHodgeTheory.PeriodRings.PolynomialsAtPoints

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "R" => AlgClosureIntegers O K
local notation "C" => CompletedAlgebraicClosure O K
local notation "B" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)
local notation "Q" => PeriodFractionField p O K

theorem deg_spec (e : ℕ) {r n : ℕ} (hn : r ≤ n) (i : ℤ) :
    p ^ r * deg p e r n (i + (p ^ (n - r) : ℕ)) = p ^ r * deg p e r n i + 1 ∧
      i / p ^ (n - r) ≤ p ^ r * deg p e r n i ∧ p ^ r * deg p e r n i ≤ i / p ^ (n - r) + 2 * e := by
  have h0 : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h1 := sub_one_pos (p := p)
  obtain ⟨a, ha, hi, hi', e1⟩ := exists_deg_eq (p := p) e hn i
  obtain ⟨b, hb, hj, hj', e2⟩ := exists_deg_eq (p := p) e hn (i + (p ^ (n - r) : ℕ))
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left] at *
  push_cast at hj hj' e2 ⊢
  obtain rfl : a = b := by
    refine le_antisymm (not_lt.1 fun h => hj' (by omega) ?_) (not_lt.1 fun h => hi' (by omega) ?_)
    · exact dvd_add ((pow_dvd_pow _ h).trans hi) (pow_dvd_pow _ (by omega))
    · exact (dvd_add_left (pow_dvd_pow _ (by omega))).1 ((pow_dvd_pow _ h).trans hj)
  have h2 : (e * p / (p - 1) * p ^ a : ℚ) ≤ 2 * e * p ^ q := by
    gcongr
    · rw [div_le_iff₀ h1]
      nlinarith [(Nat.cast_nonneg e : (0 : ℚ) ≤ e)]
    · linarith
  have h3 : (0 : ℚ) ≤ e * p / (p - 1) * p ^ a := by positivity
  rw [e1, e2, pow_add]
  generalize (e * p / (p - 1) * p ^ a : ℚ) = x at *
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)

local notation "H" => Hin O U
local notation "H∞" => KummerTowerSubgroup U ϖ

theorem coboundary_eq_linearCombination (η : PreTilt R p) (n : ℕ) (b : ℤ →₀ K0 p O K) :
    dX ϖ η n b = Finsupp.linearCombination (K0 p O K) (term ϖ η n) b := by
  rw [Finsupp.linearCombination_apply, dX]
  exact congrArg _ (funext₂ fun i x => (Algebra.smul_def (x : B) (term ϖ η n i)).symm)

theorem dX_add_single_zero (η : PreTilt R p) (n : ℕ) {b : ℤ →₀ K0 p O K} (h : b 0 = 0) (a : K0 p O K) :
    dX ϖ η n (b + .single 0 a) = Finsupp.linearCombination (K0 p O K)
      (fun l => tz ϖ n l * (tz η n l - 1)) b + algebraMap B Q ((a : B) * lg p R C η) := by
  have e (l) (hl : l ∈ b.support) : term ϖ η n l = tz ϖ n l * (tz η n l - 1) :=
    if_neg fun e : l = 0 => Finsupp.mem_support_iff.1 hl (e ▸ h)
  rw [coboundary_eq_linearCombination, map_add (Finsupp.linearCombination (K0 p O K) _), Finsupp.linearCombination_single,
    map_mul (algebraMap B Q), term, if_pos rfl]
  exact congrArg₂ _ (Finset.sum_congr rfl fun l hl => congrArg (fun x : Q => b l • x) (e l hl))
    (Algebra.smul_def (a : B) _)

include hK

theorem IsKummer.pts : Pts (K0 p O K) ϖ E where
  field := isField_K0
  bij := ⟨fun _ => fr_mem_K0, fr_injective.injOn, fun _ => exists_fr_eq_K0⟩
  val x hx h0 := by
    obtain ⟨k, m, u, -, e⟩ := exists_unit_K0 hx h0
    have h1 : ‖theta p R C u‖ = 1 := (norm_theta_le _).antisymm (by
      simpa only [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one] using
        mul_le_of_le_one_right (norm_nonneg (theta p R C u)) (norm_theta_le _ : ‖theta p R C u⁻¹.1‖ ≤ 1))
    have := congrArg (fun x => ‖thetaP p R C (jB p R C x)‖) e
    simp only [map_mul, map_pow, map_natCast, toDeRham_apply_Ainf, thetaP_iota, norm_mul, norm_pow, h1] at this
    have := norm_p_pos p C
    refine ⟨m - k, ?_⟩
    rw [zpow_sub₀ this.ne', zpow_natCast, zpow_natCast, eq_div_iff (by positivity)]
    linarith
  monic := hK.monic
  coeff i := ιb_mem_K0 (hK.coeff i)
  norm := hK.norm
  ker := hK.ker

theorem IsKummer.exists_congruent_coboundary (m L : ℕ) {r n : ℕ} (hn : r ≤ n) {ι : Type} [Fintype ι] {x : ι → B}
    (hx : ∀ i, x i ∈ TeichmullerRootAlgebra (K0 p O K) ϖ n) : ∃ b : ι → ℤ →₀ K0 p O K, (∀ i, b i 0 = 0) ∧
      (∀ i, SupportInDegreeWindow E.natDegree m r n L (b i)) ∧ (0 < m → ∀ c : ι → K0 p O K, ∑ i, c i • b i = 0 →
        ∃ κ : K0 p O K, ∀ j : Fin r, jj j (∑ i, (c i : B) * x i - (κ : B)) ∈ fil p R 1) ∧
      ∀ g ∈ H, ∀ i (c y : B) (a : K0 p O K),
        (∀ j : Fin r, jj j (g • x i - x i + y - (c - (a : B) * lg p R C (kummerCocycle₄ ϖ g))) ∈ fil p R m) →
          Cong ϖ (DD ϖ E m r) r (L + 2 * E.natDegree) ‖y‖ (algebraMap B Q c)
            (dX ϖ (kummerCocycle₄ ϖ g) n (b i + .single 0 a)) := by
  have hp : (0 : ℚ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hs := deg_spec (p := p) E.natDegree hn
  obtain ⟨b, h0, hb, h1, h⟩ := hK.pts.exists_polynomial_eq_const_add_sum_mod (G := GalK K) Q m (L + 2 * E.natDegree) hn
    (mt sharp_eq_zero.2 hK.sharp_ne_zero) (s := fun i => p ^ r * deg p E.natDegree r n i + L)
    (fun i => by rw [(hs i).1, add_right_comm])
    (fun i => add_nonneg ((hs i).2.1.trans' (by positivity)) L.cast_nonneg) (fun i hi => by
      have := (hi.trans (add_le_add_left (hs i).2.2 _))
      rw [add_assoc, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)] at this
      qify
      linarith) hx
  refine ⟨b, h0, fun i l hl => ?_, h1, fun g hg i c y a h2 => ?_⟩
  · obtain ⟨h1, h2⟩ := hb i l hl
    have : (∑ j : Fin r, m * (E.natDegree * p ^ (r - j)) : ℕ) =
        m * E.natDegree * (∑ j ∈ Finset.range r, (p : ℚ)⁻¹ ^ j) * p ^ r := by
      rw [Finset.sum_range, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [pow_sub₀ _ hp.ne' j.2.le]
      ring
    rw [this] at h2
    generalize ∑ j ∈ Finset.range r, (p : ℚ)⁻¹ ^ j = d at *
    constructor <;> field_simp <;> linarith
  obtain ⟨z, y', hy, e⟩ :=
    h g _ (fun _ => smul_K0 hg.2) (smul_eq_kummerCocycle_mul ϖ g) (hK.sharp_kummerCocycle_eq_one_of_mem hg.1) i _ y h2
  refine ⟨z, y', hy, ?_⟩
  simp only [DD, frobenius_symm_iterate, map_prod (ιb p R C), ← Finset.prod_pow, Finset.prod_range]
  rw [← e, dX_add_single_zero _ _ (h0 i), map_sub (algebraMap B Q), sub_sub_eq_add_sub]
  rfl

theorem exists_cong (c : GalK K → B) (m r : ℕ) (L : ℕ)
    (hx : ∀ j < r, ∃ x : DeRhamPeriodRingPlus₂ p R, (∀ g ∈ H∞, deRhamPlusAction p R g x = x) ∧
      ∀ g ∈ H, jB p R C (fr^[j] (c g)) = deRhamPlusAction p R g x - x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀, ∃ b : ℤ →₀ K0 p O K, b 0 = 0 ∧ SupportInDegreeWindow E.natDegree m r n L b ∧ ∀ g ∈ H,
      Cong ϖ (DD ϖ E m r) r (L + 2 * E.natDegree) ε (algebraMap B Q (c g)) (dX ϖ (kummerCocycle₄ ϖ g) n b) := by
  choose x hx hc using fun j : Fin r => hx j j.2
  obtain ⟨n, hn, f, hf, y, hy⟩ := hK.pts.exists_glue (G := GalK K) m r x (fun j l =>
    let ⟨n, f, a, h⟩ := hK.exists_near_fil (hx j) m l
    ⟨n, _, Polynomial.aeval_mem_adjoin_singleton _ _ (p := f), a, h⟩) hε
  refine ⟨n, fun n' hn' => ?_⟩
  obtain ⟨b, h0, hb, -, h⟩ := hK.exists_congruent_coboundary m L (hn.trans hn') fun _ : Unit => hK.pts.mono hn' hf
  refine ⟨b (), h0 _, hb _, fun g hg => ?_⟩
  obtain ⟨z, y', hy', e⟩ := h g hg () (c g) _ 0 fun j => by
    simpa only [ZeroMemClass.coe_zero, zero_mul, sub_zero] using (hy g).2 _ j (hc j g hg)
  exact ⟨z, y', hy'.trans (hy g).1, by rwa [Finsupp.single_zero, add_zero] at e⟩

theorem exists_invariants (m r L : ℕ) (hm : 2 ≤ m) (hr : 0 < r) (hL : L + 2 * E.natDegree ≤ p ^ r)
    (n : ℕ) (hn : r ≤ n) :
    ∃ I : Fin (E.natDegree * r) → (ℤ →₀ K0 p O K), LinearIndependent (K0 p O K) I ∧ ∀ k,
      SupportInDegreeWindow E.natDegree m r n L (I k) ∧ ∀ g ∈ H,
        Cong ϖ (DD ϖ E m r) r (L + 2 * E.natDegree) 0 0 (dX ϖ (kummerCocycle₄ ϖ g) n (I k)) := by
  have he : 0 < E.natDegree := Nat.pos_of_ne_zero fun h =>
    (IsC.norm_p R).ne (by rw [← hK.norm, h, pow_zero])
  obtain ⟨X, hX, h1, h2⟩ := hK.pts.exists_inv (G := GalK K) m hn (⟨0, he⟩, ⟨0, hr⟩) rfl
  generalize ((⟨0, he⟩, ⟨0, hr⟩) : Fin E.natDegree × Fin r) = i0 at h1 h2
  obtain ⟨b, h0, hb, h3, h4⟩ := hK.exists_congruent_coboundary m L hn hX
  refine ⟨(fun i => b i + .single 0 (if i = i0 then 1 else 0)) ∘ finProdFinEquiv.symm,
    (linearIndependent_equiv _).2 (Fintype.linearIndependent_iff.2 fun c hc => ?_),
    fun i => ⟨fun l hl => ?_, fun g hg => ?_⟩⟩
  · have h5 : c i0 = 0 := by simpa [h0] using congrArg (· 0) hc
    obtain ⟨κ, hκ⟩ := h3 (by omega) c (by
      simpa [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, h5] using hc)
    exact h2 c κ h5 hκ
  · refine (Finset.mem_union.1 (Finsupp.support_add hl)).elim (hb _ l) fun h => ?_
    obtain ⟨-, h5, h6⟩ := deg_spec (p := p) E.natDegree hn 0
    have hp : (0 : ℚ) < p ^ r := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have h7 : (2 * 1 * (p : ℚ)⁻¹ ^ 0) ≤ m * E.natDegree * ∑ j ∈ Finset.range r, (p : ℚ)⁻¹ ^ j := by
      gcongr
      · exact_mod_cast hm
      · exact_mod_cast he
      · exact Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.2 hr)
    qify at hL
    rw [((Finsupp.mem_support_single ..).1 h).1, neg_le, le_div_iff₀ hp, lt_sub_comm, div_lt_iff₀ hp]
    rw [Int.cast_zero, zero_div] at h5 h6
    constructor <;> nlinarith [(Nat.cast_nonneg L : (0 : ℚ) ≤ L)]
  · simpa using h4 g hg (finProdFinEquiv.symm i) 0 0 _ fun j => by
      simpa [apply_ite Subtype.val] using
        fil_anti m.le_succ (h1 g _ (fun _ => smul_K0 hg.2) (smul_eq_kummerCocycle_mul ϖ g) (hK.sharp_kummerCocycle_eq_one_of_mem hg.1)
          (finProdFinEquiv.symm i) j)

end PeriodRingTheory
