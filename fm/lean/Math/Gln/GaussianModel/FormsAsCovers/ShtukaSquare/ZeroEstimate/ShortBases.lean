import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.EkedahlSieve
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Function Matrix NumberField Filter Topology
open scoped nonZeroDivisors

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {U N : ℕ} {X ρ : ℝ}

local notation "m" => Fintype.card ι
local notation "e" => Module.finrank ℚ F

theorem natAbs_norm_le {x : 𝓞 F} (h : ∀ σ : F →+* ℂ, ‖σ x‖ ≤ X) : (Algebra.norm ℤ x).natAbs ≤ X ^ e := by
  have := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F))
  rw [← Algebra.coe_norm_int, norm_prod, map_intCast, Complex.norm_intCast] at this
  rw [Nat.cast_natAbs, Int.cast_abs, this, ← AlgHom.card ℚ F ℂ, ← card_univ, ← prod_const]
  gcongr with σ
  exact h σ

theorem norm_wedge_le {t : ι → ι ⊕ Unit → 𝓞 F} {w : ι ⊕ Unit → 𝓞 F} (h : ∀ (σ : F →+* ℂ) j a, ‖σ (t j a)‖ ≤ X) (k : ∀ (σ : F →+* ℂ) a, ‖σ (w a)‖ ≤ X) :
    (Algebra.norm ℤ (wedge t w)).natAbs ≤ ((m + 1).factorial * X ^ (m + 1)) ^ e := natAbs_norm_le fun σ => by
  erw [map_wedge (σ.comp (algebraMap (𝓞 F) F)), wedge_apply]
  refine (det_le (n := ι ⊕ Unit) (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (x := X) ?_).trans (by simp)
  rintro (j | j) a
  exacts [h σ j a, k σ a]

variable (F) in
theorem exists_digits_le : ∃ c > 0, ∀ (σ : F →+* ℂ) {x : Digit F → ℚ} {X : ℝ}, (∀ b, |(x b : ℝ)| ≤ X) → ‖σ (∑ b, x b • integralBasis F b)‖ ≤ c * X := by
  obtain ⟨c, p, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun σ : F →+* ℂ => eventually_ge_atTop (∑ b, ‖σ (integralBasis F b)‖))).exists
  refine ⟨c, p, fun σ x X l => le_trans ?_ (mul_le_mul_of_nonneg_right (h σ) ((abs_nonneg _).trans (l Classical.ofNonempty)))⟩
  rw [map_sum, sum_mul]
  exact norm_sum_le_of_le _ fun b _ => by rw [Rat.smul_def, map_mul, norm_mul, mul_comm]; gcongr; simpa using l b

theorem coe_digits (u : Digit F → Fin U) : (digits u : F) = ∑ b, ((u b : ℕ) : ℚ) • integralBasis F b := by simp [digits, Rat.smul_def]

theorem digits_injective : Injective (digits : _ → 𝓞 F) (α := Digit F → Fin U) := fun u w h => funext fun b => by
  have := congrArg ((RingOfIntegers.basis F).repr · b) h
  simp only [digits, Module.Basis.repr_sum_self] at this
  omega

@[simp] theorem card_digit : Fintype.card (Digit F) = e := (Module.finrank_eq_card_basis (integralBasis F)).symm

variable (F) in
theorem exists_box : ∃ C > (0 : ℝ), ∀ (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {U : ℕ} {X : ℝ}, 0 < U → 0 < X → C * FractionalIdeal.absNorm I.1 * U ^ e ≤ X ^ e → ∀ x : F,
    ∃ π : (Digit F → Fin U) → F, Injective π ∧ ∀ u, π u ∈ I.1 ∧ ∀ σ : F →+* ℂ, ‖σ (π u - x)‖ ≤ X := by
  classical
  obtain ⟨c, c0, hc⟩ := exists_digits_le F
  obtain ⟨V, hV⟩ := ENNReal.exists_nat_gt (mixedEmbedding.minkowskiBound_lt_top F 1).ne
  have V0 : 0 < V := Nat.pos_of_ne_zero (by rintro rfl; simp at hV)
  refine ⟨V * (2 * c) ^ e, by positivity, fun I U X U0 X0 h x => ?_⟩
  have I0 : (0 : ℝ) < FractionalIdeal.absNorm I.1 := mod_cast (FractionalIdeal.absNorm_nonneg _).lt_of_ne' (FractionalIdeal.absNorm_eq_zero_iff.not.2 I.ne_zero)
  obtain ⟨y, mem, ne, small⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F I (f := fun _ => (X / (2 * c * U)).toNNReal) <| calc
    _ = .ofReal (FractionalIdeal.absNorm I.1) * mixedEmbedding.minkowskiBound F 1 := by
      simp only [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis]; simp [mul_assoc]
    _ < .ofReal (FractionalIdeal.absNorm I.1) * V := by gcongr <;> simpa using I0
    _ ≤ .ofReal ((X / (2 * c * U)) ^ e) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul I0.le, div_pow, mul_pow]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 (by linarith))
    _ ≤ _ := by
      rw [mixedEmbedding.convexBodyLT_volume, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ENNReal.ofReal_pow (by positivity), ENNReal.coe_pow]
      exact le_mul_of_one_le_left' (mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)
  let z := (integralBasis F).repr (x / y)
  let o : 𝓞 F := ∑ b, ⌊z b⌋ • RingOfIntegers.basis F b
  refine ⟨fun u => (o + digits u) • y, fun u w h => digits_injective (add_left_cancel (smul_left_injective _ ne h)), fun u => ⟨Submodule.smul_mem _ _ mem, fun σ => ?_⟩⟩
  have : (o + digits u) • y - x = y * ∑ b, (⌊z b⌋ + (u b : ℕ) - z b) • integralBasis F b := by
    simp only [sub_smul, add_smul, sum_sub_distrib, sum_add_distrib, ← coe_digits]
    rw [(integralBasis F).sum_repr, mul_sub, mul_div_cancel₀ _ ne]
    simp [o, Algebra.smul_def]; ring
  have U1 : (1 : ℝ) ≤ U := mod_cast U0
  rw [this, map_mul, norm_mul]
  refine (mul_le_mul (b := X / (2 * c * U)) ((small (.mk σ)).le.trans (Real.coe_toNNReal _ (by positivity)).le) (hc σ (X := 2 * U) fun b => ?_) (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp)
  have a : (⌊z b⌋ : ℝ) ≤ z b := mod_cast Int.floor_le _
  have a' : (z b : ℝ) < ⌊z b⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one (z b)
  have l : ((u b : ℕ) : ℝ) ≤ U := mod_cast (u b).2.le
  push_cast
  exact abs_le.2 ⟨by linarith [(u b : ℕ).cast_nonneg (α := ℝ)], by linarith⟩

def IsShort (T ρ : ℝ) (t : ι → ι ⊕ Unit → 𝓞 F) : Prop := ∀ (σ : F →+* ℂ) j a, ‖σ (t j a) / T - if .inl j = a then 1 else 0‖ ≤ ρ

omit [NumberField F] [Fintype ι] in
theorem IsShort.norm_le {T} {t : ι → ι ⊕ Unit → 𝓞 F} (h : IsShort T ρ t) (T0 : 0 < T) (σ : F →+* ℂ) (j a) : ‖σ (t j a)‖ ≤ (ρ + 1) * T := by
  have := (norm_le_norm_sub_add _ _).trans (add_le_add (h σ j a) (show _ ≤ 1 by split_ifs <;> simp))
  rwa [norm_div, Complex.norm_of_nonneg T0.le, div_le_iff₀ T0] at this

def base {R : Type} [CommRing R] (j : ι) : ι ⊕ Unit → R := Pi.single (.inl j) 1 + Pi.single (.inr ()) 1

theorem wedge_base {R : Type} [CommRing R] (a : ι ⊕ Unit) : wedge (base (R := R)) (Pi.single a 1) = a.elim (fun _ => (-1 : R)) fun _ => 1 := by
  have : wedge (base (R := R) (ι := ι)) (Pi.single (.inr ()) 1) = 1 := by
    rw [wedge_last, ← det_one (n := ι)]; congr 1; ext i j; simp [base, Pi.single_apply, one_apply, eq_comm]
  obtain j | _ := a
  · exact eq_neg_of_add_eq_zero_left ((congrArg _ this.symm).trans ((map_add ..).symm.trans (wedge_self base j)))
  · exact this

omit [NumberField F] in
theorem dvd_wedge {t t' : ι → ι ⊕ Unit → 𝓞 F} {x} (h : ∀ j a, x ∣ t j a - t' j a) (w) : x ∣ wedge t w - wedge t' w := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_wedge, comp_def] at h ⊢
  simp only [h]

variable (F ι) in
theorem exists_bases (N0 : 0 < N) (ρ0 : 0 < ρ) : ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∃ (P : Type) (_ : Fintype P) (t : P → ι → ι ⊕ Unit → 𝓞 F), Injective t ∧
    (T ^ ((m + 1) * e)) ^ m ≤ C * Fintype.card P ∧ (∀ j, (Set.range (t · j)).ncard ≤ T ^ ((m + 1) * e)) ∧
    ∀ p, (∃ w, wedge (t p) w = 1) ∧ (∀ j a, (N : 𝓞 F) ∣ t p j a - base j a) ∧ IsShort T ρ (t p) := by
  classical
  obtain ⟨C, sieve⟩ := exists_sieve F ι
  obtain ⟨c, c0, hc⟩ := exists_digits_le F
  obtain ⟨K, hK⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).eventually_lt_const (show C * 0 < 1 / 2 by norm_num)).exists
  obtain ⟨L, L1, dN, dK⟩ : ∃ L, 1 < L ∧ N ∣ L ∧ K.factorial ∣ L :=
    ⟨2 * (N * K.factorial), by nlinarith [K.factorial_pos], .mul_left (by simp) _, .mul_left (by simp) _⟩
  obtain ⟨A, A1, hA⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (2 * L * c / ρ))).exists
  rw [div_le_iff₀ ρ0] at hA
  have lim := tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (show 0 < A by positivity))
  have lim' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp lim
  let d := (1 + 2 * (m + 1)) * e
  refine ⟨2 * ((2 * A) ^ ((m + 1) * e)) ^ m, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * (1 + L) / ρ), lim.eventually_gt_atTop 1, lim'.eventually_ge_atTop ((ρ + 1) * (2 * A)),
    lim'.eventually_ge_atTop (m + 1).factorial, (((lim'.const_div_atTop d).add_const (1 / (K + 1 : ℝ))).const_mul C).eventually_lt_const
      (u := 1 / 2) (by rwa [zero_add])] with T T0 big U1 Uρ Uf err
  simp only [Function.comp, id] at U1 Uρ Uf err
  have lo := (le_div_iff₀ (by positivity)).1 (Nat.floor_le (show 0 ≤ T / A by positivity))
  have hi := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one (T / A))
  generalize ⌊T / A⌋₊ = U at *
  have U1' : (1 : ℝ) < U := mod_cast U1
  replace hi : T ≤ 2 * A * U := by nlinarith
  rw [div_le_iff₀ ρ0] at big
  let t₀ (j : ι) (a) : 𝓞 F := base j a + L * if .inl j = a then (⌊T / L⌋₊ : 𝓞 F) else 0
  have cong (ω : _ → Fin U) (j a) : (L : 𝓞 F) ∣ tuple t₀ L ω j a - base j a := ⟨_, by simp only [tuple, t₀, add_assoc, ← mul_add, add_sub_cancel_left]; rfl⟩
  have short (ω : _ → Fin U) : IsShort T ρ (tuple t₀ L ω) := fun σ j a => by
    have p : ‖σ (base j a : 𝓞 F)‖ ≤ 1 := by simp only [base, Pi.add_apply, Pi.single_apply]; split_ifs with p q <;> first | cases p.symm.trans q | simp
    have q : ‖if .inl j = a then ((L * ⌊T / L⌋₊ - T : ℝ) : ℂ) else 0‖ ≤ L := by
      have := (le_div_iff₀ (by positivity)).1 (Nat.floor_le (show 0 ≤ T / L by positivity))
      have := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one (T / L))
      split_ifs
      · rw [Complex.norm_real]; exact abs_le.2 ⟨by linarith, by linarith⟩
      · simp
    have r : ‖σ (digits fun b => ω (j, a, b) : 𝓞 F)‖ ≤ c * U := by rw [coe_digits]; exact hc σ fun b => by simp
    rw [← mul_le_mul_iff_left₀ T0, ← Complex.norm_of_nonneg T0.le, ← norm_mul, Complex.norm_of_nonneg T0.le, sub_mul, div_mul_cancel₀ _ (mod_cast T0.ne')]
    refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add_le_of_le (norm_add_le_of_le p q) (norm_mul_le_of_le (Complex.norm_natCast L).le r)).trans (by nlinarith))
    simp only [tuple, t₀]
    split_ifs <;> simp <;> ring
  have half := (sieve (t := t₀) (d := d) U1 dK fun ω => ⟨⟨_, by simpa [wedge_base] using dvd_wedge (cong ω) (Pi.single (.inr ()) 1)⟩, fun a => ⟨fun z => by
    have : (L : 𝓞 F) ∣ 1 := by have := dvd_wedge (cong ω) (Pi.single a 1); rw [z] at this; cases a <;> simpa [wedge_base] using this
    have := Int.isUnit_iff_natAbs_eq.1 ((isUnit_of_dvd_one this).map (Algebra.norm ℤ))
    simp [Algebra.norm_natCast, L1.ne', Module.finrank_pos.ne'] at this, by
    rw [← Nat.cast_le (α := ℝ)]
    refine (norm_wedge_le (X := U ^ 2) (fun σ j a => ((short ω).norm_le T0 σ j a).trans (by nlinarith))
      fun σ b => le_trans (by rw [Pi.single_apply]; split_ifs <;> simp) (one_le_pow₀ U1'.le)).trans ?_
    rw [Nat.cast_pow, pow_mul, pow_add _ 1, pow_one, pow_mul]
    gcongr⟩⟩).trans err.le
  refine ⟨{ω : _ → Fin U // ∃ w, wedge (tuple t₀ L ω) w = 1}, inferInstance, fun ω => tuple t₀ L ω.1, fun p q h => Subtype.ext (funext fun ⟨j, a, b⟩ =>
    congrFun (digits_injective (mul_left_cancel₀ (Nat.cast_ne_zero.2 (by omega)) (add_left_cancel (congrFun₂ h j a)))) b), ?_, fun j => ?_,
    fun p => ⟨p.2, fun j a => (Nat.cast_dvd_cast dN).trans (cong ..), short _⟩⟩
  · have all := card_filter_add_card_filter_not (s := univ) fun ω : _ → Fin U => ∃ w, wedge (tuple t₀ L ω) w = 1
    have size : Fintype.card (ι × (ι ⊕ Unit) × Digit F → Fin U) = (U ^ ((m + 1) * e)) ^ m := by simp [← pow_mul, mul_comm]
    rw [chance, Fintype.expect_eq_sum_div_card, size, div_le_iff₀ (by positivity)] at half
    rw [card_univ, size, ← Nat.cast_inj (R := ℝ), Nat.cast_add] at all
    replace half : (#{ω : _ → Fin U | ¬∃ w, wedge (tuple t₀ L ω) w = 1} : ℝ) ≤ _ := le_trans (by rw [← sum_boole]; exact le_of_eq (by congr!)) half
    calc _ ≤ ((2 * A * U) ^ ((m + 1) * e)) ^ m := by gcongr
      _ ≤ _ := by
        rw [mul_pow, mul_pow _ _ m, mul_assoc, mul_left_comm, Fintype.card_subtype]
        push_cast at all half
        gcongr; linarith
  · let g (u : (ι ⊕ Unit) × Digit F → Fin U) (a : ι ⊕ Unit) : 𝓞 F := t₀ j a + L * digits fun b => u (a, b)
    refine le_trans (Nat.cast_le.2 (le_trans (Set.ncard_le_ncard ?_ (Set.finite_univ.image g)) Set.ncard_image_le)) ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨fun x => p.1 (j, x), trivial, by funext a; simp only [g, tuple]⟩
    simpa using pow_le_pow_left₀ U.cast_nonneg (show U ≤ T by nlinarith) _

end FormsAsCovers.Blur.Zero
