import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PlacesUnderEmbeddings
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql Ol)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DeepElementEmbedding
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem norm_unit (ι : Ql p ≃+* ℂ) (σ : F →+* ℂ) (d : 𝓞 F) (hd : d ∉ (WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃ ι σ).asIdeal) :
    ‖ι.symm (σ (d : F))‖ = 1 :=
  le_antisymm (WeightedShifting.EmbeddingIdealAboveP.norm_emb_le ι σ d) (not_lt.1 fun h => hd (WeightedShifting.EmbeddingIdealAboveP.mem_idealUnderEmbedding.2 h))

theorem norm_le_one_of_val (ι : Ql p ≃+* ℂ) (σ : F →+* ℂ) (x : F)
    (hx : (WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃ ι σ).valuation F x ≤ 1) : ‖ι.symm (σ x)‖ ≤ 1 := by
  obtain ⟨n, d, h⟩ := (WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃ ι σ).exists_primeCompl_mul_eq_of_integer x hx
  have h1 := norm_unit ι σ (d : 𝓞 F) d.2
  have h2 := WeightedShifting.EmbeddingIdealAboveP.norm_emb_le ι σ n
  have e : ι.symm (σ x) * ι.symm (σ ((d : 𝓞 F) : F)) = ι.symm (σ (n : F)) := by
    rw [← map_mul, ← map_mul]; exact congrArg (fun y => ι.symm (σ y)) h
  have e2 := congrArg norm e
  rw [norm_mul, h1, mul_one] at e2
  rw [e2]; exact h2

theorem absNorm_p : Ideal.absNorm (Ideal.span {((p : ℕ) : 𝓞 F)}) = p ^ Module.finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton]
  have e : ((p : ℕ) : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
  rw [e, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp [Int.natAbs_pow]

theorem p_notMem (u : Pl F) : ((p : ℕ) : 𝓞 F) ∉ u.asIdeal ^ (Module.finrank ℚ F + 1) := by
  intro h
  have hle : Ideal.span {((p : ℕ) : 𝓞 F)} ≤ u.asIdeal ^ (Module.finrank ℚ F + 1) :=
    (Ideal.span_singleton_le_iff_mem _).2 h
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [absNorm_p, map_pow] at hd
  have ha : 1 < Ideal.absNorm u.asIdeal := HeightOneSpectrum.one_lt_absNorm u
  have hpp : (p).Prime := Fact.out
  obtain ⟨i, hi, hai⟩ := (Nat.dvd_prime_pow hpp).1 (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) hd)
  rw [hai, ← pow_mul] at hd
  have h3 := (Nat.pow_dvd_pow_iff_le_right hpp.one_lt).1 hd
  have hi1 : 1 ≤ i := by
    rcases i with _ | i
    · rw [pow_zero] at hai; omega
    · omega
  nlinarith

theorem val_p (u : Pl F) : WithZero.exp (-(Module.finrank ℚ F : ℤ)) ≤ u.valuation F ((p : ℕ) : F) := by
  have e : ((p : ℕ) : F) = algebraMap (𝓞 F) F ((p : ℕ) : 𝓞 F) := by simp
  rw [e, HeightOneSpectrum.valuation_of_algebraMap]
  have hn := mt (u.intValuation_le_pow_iff_mem _ _).1 (p_notMem (p := p) u)
  have hne : u.intValuation ((p : ℕ) : 𝓞 F) ≠ 0 := by
    intro h; apply hn; rw [h]; exact zero_le
  rw [← WithZero.exp_log hne] at hn ⊢
  rw [WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hn
  push_cast at hn
  omega

theorem val_le (u : Pl F) (x : F) (m : ℕ) (hx : ‖(x : Fv F u)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ m) :
    u.valuation F x ≤ WithZero.exp (-(m : ℤ)) := by
  have he : (1 : NNReal) < (Ideal.absNorm u.asIdeal : NNReal) := HeightOneSpectrum.one_lt_absNorm_nnreal u
  rw [← (WithZeroMulInt.toNNReal_strictMono he).le_iff_le, ← NNReal.coe_le_coe]
  have h1 := FinitePlace.norm_embedding' (K := F) u x
  rw [FinitePlace.embedding_apply] at h1
  refine le_of_eq_of_le h1.symm (hx.trans (le_of_eq ?_))
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have e : ∀ h, Multiplicative.toAdd (WithZero.unzero (x := WithZero.exp (-(m : ℤ))) h) = -(m : ℤ) := fun h => rfl
  rw [e]
  simp only [SymplecticTransfer.qv]
  push_cast [zpow_neg, zpow_natCast]
  rw [inv_pow]

theorem emb_le (ι : Ql p ≃+* ℂ) (σ : F →+* ℂ) (x : F) (m k : ℕ) (hm : k * Module.finrank ℚ F ≤ m)
    (hx : ‖(x : Fv F (WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃ ι σ))‖ ≤ (SymplecticTransfer.qv (WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃ ι σ))⁻¹ ^ m) :
    ‖ι.symm (σ x)‖ ≤ ‖(p : Ql p)‖ ^ k := by
  set u := WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃ ι σ
  have h1 := val_le u x m hx
  have h2 := val_p (p := p) u
  have hp0 : u.valuation F ((p : ℕ) : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h5 : WithZero.exp (-(m : ℤ)) ≤ WithZero.exp (-(Module.finrank ℚ F : ℤ)) ^ k := by
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp]
    have : ((k * Module.finrank ℚ F : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
    push_cast at this
    simp only [smul_neg, nsmul_eq_mul]
    linarith
  have h3 : u.valuation F (x / ((p : ℕ) : F) ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, div_eq_mul_inv, mul_inv_le_iff₀ (pow_pos (zero_lt_iff.2 hp0) k), one_mul]
    exact h1.trans (h5.trans (pow_le_pow_left₀ zero_le h2 k))
  have h4 := norm_le_one_of_val ι σ _ h3
  rw [map_div₀, map_div₀, map_pow, map_pow, map_natCast, map_natCast, norm_div, norm_pow] at h4
  have hpn : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rwa [div_le_one (pow_pos hpn k)] at h4

section km
variable {E : Type} [Field E] [NumberField E] (w : Pl E) {n : ℕ}
def EntriesCloseToOne (r : ℝ) (g : Matrix (Fin n) (Fin n) (Fv E w)) : Prop := ∀ i j, ‖(g - 1) i j‖ ≤ r
def EntriesNormLeOne₂ (g : Matrix (Fin n) (Fin n) (Fv E w)) : Prop := ∀ i j, ‖g i j‖ ≤ 1

theorem entriesNormLeOne_mul {g h : Matrix (Fin n) (Fin n) (Fv E w)} (hg : EntriesNormLeOne₂ w g) (hh : EntriesNormLeOne₂ w h) : EntriesNormLeOne₂ w (g * h) := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hg i l) (norm_nonneg _) (hh l j)

theorem itg_inv_of_mem_integralGL (g : GL (Fin n) (Fv E w)) (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) : EntriesNormLeOne₂ w (g⁻¹).val := by
  have key : EntriesNormLeOne₂ w g.val ∧ EntriesNormLeOne₂ w (g⁻¹).val := by
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨hx.1, hx.2⟩
    | one => exact ⟨fun i j => by rw [Units.val_one, Matrix.one_apply]; split_ifs <;> simp,
        fun i j => by rw [inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp⟩
    | mul x y _ _ hx hy => exact ⟨by rw [Units.val_mul]; exact entriesNormLeOne_mul w hx.1 hy.1,
        by rw [mul_inv_rev, Units.val_mul]; exact entriesNormLeOne_mul w hy.2 hx.2⟩
    | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
  exact key.2

theorem cl_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) {g h : Matrix (Fin n) (Fin n) (Fv E w)}
    (hg : EntriesCloseToOne w r g) (hh : EntriesCloseToOne w r h) : EntriesCloseToOne w r (g * h) := by
  intro i j
  have e : g * h - 1 = (g - 1) * (h - 1) + (g - 1) + (h - 1) := by noncomm_ring
  rw [e, Matrix.add_apply, Matrix.add_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ?_ (hg i j))) (hh i j))
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun l _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hg i l) (hh l j) (norm_nonneg _) hr0).trans (mul_le_of_le_one_left hr0 hr)

theorem cl_inv {r : ℝ} (hr0 : 0 ≤ r) (g : GL (Fin n) (Fv E w)) (hi : EntriesNormLeOne₂ w (g⁻¹).val) (hg : EntriesCloseToOne w r g.val) :
    EntriesCloseToOne w r (g⁻¹).val := by
  intro i j
  have e : (g⁻¹).val - 1 = -((g⁻¹).val * (g.val - 1)) := by
    rw [Matrix.mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]; abel
  rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun l _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hi i l) (hg l j) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul r))

theorem norm_sub_one_entry_le_of_mem_km {m : ℕ} {g : GL (Fin n) (Fv E w)} (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n m) :
    ∀ i j, ‖(g.val - 1) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := by
  have q1 : (1 : ℝ) ≤ SymplecticTransfer.qv w := by
    have := HeightOneSpectrum.one_lt_absNorm w
    simp only [SymplecticTransfer.qv]; exact_mod_cast this.le
  have hr0 : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (zero_le_one.trans q1)) m
  have hr1 : (SymplecticTransfer.qv w)⁻¹ ^ m ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans q1)) (inv_le_one_of_one_le₀ q1)
  have key : EntriesCloseToOne w ((SymplecticTransfer.qv w)⁻¹ ^ m) g.val ∧ EntriesCloseToOne w ((SymplecticTransfer.qv w)⁻¹ ^ m) (g⁻¹).val := by
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨hx.2, cl_inv w hr0 x (itg_inv_of_mem_integralGL w x hx.1) hx.2⟩
    | one => exact ⟨fun i j => by simpa using hr0, fun i j => by simpa using hr0⟩
    | mul x y _ _ hx hy => exact ⟨by rw [Units.val_mul]; exact cl_mul w hr0 hr1 hx.1 hy.1,
        by rw [mul_inv_rev, Units.val_mul]; exact cl_mul w hr0 hr1 hy.2 hx.2⟩
    | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
  exact key.1
end km

theorem deep_emb (ι : Ql p ≃+* ℂ) {n : ℕ} (γ : GL (Fin n) F) (m k : ℕ) (hm : k * Module.finrank ℚ F ≤ m)
    (h : ∀ u ∈ UnitaryTraceFormula.ovP F p, ArithmeticGroupCohomology.localComponentGL u (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u n m) (σ : F →+* ℂ) (a b : Fin n) :
    ‖ι.symm (σ (γ.val a b)) - (1 : Matrix (Fin n) (Fin n) (Ql p)) a b‖ ≤ ‖(p : Ql p)‖ ^ k := by
  set u := WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃ ι σ
  have hk := norm_sub_one_entry_le_of_mem_km u (h u (WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding_mem_placesOver ι σ)) a b
  have hx : ‖((γ.val a b - (1 : Matrix (Fin n) (Fin n) F) a b : F) : Fv F u)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ m := by
    refine le_of_eq_of_le ?_ hk
    congr 1
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    have e : (ArithmeticGroupCohomology.localComponentGL u (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ)).val a b = ((γ.val a b : F) : Fv F u) := rfl
    rw [e]
    split_ifs
    · rw [← FinitePlace.embedding_apply, ← FinitePlace.embedding_apply, map_sub, map_one]
    · simp
  have := emb_le ι σ _ m k hm hx
  rw [map_sub, map_sub] at this
  convert this using 3
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end DeepElementEmbedding
end WeightedShifting
end
end
section
open scoped Classical
open AutomorphyLiftingStatement (Ql Ol)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace NearIdentityValueClosure
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [One Γ]
def Good (p : ℕ) [Fact p.Prime] (D : ℕ → Γ → Prop) (f : Γ → Ql p) : Prop :=
  ∃ (c : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ k γ, D (c + k) γ → ‖f γ - f 1‖ ≤ B * ‖(p : Ql p)‖ ^ k

theorem rho_nonneg : 0 ≤ ‖(p : Ql p)‖ := norm_nonneg _
theorem rho_lt : ‖(p : Ql p)‖ < 1 := WeightedShifting.EmbeddingIdealAboveP.norm_p_lt

theorem shift {D : ℕ → Γ → Prop} {f : Γ → Ql p} {c₁ c : ℕ} {B : ℝ} (hB : 0 ≤ B) (hc : c₁ ≤ c)
    (hf : ∀ k γ, D (c₁ + k) γ → ‖f γ - f 1‖ ≤ B * ‖(p : Ql p)‖ ^ k) :
    ∀ k γ, D (c + k) γ → ‖f γ - f 1‖ ≤ B * ‖(p : Ql p)‖ ^ k := by
  intro k γ hγ
  have e : c + k = c₁ + (c - c₁ + k) := by omega
  rw [e] at hγ
  refine (hf _ γ hγ).trans (mul_le_mul_of_nonneg_left ?_ hB)
  exact pow_le_pow_of_le_one rho_nonneg rho_lt.le (by omega)

theorem good_const (D : ℕ → Γ → Prop) (a : Ql p) : Good p D (fun _ => a) :=
  ⟨0, 0, le_refl _, fun k γ _ => by simp⟩

theorem good_add {D : ℕ → Γ → Prop} {f g : Γ → Ql p} (hf : Good p D f) (hg : Good p D g) :
    Good p D (fun γ => f γ + g γ) := by
  obtain ⟨c₁, B₁, h₁, hf⟩ := hf
  obtain ⟨c₂, B₂, h₂, hg⟩ := hg
  refine ⟨max c₁ c₂, B₁ + B₂, add_nonneg h₁ h₂, fun k γ hγ => ?_⟩
  have a1 := shift h₁ (le_max_left _ _) hf k γ hγ
  have a2 := shift h₂ (le_max_right _ _) hg k γ hγ
  have e : f γ + g γ - (f 1 + g 1) = (f γ - f 1) + (g γ - g 1) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add a1 a2)

theorem norm_le_of {D : ℕ → Γ → Prop} {f : Γ → Ql p} {c : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k γ, D (c + k) γ → ‖f γ - f 1‖ ≤ B * ‖(p : Ql p)‖ ^ k) (k : ℕ) (γ : Γ) (hγ : D (c + k) γ) :
    ‖f γ‖ ≤ ‖f 1‖ + B := by
  have h1 := hf k γ hγ
  have h2 : B * ‖(p : Ql p)‖ ^ k ≤ B := mul_le_of_le_one_right hB (pow_le_one₀ rho_nonneg rho_lt.le)
  calc ‖f γ‖ = ‖f 1 + (f γ - f 1)‖ := by ring_nf
    _ ≤ ‖f 1‖ + ‖f γ - f 1‖ := norm_add_le _ _
    _ ≤ ‖f 1‖ + B := by linarith

theorem good_mul {D : ℕ → Γ → Prop} {f g : Γ → Ql p} (hf : Good p D f) (hg : Good p D g) :
    Good p D (fun γ => f γ * g γ) := by
  obtain ⟨c₁, B₁, h₁, hf⟩ := hf
  obtain ⟨c₂, B₂, h₂, hg⟩ := hg
  refine ⟨max c₁ c₂, B₁ * (‖g 1‖ + B₂) + ‖f 1‖ * B₂,
    add_nonneg (mul_nonneg h₁ (add_nonneg (norm_nonneg _) h₂)) (mul_nonneg (norm_nonneg _) h₂), fun k γ hγ => ?_⟩
  have a1 := shift h₁ (le_max_left _ _) hf k γ hγ
  have hg' := shift (c := max c₁ c₂) h₂ (le_max_right _ _) hg
  have a2 := hg' k γ hγ
  have a3 := norm_le_of h₂ hg' k γ hγ
  have e : f γ * g γ - f 1 * g 1 = (f γ - f 1) * g γ + f 1 * (g γ - g 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have r0 : 0 ≤ ‖(p : Ql p)‖ ^ k := pow_nonneg rho_nonneg k
  have b1 : ‖f γ - f 1‖ * ‖g γ‖ ≤ B₁ * ‖(p : Ql p)‖ ^ k * (‖g 1‖ + B₂) :=
    mul_le_mul a1 a3 (norm_nonneg _) (mul_nonneg h₁ r0)
  have b2 : ‖f 1‖ * ‖g γ - g 1‖ ≤ ‖f 1‖ * (B₂ * ‖(p : Ql p)‖ ^ k) := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
  nlinarith

theorem good_sum {κ : Type} (s : Finset κ) {D : ℕ → Γ → Prop} {f : κ → Γ → Ql p}
    (hf : ∀ i ∈ s, Good p D (f i)) : Good p D (fun γ => ∑ i ∈ s, f i γ) := by
  induction s using Finset.induction_on with
  | empty => simpa using good_const (p := p) D 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact good_add (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem good_prod {κ : Type} (s : Finset κ) {D : ℕ → Γ → Prop} {f : κ → Γ → Ql p}
    (hf : ∀ i ∈ s, Good p D (f i)) : Good p D (fun γ => ∏ i ∈ s, f i γ) := by
  induction s using Finset.induction_on with
  | empty => simpa using good_const (p := p) D 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact good_mul (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem good_pow {D : ℕ → Γ → Prop} {f : Γ → Ql p} (hf : Good p D f) (N : ℕ) :
    Good p D (fun γ => f γ ^ N) := by
  have := good_prod (Finset.range N) (f := fun _ => f) (fun _ _ => hf)
  simpa using this

theorem good_inv {D : ℕ → Γ → Prop} {f : Γ → Ql p} (hf : Good p D f) (h1 : f 1 ≠ 0) :
    Good p D (fun γ => (f γ)⁻¹) := by
  obtain ⟨c₁, B₁, h₁, hf⟩ := hf
  have ha : 0 < ‖f 1‖ := norm_pos_iff.2 h1
  obtain ⟨c₀, hc₀⟩ := exists_pow_lt_of_lt_one (div_pos ha (by linarith : (0:ℝ) < 2 * (B₁ + 1))) (rho_lt (p := p))
  refine ⟨c₁ + c₀, 2 * B₁ / ‖f 1‖ ^ 2, by positivity, fun k γ hγ => ?_⟩
  have e : c₁ + c₀ + k = c₁ + (c₀ + k) := by omega
  rw [e] at hγ
  have b1 := hf _ γ hγ
  rw [pow_add] at b1
  have r0 : 0 ≤ ‖(p : Ql p)‖ ^ k := pow_nonneg rho_nonneg k
  have r1 : 0 ≤ ‖(p : Ql p)‖ ^ c₀ := pow_nonneg rho_nonneg _
  have rc1 : ‖(p : Ql p)‖ ^ c₀ ≤ 1 := pow_le_one₀ rho_nonneg rho_lt.le
  have rk1 : ‖(p : Ql p)‖ ^ k ≤ 1 := pow_le_one₀ rho_nonneg rho_lt.le
  have hc : B₁ * ‖(p : Ql p)‖ ^ c₀ ≤ ‖f 1‖ / 2 := by
    have h2 : (B₁ + 1) * ‖(p : Ql p)‖ ^ c₀ < (B₁ + 1) * (‖f 1‖ / (2 * (B₁ + 1))) :=
      mul_lt_mul_of_pos_left hc₀ (by linarith)
    have h3 : (B₁ + 1) * (‖f 1‖ / (2 * (B₁ + 1))) = ‖f 1‖ / 2 := by field_simp
    nlinarith
  have d1 : ‖f γ - f 1‖ ≤ ‖f 1‖ / 2 := by
    refine b1.trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc r0).trans (mul_le_of_le_one_right (by positivity) rk1)
  have d2 : ‖f γ - f 1‖ ≤ B₁ * ‖(p : Ql p)‖ ^ k := by
    refine b1.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h₁ rc1) r0
  have d3 : ‖f 1‖ / 2 ≤ ‖f γ‖ := by
    have := norm_sub_norm_le (f 1) (f γ)
    rw [norm_sub_rev] at this
    linarith
  have hfγ : f γ ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [inv_sub_inv hfγ h1, norm_div, norm_mul, norm_sub_rev, div_le_iff₀ (by positivity)]
  have e3 : 2 * B₁ / ‖f 1‖ ^ 2 * ‖(p : Ql p)‖ ^ k * (‖f 1‖ / 2 * ‖f 1‖) = B₁ * ‖(p : Ql p)‖ ^ k := by
    field_simp
  calc ‖f γ - f 1‖ ≤ B₁ * ‖(p : Ql p)‖ ^ k := d2
    _ = 2 * B₁ / ‖f 1‖ ^ 2 * ‖(p : Ql p)‖ ^ k * (‖f 1‖ / 2 * ‖f 1‖) := e3.symm
    _ ≤ 2 * B₁ / ‖f 1‖ ^ 2 * ‖(p : Ql p)‖ ^ k * (‖f γ‖ * ‖f 1‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right d3 ha.le

end NearIdentityValueClosure
end WeightedShifting
end
end
