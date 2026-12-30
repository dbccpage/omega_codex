import Gln.ZilberPink.SiegelEffective.ThetaDerivatives.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P
open SiegelZilberPink Matrix Complex
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g : ℕ}

theorem IsLargeLevel.pos {M : ℕ} (h : IsLargeLevel g M) : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) h.1
theorem IsLargeLevel.two {M : ℕ} (h : IsLargeLevel g M) : 2 ∣ M := dvd_trans ⟨2, rfl⟩ h.2

theorem four (mom : GaussianMomentCalculus) (cmb : CongruenceCharacterExpansion) (qrt : ThetaQuarticRelation) {M : ℕ} (hM : IsLargeLevel g M) (c : LevelCharacteristic g M) :
    ∃ z : (LevelCharacteristic g M × LevelCharacteristic g M × LevelCharacteristic g M) × (Fin 4 → LevelCharacteristic g M) → ℂ, ∀ v ∈ HS g, ∀ s t : ComplexVec g,
      WeightedThetaChar M c (ez s) v * WeightedThetaHalfLevel M 0 0 (ez t) v * WeightedThetaHalfLevel M 0 (fun i => c i) 1 v * T0 M v =
      ∑ d, z d * (WeightedThetaChar M (d.2 0) (ez ((1 / 2 : ℂ) • (s + t))) v * WeightedThetaChar M (d.2 1) (ez ((1 / 2 : ℂ) • (s + t))) v *
        (WeightedThetaChar M (d.2 2) (ez ((1 / 2 : ℂ) • (s - t))) v * WeightedThetaChar M (d.2 3) (ez ((1 / 2 : ℂ) • (s - t))) v)) := by
  obtain ⟨z0, p0, h0⟩ := cmb g M 0 0 hM.pos hM.two
  obtain ⟨z1, p1, h1⟩ := cmb g M 0 (fun i => c i) hM.pos hM.two
  have : ∀ a : LevelCharacteristic g M × LevelCharacteristic g M × LevelCharacteristic g M, ∃ Z : (Fin 4 → LevelCharacteristic g M) → ℂ, ∀ v ∈ HS g, ∀ s t : ComplexVec g,
      WeightedThetaChar M c (ez s) v * (z0 a.1 * WeightedThetaChar M a.1 (ez t) v) * (z1 a.2.1 * WeightedThetaChar M a.2.1 1 v) * (z0 a.2.2 * WeightedThetaChar M a.2.2 1 v) =
      ∑ d, Z d * (WeightedThetaChar M (d 0) (ez ((1 / 2 : ℂ) • (s + t))) v * WeightedThetaChar M (d 1) (ez ((1 / 2 : ℂ) • (s + t))) v *
        (WeightedThetaChar M (d 2) (ez ((1 / 2 : ℂ) • (s - t))) v * WeightedThetaChar M (d 3) (ez ((1 / 2 : ℂ) • (s - t))) v)) := by
    rintro ⟨a, b, e⟩
    by_cases h : z0 a * z1 b * z0 e = 0
    · refine ⟨0, fun v _ s t => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination WeightedThetaChar M c (ez s) v * WeightedThetaChar M a (ez t) v * WeightedThetaChar M b 1 v * WeightedThetaChar M e 1 v * h
    · simp only [mul_eq_zero, not_or] at h
      obtain ⟨Z, hZ⟩ := qrt g M ![c, a, b, e] hM.pos hM.two fun i => by
        have k1 := p0 a h.1.1 i
        have k2 := p1 b h.1.2 i
        have k3 := p0 e h.2 i
        simp only [Fin.sum_univ_four, Pi.zero_apply] at k1 k3 ⊢
        show 2 ∣ (c i : ℕ) + a i + b i + e i
        omega
      refine ⟨fun d => z0 a * z1 b * z0 e * Z d, fun v hv s t => ?_⟩
      have k : WeightedThetaChar M c (ez s) v * WeightedThetaChar M a (ez t) v * WeightedThetaChar M b 1 v * WeightedThetaChar M e 1 v = _ := hZ v hv s t
      simp only [mul_assoc (z0 a * z1 b * z0 e), ← Finset.mul_sum]
      rw [← k]; ring
  choose Z hZ using this
  refine ⟨fun d => Z d.1 d.2, fun v hv s t => ?_⟩
  rw [Fintype.sum_prod_type, T0, h0 _ (isExpGrowthTestFunction_ez mom t) v hv, h1 _ (t_one mom) v hv, h0 _ (t_one mom) v hv]
  simp only [← hZ _ v hv s t, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (M : ℕ)
def yw (w : ComplexVec g) (v : SymmetricCoordinateSpace g) (u : ComplexVec g) : ℂ := u ⬝ᵥ (BB M v)⁻¹ *ᵥ w
def hw (w : ComplexVec g) (v : SymmetricCoordinateSpace g) : ℂ := w ⬝ᵥ hh M v *ᵥ w
def ej (μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ) (w : ComplexVec g) (v : SymmetricCoordinateSpace g) : ℕ → ℂ → ℂ := ga (hw M w v) (T0 M v) fun k x =>
  μ (fun u => (u ⬝ᵥ (BB M v)⁻¹ *ᵥ w) ^ k * exp (u ⬝ᵥ x • (BB M v)⁻¹ *ᵥ w)) v
def HermiteJetPolynomial (w : ComplexVec g) (v : SymmetricCoordinateSpace g) : ℕ → ComplexVec g → ℂ
  | 0 => 1
  | 1 => yw M w v
  | 2 => fun u => yw M w v u ^ 2 - hw M w v * 1
  | 3 => fun u => yw M w v u ^ 3 - 3 * hw M w v * yw M w v u
  | _ + 4 => fun u => yw M w v u ^ 4 - 6 * hw M w v * yw M w v u ^ 2 + 3 * hw M w v ^ 2 * 1
variable {M}
theorem isExpGrowthTestFunction_hermiteJetPolynomial (mom : GaussianMomentCalculus) (w : ComplexVec g) (v : SymmetricCoordinateSpace g) : ∀ k, IsExpGrowthTestFunction (HermiteJetPolynomial M w v k)
  | 0 => t_one mom
  | 1 => t_dot mom _
  | 2 => t_sub mom (t_pow mom (t_dot mom _) 2) (t_const mom _)
  | 3 => t_sub mom (t_pow mom (t_dot mom _) 3) (t_mul mom (t_const mom _) (t_dot mom _))
  | _ + 4 => t_add mom (t_sub mom (t_pow mom (t_dot mom _) 4) (t_mul mom (t_const mom _) (t_pow mom (t_dot mom _) 2)))
      (t_const mom _)

theorem jet_apply_zero_eq_moment_div (mom : GaussianMomentCalculus) {μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ} (hμ : IsHeatFunctional μ) (w : ComplexVec g) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) (k : ℕ)
    (hk : k < 5) : ej M μ w v k 0 = μ (HermiteJetPolynomial M w v k) v / T0 M v := by
  have y : IsExpGrowthTestFunction (yw M w v) := t_dot mom _
  have c := fun z => t_const (g := g) mom z
  have o : μ (fun _ => 1) v = μ 1 v := rfl
  interval_cases k
  · simp [ej, ga, HermiteJetPolynomial, o]
  · simp only [ej, ga, HermiteJetPolynomial]; simp; rfl
  · simp only [HermiteJetPolynomial]
    rw [hμ.sub' mom hv (t_pow mom y 2) (c _), hμ.const_mul₄]
    simp only [ej, ga, yw]; simp [sub_eq_add_neg]
  · simp only [HermiteJetPolynomial]
    rw [hμ.sub' mom hv (t_pow mom y 3) (t_mul mom (c _) y), hμ.const_mul₄]
    simp only [ej, ga]; simp [sub_eq_add_neg]; rfl
  · simp only [HermiteJetPolynomial]
    rw [hμ.add' hv (t_sub mom (t_pow mom y 4) (t_mul mom (c _) (t_pow mom y 2))) (c _),
      hμ.sub' mom hv (t_pow mom y 4) (t_mul mom (c _) (t_pow mom y 2)), hμ.const_mul₄, hμ.const_mul₄]
    simp only [ej, ga, yw]; simp [sub_eq_add_neg]

theorem yw_eq_sum_mul_ut (w : ComplexVec g) (v : SymmetricCoordinateSpace g) (u : ComplexVec g) : yw M w v u = ∑ i, w i * ut M v i u := by
  rw [yw, dotProduct_mulVec, dotProduct_comm]; rfl

theorem T0_ne (es : ThetaQuotientEstimate) (hM : IsLargeLevel g M) {v : SymmetricCoordinateSpace g} (hv : v ∈ SiegelReducedSet g) (c : SymplecticIndex g → ℕ) : WeightedThetaHalfLevel M 0 c 1 v ≠ 0 := by
  simpa [ee] using ((es g M hM).2.2 v hv).1 none none c

theorem weightedThetaHalfLevel_hermiteJetPolynomial_two (mom : GaussianMomentCalculus) (es : ThetaQuotientEstimate) (hM : IsLargeLevel g M) (w : ComplexVec g) {v : SymmetricCoordinateSpace g} (hv : v ∈ SiegelReducedSet g) :
    WeightedThetaHalfLevel M 0 0 (HermiteJetPolynomial M w v 2) v = 0 := by
  have hH := mem_HS_of_mem_Rd mom hv
  have f := f_Th mom hM 0 0
  have h0 : T0 M v ≠ 0 := T0_ne es hM hv 0
  set W := (BB M v)⁻¹ *ᵥ w with hW
  have e1 : (fun u => yw M w v u ^ 2) = fun u : ComplexVec g => ∑ p : Fin g × Fin g, W p.1 * W p.2 * (u p.1 * u p.2) := by
    funext u
    rw [yw, ← hW, sq, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : hw M w v = W ⬝ᵥ mm M v *ᵥ W := by
    rw [hw, hh, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  simp only [HermiteJetPolynomial]
  rw [f.sub' mom hH (t_pow mom (show IsExpGrowthTestFunction (yw M w v) from t_dot mom _) 2) (t_const mom _), f.const_mul₄, e1,
    f.sum mom hH _ (fun p : Fin g × Fin g => W p.1 * W p.2) fun p => t_mul mom (t_co mom p.1) (t_co mom p.2), e2, sub_eq_zero, Fintype.sum_prod_type]
  show _ = _ * T0 M v
  simp only [dotProduct, mulVec, mm, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp

theorem pl_weightedThetaChar_hermiteJetPolynomial_div (mom : GaussianMomentCalculus) (cmb : CongruenceCharacterExpansion) (qrt : ThetaQuarticRelation) (es : ThetaQuotientEstimate) (hM : IsLargeLevel g M) (w : ComplexVec g) (c : LevelCharacteristic g M) (k : ℕ) (hk : k < 5) :
    IsPolynomialOnReducedSet (ph M) 90 fun v => WeightedThetaChar M c (HermiteJetPolynomial M w v k) v / T0 M v := by
  let a : LevelCharacteristic g M → ℕ → SymmetricCoordinateSpace g → ℂ := fun c k v => ej M (WeightedThetaChar M c) w v k 0
  have ea : ∀ c k, k < 5 → ∀ v ∈ SiegelReducedSet g, a c k v = WeightedThetaChar M c (HermiteJetPolynomial M w v k) v / T0 M v := fun c k hk v hv =>
    jet_apply_zero_eq_moment_div mom (isHeatFunctional_weightedThetaChar mom M c) w (mem_HS_of_mem_Rd mom hv) k hk
  have a0 : ∀ c, IsPolynomialOnReducedSet (ph M) 1 (a c 0) := fun c => (IsPolynomialOnReducedSet.var (φ := ph M) (Sum.inl c)).congr fun v hv => ea c 0 (by norm_num) v hv
  have a1 : ∀ c, IsPolynomialOnReducedSet (ph M) 1 (a c 1) := fun c =>
    (IsPolynomialOnReducedSet.sum Finset.univ fun i => (IsPolynomialOnReducedSet.var (φ := ph M) (.inr (.inl (c, i)))).const_mul₃ (w i)).congr fun v hv => by
      rw [ea c 1 (by norm_num) v hv, HermiteJetPolynomial, funext (yw_eq_sum_mul_ut w v), (isHeatFunctional_weightedThetaChar mom M c).sum mom (mem_HS_of_mem_Rd mom hv) _ _ (isExpGrowthTestFunction_ut mom M v),
        Finset.sum_div]
      simp only [ph, mul_div_assoc]
  have K : ∀ c, ∃ z : (LevelCharacteristic g M × LevelCharacteristic g M × LevelCharacteristic g M) × (Fin 4 → LevelCharacteristic g M) → ℂ, ∀ v ∈ SiegelReducedSet g,
      let G := fun (d : _ × (Fin 4 → LevelCharacteristic g M)) k => pr (ej M (WeightedThetaChar M (d.2 0)) w v) (ej M (WeightedThetaChar M (d.2 1)) w v) k 0
      let G' := fun (d : _ × (Fin 4 → LevelCharacteristic g M)) k => pr (ej M (WeightedThetaChar M (d.2 2)) w v) (ej M (WeightedThetaChar M (d.2 3)) w v) k 0
      let r := ph M (.inr (.inr ((none, none), c))) v
      a c 2 v = (∑ d, z d * (G d 1 * G' d 1)) * r ∧ a c 3 v = (∑ d, z d * (1 / 2 * (G d 2 * G' d 1 + G d 1 * G' d 2))) * r ∧
        a c 4 v = (∑ d, z d * (1 / 4 * (G d 3 * G' d 1 + 2 * (G d 2 * G' d 2) + G d 1 * G' d 3))) * r := by
    intro c
    obtain ⟨z, hz⟩ := four mom cmb qrt hM c
    refine ⟨z, fun v hv => ?_⟩
    have hH := mem_HS_of_mem_Rd mom hv
    have h0 : T0 M v ≠ 0 := T0_ne es hM hv 0
    have h1 := T0_ne es hM hv fun i => c i
    have ch : ∀ {μ}, IsHeatFunctional μ → IsDerivativeChain (ej M μ w v) 4 := fun f => IsDerivativeChain.ga _ _ fun k x => f.gen _ k v hH x
    have cT := fun c => ch (isHeatFunctional_weightedThetaChar mom M c)
    obtain ⟨k2, k3, k4⟩ := key z (WeightedThetaHalfLevel M 0 (fun i => c i) 1 v / T0 M v) (cT c) (ch (f_Th mom hM 0 0))
      (fun d => (cT (d.2 0)).pr (cT (d.2 1))) (fun d => (cT (d.2 2)).pr (cT (d.2 3)))
      (by rw [jet_apply_zero_eq_moment_div mom (f_Th mom hM 0 0) w hH 0 (by norm_num)]; exact div_self h0)
      (by rw [jet_apply_zero_eq_moment_div mom (f_Th mom hM 0 0) w hH 2 (by norm_num), weightedThetaHalfLevel_hermiteJetPolynomial_two mom es hM w hv, zero_div]) fun s t => by
        have q := hz v hH (s • (BB M v)⁻¹ *ᵥ w) (t • (BB M v)⁻¹ *ᵥ w)
        rw [← add_smul, ← sub_smul, smul_smul, smul_smul, show 1 / 2 * (s + t) = (s + t) / 2 by ring,
          show 1 / 2 * (s - t) = (s + -1 * t) / 2 by ring] at q
        have ge : exp (-hw M w v * s ^ 2 / 2) * exp (-hw M w v * t ^ 2 / 2) =
            exp (-hw M w v * ((s + t) / 2) ^ 2 / 2) ^ 2 * exp (-hw M w v * ((s + -1 * t) / 2) ^ 2 / 2) ^ 2 := by
          simp only [sq (exp _), ← exp_add]; congr 1; ring
        have e0 : ∀ μ x, ej M μ w v 0 x = exp (-hw M w v * x ^ 2 / 2) * μ (ez (x • (BB M v)⁻¹ *ᵥ w)) v / T0 M v :=
          fun μ x => by simp only [ej, ga, pow_zero, one_mul]; rfl
        simp only [pr, e0]
        calc _ = exp (-hw M w v * s ^ 2 / 2) * exp (-hw M w v * t ^ 2 / 2) / T0 M v ^ 4 * (_ * _ * _ * T0 M v) := ?_
          _ = _ := by
            rw [q, ge, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        field_simp
    have r : ∀ x y : ℂ, x * (WeightedThetaHalfLevel M 0 (fun i => c i) 1 v / T0 M v) = y → x = y * ph M (.inr (.inr ((none, none), c))) v := by
      rintro x _ rfl
      simp only [ph, ee, Option.elim, add_zero]
      field_simp
    exact ⟨r _ _ k2, r _ _ (k3.trans (Finset.sum_congr rfl fun d _ => by ring)),
      r _ _ (k4.trans (Finset.sum_congr rfl fun d _ => by ring))⟩
  choose z hz using K
  have g1 := fun c d => ((a1 c).mul (a0 d)).add ((a0 c).mul (a1 d))
  have a2 : ∀ c, IsPolynomialOnReducedSet (ph M) 5 (a c 2) := fun c =>
    ((IsPolynomialOnReducedSet.sum _ fun d => ((g1 _ _).mul (g1 _ _)).const_mul₃ (z c d)).mul (IsPolynomialOnReducedSet.var _)).congr fun v hv => (hz c v hv).1
  have g2 := fun c d => (((a2 c).mul (a0 d)).add (((a1 c).mul (a1 d)).const_mul₃ 2).mono).add ((a0 c).mul (a2 d))
  have a3 : ∀ c, IsPolynomialOnReducedSet (ph M) 9 (a c 3) := fun c =>
    ((IsPolynomialOnReducedSet.sum _ fun d => ((((g2 _ _).mul (g1 _ _)).add ((g1 _ _).mul (g2 _ _))).const_mul₃ _).const_mul₃ (z c d)).mul (IsPolynomialOnReducedSet.var _)).congr
      fun v hv => (hz c v hv).2.1
  have g3 := fun c d => ((((a3 c).mul (a0 d)).add (((a2 c).mul (a1 d)).const_mul₃ 3).mono).add
    (((a1 c).mul (a2 d)).const_mul₃ 3).mono).add ((a0 c).mul (a3 d))
  have a4 : IsPolynomialOnReducedSet (ph M) 13 (a c 4) :=
    ((IsPolynomialOnReducedSet.sum _ fun d => (((((g3 _ _).mul (g1 _ _)).add (((g2 _ _).mul (g2 _ _)).const_mul₃ 2)).add
      ((g1 _ _).mul (g3 _ _))).const_mul₃ _).const_mul₃ (z c d)).mul (IsPolynomialOnReducedSet.var _)).congr fun v hv => (hz c v hv).2.2
  refine IsPolynomialOnReducedSet.congr ?_ fun v hv => (ea c k hk v hv).symm
  interval_cases k
  exacts [(a0 c).mono, (a1 c).mono, (a2 c).mono, (a3 c).mono, a4.mono]

theorem thetaJetsOfInputs_holds : ThetaJetsOfInputs := by
  intro mom cmb qrt es g M hM c i j k l
  have pol : ∀ (n m : ℕ) (z : Fin n → ℂ) (w : Fin n → ComplexVec g) (F : SymmetricCoordinateSpace g → ComplexVec g → ℂ), m < 5 →
      (∀ v u, F v u = ∑ r, z r * HermiteJetPolynomial M (w r) v m u) → IsPolynomialOnReducedSet (ph M) 90 fun v => WeightedThetaChar M c (F v) v / T0 M v :=
    fun n m z w F hm e => (IsPolynomialOnReducedSet.sum Finset.univ fun r => (pl_weightedThetaChar_hermiteJetPolynomial_div mom cmb qrt es hM (w r) c m hm).const_mul₃ (z r)).congr fun v hv => by
      rw [funext (e v), (isHeatFunctional_weightedThetaChar mom M c).sum mom (mem_HS_of_mem_Rd mom hv) _ _ fun r => isExpGrowthTestFunction_hermiteJetPolynomial mom (w r) v m, Finset.sum_div]
      simp only [mul_div_assoc]
  let e : Fin g → ComplexVec g := fun i => Pi.single i 1
  have y1 : ∀ v i u, u ⬝ᵥ (BB M v)⁻¹ *ᵥ e i = ut M v i u := fun v i u => by
    rw [dotProduct_mulVec]; simp [e, ut]
  have h1 : ∀ v i j, e i ⬝ᵥ hh M v *ᵥ e j = hh M v i j := fun v i j => by simp [e]
  refine ⟨pol 2 2 ![1 / 4, -1 / 4] ![e i + e j, e i - e j] _ (by norm_num) fun v u => ?_,
    pol 4 3 ![1 / 24, -1 / 24, -1 / 24, 1 / 24] ![e i + e j + e k, e i + e j - e k, e i - e j + e k, e i - e j - e k] _
      (by norm_num) fun v u => ?_,
    pol 8 4 ![1 / 192, -1 / 192, -1 / 192, 1 / 192, -1 / 192, 1 / 192, 1 / 192, -1 / 192]
      ![e i + e j + e k + e l, e i + e j + e k - e l, e i + e j - e k + e l, e i + e j - e k - e l,
        e i - e j + e k + e l, e i - e j + e k - e l, e i - e j - e k + e l, e i - e j - e k - e l] _
      (by norm_num) fun v u => ?_⟩
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, HermiteJetPolynomial, yw, hw, w2, w3, w4, mulVec_add,
      mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, y1, h1, hh_swap_indices M v i j, hh_swap_indices M v i k,
      hh_swap_indices M v i l, hh_swap_indices M v j k, hh_swap_indices M v j l, hh_swap_indices M v k l]
    ring

end SiegelEffective.P
