import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Filter Topology MeasureTheory
open AppellHumbert₂ (E Period lat Principal)

namespace MahlerCompactnessTori
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem box (M : Matrix ι ι ℝ) (hM : |M.det| = 1) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (h1 : 1 < ∏ i, r i) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ ∀ i, |(M *ᵥ fun j => (a j : ℝ)) i| < r i := by
  have hU : IsUnit M := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h
    simp [h] at hM
  let b := basisOfLinearIndependentOfCardEqFinrank' M.col (linearIndependent_cols_iff_isUnit.2 hU) (by simp)
  have hb : ⇑b = M.col := Module.Basis.coe_mk _ _
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨⟨x, hx⟩, h0, hs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (s := Set.pi Set.univ fun i => Set.Ioo (-r i) (r i)) (ZSpan.isAddFundamentalDomain' b volume)
    (fun x hx i _ => ⟨neg_lt_neg (hx i trivial).2, neg_lt.1 (hx i trivial).1⟩)
    (convex_pi fun i _ => convex_Ioo _ _) (by
      have e : (Matrix.of b).det = M.det := by
        rw [hb, ← det_transpose M]
        rfl
      rw [ZSpan.volume_fundamentalDomain, e, hM, Real.volume_pi_Ioo,
        ← ENNReal.ofReal_prod_of_nonneg fun i _ => by linarith [hr i]]
      have e2 : ∏ i, (r i - -r i) = 2 ^ Fintype.card ι * ∏ i, r i := by
        simp only [sub_neg_eq_add, ← two_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      have e3 : (2 : ENNReal) ^ Fintype.card ι = ENNReal.ofReal (2 ^ Fintype.card ι) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      have p : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
      rw [e2, ENNReal.ofReal_one, one_mul, Module.finrank_fintype_fun_eq_card, e3,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg p.le]
      exact lt_mul_of_one_lt_right p h1)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  refine ⟨a, ?_, fun i => ?_⟩
  · rintro rfl
    exact h0 (Subtype.ext (by simp))
  · have e : (M *ᵥ fun j => (a j : ℝ)) i = (∑ j, a j • b j) i := by
      simp [hb, mulVec, dotProduct, mul_comm]
    rw [e, abs_lt]
    exact hs i trivial

theorem short {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ M : Matrix ι ι ℝ, |M.det| = 1 →
    (∀ a : ι → ℤ, a ≠ 0 → ε ≤ ‖M *ᵥ fun j => (a j : ℝ)‖) →
    ∃ N : Matrix ι ι ℤ, N.det ≠ 0 ∧ ∀ i j, |(M * intMat ℝ N) i j| ≤ R := by
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ (Fintype.card ι + 1) * δ = ε :=
    ⟨ε / (Fintype.card ι + 1), by positivity, by field_simp⟩
  obtain ⟨t, ht, hδt⟩ : ∃ t : ℝ, 1 ≤ t ∧ 1 < δ ^ Fintype.card ι * t := by
    have p : 0 < δ ^ Fintype.card ι := by positivity
    refine ⟨1 + (δ ^ Fintype.card ι)⁻¹, by linarith [inv_pos.2 p], ?_⟩
    rw [mul_add, mul_inv_cancel₀ p.ne']
    linarith
  refine ⟨δ * t, fun M hM hl => ?_⟩
  let S : Set (ι → ℝ) := {x | (∃ a : ι → ℤ, x = M *ᵥ fun j => (a j : ℝ)) ∧ ∀ i, |x i| ≤ δ * t}
  have hS : ⊤ ≤ Submodule.span ℝ S := by
    by_contra h
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun e => h e.ge)
    obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ x, f x = ∑ j, x j * c j :=
      ⟨_, fun x => LinearMap.pi_apply_eq_sum_univ f x⟩
    obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
      by_contra! h
      exact f0 (LinearMap.ext fun x => by simp [hc, h])
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |c j|) ⟨k, Finset.mem_univ k⟩
    have ci : 0 < |c i| := (abs_pos.2 hk).trans_le (hi k (Finset.mem_univ k))
    obtain ⟨a, a0, ha⟩ := box M hM (fun j => δ * if j = i then t else 1)
      (fun j => mul_pos hδ (by split_ifs <;> linarith)) (by rw [Finset.prod_mul_distrib]; simpa using hδt)
    have h1 := hl a a0
    generalize hx : (M *ᵥ fun j => (a j : ℝ)) = x at ha h1
    have hxS : x ∈ S := ⟨⟨a, hx.symm⟩, fun j => (ha j).le.trans
      (mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) hδ.le)⟩
    have h0 : f x = 0 := hf (Submodule.subset_span hxS)
    have hj : ∀ j, j ≠ i → |x j| < δ := fun j hj => by simpa [hj] using ha j
    rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_zero_iff_eq_neg] at h0
    have h2 : |x i| * |c i| ≤ Fintype.card ι * δ * |c i| := by
      rw [← abs_mul, h0, abs_neg]
      calc _ ≤ ∑ j ∈ Finset.univ.erase i, |x j * c j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, δ * |c i| := Finset.sum_le_sum fun j h => by
          rw [abs_mul]
          exact mul_le_mul (hj j (Finset.ne_of_mem_erase h)).le (hi j (Finset.mem_univ j)) (abs_nonneg _) hδ.le
        _ ≤ ∑ j : ι, δ * |c i| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
        _ = _ := by simp [mul_assoc]
    have h3 := le_of_mul_le_mul_right h2 ci
    have h4 : (0 : ℝ) ≤ Fintype.card ι * δ := by positivity
    refine h1.not_gt ((pi_norm_lt_iff hε).2 fun j => ?_)
    rw [Real.norm_eq_abs]
    by_cases e : j = i
    · rw [e]
      linarith
    · linarith [hj j e]
  let b := (Module.Basis.ofSpan hS).reindex ((Module.Basis.ofSpan hS).indexEquiv (Pi.basisFun ℝ ι))
  have hb : ∀ j, b j ∈ S := fun j => Module.Basis.ofSpan_subset hS ⟨_, (Module.Basis.reindex_apply _ _ j).symm⟩
  choose a ha using fun j => (hb j).1
  have e : (M * intMat ℝ (Matrix.of fun i j => a j i)).col = ⇑b := by
    funext j
    rw [ha j]
    rfl
  refine ⟨Matrix.of fun i j => a j i, fun h => ?_, fun i j => ?_⟩
  · have u := linearIndependent_cols_iff_isUnit.1 (e ▸ b.linearIndependent)
    rw [isUnit_iff_isUnit_det, det_mul, ← Int.cast_det, h] at u
    simp at u
  · have := (hb j).2 i
    rwa [← e] at this

theorem int_const {f : ℕ → ℤ} {x : ℝ} (h : Tendsto (fun k => (f k : ℝ)) atTop (𝓝 x)) : ∃ c, ∀ᶠ k in atTop, f k = c := by
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff'.1 h.cauchySeq 1 one_pos
  refine ⟨f K, eventually_atTop.2 ⟨K, fun k hk => ?_⟩⟩
  have := hK k hk
  rw [Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at this
  have h2 : |f k - f K| < 1 := by exact_mod_cast this
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)

omit [DecidableEq ι] in
theorem intMat_mul (A B : Matrix ι ι ℤ) : intMat ℝ (A * B) = intMat ℝ A * intMat ℝ B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem unit_of_congr {N N' : Matrix ι ι ℤ} {D : ℕ} (hD : D ≠ 0) (h : N.det.natAbs = D) (h' : N'.det.natAbs = D)
    (e : intMat (ZMod D) N = intMat (ZMod D) N') : ∃ S, IsUnit S ∧ N = S * N' := by
  have : ∀ i j, ∃ w, N i j - N' i j = N'.det * w := fun i j => by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ D).1 (congrFun (congrFun e i) j).symm
    rw [← h', Int.natAbs_dvd] at this
    exact this
  choose W hW using this
  have e2 : N = (1 + Matrix.of W * N'.adjugate) * N' := by
    rw [add_mul, one_mul, mul_assoc, adjugate_mul, mul_smul_comm, mul_one]
    ext i j
    simp [← hW]
  refine ⟨_, ?_, e2⟩
  have e3 := congrArg (fun A => A.det.natAbs) e2
  simp only [det_mul, Int.natAbs_mul, h, h'] at e3
  rw [isUnit_iff_isUnit_det, Int.isUnit_iff_natAbs_eq]
  exact mul_right_cancel₀ hD (by rw [one_mul]; exact e3.symm)

theorem matrices {ε : ℝ} (hε : 0 < ε) (M : ℕ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (ψ : ℕ → Matrix ι ι ℤ)
    (hM : ∀ k, |(M k).det| = 1) (hl : ∀ k (a : ι → ℤ), a ≠ 0 → ε ≤ ‖M k *ᵥ fun j => (a j : ℝ)‖)
    (hψ : ∀ k, (M k)ᵀ * F * M k = intMat ℝ (ψ k)) :
    ∃ (φ : ℕ → ℕ) (S : ℕ → Matrix ι ι ℤ) (B : Matrix ι ι ℝ), StrictMono φ ∧
      (∀ k, IsUnit (S k) ∧ (intMat ℝ (S k))ᵀ * intMat ℝ (ψ (φ k)) * intMat ℝ (S k) = intMat ℝ (ψ (φ 0))) ∧
      Tendsto (fun k => M (φ k) * intMat ℝ (S k)) atTop (𝓝 B) := by
  obtain ⟨R, hR⟩ := short (ι := ι) hε
  choose N N0 hN using fun k => hR (M k) (hM k) (hl k)
  have hK : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨P, φ, hφ, hP⟩ : ∃ (P : Matrix ι ι ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => M (φ k) * intMat ℝ (N (φ k))) atTop (𝓝 P) := by
    obtain ⟨P, -, φ, hφ, hP⟩ := hK.tendsto_subseq (x := fun k i j => (M k * intMat ℝ (N k)) i j)
      fun k i _ j _ => abs_le.1 (hN k i j)
    exact ⟨P, φ, hφ, hP⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ᶠ k in atTop, |(N (φ k)).det| = d := by
    have c : Continuous fun A : Matrix ι ι ℝ => |A.det| := continuous_id.matrix_det.abs
    refine int_const (((c.tendsto P).comp hP).congr fun k => ?_)
    simp only [Function.comp, det_mul, abs_mul, hM, one_mul, Int.cast_abs, Int.cast_det]
  have hG : ∀ i j, ∃ c, ∀ᶠ k in atTop, ((N (φ k))ᵀ * ψ (φ k) * N (φ k)) i j = c := fun i j => by
    have c : Continuous fun A : Matrix ι ι ℝ => (Aᵀ * F * A) i j :=
      ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id).matrix_elem i j
    refine int_const (((c.tendsto P).comp hP).congr fun k => ?_)
    change _ = intMat ℝ ((N (φ k))ᵀ * ψ (φ k) * N (φ k)) i j
    rw [intMat_mul, intMat_mul, ← hψ]
    simp only [Function.comp, transpose_mul, Matrix.mul_assoc, transpose_map]
  choose G hG using hG
  have hD : d.natAbs ≠ 0 := by
    obtain ⟨k, hk⟩ := hd.exists
    rw [← hk]
    simpa using N0 (φ k)
  have : NeZero d.natAbs := ⟨hD⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix ι ι (ZMod d.natAbs), ∃ᶠ k in atTop, intMat _ (N (φ k)) = C :=
    frequently_exists.1 (Frequently.of_forall fun k => ⟨_, rfl⟩)
  obtain ⟨χ, hχ, h⟩ := extraction_of_frequently_atTop
    (hC.and_eventually (hd.and (eventually_all.2 fun i => eventually_all.2 fun j => hG i j)))
  have hdk : ∀ k, (N (φ (χ k))).det.natAbs = d.natAbs := fun k => by rw [← (h k).2.1, Int.natAbs_abs]
  choose S hS hSN using fun k => unit_of_congr hD (hdk k) (hdk 0) ((h k).1.trans (h 0).1.symm)
  have u : IsUnit (intMat ℝ (N (φ (χ 0)))) := by
    rw [isUnit_iff_isUnit_det, ← Int.cast_det, isUnit_iff_ne_zero]
    exact_mod_cast N0 _
  refine ⟨φ ∘ χ, S, P * (intMat ℝ (N (φ (χ 0))))⁻¹, hφ.comp hχ, fun k => ⟨hS k, ?_⟩, ?_⟩
  · have e : (N (φ (χ k)))ᵀ * ψ (φ (χ k)) * N (φ (χ k)) = (N (φ (χ 0)))ᵀ * ψ (φ (χ 0)) * N (φ (χ 0)) := by
      ext i j
      exact ((h k).2.2 i j).trans ((h 0).2.2 i j).symm
    rw [hSN k] at e
    have e2 := congrArg (intMat ℝ) e
    refine ((isUnit_transpose _).2 u).mul_left_cancel (u.mul_right_cancel ?_)
    simpa only [transpose_mul, intMat_mul, transpose_map, Matrix.mul_assoc, Function.comp] using e2
  · refine ((hP.comp hχ.tendsto_atTop).mul_const _).congr fun k => ?_
    simp only [Function.comp]
    rw [hSN k, intMat_mul, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u)]

theorem form_ext {A B : Matrix ι ι ℝ} (h : ∀ a b, a ⬝ᵥ A *ᵥ b = a ⬝ᵥ B *ᵥ b) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

omit [DecidableEq ι] in
theorem form_mul (A F : Matrix ι ι ℝ) (a b) : (A *ᵥ a) ⬝ᵥ F *ᵥ A *ᵥ b = a ⬝ᵥ (Aᵀ * F * A) *ᵥ b := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

end MahlerCompactnessTori
open MahlerCompactnessTori

theorem mahler : AppellHumbertInputs → StMahler := by
  rintro ⟨-, -, -, -, hS, -, -⟩ g Ω ε hε hP hl
  choose ψ ψ1 hψ using hP
  let M : ℕ → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ := fun k => LinearMap.toMatrix' ((Ω k).trans (Ω 0).symm).toLinearMap
  have hM : ∀ k a, Ω 0 (M k *ᵥ a) = Ω k a := fun k a => by
    simp [M, LinearMap.toMatrix'_mulVec]
  have hF : ∀ k, (M k)ᵀ * intMat ℝ (ψ 0) * M k = intMat ℝ (ψ k) := fun k => form_ext fun a b => by
    rw [← form_mul, ← hψ, ← hψ, hM, hM]
  have hdet : ∀ k, |(M k).det| = 1 := fun k => by
    have := congrArg det (hF k)
    rw [det_mul, det_mul, det_transpose, ← Int.cast_det, ← Int.cast_det, ψ1, ψ1, Int.cast_one, mul_one] at this
    rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
  let L : (HomologyBasisIndex g → ℝ) →L[ℝ] E g := LinearMap.toContinuousLinearMap (Ω 0).toLinearMap
  obtain ⟨C, hC, hL⟩ := L.bound
  obtain ⟨φ, S, B, hφ, h, hB⟩ := matrices (div_pos hε hC) M _ ψ hdet (fun k a a0 => by
    rw [div_le_iff₀' hC]
    refine (hl k a a0).trans (le_of_eq_of_le ?_ (hL _))
    exact congrArg norm (hM k _).symm) hF
  obtain ⟨Q, hQ, hJ⟩ := hS g (ψ (φ 0)) (by
    ext i j
    have h1 := hψ (φ 0) (Pi.single i 1) (Pi.single j 1)
    have h2 := hψ (φ 0) (Pi.single j 1) (Pi.single i 1)
    rw [← inner_conj_symm, Complex.conj_im, h1] at h2
    have h3 : -(ψ (φ 0) i j : ℝ) = ψ (φ 0) j i := by simpa using h2
    have h4 : -ψ (φ 0) i j = ψ (φ 0) j i := by exact_mod_cast h3
    exact h4.symm) (by rw [ψ1]; exact isUnit_one)
  have hJ' : (intMat ℝ Q)ᵀ * intMat ℝ (ψ (φ 0)) * intMat ℝ Q = J (Fin g) ℝ := by
    rw [← transpose_map, ← intMat_mul, ← intMat_mul, hJ]
    ext (i | i) (j | j) <;> simp [J, Matrix.one_apply]
  let Φ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ →ₗ[ℝ] (HomologyBasisIndex g → ℝ) →L[ℝ] E g :=
    (ContinuousLinearMap.compL ℝ _ _ _ L).toLinearMap ∘ₗ
      (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hΦ : ∀ A a, Φ A a = Ω 0 (A *ᵥ a) := fun A a => rfl
  have hA : ∀ k, ⇑(Φ (M (φ k) * intMat ℝ (S k) * intMat ℝ Q)) = chg (Ω (φ k)) (S k * Q) := fun k => by
    funext a
    rw [hΦ, chg, intMat_mul, Matrix.mul_assoc, ← mulVec_mulVec, hM]
  have hstd : ∀ k, Std (Φ (M (φ k) * intMat ℝ (S k) * intMat ℝ Q)) := fun k a b => by
    rw [hA, chg, chg, hψ, form_mul, ← hJ', ← (h k).2, intMat_mul]
    simp only [transpose_mul, Matrix.mul_assoc]
  have ht := (Φ.continuous_of_finiteDimensional.tendsto _).comp (hB.mul_const (intMat ℝ Q))
  refine ⟨φ, fun k => S k * Q, _, _, hφ, fun k => ⟨(h k).1.mul ((isUnit_iff_isUnit_det Q).2 hQ), hstd k, hA k⟩,
    fun a b => ?_, ht⟩
  have c : Continuous fun A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g => (inner ℂ (A a) (A b)).im := by fun_prop
  exact tendsto_nhds_unique ((c.tendsto _).comp ht) (tendsto_const_nhds.congr fun k => (hstd k a b).symm)

end AbelianMotives.ClassicalResults₂.SiegelFamily
