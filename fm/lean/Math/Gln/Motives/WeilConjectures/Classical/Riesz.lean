import Gln.Motives.WeilConjectures.Classical.FittingNuclearEndomorphisms

open Module LinearMap Polynomial BoundedContinuousFunction IsUltrametricDist Matrix NNReal

namespace Weil
variable {K I B : Type} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]
  {l : I → StrongDual K B} {x : I → B} {A : B →L[K] B}
  (hA : HasSum (fun i ↦ (l i).smulRight (x i)) A) (hx : ∀ i, ‖x i‖₊ = 1)

include hA in
theorem hasSum_smulRight_comp {E : Type} [NormedAddCommGroup E] [NormedSpace K E] (a : B →L[K] E)
    (b : E →L[K] B) : HasSum (fun i ↦ (l i ∘L b).smulRight (a (x i))) (a ∘L A ∘L b) :=
  (hA.mapL (b.precomp E ∘L a.postcomp B)).congr_fun fun i ↦ by ext; simp

variable [IsUltrametricDist K] [IsAlgClosed K]

theorem norm_trace_le [FiniteDimensional K B] (u : B →L[K] B) :
    ‖trace K B u.toLinearMap‖ ≤ ‖u‖ := by
  classical
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), Multiset.sum_eq_sum_coe]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun z _ ↦ ?_
  obtain ⟨v, hv⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly _ z.1).2
    (Polynomial.isRoot_of_mem_roots Multiset.coe_mem)).exists_hasEigenvector
  simpa [norm_smul, hv.2] using (congrArg norm hv.apply_eq_smul).ge.trans (u.le_opNorm v)

include hA in
theorem hasSum_trace [FiniteDimensional K B] :
    HasSum (fun i ↦ l i (x i)) (trace K B A.toLinearMap) := by
  simpa [trace_smulRight, Function.comp_def] using hA.map (trace K B ∘ₗ ContinuousLinearMap.coeLM K)
    (AddMonoidHomClass.continuous_of_bound _ 1 (by simpa using norm_trace_le))

include hA in
theorem norm_le_of_hasSum {t} (ht : HasSum (fun i ↦ l i (x i)) t) : ‖t‖ ≤ ‖A‖ := by
  refine le_of_tendsto_of_tendsto' ht.norm hA.norm fun S ↦ ?_
  classical
  let W := Submodule.span K (S.image x : Set B)
  have restricted := hasSum_trace (hasSum_fintype fun i : S ↦
    (l i ∘L W.subtypeL).smulRight (⟨x i, by aesop⟩ : W))
  grw [← restricted.unique (S.hasSum fun i ↦ l i (x i)), norm_trace_le]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
    (ContinuousLinearMap.le_opNorm _ v.1).trans_eq' (by simp [← S.sum_coe_sort])

variable [CompleteSpace K]

theorem surjOn_aeval_shift {p : K[X]} (monic : p.Monic) (r : ℝ≥0) : Set.SurjOn
    (aeval (funLeft K K Nat.succ : End K _) p) {u | ∀ j, ‖u j‖₊ ≤ r} {v | ∀ j, ‖v j‖₊ ≤ r} := by
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic monic]
  induction p.roots using Multiset.induction with
  | empty => simp [Set.SurjOn]
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, End.coe_mul]
    refine .comp (fun v hv ↦ ?_) ih
    obtain small | large := le_or_gt ‖z‖₊ 1
    ·
      refine ⟨Nat.rec 0 fun j w ↦ z * w + v j, Nat.rec (by simp) fun j ih ↦ ?_, funext (by simp)⟩
      grw [nnnorm_add_le_max, nnnorm_mul, small, ih, hv j, one_mul, max_self]
    ·
      have summable (j) : Summable fun k ↦ -v (j + k) / z ^ k :=
        ((summable_geometric (inv_lt_one_of_one_lt₀ large)).mul_left r).of_nnnorm_bounded
          (by simp [div_eq_mul_inv, mul_le_mul_left, hv _])
      refine ⟨fun j ↦ ∑' k, -v (j + k) / z ^ (k + 1),
        fun j ↦ nnnorm_tsum_le_of_forall_le fun k ↦ ?_, funext fun j ↦ ?_⟩
      · simp [div_le_of_le_mul, le_mul_of_le_of_one_le (hv _), one_le_pow₀ large.le]
      · simp [pow_succ, ← div_div, tsum_div_const, (summable j).tsum_eq_zero_add, mul_div_cancel₀,
          nnnorm_pos.1 large.pos, Nat.succ_add_eq_add_succ]

theorem exists_system_solution [Fintype I] {M : Matrix I I K} {v : I → ℕ → K} {β : I → ℝ≥0} {r}
    (hM : ∀ k m, ‖M k m‖₊ ≤ β k) (hv : ∀ k j, ‖v k j‖₊ ≤ β k * r) : ∃ a : I → ℕ → K,
      (∀ k j, ‖a k j‖₊ ≤ (∏ k, max 1 (β k)) * r) ∧
        ∀ k j, a k (j + 1) = v k j + ∑ m, M k m * a m j := by
  classical
  choose b hb eq using fun i ↦ surjOn_aeval_shift M.charpoly_monic _ (hv i)
  set σ : End K _ := funLeft K K Nat.succ
  have entry (k m) {u ρ} (le : ∀ j, ‖u j‖₊ ≤ ρ) (j) :
      ‖aeval σ (M.charmatrix k m) u j‖₊ ≤ max 1 (β k) * ρ := by
    grw [max_mul, charmatrix_apply, sub_eq_add_neg, map_add, LinearMap.add_apply, Pi.add_apply,
      nnnorm_add_le_max]
    gcongr
    · simp [diagonal_apply, apply_ite, ite_apply, σ, le]
    · simpa using! mul_le_mul' (hM k m) (le j)
  have product (s : Finset I) (π : I → I) {u ρ} (le : ∀ j, ‖u j‖₊ ≤ ρ) (j) :
      ‖aeval σ (∏ k ∈ s, M.charmatrix k (π k)) u j‖₊ ≤ (∏ k ∈ s, max 1 (β k)) * ρ := by
    induction s using Finset.induction generalizing j with
    | empty => simp [le]
    | insert k s new ih => simpa [new, mul_assoc] using entry k _ ih j
  refine ⟨fun c j ↦ ∑ i, aeval σ (M.charmatrix.adjugate c i) (b i) j,
    fun c j ↦ nnnorm_sum_le_of_forall_le fun i _ ↦ ?_, fun k j ↦ ?_⟩
  ·
    simp only [adjugate_def, of_apply, cramer_apply, det_apply, map_sum, LinearMap.sum_apply,
      Finset.sum_apply, Units.smul_def, map_zsmul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      map_mul, mul_assoc, updateCol_self]
    refine nnnorm_sum_le_of_forall_le fun π _ ↦ (IsUltrametricDist.nnnorm_zsmul_le ..).trans ?_
    rw [Finset.prod_congr rfl fun k hk ↦ updateCol_ne (Finset.ne_of_mem_erase hk)]
    refine product _ π (fun j ↦ ?_) j
    by_cases π i = c <;> simp [max_mul, hb i j, *]
  ·
    have cramer : ∑ i, aeval σ ((M.charmatrix * M.charmatrix.adjugate) k i) (b i) = v k := by
      simp [mul_adjugate, one_apply, apply_ite, ite_apply, ← Matrix.charpoly.eq_1, eq]
    simpa [Matrix.mul_apply, charmatrix_apply, diagonal_apply, sub_mul, apply_ite, ite_apply,
      Finset.mul_sum, sub_eq_iff_eq_add, Finset.sum_comm (f := fun _ c ↦ M k c * _)] using!
      congrFun cramer j

variable [IsUltrametricDist B]
include hx

theorem exists_solution [Fintype I] (t : (ℕ →ᵇ B) × B) : ∃ u : (I → K) × (ℕ →ᵇ B),
    ‖u‖₊ ≤ (∏ i, max 1 ‖l i‖₊) * ‖t‖₊ ∧
      (∀ j, u.2 (j + 1) = t.1 j + ∑ i, l i (u.2 j) • x i) ∧ u.2 0 = t.2 + ∑ i, u.1 i • x i := by
  let w : ℕ → B := Nat.rec t.2 fun j _ ↦ t.1 j
  have hw : ∀ j, ‖w j‖₊ ≤ ‖t‖₊ :=
    Nat.rec (norm_snd_le t) fun j _ ↦ (t.1.nnnorm_coe_le_nnnorm j).trans (norm_fst_le t)
  obtain ⟨a, le, step⟩ := exists_system_solution (M := of fun i k ↦ l i (x k))
    (fun i k ↦ by simpa [hx] using (l i).le_opNNNorm (x k))
    fun i j ↦ ((l i).le_opNNNorm _).trans (mul_le_mul_right (hw j) _)
  have bound (j) : ‖w j + ∑ k, a k j • x k‖₊ ≤ (∏ i, max 1 ‖l i‖₊) * ‖t‖₊ :=
    (nnnorm_add_le_max ..).trans <| max_le
      (le_mul_of_one_le_of_le (Finset.one_le_prod' fun _ _ ↦ le_max_left ..) (hw j))
      (nnnorm_sum_le_of_forall_le (by simpa [nnnorm_smul, hx] using (le · j)))
  exact ⟨((a · 0), ofNormedAddCommGroupDiscrete _ _ bound),
    by simp [pi_nnnorm_le_iff, nnnorm_le, le, bound], by simp [w, step, mul_comm (l _ _)], rfl⟩

variable [CompleteSpace B]
include hA

theorem exists_embedding : ∃ (O : Submodule K (ℕ →ᵇ B)) (σ : O →L[K] O) (f : O →L[K] B),
    CompleteSpace O ∧ ‖σ‖ ≤ 1 ∧ f.ker = ⊥ ∧ f.range.CoFG ∧ Function.Semiconj f σ A := by
  let shift := compContinuousCLM B K (ContinuousMap.addRight (1 : ℕ))
  let O := shift.eqLocus (A.compLeftContinuousBounded ℕ)
  have mem {γ} : γ ∈ O ↔ ∀ j, γ (j + 1) = A (γ j) := DFunLike.ext_iff
  refine ⟨O, shift.restrict fun γ ↦ congrArg shift, evalCLM K 0 ∘L O.subtypeL, inferInstance,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun γ ↦ ?_,
    ker_eq_bot'.2 fun γ (h : γ.1 0 = 0) ↦ ?_, ?_, fun γ ↦ mem.1 γ.2 0⟩
  ·
    simpa using! γ.1.norm_compContinuous_le _
  ·
    ext j
    induction j <;> simp [mem.1 γ.2, *]
  have rows := hA.summable.tendsto_cofinite_zero.nnnorm.eventually_le_const (u := 1) (by simp)
  have product : Multipliable (max 1 ‖l ·‖₊) :=
    multipliable_of_hasFiniteMulSupport (rows.mono (by simp [hx]))
  obtain ⟨S, small⟩ := (((hA.sub_const A).nnnorm.mul product.hasProd).eventually_lt_const
    (u := 1) (by simp)).exists
  rw [← S.sum_coe_sort, ← S.prod_coe_sort, ← lt_inv_iff_mul_lt (by positivity)] at small
  set F := ∑ i : S, (l i).smulRight (x i)
  let g : (S → K) →L[K] B := -∑ i : S, .smulRight (.proj i) (x i)
  let Φ (T : B →L[K] B) :=
    ((shift - T.compLeftContinuousBounded ℕ) ∘L .snd K _ _).prod (g.coprod (evalCLM K 0))
  choose G le jumps start using exists_solution (l := fun i : S ↦ l i) (hx ·)
  have close : ApproximatesLinearOn (Φ A) (Φ F) .univ ‖F - A‖₊ := fun u _ v _ ↦ by
    rw [← map_sub]
    simpa [Φ, norm_le, mul_nonneg] using fun j ↦
      (F - A).le_opNorm_of_le ((norm_coe_le_norm _ j).trans (norm_snd_le (u - v)))
  have isOpen := close.open_image ⟨G, _, le, fun t ↦ by ext <;> simp [Φ, g, F, shift, *]⟩
    isOpen_univ (.inr small)
  have onto : (Φ A).range = ⊤ := Submodule.eq_top_of_nonempty_interior' _
    ⟨0, by simpa using! isOpen.interior_eq.ge ⟨0, trivial, map_zero _⟩⟩
  refine (Submodule.fg_range g.1).cofg_of_codisjoint <|
    Submodule.codisjoint_iff_exists_add_eq.2 fun y ↦ ?_
  obtain ⟨u, hu⟩ := range_eq_top.1 onto (0, y)
  exact ⟨_, _, ⟨u.1, rfl⟩, ⟨⟨u.2, sub_eq_zero.1 congr($hu.1)⟩, rfl⟩, congr($hu.2)⟩

theorem exists_finitePart (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (T : End K (Fin n → K)),
      (∀ z : K, ε ≤ ‖z‖ → NuclearAt A.toLinearMap z ∧
        multiplicity A.toLinearMap z = multiplicity T z) ∧
      ∀ (r : ℕ) (t : K), HasSum (fun i ↦ l i ((A ^ r) (x i))) t →
        dist (trace K _ (T ^ (r + 1))) t ≤ ε ^ (r + 1) := by
  obtain ⟨c, c_pos, c_lt⟩ := NormedField.exists_norm_lt K hε
  obtain ⟨O, shift, f, complete, shift_le, injective, cofg, f_comm⟩ :=
    exists_embedding (hasSum_smulRight_comp hA 1 (c⁻¹ • .id K B)) hx
  let σ := c • shift
  have σ_lt : ‖σ‖ < ε := by grw [norm_smul, shift_le, mul_one, c_lt]
  replace f_comm : Function.Semiconj f σ A := fun γ ↦ by simp [σ, f_comm.eq, norm_pos_iff.1 c_pos]
  obtain ⟨W, compl⟩ := f.range.exists_isCompl
  have finite : FiniteDimensional K W := .of_fg (cofg.fg_of_isCompl compl)
  let g : _ →L[K] B := ⟨W.subtype ∘ₗ (finBasis K W).equivFun.symm.toLinearMap, continuous_on_pi _⟩
  let e := (ContinuousLinearEquiv.ofBijective (f.coprod g)
    (by simp [ker_coprod_of_disjoint_range, g, injective, compl.disjoint, ker_comp])
    (by simp [range_coprod, g, compl.sup_eq_top])).symm
  let p := .fst K O _ ∘L e.toContinuousLinearMap
  let q := .snd K O _ ∘L e.toContinuousLinearMap
  have split (y : B) : f (p y) + g (q y) = y := e.symm_apply_apply y
  have e_f (γ : O) : e (f γ) = (γ, 0) := e.eq_symm_apply.1 (by simp [e])
  have ker_q : q.ker = f.range := by
    simp [Submodule.ext_iff, q, ← e.injective.eq_iff, e_f, Prod.ext_iff, eq_comm]
  let T : End K _ := (q ∘L A ∘L g).toLinearMap
  have q_comm : Function.Semiconj q A T := fun y ↦ by
    simpa [T, ← f_comm.eq, q, e_f] using congrArg (q ∘L A) (split y).symm
  refine ⟨_, T, fun z large ↦ ?_, fun r t ht ↦ ?_⟩
  ·
    have unit : z ∈ resolventSet K σ := spectrum.mem_resolventSet_of_norm_lt_mul <| by
      grw [ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id_le, mul_one, σ_lt, large]
    obtain ⟨nuclear, zero⟩ := nuclearAt_of_isUnit
      ((IsUnit.sub_iff.1 unit).map ContinuousLinearMap.toLinearMapRingHom)
    have on_ker := nuclearAt_congr _ _ z f_comm (ker_eq_bot.1 injective) ⊤
    rw [Submodule.map_top, ← ker_q] at on_ker
    simpa [← on_ker.2, zero] using (two_of_three z q_comm (by simp [q])).2.2 (on_ker.1.1 nuclear)
      nuclearAt_of_finiteDimensional
  ·
    have on_O : (p ∘L A ^ r) ∘L A ∘L f = σ ^ (r + 1) := by
      ext1 γ
      simpa [p, e_f] using congrArg p (f_comm.iterate_right (r + 1) γ).symm
    have on_W : ((q ∘L A ^ r) ∘L A ∘L g).toLinearMap = T ^ (r + 1) :=
      ext fun y ↦ by simpa [End.pow_apply] using! q_comm.iterate_right r _
    have trace_W := hasSum_trace (hasSum_smulRight_comp hA (q ∘L A ^ r) g)
    have trace_O := norm_le_of_hasSum (hasSum_smulRight_comp hA (p ∘L A ^ r) f)
      ((ht.sub trace_W).congr_fun (by simp [eq_sub_iff_add_eq, ← map_add, split]))
    grw [dist_eq_norm', ← on_W, trace_O, on_O, norm_pow_le' _ r.succ_pos, σ_lt]

theorem nuclearAt_and_hasSum : (∀ z : Kˣ, NuclearAt A.toLinearMap z) ∧
    ∀ (r : ℕ) t, HasSum (fun i ↦ l i ((A ^ r) (x i))) t →
      HasSum (fun z : Kˣ ↦ multiplicity A.toLinearMap z • z.1 ^ (r + 1)) t := by
  choose n T nuclear near using exists_finitePart hA hx
  refine ⟨fun z ↦ (nuclear _ z.norm_pos z le_rfl).1,
    fun r t ht ↦ Metric.tendsto_nhds.2 fun δ hδ ↦ ?_⟩
  obtain ⟨ε, hε, -, lt⟩ := exists_pow_btwn r.succ_ne_zero hδ hδ
  have trace_T := (Units.val_injective.hasSum_iff (by simp [Units.exists0])).2
    ((T ε hε).hasSum_trace_pow (r + 1))
  filter_upwards [trace_T (Metric.isOpen_ball.mem_nhds ((near ε hε r t ht).trans_lt lt))] with S hS
  refine (_root_.dist_triangle_max ..).trans_lt (max_lt (lt.trans_le' ?_) hS)
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun z _ ↦ ?_
  obtain large | small := le_or_gt ε ‖z.1‖
  ·
    simp [nuclear ε hε z large, hε.le]
  ·
    grw [Function.comp, ← natCast_zsmul, ← natCast_zsmul, ← sub_smul,
      IsUltrametricDist.norm_zsmul_le, norm_pow, small]

omit hA hx in
open scoped ENNReal lp in
theorem nuclearAt_of_rows [DecidableEq I] (φ : End K ℓ^∞(I, K)) {b : I → ℝ} (hb : Summable b)
    (rows : ∀ y i, ‖φ y i‖ ≤ b i * ‖y‖) : (∀ z : Kˣ, NuclearAt φ z) ∧
    ∀ r ≠ 0, ∃ t, HasSum (fun i ↦ (φ ^ r) (lp.single ∞ i 1) i) t ∧
      HasSum (fun z : Kˣ ↦ multiplicity φ z • z.1 ^ r) t := by
  have : IsUltrametricDist ℓ^∞(I, K) := isUltrametricDist_of_isNonarchimedean_norm fun a b ↦
    lp.norm_le_of_forall_le (by positivity) fun i ↦ (norm_add_le_max ..).trans
      (by gcongr <;> simp [lp.norm_apply_le_norm])
  let l (i) := (lp.evalₗ _ _ i ∘ₗ φ).mkContinuous _ (rows · i)
  have norm_le (i) : ‖l i‖ ≤ |b i| := (mkContinuous_norm_le' ..).trans (by grind)
  obtain ⟨A, hA⟩ : Summable fun i ↦ (l i).smulRight (lp.single ∞ i 1 : ℓ^∞(I, K)) :=
    hb.abs.of_norm_bounded (by simpa [lp.norm_single] using norm_le)
  obtain rfl : A.toLinearMap = φ := by
    ext y i
    simpa [lp.evalCLM, Pi.single_apply] using!
      (hA.mapL (lp.evalCLM K _ ∞ i ∘L .apply K _ y)).tsum_eq.symm
  refine (nuclearAt_and_hasSum hA fun _ ↦ by ext; simp [lp.norm_single]).imp_right
    fun trace ↦ (Nat.forall_ne_zero_iff _).2 fun r ↦ ?_
  obtain ⟨t, ht⟩ : Summable fun i ↦ l i ((A ^ r) (lp.single ∞ i 1)) :=
    (hb.abs.mul_right ‖A ^ r‖).of_norm_bounded fun i ↦ by
      grw [(l i).le_opNorm, norm_le, (A ^ r).unit_le_opNorm _ (by simp [lp.norm_single])]
  exact ⟨t, by simpa only [pow_succ', ← A.toLinearMap_pow] using! ht, trace r t ht⟩

end Weil
