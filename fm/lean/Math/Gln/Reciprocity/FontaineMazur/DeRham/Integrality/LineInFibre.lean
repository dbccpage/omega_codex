import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.FibreTransfer
import Gln.Reciprocity.FontaineMazur.Traces.Readings.Barycentres

noncomputable section

open Finset Function Filter Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators NNReal Pointwise

namespace FontaineMazurTheory.DeRham.Integral

section

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {M : Model} {σ : ∀ p, M.Place p → Equiv.Perm Ω} {x : M.Point Ω}
  {first : ℕ} {P b ν ε T e : ℝ}

theorem exists_reciprocal (hF : M.Fibres σ first P (ε * T) x) (hx : ‖x‖ ≤ T) (pos : 0 < ε)
    (le_one : ε ≤ 1) (hb : 0 < b) (hν : 0 < ν) : ∃ b' > 0, ∃ h, M.IsFibre σ (M.eta σ x 1 b) (ε * T) ν h ∧
    ∀ {X : ℝ} {z : ∀ p, M.Place p → M.Point Ω} {η}, M.IsBarycentre (window 1 X) (b' * X) z η → first ≤ X →
      2 * P ^ 2 ≤ ε ^ 2 * X → 2 * P ^ 2 ≤ ε ^ 2 * (X * ν) → (∀ p v, ‖z p v‖ ≤ T) →
      (∀ p ∈ window 1 X, ∀ v,
        -(2 * ε * T ^ 2) ≤ ⟪M.relabel (σ p v) (z p v), M.eta σ x 1 b (p * ν)⟫) →
      -(20 * ε * T ^ 2) ≤ ⟪h, η⟫ := by
  have oneP := hF.one_le
  have x0 := EuclideanCone.norm_nonneg x
  have T0 : 0 ≤ T := x0.trans hx
  have hb' : 0 < ε * (b * ν / P) := by positivity
  obtain ⟨h, E, height, few, near⟩ := hF.exists_fibre hb hν
  have fibre : M.IsFibre σ (M.eta σ x 1 b) (ε * T) ν h := by
    refine ⟨hν, ⟨_, height⟩, (b * ν / P), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop first, Nat.cofinite_eq_atTop ▸ E.eventually_cofinite_notMem]
      with p first out prime using near p prime first out
  have norm : ‖h‖ ≤ 5 * T := by
    obtain ⟨X, hX, le, -⟩ := fibre.exists_far 1
    nlinarith [M.norm_eta_le_four_mul σ x hb (one_pos.trans_le hX)]
  refine ⟨_, hb', h, fibre, fun {X z η} bary first large large' hz acute => ?_⟩
  have hX : 0 < X := (mul_pos_iff_of_pos_left hb').1 bary.pos
  have small : P ^ 2 * (1 + ν⁻¹) / X ≤ ε ^ 2 := by
    rw [div_le_iff₀ hX]
    field_simp
    nlinarith
  have main := M.integral_le_add (s := window 1 X) (f := fun _ _ => -(7 / 2 * ε * T ^ 2))
    (g := fun p v => (M.atDepth v (ε * (b * ν / P) * X / p)).pair h (z p v)) (c := 5 * T ^ 2) (E ∩ window 1 X)
    (by positivity) (fun p hp out => by
      obtain ⟨prime, ge, -⟩ := mem_window.1 hp
      have := prime.pos
      have change := M.abs_expect_pair_sub_le
        (near p prime (mod_cast first.trans ge) fun mem => out (mem_inter.2 ⟨mem, hp⟩))
        fun v => (M.norm_relabel (σ p v) _).trans_le (hz p v)
      simp only [Points.Pairing.pair_relabel] at change
      have low := le_expect (s := univ) univ_nonempty fun v _ =>
        (acute p hp v).trans ((M.atDepth v (b * ν / P)).inner_le_pair ..)
      have swap : 𝔼 v, (M.atDepth v (b * ν / P)).pair (z p v) h ≤
          𝔼 v, ((M.atDepth v (ε * (b * ν / P) * X / p)).pair h (z p v) + ε * T ^ 2 / 2) :=
        expect_le_expect fun v _ => by
          have := EuclideanCone.norm_nonneg (z p v)
          grw [← hz p v]
          exact M.swap v pos (by positivity)
            (by rw [div_le_iff₀ (by positivity)]; gcongr) ..
      simp only [expect_add_distrib, Fintype.expect_const] at swap ⊢
      linarith [(abs_le.1 change).2])
    (fun p _ _ => by
      have : -(5 * T * T) ≤ 𝔼 v, (M.atDepth v (ε * (b * ν / P) * X / p)).pair h (z p v) :=
        le_expect univ_nonempty fun v _ => (neg_le_neg (mul_le_mul norm (hz p v)
          (EuclideanCone.norm_nonneg _) (by positivity))).trans (Points.Pairing.neg_le_pair ..)
      rw [Fintype.expect_const]
      linarith [show 0 ≤ ε * T ^ 2 by positivity])
  have light : weight (E ∩ window 1 X) ≤ ε := calc
    _ ≤ (∑ p ∈ E ∩ window 1 X, log p) / X :=
      Primes.sum_weight_le_sum_log_div hX fun p hp => (mem_window.1 (mem_inter.1 hp).2).2.1
    _ ≤ P ^ 2 * (1 + ν⁻¹) / X := by
      grw [← le_self_pow₀ oneP two_ne_zero, ← few]
      gcongr
      exact inter_subset_left
    _ ≤ ε := by nlinarith
  have cheap : b * P * (1 + ν) * ‖x‖ ^ 2 / (ε * (b * ν / P) * X) ≤ ε * T ^ 2 := calc
    _ = P ^ 2 * (1 + ν⁻¹) / X / ε * ‖x‖ ^ 2 := by field_simp; ring
    _ ≤ ε ^ 2 / ε * T ^ 2 := by gcongr
    _ = _ := by field_simp
  grw [M.integral_const, mul_neg, Window.weight_le_four le_rfl hX, light] at main
  have := bary.gain_le height
  rw [Model.gain] at this
  linarith

theorem exists_far {η h} (F : M.IsFibre σ η e ν h) (X₁ : ℝ) :
    ∃ X ≥ X₁, ‖h‖ ≤ ‖η X‖ + e ∧ M.mass h ≤ M.mass (η X) + ‖M.whole Ω‖ * e := by
  obtain ⟨δ, -, near⟩ := F.near
  obtain ⟨p, prime, near, far⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOf_prime).and_eventually
    (near.and ((tendsto_natCast_atTop_atTop.atTop_mul_const F.pos).eventually_ge_atTop X₁))).exists
  have mass := M.abs_expect_pair_sub_le (near prime) (y := fun _ => M.whole Ω) fun _ => le_rfl
  simp only [Points.Pairing.whole_pair, Points.mass_relabel, Fintype.expect_const] at mass
  exact ⟨_, far, by linarith [(abs_le.1 (M.abs_norm_sub_le (near prime))).1], by linarith [(abs_le.1 mass).1]⟩

end

open Rep

variable {R : Rep} {n : ℕ} {γ ε θ e X₁ X b ν : ℝ} {M : R.Level (R.level n) γ} {S : Digits R.ℓ n}

theorem sq_le_of_le_sqrt_add {a m T : ℝ} (a0 : 0 ≤ a) (m0 : 0 ≤ m) (T0 : 0 ≤ T) (le : m ≤ T ^ 2) (pos : 0 < ε)
    (one : ε ≤ 1) (h : a ≤ (1 + ε) * √m + ε * T) : a ^ 2 ≤ m + 8 * ε * T ^ 2 := by
  have root : √m ≤ T := sqrt_le_iff.2 ⟨T0, le⟩
  have : a ≤ √m + 2 * ε * T := by linear_combination h + ε * root
  linear_combination pow_le_pow_left₀ a0 this 2 + sq_sqrt m0 + 4 * ε * T * root + 4 * ε * T ^ 2 * one

theorem exists_fibre_near (h : R.Precise M ε X₁) (hS : R.copyLevel ≤ S.k) (hS' : S.k + R.copyLevel ≤ n)
    (hb : 0 < b) (hν : 0 < ν) (le : X₁ ≤ X) (le' : X₁ ≤ X * ν) (fits : R.Fits (ε * (n * log R.ℓ)) S S (X * ν)) :
    ∃ b' > 0, ∃ y, M.IsFibre (fun p v => R.left n (M.φ p v))
        (M.eta (fun p v => R.left n (M.φ p v)) (R.noiseMark M.toPoints S) 1 b) (ε * R.unit n) ν y ∧
      ‖y‖ ^ 2 ≤ R.dim * (S.k * log R.ℓ) + 8 * ε * R.unit n ^ 2 ∧
      dist (R.readingBarycentre M S b' X ∔ M.neg _) y ^ 2 ≤ 64 * ε * R.unit n ^ 2 := by
  have pos := h.pos
  have T0 := R.unit_nonneg n
  have hc := R.copies_pos
  have m0 : 0 ≤ R.dim * (S.k * log R.ℓ) := by positivity
  have m1 := R.dim_mul_le_unit_sq (R.k_mul_log_le S)
  obtain ⟨L, -, hL, fibres⟩ := h.fibres
  obtain ⟨b', hb', y, fibre, reciprocal⟩ := exists_reciprocal (fibres S).2 (R.norm_noiseMark_le _ S) pos h.le_one hb hν
  obtain ⟨Z, far, norm, mass⟩ := exists_far fibre X₁
  have hZ := h.pos_of_le far
  have short : ‖y‖ ^ 2 ≤ R.dim * (S.k * log R.ℓ) + 8 * ε * R.unit n ^ 2 := by
    refine sq_le_of_le_sqrt_add (EuclideanCone.norm_nonneg _) m0 T0 m1 pos h.le_one (norm.trans ?_)
    rw [add_le_add_iff_right]
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [noiseMark, M.eta_smul _ _ hc 1 hb hZ, EuclideanCone.norm_smul, mul_pow, mul_pow, sq_sqrt m0]
    grw [R.norm_eta_noise_sq_le S M.toModel M.φ hS' (by positivity) hZ (h.integral_le far)]
    exact le_of_eq (by field_simp)
  refine ⟨b', hb', y, fibre, short, ?_⟩
  have acute : -(20 * ε * R.unit n ^ 2) ≤ ⟪y, R.readingBarycentre M S b' X⟫ :=
    reciprocal (M.isBarycentre_eta _ _ 1 hb' (h.pos_of_le le)) (h.first_le.trans le) (by grw [hL, le])
      (by grw [hL, le']) (fun p v => by simpa using R.norm_readingMark_le_unit _ S) fun p hp v => by
    obtain ⟨prime, ge, lt⟩ := mem_window.1 hp
    have := prime.pos
    have eq (g : R.Γ) (𝒞 : R.Index → R.Copy) : M.relabel (R.left n g) (M.info (R.reading S 𝒞 g)) =
        M.info (R.reading S (fun i => R.copy g * 𝒞 i) 1) :=
      M.relabel_info_eq _ fun _ _ => by simp [funext_iff, sampleReading_apply, left_apply]
    rw [readingPoint, M.relabel_smul, M.relabel_smul, relabel_right_info_reading, mul_one, eq, CatZeroCone.inner_smul_left]
    grw [← (M.isBarycentre_eta _ _ 1 hb (X := p * ν) (by positivity)).test (M.height_info _),
      ← fits.le_integral (X := p * ν) (a := 2 * R.dim) (h.first_le.trans le') (by gcongr)
        (by grw [lt, mul_assoc]) (by positivity) fun q w => ?_, unit_sq]
    · linarith
    rw [noiseMark, M.relabel_smul, relabel_left_noise, EuclideanCone.inner_smul_right]
    grw [← R.neg_carry_le_inner _ (le_refl S.k) (fun i j e => R.base_injective (by simpa using e))
      fun i j e => R.base_injective (by simpa using e)]
    simp only [mul_one, dim_eq]
    linarith
  have long := sq_le_of_le_sqrt_add (EuclideanCone.norm_nonneg _) (mul_nonneg R.dim.cast_nonneg S.logCardTops_nonneg) T0
    (R.dim_mul_le_unit_sq S.logCardTops_le) pos h.le_one
    ((h.norm_readingBarycentre_le hS hb' le).trans (le_add_of_nonneg_right (by positivity)))
  have heavy := h.le_mass_readingBarycentre (S := S) hb' le
  grw [norm_whole_le_unit, M.mass_eta_eq_weight_mul _ _ hb hZ, mass_noiseMark] at mass
  have whole := R.norm_whole_sq_le M.toPoints n
  rw [M.norm_whole_sq] at whole
  rw [EuclideanCone.dist_sq_eq, ← EuclideanCone.inner_self (_ ∔ _)]
  simp only [M.coneAdd_neg_inner, M.inner_coneAdd_neg, M.mass_coneAdd, M.mass_neg, EuclideanCone.inner_self]
  rw [EuclideanCone.inner_comm] at acute
  rw [Digits.logCardTops] at long heavy
  linarith [mul_le_mul_of_nonneg_right (abs_le.1 (h.abs_weight_sub_le far)).1 m0,
    mul_le_mul_of_nonneg_left m1 pos.le, show 0 ≤ ε * R.unit n ^ 2 by positivity]

variable {B : Type} [Finite B] [Nonempty B] {K : Set (ZMod (R.ℓ ^ n))} {f : B → ZMod (R.ℓ ^ n)}

theorem le_inner_readingBarycentre (hb : 0 < b) (hX : 0 < X) (first : R.first ≤ X) (e0 : 0 ≤ e) (zero : 0 ∈ K)
    (mem : ∀ s, f s ∈ K) (carry : ∀ p ∈ window 1 X, S.carry (PadicInt.toZModPow n (R.trace p 1) • K) ≤ e) :
    log (Nat.card B) - 8 * R.dim * e ≤
      ⟪M.sum (R.readingBarycentre M S b X ∔ M.neg _) (M.neg B), graph M.toPoints fun s => f s • R.vec n 1 1⟫ := by
  set g := fun s => f s • R.vec n 1 1
  have test := (M.le_integral (c := -(2 * R.dim * e)) fun p hp v => ?_).trans
    (((M.isBarycentre_eta (fun p v => R.right n (M.φ p v)) (R.readingPoint M.toPoints S) 1 hb hX).sum_zero).test
      (height_graph M.toModel g))
  · rw [← zero_coneAdd (M.neg B), ← M.sum_coneAdd_sum, M.sum_neg, M.coneAdd_neg_inner, EuclideanCone.inner_comm]
    grw [readingBarycentre, ← test, mul_neg, Window.weight_le_four le_rfl hX, graph, M.mass_noise (isFrame_graph g).left,
      ← (isFrame_graph g).logRange_add, logRange_of_surjective Prod.snd_surjective]
    linarith
  obtain ⟨prime, ge, -⟩ := mem_window.1 hp
  rw [readingPoint, M.relabel_smul, relabel_right_info_reading, ← EuclideanCone.smul_zero R.copies, ← M.smul_sum,
    EuclideanCone.inner_smul_right, ← M.info_comp_fst, EuclideanCone.inner_comm, graph]
  have hZ := (R.isUniform_sampleReading S (𝒞 := fun i => R.base i * (R.copy (M.φ p v))⁻¹)
    (fun i j e => R.base_injective (by simpa using e)) (M.φ p v * 1)).comp_fst (Ω' := B)
  have hU := hZ.comp_equiv (shearBy g).symm
  grw [← M.noise_neg_dist_sq_le_inner_infoSubWhole hZ hU (isFrame_graph g).left (fun _ _ h => congrArg _ h)
    (logRange_comp (shearBy g).symm.surjective).ge,
    M.dist_info_sq_le_card_mul hZ hU (S.carries (PadicInt.toZModPow n (R.trace p 1) • K)).toFinite fun x i => ?_,
    ← Digits.carry, carry p hp, dim_eq, Nat.card_eq_fintype_card]
  · linarith
  obtain ⟨x, rfl⟩ := (shearBy g).surjective x
  rw [Equiv.symm_apply_apply]
  simp only [sampleReading_apply, shearBy_apply, map_add]
  refine S.top_add_sub_mem _ ?_
  rw [map_smul, read_vec, one_mul, mul_one, R.trMod_of_isConj n (M.isConj ⟨prime, mod_cast first.trans ge⟩ v)]
  split_ifs
  exacts [⟨_, mem _, mul_comm ..⟩, ⟨0, zero, by simp⟩]

theorem exists_fibre_line {U : ℝ} (h : R.Precise M ε X₁) (hS : R.copyLevel ≤ S.k) (hS' : S.k + R.copyLevel ≤ n)
    (U0 : 0 ≤ U) (hU : ε * R.unit n ^ 2 = U ^ 2) (hb : 0 < b) (hν : 0 < ν) (le : X₁ ≤ X) (le' : X₁ ≤ X * ν)
    (sub : S.diff ⊆ K) (mem : ∀ s, f s ∈ K) (carry : ∀ p, p ∈ window 1 X ∨ p ∈ window 2 (X * ν) →
      S.carry (PadicInt.toZModPow n (R.trace p 1) • K) ≤ ε * (n * log R.ℓ) / 12) :
    ∃ y, M.IsFibre (fun p v => R.left n (M.φ p v))
        (M.eta (fun p v => R.left n (M.φ p v)) (M.noise (R.kept S (fun i => (R.base i)⁻¹) 1)) 1 b) U ν y ∧
      ‖y‖ ^ 2 ≤ R.dim * (S.k * log R.ℓ) + 8 * U ^ 2 ∧ log (Nat.card B) - U ^ 2 - 8 * U * √(log (Nat.card B)) ≤
        R.copies * ⟪M.sum y (R.copies⁻¹ • M.neg B), graph M.toPoints fun s => f s • R.vec n 1 1⟫ := by
  have pos := h.pos
  have T0 := R.unit_nonneg n
  have hc := R.copies_pos
  have inv : ((R.copies⁻¹ : ℝ≥0) : ℝ) ≤ 1 := inv_le_one_of_one_le₀ R.one_le_copies
  obtain ⟨b', hb', y, fibre, norm, near⟩ := exists_fibre_near h hS hS' (b := b / R.copies) (by positivity) hν le le'
    ⟨le_rfl, (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      ((S.carry_mono (Set.smul_set_mono sub)).trans (carry p (.inr hp))) (by positivity)).trans <| by
        grw [← sum_mul, ← weight, weight_window_two_le (h.pos_of_le le')]
        linarith⟩
  refine ⟨R.copies⁻¹ • y, isFibre_smul fibre (inv_pos.2 hc) (fun Z hZ => ?_) ?_, ?_, ?_⟩
  · rw [noiseMark, M.eta_smul _ _ hc 1 (by positivity) hZ, inv_smul_smul₀ hc.ne', mul_div_cancel₀ _ (by positivity)]
  · grw [inv]
    exact (abs_le_of_sq_le_sq' (by linear_combination hU + ε * R.unit n ^ 2 * h.le_one) U0).2
  · grw [EuclideanCone.norm_smul, mul_pow, inv]
    linarith
  have test := le_inner_readingBarycentre (M := M) hb' (h.pos_of_le le) (h.first_le.trans le) (by positivity)
    (sub S.zero_mem_diff) mem fun p hp => carry p (.inl hp)
  have close : dist (R.readingBarycentre M S b' X ∔ M.neg _) y ≤ 8 * U := (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
  have := Boxes.pair_sub_left M.innerPairing (M.sum (R.readingBarycentre M S b' X ∔ M.neg _) (M.neg B)) (M.sum y (M.neg B))
    (graph M.toPoints fun s => f s • R.vec n 1 1)
  simp only [Points.innerPairing_pair, norm_graph, M.dist_sum_left] at this
  grw [close] at this
  rw [← M.smul_sum, ← CatZeroCone.inner_smul_left, smul_inv_smul₀ hc.ne']
  linarith [mul_le_mul_of_nonneg_left (R.dim_mul_le_unit_sq (n := n) le_rfl) pos.le, sq_nonneg U]

end FontaineMazurTheory.DeRham.Integral
