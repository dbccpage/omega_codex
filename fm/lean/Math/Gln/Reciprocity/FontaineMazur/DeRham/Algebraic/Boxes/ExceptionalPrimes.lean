import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.ResidueSets
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.NoiseFibre
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.NegligibleNumbers
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence

noncomputable section

open Filter Real Finset CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.DeRham.Algebraic

namespace Unseen

theorem shearDist_le {M : Model} {A : Type} [AddCommGroup A] [Finite A] {t B} {σ : ∀ p, M.Place p → Equiv.Perm A}
    (add : ∀ p v a b, σ p v (a + b) = σ p v a + σ p v b) (light : weight t ≤ 4) {x y η ξ : M.Point A}
    (h : M.IsBarycentre t B (fun p v => M.relabel (σ p v) x) η) (k : M.IsBarycentre t B (fun p v => M.relabel (σ p v) y) ξ) :
    M.shearDist (fun a => a) ((4⁻¹ : ℝ≥0) • η) ((4⁻¹ : ℝ≥0) • ξ) ≤ M.shearDist (fun a => a) x y := by
  have key := ((h.sum k).relabel (shearBy fun a => a)).dist_le (h.sum k)
  have same p v := M.shearDist_relabel (σ p v) (σ p v) (θ := fun a => a) (θ' := fun a => a) (fun a b => (add ..).symm) x y
  simp only [← M.shearDist_eq, same, M.integral_const] at key
  rw [M.shearDist_smul]; push_cast
  nlinarith [M.shearDist_nonneg (fun a => a) x y]

theorem isCrudeSubgroup_quarter {S : Scale ℕ} {M : ℕ → Model} {A : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    {t : ℕ → Finset ℕ} {B : ℕ → ℝ} {σ : ∀ i p, (M i).Place p → Equiv.Perm (A i)} {x η : ∀ i, (M i).Point (A i)}
    (h : ∀ i, (M i).IsBarycentre (t i) (B i) (fun p v => (M i).relabel (σ i p v) (x i)) (η i))
    (add : ∀ i p v a b, σ i p v (a + b) = σ i p v a + σ i p v b) (light : ∀ i, weight (t i) ≤ 4) (crude : S.IsCrudeSubgroup₂ x) :
    S.IsCrudeSubgroup₂ fun i => (4⁻¹ : ℝ≥0) • η i := by
  have zero i := (M i).isBarycentre_zero (Ω := A i) (h i).prime (h i).pos
  refine ⟨crude.zero.short.arrow fun i => ?_, crude.self.short.arrow fun i => shearDist_le (add i) (light i) (h i) (h i),
    (crude.neg.short.arrow fun i => shearDist_le (add i) (light i) (h i) ((zero i).coneAdd_neg.congr (by simp))).trans
      (κ := fun _ a => a) (.of_eq_zero fun i => le_antisymm ?_ ((M i).shearDist_nonneg ..))⟩
  · simpa using shearDist_le (x := 0) (add i) (light i) ((zero i).congr (by simp)) (h i)
  obtain ⟨a, ha⟩ := exists_add_of_le (a := 4⁻¹ * (weight (t i)).toNNReal) (b := 1)
    (inv_mul_le_one_of_le₀ (by simpa using light i) (by simp))
  rw [zero_coneAdd, smul_smul]
  generalize 4⁻¹ * (weight (t i)).toNNReal = c at ha
  have key := (M i).shearDist_coneAdd_le (fun a : A i => a) (c • (M i).neg _) (a • 0) (c • (M i).neg _) (a • (M i).neg _)
  rw [(M i).shearDist_smul, (M i).shearDist_smul, smul_coneAdd_smul, ← ha] at key
  simpa using key

variable (R : Rep) (n : ℕ)

abbrev Square := Matrix (Fin R.r) (Fin R.r) (ZMod (R.ℓ ^ n))

def act : R.Γ →* Equiv.Perm (Square R n) := (MulAction.toPermHom _ _).comp (matrixMod R.ρ n).toHomUnits

theorem act_apply (g z) : act R n g z = matrixMod R.ρ n g * z := rfl

def scalar : ZMod (R.ℓ ^ n) →+ Square R n := (algebraMap _ (Square R n)).toAddMonoidHom

variable {R n}

theorem ncard_scalar (Ψ) : (scalar R n '' Ψ).ncard = Ψ.ncard :=
  have := NeZero.of_pos R.r_pos
  Set.ncard_image_of_injective _ fun _ _ => Matrix.scalar_inj.1

variable (s : Setting R)

instance : s.scale.Moderate fun i => Square R (s.n i) :=
  inferInstanceAs (s.scale.Moderate fun i => Fin R.r → Fin R.r → ZMod (R.ℓ ^ s.n i))

instance : BoundedPrimes fun i => Square R (s.n i) :=
  inferInstanceAs (BoundedPrimes fun i => Fin R.r → Fin R.r → ZMod (R.ℓ ^ s.n i))

theorem small_pair {Ψ Ξ : ∀ i, Set (ZMod (R.ℓ ^ s.n i))} (hΨ : s.scale.IsApprox Ψ) (hΞ : s.scale.IsApprox Ξ)
    {x η : ∀ i, (s.M i).Point (Square R (s.n i))} (hx : s.scale.Represents x fun i => scalar R _ '' Ψ i)
    {t : ℕ → Finset ℕ} {B : ℕ → ℝ} (light : ∀ i, weight (t i) ≤ 4)
    (h : ∀ i, (s.M i).IsBarycentre (t i) (B i) (fun p v => (s.M i).relabel (act R _ ((s.M i).φ p v)) (x i)) (η i))
    (c : ℕ → ℤ_[R.ℓ]) (g : ℕ → R.Γ) (β : ∀ i, (s.M i).Pairing) [∀ i, (β i).IsLocal] :
    s.scale.Small fun i => 4 * ((β i).pair ((s.M i).relabel (act R _ (g i)) (x i)) ((4⁻¹ : ℝ≥0) • η i) +
      gain (c i * (R.ρ (g i)).trace) (Ψ i) (Ξ i) - log (Ψ i).ncard) -
      (s.M i).integral (t i) fun p v => gain (c i * (R.ρ ((s.M i).φ p v)).trace) (Ψ i) (Ξ i) := by
  let τ i : Square R (s.n i) →+ _ := (AddMonoidHom.mulLeft (PadicInt.toZModPow (s.n i) (c i))).comp (Matrix.traceAddMonoidHom _ _)
  obtain ⟨y, hy, height⟩ : ∃ y : ∀ i, (s.M i).Point _, s.scale.Represents y (fun i => almostPreimage (τ i) (Ξ i)) ∧
      ∀ i, (s.M i).HeightLE (y i ∔ (s.M i).whole _) 0 :=
    ⟨_, (hΞ.preimage (isAlmostHom τ)).represents, fun i => (s.M i).constant_coneAdd ((s.M i).height_ofSet _) ((s.M i).height_whole _)⟩
  have moved (g : ℕ → R.Γ) := hx.image (e := fun i => act R _ (g i)) (isAlmostHom fun i => .mulLeft (matrixMod R.ρ (s.n i) (g i)))
  have rΨ := hΨ.represents (P := fun i => (s.M i).toPoints)
  have rΞ := hΞ.represents (P := fun i => (s.M i).toPoints)
  have := rΨ.isCrudeSubgroup
  have := hy.isCrudeSubgroup
  have key {β : ∀ i, (s.M i).Pairing} [∀ i, (β i).IsLocal] (E : Elements s.scale β) (g : ℕ → R.Γ) :
      (E.value fun i => gain (c i * (R.ρ (g i)).trace) (Ψ i) (Ξ i)) =
        relDim E (E.group fun i => (s.M i).relabel (act R _ (g i)) (x i)) (E.group y) := by
    let f i := (AddMonoidHom.mulLeft (matrixMod R.ρ (s.n i) (g i))).comp (scalar R (s.n i))
    have line := moved g
    simp only [Set.image_image] at line
    rw [value_gain E hΨ hΞ, rΨ.group_image E (isAlmostHom f) line, E.almostHomMap_hom_eq_map, relDim_map,
      rΞ.group_preimage E (isAlmostHom τ) hy, E.almostHomMap_hom_eq_map, AddSubgroup.comap_comap]
    congr 2; ext a
    rw [AddMonoidHom.comp_apply, ← E.comp_map]
    congr 2; ext i z
    simp [τ, f, scalar, Algebra.algebraMap_eq_smul_one, Matrix.trace, ← mul_sum]; ring
  have test : s.scale.Small fun i => -(s.M i).mass (η i) - ⟪y i, η i⟫ -
      (s.M i).integral (t i) fun p v => gain (c i * (R.ρ ((s.M i).φ p v)).trace) (Ψ i) (Ξ i) := by
    refine s.small_of_forall (fun i g => -⟪y i ∔ (s.M i).whole _, (s.M i).relabel (act R _ g) (x i)⟫ -
      gain (c i * (R.ρ g).trace) (Ψ i) (Ξ i)) 1 (fun g => small_of_elements (fun i => (s.M i).innerPairing) fun E => ?_)
      fun i b hb le => ?_
    · have := (moved g).isCrudeSubgroup
      rw [E.value_sub, key, relDim, inf_comm, hy.isSharp.dim_inf, E.dim_group]
      simp
    have mean := (s.M i).integral_le (s := t i) fun p _ v => le ((s.M i).φ p v)
    have test := (h i).test (height i)
    rw [Model.integral_sub, Model.integral_neg] at mean
    rw [Points.coneAdd_whole_inner] at test
    nlinarith [light i, s.four_le i]
  have crude := isCrudeSubgroup_quarter (M := fun i => (s.M i).toModel) h (fun _ _ _ _ _ => mul_add ..) light hx.isCrudeSubgroup
  have meet : s.scale.Small fun i => (β i).pair ((s.M i).relabel (act R _ (g i)) (x i)) ((4⁻¹ : ℝ≥0) • η i) +
      gain (c i * (R.ρ (g i)).trace) (Ψ i) (Ξ i) - log (Ψ i).ncard + (s.M i).mass ((4⁻¹ : ℝ≥0) • η i) +
      (β i).pair (y i) ((4⁻¹ : ℝ≥0) • η i) := small_of_elements β fun E => by
    have := (moved g).isCrudeSubgroup
    have triangle := relDim_triangle E (E.group fun i => (s.M i).relabel (act R _ (g i)) (x i))
      (E.group fun i => (4⁻¹ : ℝ≥0) • η i) (E.group y)
    rw [← key, relDim, relDim, inf_comm _ (E.group y), hy.isSharp.dim_inf, (moved g).isSharp.dim_inf, (moved g).dim_group,
      E.dim_group] at triangle
    simp only [Set.ncard_image_of_injective _ (Equiv.injective _), ncard_scalar] at triangle
    simp only [E.value_add, E.value_sub]
    linarith
  refine ((meet.const_mul 4).add test).mono fun i => ?_
  have := (β i).inner_le_pair (y i) ((4⁻¹ : ℝ≥0) • η i)
  rw [EuclideanCone.inner_smul_right] at this
  rw [Points.mass_smul]; push_cast at this ⊢
  linarith

theorem exists_meeting {γ Λ Λ' : ℝ} (M : R.Level (R.level n) γ) {κ : Square R n → ℕ} (uniform : IsUniform κ)
    (pos : 0 < ‖M.noise κ‖ ^ 2) (hΛ : 2 ≤ Λ) (hγ : γ ≤ Λ') (hΛ' : Λ ≤ Λ')
    (size : 100 * log (Nat.card (Square R n)) ≤ Λ * ‖M.noise κ‖ ^ 2) :
    ∃ exceptions : Finset ℕ, #exceptions ≤ 8 * Λ' ^ R.C₀ + 3 * R.first ∧ ∀ q, R.Good q → q ∉ exceptions →
      ∃ v δ t B η, t ⊆ window 1 (q / exp 1) ∧ (∀ p ∈ t, R.Good p) ∧
        M.IsBarycentre t B (fun p v => M.relabel (act R n (M.φ p v)) (M.noise κ)) η ∧
        9 * (‖M.noise κ‖ ^ 2 / Λ) ≤ (M.atDepth v δ).pair (M.relabel (act R n (M.φ q v)) (M.noise κ)) η := by
  obtain ⟨w, δ, h, E, hw, -, sees, few, agree⟩ := exists_fibre_sees
    (M.hasFibres (act R n) (fun g hg => Equiv.ext fun z => by simp [act_apply, MonoidHom.mem_ker.1 hg]) (M.isMark_infoSubWhole_for_noise uniform))
    (M.noise_heightLE_infoSubWhole κ) (by nlinarith [EuclideanCone.norm_nonneg (M.noise κ)])
    (by rw [M.mass_noise uniform, M.norm_noise_sq uniform, neg_sub]) M.two_le hΛ hγ hΛ' size
  refine ⟨{p ∈ E | p.Prime} ∪ range (3 * R.first), ?_, fun q good out => ?_⟩
  · have count := card_nsmul_le_sum {p ∈ E | p.Prime} (fun p => log p) (1 / 2) fun p hp => by
      linarith [log_le_log two_pos (y := p) (mod_cast (mem_filter.1 hp).2.two_le), log_two_gt_d9]
    have := sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime E) fun p _ _ => log_natCast_nonneg p
    grw [card_union_le]
    simp at count ⊢; linarith
  simp only [mem_union, mem_filter, good.1, and_true, mem_range, not_or, not_lt] at out
  obtain ⟨v, -, near⟩ := exists_le_of_expect_le univ_nonempty (agree q good.1 good.2 out.1 1 le_rfl)
  rw [pow_one, pow_one] at near
  have hq := good.1.pos
  have sub : window w (q / exp w) ⊆ window 1 (q / exp 1) := fun p hp => by
    rw [mem_window, mul_div_cancel₀ _ (exp_ne_zero _)] at hp ⊢
    exact ⟨hp.1, le_trans (by gcongr) hp.2.1, hp.2.2⟩
  refine ⟨v, δ, _, _, _, sub, fun p hp => ?_, M.isBarycentre_eta _ _ w one_pos (by positivity), ?_⟩
  · obtain ⟨prime, le, -⟩ := mem_window.1 (sub hp)
    rw [div_le_iff₀ (exp_pos _)] at le
    have : q ≤ p * 3 := by grw [exp_one_lt_three.le] at le; exact_mod_cast le
    exact ⟨prime, by omega⟩
  have change := (abs_le.1 (((M.atDepth v δ).abs_pair_sub_le_norm_mul_pairingDist (M.relabel (act R n (M.φ q v)) (M.noise κ)) _ _).trans
    (mul_le_mul_of_nonneg_left near (EuclideanCone.norm_nonneg _)))).1
  rw [Points.Pairing.pair_relabel, M.norm_relabel, ← mul_div_assoc, ← sq] at change
  linarith [(M.atDepth v δ).inner_le_pair (M.noise κ) h]

theorem false_of_new {Ψ Ξ : ∀ i, Set (ZMod (R.ℓ ^ s.n i))} (hΨ : s.scale.IsApprox Ψ) (hΞ : s.scale.IsApprox Ξ)
    (zero : ∀ i, 0 ∈ Ψ i) (c : ℕ → ℤ_[R.ℓ]) (big : ∀ i, s.n i / s.Λ i ≤ log (Ψ i).ncard)
    (new : ∀ i (exceptions : Finset ℕ), #exceptions ≤ s.n i ^ s.C i → ∃ q, R.Good q ∧ q ∉ exceptions ∧
      ∑ p ∈ window 1 (q / exp 1), log p / p * gain (c i * R.trace p 1) (Ψ i) (Ξ i) ≤ s.n i / s.Λ i ^ s.C i ∧
      log (Ψ i).ncard ≤ gain (c i * R.trace q 1) (Ψ i) (Ξ i)) : False := by
  obtain ⟨κ, gauge⟩ : ∃ κ : ∀ i, Square R (s.n i) → ℕ, s.scale.IsGauge κ fun i => scalar R _ '' Ψ i :=
    ⟨_, (hΨ.image (isAlmostHom fun i => scalar R (s.n i))).isGauge⟩
  have hx := gauge.represents (P := fun i => (s.M i).toPoints)
  obtain ⟨i₀, large⟩ := eventually_atTop.1 <| (s.eventually_le ((hx.norm_sq (bounded_log_ncard _)).const_mul 2)).and <|
    (s.eventually_le_C (200 * (R.r * (R.r * log R.ℓ)))).and (s.eventually_le_C (firstPower R * R.C₀ + 3 * R.first + 8 : ℕ))
  have (i : ℕ) : ∃ q v δ t B η, weight t ≤ 4 ∧
      (s.M i).IsBarycentre t B (fun p v => (s.M i).relabel (act R _ ((s.M i).φ p v)) ((s.M i).noise (κ i))) η ∧ (i₀ ≤ i →
      2 * (s.n i / s.Λ i ^ 3) ≤ ((s.M i).atDepth v δ).pair ((s.M i).relabel (act R _ ((s.M i).φ q v)) ((s.M i).noise (κ i))) η ∧
      log (Ψ i).ncard ≤ gain (c i * (R.ρ ((s.M i).φ q v)).trace) (Ψ i) (Ξ i) ∧
      ((s.M i).integral t fun p v => gain (c i * (R.ρ ((s.M i).φ p v)).trace) (Ψ i) (Ξ i)) ≤ s.n i / s.Λ i ^ s.C i) := by
    obtain lt | ge := lt_or_ge i i₀
    · exact ⟨0, Classical.arbitrary _, 0, ∅, 1, 0, by simp [weight],
        ((s.M i).isBarycentre_zero (by simp) one_pos).congr (by simp), by omega⟩
    obtain ⟨near, size, power⟩ := large i ge
    have four := s.four_le i
    have hn := s.one_le_n i
    rw [ncard_scalar] at near
    have long : s.n i / s.Λ i / 2 ≤ ‖(s.M i).noise (κ i)‖ ^ 2 := by
      linarith [big i, neg_abs_le (‖(s.M i).noise (κ i)‖ ^ 2 - log (Ψ i).ncard)]
    obtain ⟨E, few, meets⟩ := exists_meeting (Λ := s.Λ i ^ 2) (s.M i) (gauge.uniform i) (long.trans_lt' (by positivity))
      (by nlinarith) (s.γ_le i) (by grw [s.Λ_le]; exact pow_le_pow_right₀ hn (two_le_firstPower R)) (by
        grw [← long]
        simp only [Square, Matrix, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.cast_pow, log_pow]
        field_simp; linarith [s.large i])
    obtain ⟨q, good, out, before, after⟩ := new i E <| by
      have le : s.C i + 2 ≤ s.n i := mod_cast (s.large i).trans (s.Λ_le i)
      rw [Setting.X₁, ← pow_mul] at few
      norm_cast at few power
      have := Nat.one_le_pow (firstPower R * R.C₀) (s.n i) (by omega)
      have : 3 * R.first + 8 ≤ s.n i := by omega
      exact le_trans (by rw [pow_succ]; nlinarith) (Nat.pow_le_pow_right (i := firstPower R * R.C₀ + 1) (by omega) (by omega))
    obtain ⟨v, δ, t, B, η, sub, goods, bary, sees⟩ := meets q good out
    refine ⟨q, v, δ, t, B, η, (Window.weight_mono sub).trans (Window.weight_le_four le_rfl (by have := good.1.pos; positivity)),
      bary, fun _ => ⟨le_trans (by grw [← long]; field_simp; norm_num) sees, ?_, le_trans ?_ before⟩⟩
    · rwa [R.trace_of_isConj ((s.M i).isConj good v)]
    rw [(s.M i).integral_congr (g := fun p _ => gain (c i * R.trace p 1) (Ψ i) (Ξ i))
      fun p hp v => by rw [R.trace_of_isConj ((s.M i).isConj (goods p hp) v)], Model.integral_of_primes]
    exact sum_le_sum_of_subset_of_nonneg sub fun p _ _ => mul_nonneg (by positivity) (gain_nonneg' _ _ (zero i))
  choose q v δ t B η light bary facts using this
  obtain ⟨i, le, ge⟩ := (((small_pair s hΨ hΞ hx light bary c (fun i => (s.M i).φ _ (v i))
    fun i => (s.M i).atDepth (v i) (4 * δ i)).add s.small_slack 3).and (eventually_ge_atTop i₀)).exists
  obtain ⟨sees, after, before⟩ := facts i ge
  simp only [Model.pair_smul, NNReal.coe_inv, NNReal.coe_ofNat, inv_mul_cancel_left₀ (four_ne_zero (α := ℝ))] at le
  linarith [div_pos (one_pos.trans_le (s.one_le_n i)) (pow_pos (s.Λ_pos i) 3)]

end Unseen

theorem exists_unseen (R : Rep) : ∃ C : ℕ, ∀ {n : ℕ} {Λ : ℝ} {Ψ Ξ : Set (ZMod (R.ℓ ^ n))} (c : ℤ_[R.ℓ]),
    C + 2 ≤ Λ → Λ ^ C ≤ n → IsSeed (n / Λ ^ C) Ψ → IsSeed (n / Λ ^ C) Ξ → n / Λ ≤ log Ψ.ncard →
    ∃ exceptions : Finset ℕ, #exceptions ≤ n ^ C ∧ ∀ q, R.Good q → q ∉ exceptions →
      ∑ p ∈ window 1 (q / exp 1), log p / p * gain (c * R.trace p 1) Ψ Ξ ≤ n / Λ ^ C →
      gain (c * R.trace q 1) Ψ Ξ < log Ψ.ncard := by
  by_contra! not
  choose n Λ Ψ Ξ c large le hΨ hΞ big new using fun i => not (i + firstConstant R)
  let s : Setting R := ⟨n, Λ, _, fun _ => le_rfl, large, le⟩
  exact Unseen.false_of_new s (isApprox_of_doubling s.small_slack fun i => (hΨ i).toDoubling)
    (isApprox_of_doubling s.small_slack fun i => (hΞ i).toDoubling) (fun i => (hΨ i).zero_mem) c big new

end FontaineMazurTheory.DeRham.Algebraic
