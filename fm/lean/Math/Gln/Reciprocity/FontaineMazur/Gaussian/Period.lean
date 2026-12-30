import Gln.Reciprocity.FontaineMazur.Gaussian.Zeta
import Gln.Reciprocity.FontaineMazur.WeilPairing.Fold

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {p : ℕ}

section Stage

variable {κ α β : Type} [Fintype κ] {V : SampleSpace → κ → ℤ} {k : ℕ}

theorem exists_info_complement {Z : SampleSpace → α} {Z' : SampleSpace → β} (hZ : Uniform Z) (hZ' : Uniform Z')
    (h : Z.FactorsThrough Z') : ∃ (γ : Type) (T : SampleSpace → γ),
      Independent Z T ∧ T.FactorsThrough Z' ∧ info X Z' = info X Z ∔ info X T := by
  have := hZ.nonempty
  obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff Z).1 h
  obtain ⟨γ, r, bij⟩ := hZ'.isBalanced_of_comp hZ
  have joint : Uniform (pair (f ∘ Z') (r ∘ Z')) := hZ'.comp (.of_bijective bij)
  exact ⟨γ, r ∘ Z', joint.independent, .comp_left .rfl _,
    (info_comp_of_injective bij.1).symm.trans (info_pair joint.independent)⟩

theorem cubeMod_factorsThrough {m n : ℕ} (dvd : m ∣ n) : (cubeMod m ∘ V).FactorsThrough (cubeMod n ∘ V) :=
  fun o o' eq => by
    simp only [Function.comp_apply] at eq ⊢
    rw [← sub_eq_zero, ← map_sub, coordMod_eq_zero_iff] at eq ⊢
    exact (Nat.cast_dvd_cast dvd).trans eq

variable (X p V) in
def residueSum : ℕ → X
  | 0 => 0
  | k + 1 => residueSum k ∔ info X (cubeMod (p ^ (k + 1)) ∘ V)

instance : IsCentered (residueSum X p V k) := by
  induction k <;> unfold residueSum <;> infer_instance

theorem vertical_eq_residueSum (P : ResiduePoint (𝓞 F)) (s : ℝ≥0) :
    vertical (intFrame X κ P) s V k = s • residueSum X P.p V k := by
  induction k with
  | zero => exact (EuclideanCone.smul_zero s).symm
  | succ k ih => rw [vertical, residueSum, ih, smul_coneAdd]

theorem heightLE_residueSum : HeightLE (residueSum X p V k) 0 := by
  induction k with
  | zero => exact heightLE_zero
  | succ k ih => simpa [residueSum] using ih.coneAdd (heightLE_info_zero _)

theorem dependsOnVar_residueSum (hV : IsLocal V) : DependsOnVar (residueSum X p V k) (cubeMod (p ^ k) ∘ V) := by
  induction k with
  | zero => exact .zero _
  | succ k ih =>
    exact (ih.mono (cubeMod_factorsThrough (pow_dvd_pow _ k.le_succ))).coneAdd (dependsOnVar_info (hV.comp _))

theorem norm_residueSum_le {Z : SampleSpace → α} (hZ : IsLocal Z) (h : V.FactorsThrough Z) :
    ‖residueSum X p V k‖ ≤ k * ‖info X Z‖ := by
  induction k with
  | zero => simp [residueSum]
  | succ k ih =>
    have le := (norm_sq_le_inner_info (X := X) hZ (h.comp_left (cubeMod (p ^ (k + 1))))).trans
      (inner_le_norm_mul_norm _ _)
    rw [Nat.cast_succ, add_one_mul]
    exact (norm_coneAdd_le _ _).trans (add_le_add ih (by nlinarith [EuclideanCone.norm_nonneg (info X Z)]))

theorem exists_residueSum_complement (hV : UniformMod (Pi.basisFun ℤ κ) (p ^ k) V) :
    ∃ w : X, IsCentered w ∧ DependsOnVar w (cubeMod (p ^ k) ∘ V) ∧ HeightLE w 0 ∧
      residueSum X p V k ∔ w = (k : ℝ≥0) • info X (cubeMod (p ^ k) ∘ V) := by
  induction k with
  | zero => exact ⟨0, inferInstance, .zero _, heightLE_zero, by simp [residueSum, EuclideanCone.zero_smul]⟩
  | succ k ih =>
    have low := hV.mono (pow_dvd_pow p k.le_succ) .rfl
    have factors := cubeMod_factorsThrough (V := V) (pow_dvd_pow p k.le_succ)
    obtain ⟨w, _, hw, free, sum⟩ := ih low
    obtain ⟨γ, T, indep, hT, eq⟩ := exists_info_complement (X := X) low.uniform hV.uniform factors
    obtain ⟨o, ho⟩ := hV.uniform.exists_isOppositeInfo X
    have hv := dependsOnVar_residueSum (X := X) (p := p) (k := k) hV.isLocal
    have ht := (dependsOnVar_info (X := X) indep.right).nnreal_smul k
    have new := (ht.mono hT).coneAdd (hw.mono factors)
    refine ⟨_, inferInstance, new, coneAdd_comm w _ ▸ free.coneAdd_smul (heightLE_info_zero T) k, ?_⟩
    rw [residueSum, coneAdd_comm, ← Splits.coneAdd_assoc ho.isOpposite (ho.splits new) (ho.splits (hv.mono factors)),
      indep.symm.coneAdd_assoc ht hw hv, coneAdd_comm w, sum, ← smul_coneAdd, coneAdd_comm (info X T), ← eq,
      Nat.cast_succ, ← smul_coneAdd_smul, one_smul]

variable (X) in
theorem exists_residueSum_opposite (hV : UniformMod (Pi.basisFun ℤ κ) (p ^ k) V) :
    ∃ o : X, IsCentered o ∧ HeightLE o 0 ∧ IsOpposite (residueSum X p V k) o ∧
      ∀ α, Full X α V → -(k * profileMass fun _ : κ => α) ≤ ⟪digit X α V, o⟫ := by
  classical
  obtain ⟨w, _, hw, free, sum⟩ := exists_residueSum_complement (X := X) hV
  obtain ⟨o, ho⟩ := hV.uniform.exists_isOppositeInfo X
  have : IsCentered o := by obtain ⟨_, _, _, rfl⟩ := ho; infer_instance
  refine ⟨_, inferInstance, free.coneAdd_smul ho.heightLE k,
    ho.isOpposite_of_coneAdd_eq (dependsOnVar_residueSum hV.isLocal) hw sum, fun α full => ?_⟩
  have first := full.inner_digitPoint_nonneg (hw.isFinitelySupported hV.uniform.isLocal)
  have second := X.neg_profileMass_le_inner_digitPoint_of_isOppositeInfo full.isCompactlySupported full.isLocal ho
  refine le_trans ?_ (inner_add_inner_le ..)
  rw [EuclideanCone.inner_smul_right, EuclideanCone.inner_comm, NNReal.coe_natCast]
  nlinarith [k.cast_nonneg (α := ℝ)]

theorem inner_digit_low_nonpos {q r : ℕ} [NeZero q] [NeZero r] {E : SampleSpace → κ → ZMod (q * r)} (hE : Uniform E)
    {α : DigitProfile} (full : ∀ U, UniformMod (Pi.basisFun ℤ κ) r U → Full X α U) {x : X}
    (hx : DependsOnVar x (cubeMod q ∘ leastResidue ∘ E)) : ⟪x, digit X α (leastResidue ∘ E)⟫ ≤ 0 := by
  obtain ⟨e, eq⟩ := exists_equiv_boxRep_eq (Pi.basisFun ℤ κ) (q := q) (q' := r) rfl
  simp only [← leastResidue_eq] at eq
  have joint : Uniform (pair (fun o => (e (E o)).1) fun o => (e (E o)).2) := hE.comp (.of_bijective e.bijective)
  have low : cubeMod q ∘ leastResidue ∘ E = fun o => (e (E o)).1 := funext fun o => by
    simp only [Function.comp_apply, ← eq, coordMod_add_smul, cubeMod_leastResidue]
  have upper := full _ (uniformMod_leastResidue dvd_rfl joint.snd)
  have scaled := upper.of_digitPoint_eq (upper.isLocal.comp ((q : 𝓞 F) • ·))
    (X.digitPoint_smul_right upper.isLocal (NeZero.ne (q : 𝓞 F)))
  refine le_of_eq_of_le ?_ (scaled.inner_digitPoint_add_nonpos
    (V' := fun o k => (leastResidue (e (E o)).1 k : 𝓞 F))
    (joint.independent.symm.mono (fun o o' h => by simp [h]) .rfl) (fun o o' h => by simp [h]) (low ▸ hx))
  rw [digit]
  congr 2
  funext o k
  simp [← eq, add_comm]

end Stage

variable {V : Vec} {n n' a b a' b' : ℝ}

theorem mass_mul_block {g : ℝ → ℝ} (hn : 0 ≤ n) (zero : ∀ j > n, g j = 0) :
    mass (fun j u => g j * block a b u) = (∫ j in 0..n, g j) * max (b - a) 0 := by
  simp only [mass, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
    integral_Ioi_eq_interval hn zero, block, MeasureTheory.integral_indicator_one measurableSet_Ioc,
    Real.volume_real_Ioc]

theorem mass_stairs_eq (hn : 0 ≤ n) (le : a ≤ b) : mass (stairs n a b) = n ^ 2 / 2 * (b - a) := by
  refine (mass_mul_block hn fun j h => by simp [h.le]).trans ?_
  rw [intervalIntegral.integral_congr (g := fun j => n - j) fun j h => by simp_all,
    intervalIntegral.integral_comp_sub_left (fun x => x)]
  simp [le]

theorem mass_stairs_mul_stairs (hn : 0 ≤ n) (le : n ≤ n') : mass (stairs n a b * stairs n' a' b') =
    max (min b b' - max a a') 0 * (n ^ 2 * (3 * n' - n) / 6) := by
  have eq : stairs n a b * stairs n' a' b' =
      fun j u => (max (n - j) 0 * max (n' - j) 0) * block (max a a') (min b b') u := by
    simp only [block, ← Set.Ioc_inter_Ioc, Set.inter_indicator_one]
    funext j u
    exact mul_mul_mul_comm ..
  rw [eq, mass_mul_block hn fun j h => by simp [h.le], mul_comm,
    intervalIntegral.integral_congr (g := fun j => (n - j) ^ 2 + (n' - n) * (n - j)) fun j h => by
      rw [Set.uIcc_of_le hn] at h
      simp only [max_eq_left (sub_nonneg.2 h.2), max_eq_left (sub_nonneg.2 (h.2.trans le))]; ring,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ 2 + (n' - n) * x),
    intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) ..),
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  ring

theorem fold_smul_block_le (hp : p.Prime) (hn : 0 ≤ n) (short : b ≤ a + Real.log p) (u : ℝ) :
    fold p (n • block a b) u ≤ n := by
  rw [fold_smul]
  exact mul_le_of_le_one_right hn (by simpa using fold_block_le (n := 1) hp.two_le (by simp; linarith) u)

theorem smul_block_nonneg (hn : 0 ≤ n) : 0 ≤ n • block a b :=
  smul_nonneg hn (Set.indicator_nonneg fun _ _ => zero_le_one)

theorem fits_of_period (hp : p.Prime) (hn : 0 ≤ n) (low : n ≤ 1 / Real.log p) (short : b ≤ a + Real.log p) :
    Fits 1 (n • block a b) :=
  ⟨(IsStep.block ..).smul n, smul_block_nonneg hn, p, hp, fun u => (fold_smul_block_le hp hn short u).trans low⟩

theorem isFull_of_period (hp : p.Prime) (hn : 0 ≤ n) (short : b ≤ a + Real.log p)
    (hV : ∀ i, UniformMod (Pi.basisFun ℤ _) (p ^ ⌊n * i.N⌋₊) (V i)) : IsFull X (n • block a b) V :=
  isFull_of_fold ((IsStep.block ..).smul n) (smul_block_nonneg hn) hp (fold_smul_block_le hp hn short) (.of_forall hV)

theorem isSide_split (hp : p.Prime) (hn : 0 ≤ n) (low : n ≤ 1 / Real.log p) :
    IsSide 1 fun i => p ^ ⌊n * i.N⌋₊ * p ^ ⌊(1 / Real.log p - n) * i.N⌋₊ := by
  have pos : 0 < Real.log p := Real.log_pos (mod_cast hp.one_lt)
  have := hp.pos
  have lim := (isSide_pow hp (mul_nonneg hn pos.le)).tendsto.add
    (isSide_pow hp (mul_nonneg (sub_nonneg.2 low) pos.le)).tendsto
  simp only [mul_div_cancel_right₀ _ pos.ne', ← add_mul, add_sub_cancel, one_div_mul_cancel pos.ne'] at lim
  exact ⟨fun _ => by positivity, lim.congr fun i => by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]⟩

theorem exp_add_log_prime (hp : p.Prime) (a : ℝ) : Real.exp (a + Real.log p) = p * Real.exp a := by
  rw [Real.exp_add, Real.exp_log (mod_cast hp.pos), mul_comm]

variable (X) (hV : HasSize 1 V) (hp : p.Prime) (hn : 0 ≤ n) (low : n ≤ 1 / Real.log p)
include hV hp hn low

theorem HasSize.inner_stairs_period (le : a ≤ b) (le' : b ≤ a + Real.log p) :
    ⟪zeta X V (stairs n a b), zeta X V (stairs n b (a + Real.log p))⟫ = 0 := by
  have fits := fits_of_period (a := a) hp hn low le_rfl
  rw [hV.inner_zeta fits
    ((under_stairs ..).mono fits.isStep (smul_le_smul_of_nonneg_left (block_mono le_rfl le') hn))
    ((under_stairs ..).mono fits.isStep (smul_le_smul_of_nonneg_left (block_mono le le_rfl) hn)),
    mass_stairs_mul_stairs hn le_rfl]
  simp [le, le']

theorem HasSize.apart_stairs (le : a ≤ b) (le' : b ≤ a + Real.log p) :
    Apart p (zeta X V (stairs n a b)) (zeta X V (stairs n b (a + Real.log p))) := by
  rintro P rfl s
  obtain ⟨E, hE, near⟩ := hV.exists_box (isSide_split hp hn low)
  have mod (i : Index) : UniformMod (Pi.basisFun ℤ _) (P.p ^ ⌊n * i.N⌋₊) (box E i) :=
    uniformMod_leastResidue (dvd_mul_right ..) (hE i)
  rw [hV.inner_stairs_period X hp hn low le le', mul_zero, near.zeta_eq (under_stairs ..),
    near.zeta_eq (under_stairs ..)]
  have first := (isFull_of_period (X := X) hp hn le' mod).rep_stair 1
  have second := (isFull_of_period (X := X) hp hn (add_le_add_left le _) mod).rep_stair 1
  rw [one_smul] at first second
  refine le_of_tendsto' (first.tendsto_pair (second.smul s) _) fun i =>
    div_nonpos_of_nonpos_of_nonneg (((X.localPairing P).pair_le_inner_red _ _).trans ?_) (by positivity)
  simp only [ResiduePoint.red_smul, EuclideanCone.inner_smul_left, EuclideanCone.inner_smul_right, ← mul_assoc,
    exp_add_log_prime hp]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) <|
    stair_orthogonal (Φ := intFrame X _ P) (isFrobenius_intCoordinates P) (Real.exp_pos a) (Real.exp_le_exp.2 le)
      ((Real.exp_le_exp.2 le').trans_eq (exp_add_log_prime hp a)) (mod i)

theorem HasSize.exists_vertical : ∃ v v' : Cone X, HeightAtMost v 0 ∧ HeightAtMost v' 0 ∧ IsOpposite v v' ∧
    (∀ (a : ℝ) (s : ℝ≥0), s ≤ Real.exp a → Congruent p (s • zeta X V (stairs n a (a + Real.log p))) (s • v)) ∧
    ∀ m a b, 0 ≤ m → m + n ≤ 1 / Real.log p → b ≤ a + Real.log p →
      ⟪zeta X V (stairs m a b), v⟫ ≤ 0 ∧ -(n * mass (stairs m a b)) ≤ ⟪zeta X V (stairs m a b), v'⟫ := by
  obtain ⟨E, hE, near⟩ := hV.exists_box (isSide_split hp hn low)
  have mod (i : Index) : UniformMod (Pi.basisFun ℤ _) (p ^ ⌊n * i.N⌋₊) (box E i) :=
    uniformMod_leastResidue (dvd_mul_right ..) (hE i)
  choose o centred free opposite acute using fun i => exists_residueSum_opposite X (mod i)
  have floor (i : Index) : (i.N : ℝ)⁻¹ * ⌊n * i.N⌋₊ ≤ n :=
    (inv_mul_le_iff₀' (mod_cast i.N_pos)).2 (Nat.floor_le (by positivity))
  have hv := (((isSide_split hp hn low).rep_info (X := X) hE).smul n.toNNReal).of_norm_le
    (y := fun i => (i.N : ℝ≥0)⁻¹ • residueSum X p (box E i) ⌊n * i.N⌋₊) <| .of_forall fun i => by
      rw [EuclideanCone.norm_smul, EuclideanCone.norm_smul, Real.coe_toNNReal _ hn]
      grw [norm_residueSum_le (V := box E i) (hE i).isLocal (.comp_left .rfl _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (floor i) (EuclideanCone.norm_nonneg _)
  have ho := hv.of_norm_le (.of_forall fun i => ((opposite i).smul (i.N : ℝ≥0)⁻¹).norm_eq.le)
  refine ⟨_, _, hv.heightAtMost_zero (.of_forall fun _ => inferInstance)
      (.of_forall fun i => by simpa using heightLE_residueSum.smul (i.N : ℝ≥0)⁻¹),
    ho.heightAtMost_zero (.of_forall fun _ => inferInstance)
      (.of_forall fun i => by simpa using (free i).smul (i.N : ℝ≥0)⁻¹),
    hv.isOpposite ho (.of_forall fun i => (opposite i).smul _), fun a s hs => ?_, fun m a b hm room short => ?_⟩
  · rw [near.zeta_eq (under_stairs ..)]
    refine ((isFull_of_period hp hn le_rfl mod).rep_stair s).congruent (hv.smul s) ?_
    rintro P rfl
    refine .of_forall fun i z => ?_
    have same := stair_vertical (Φ := intFrame X _ P) (ram_ne_zero P) (coe_ram P).le (Real.exp_pos a) hs (mod i) z
    rw [ResiduePoint.scaledPairing_pair, ResiduePoint.scaledPairing_pair, vertical_eq_residueSum] at same
    rw [smul_comm s, exp_add_log_prime hp]
    simp only [smul_inv_smul₀ (Nat.cast_ne_zero.2 i.N_pos.ne' : (i.N : ℝ≥0) ≠ 0)]
    exact mul_left_cancel₀ (by simpa using ram_ne_zero P) same
  have : NeZero p := ⟨hp.ne_zero⟩
  have under := under_stairs m a b
  obtain ⟨C, bound⟩ := under.exists_le_smul
  have full (i : Index) (U) (hU : UniformMod (Pi.basisFun ℤ (Fin i.m)) (p ^ ⌊(1 / Real.log p - n) * i.N⌋₊) U) :
      Full X (atDigits i.N (stairs m a b)) U :=
    (full_of_fold under.isStep (smul_block_nonneg hm) hp
      (fun u => (fold_smul_block_le hp hm short u).trans (le_sub_iff_add_le.2 room)) i.N_pos hU).of_le_smul (c := C)
      fun _ => bound _ i.N_pos
  rw [near.zeta_eq under]
  refine ⟨(under.rep X _).inner_nonpos hv (.of_forall fun i => ?_),
    le_of_tendsto_of_tendsto' (under.tendsto_profileMass.const_mul n).neg ((under.rep X _).tendsto_inner ho) fun i => ?_⟩
  · rw [EuclideanCone.inner_smul_right, EuclideanCone.inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (inner_digit_low_nonpos (hE i) (full i) (dependsOnVar_residueSum (mod i).isLocal))
  · have nonneg := profileInner_nonneg (fun _ : Fin i.m => atDigits i.N (stairs m a b)) 1
    rw [profileInner_one_right] at nonneg
    rw [← mul_div_assoc, ← neg_div, EuclideanCone.inner_smul_right]
    gcongr
    grw [← acute i _ (full i _ (uniformMod_leastResidue (dvd_mul_left ..) (hE i)))]
    push_cast
    nlinarith [floor i]

end FontaineMazurTheory.Gaussian
