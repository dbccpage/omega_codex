import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.JetCount

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open Set MeasureTheory
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Type} [Fintype σ] {n k K : ℕ}

abbrev Exp (n : ℕ) := Fin n → Fin n → ℚ_[ℓ]

def turn (γ : SL(n, ℚ_[ℓ])) : Exp n →L[ℚ_[ℓ]] Exp n := LinearMap.toContinuousLinearMap ((Matrix.vecMulLinear γ.1).compLeft _)

theorem of_turn (γ : SL(n, ℚ_[ℓ])) (t) : Matrix.of (turn γ t) = .of t * γ.1 := rfl

theorem turn_turn (γ δ : SL(n, ℚ_[ℓ])) (t) : turn δ (turn γ t) = turn (γ * δ) t := Matrix.of.injective (by simp only [of_turn]; exact mul_assoc ..)

@[simp] theorem turn_one (t : Exp n) : turn 1 t = t := Matrix.of.injective (by rw [of_turn]; exact mul_one _)

def lat (k : ℕ) (γ : SL(n, ℚ_[ℓ])) : AddSubgroup (Exp n) where
  carrier := {t | ‖turn γ t‖ ≤ (ℓ : ℝ) ^ k}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := (congrArg _ (map_add ..)).trans_le (Local.add_le a b)

variable {γ : SL(n, ℚ_[ℓ])} {Λ Λ' : AddSubgroup (Exp n)} {e : σ → Exp n}

theorem mem_lat {t} : t ∈ lat k γ ↔ ‖turn γ t‖ ≤ (ℓ : ℝ) ^ k := .rfl

theorem isOpen_lat : IsOpen (lat k γ : Set (Exp n)) := by
  convert (IsUltrametricDist.isOpen_closedBall (0 : Exp n) (pow_pos Local.p_pos k).ne').preimage (turn γ).continuous
  ext; simp [mem_lat]

theorem isCompact_lat : IsCompact (lat k (1 : SL(n, ℚ_[ℓ])) : Set (Exp n)) := by
  convert isCompact_closedBall (0 : Exp n) (ℓ ^ k); ext; simp [mem_lat]

variable (k γ) in
theorem eventually_lat : ∀ᶠ K in .atTop, lat k γ ≤ lat K 1 := (Leaf.eventually_le_pow (‖turn γ⁻¹‖ * ℓ ^ k)).mono fun K l t m => by
  simpa [mem_lat, turn_turn] using ((turn γ⁻¹).le_opNorm_of_le (mem_lat.1 m)).trans l

structure Reps (Λ Λ' : AddSubgroup (Exp n)) (e : σ → Exp n) : Prop where
  le : Λ ≤ Λ'
  mem (a) : e a ∈ Λ'
  onto : ∀ t ∈ Λ', ∃ a, t - e a ∈ Λ
  inj (a b) : e a - e b ∈ Λ → a = b

theorem Reps.measure [MeasurableSpace (Exp n)] [BorelSpace (Exp n)] (μ : Measure (Exp n)) [μ.IsAddHaarMeasure] (h : Reps (lat k γ) Λ' e) :
    μ Λ' = Fintype.card σ * μ (lat k γ) := by
  have : (Λ' : Set (Exp n)) = ⋃ a, (· - e a) ⁻¹' lat k γ := ext fun t => ⟨fun m => mem_iUnion.2 (h.onto t m), fun m =>
    (mem_iUnion.1 m).elim fun a m => by simpa using add_mem (h.le m) (h.mem a)⟩
  rw [this, measure_iUnion (fun a b n => disjoint_left.2 fun t u v => n (h.inj a b (by simpa using (lat k γ).sub_mem v u)))
    fun a => (isOpen_lat.preimage (by fun_prop)).measurableSet]
  simp [sub_eq_add_neg]

theorem exists_digits (k : ℕ) : ∃ e : ZMod (ℓ ^ k) → ℚ_[ℓ], (∀ a, ‖e a‖ ≤ (ℓ : ℝ) ^ k) ∧ (∀ t, ‖t‖ ≤ (ℓ : ℝ) ^ k → ∃ a, ‖t - e a‖ ≤ 1) ∧ ∀ a b, ‖e a - e b‖ ≤ 1 → a = b := by
  have p := pow_pos Local.p_pos k
  have key (x y : ℤ_[ℓ]) : ‖(x : ℚ_[ℓ]) / ℓ ^ k - y / ℓ ^ k‖ ≤ 1 ↔ x.toZModPow k = y.toZModPow k := by
    rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← sub_div, norm_div, div_le_one (by simpa), PadicInt.norm_def]; simp
  choose f e using ZMod.ringHom_surjective (PadicInt.toZModPow (p := ℓ) k)
  refine ⟨fun a => f a / ℓ ^ k, fun a => by simpa [p] using (f a).norm_le_one, fun t l => ?_, by simp [key, e]⟩
  obtain ⟨x, rfl⟩ : ∃ x : ℤ_[ℓ], (x : ℚ_[ℓ]) / ℓ ^ k = t := ⟨⟨ℓ ^ k * t, by grw [norm_mul, l]; simp⟩, mul_div_cancel_left₀ _ (NeZero.ne _)⟩
  exact ⟨_, (key ..).2 (e _).symm⟩

theorem exists_standard (n k) : ∃ e : (Fin n → Fin n → ZMod (ℓ ^ k)) → Exp n, Reps (lat 0 1) (lat k 1) e := by
  obtain ⟨e, a, b, c⟩ := exists_digits k
  choose! f b using b
  have m (k) (t : Exp n) : t ∈ lat k 1 ↔ ∀ i j, ‖t i j‖ ≤ (ℓ : ℝ) ^ k := by simp only [mem_lat, turn_one, pi_norm_le_iff_of_nonneg (pow_pos Local.p_pos k).le]
  refine ⟨fun x i j => e (x i j), fun t o => (mem_lat.1 o).trans (pow_le_pow_right₀ Local.one_lt_p.le k.zero_le), ?_, ?_, ?_⟩ <;> simp only [m, pow_zero]
  exacts [fun _ _ _ => a _, fun t l => ⟨fun i j => f (t i j), fun i j => b _ (l i j)⟩, fun x y l => funext₂ fun i j => c _ _ (l i j)]

open Matrix.SpecialLinearGroup in
theorem character_eq_one {A : Type} [CommGroup A] (χ : SL(n, ℚ_[ℓ]) →* A) (g) : χ g = 1 := by
  obtain _ | _ := subsingleton_or_nontrivial (Fin n); · rw [Subsingleton.elim g 1, map_one]
  have ev {i j : Fin n} (h : i ≠ j) (c : ℚ_[ℓ]) (r s) : (transvection h c).1 r s = (if r = s then 1 else 0) + if i = r ∧ j = s then c else 0 := rfl
  have one (i j : Fin n) (h : i ≠ j) (c : ℚ_[ℓ]) : χ (transvection h c) = 1 := by
    have : transvection h (c + c / 3) * diag2n h 2 two_ne_zero = diag2n h 2 two_ne_zero * transvection h (c / 3) := by
      ext r s
      simp only [Matrix.SpecialLinearGroup.coe_mul, diag2n_coe, Matrix.mul_diagonal, Matrix.diagonal_mul, ev]
      grind
    simpa [transvection_add, mul_comm (χ (diag2n ..))] using congr(χ $this)
  refine diagonal_transvection_induction' (χ · = 1) g (fun i j h c z => ?_) one fun _ _ a b => by rw [map_mul, a, b, mul_one]
  have mul {i j : Fin n} (h : i ≠ j) (c) (g : SL(n, ℚ_[ℓ])) (r s) : (g * transvection h c).1 r s = g.1 r s + if s = j then c * g.1 r i else 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    obtain rfl | e := eq_or_ne s j <;> simp [transvection, *]
  have : diag2n h c z = transvection h c * transvection h.symm (-c⁻¹) * transvection h (c - 1) * transvection h.symm 1 * transvection h (-1) := by
    ext r s
    simp only [mul, ev, diag2n_coe, Matrix.diagonal_apply]
    grind (splits := 40)
  simp [this, one]

theorem exists_reps (l : lat k γ ≤ lat K 1) : ∃ (σ : Type) (_ : Fintype σ) (e : σ → Exp n), Reps (lat k γ) (lat K 1) e ∧
    Fintype.card σ * ℓ ^ (k * (n * n)) = ℓ ^ (K * (n * n)) := by
  let H := (lat k γ).addSubgroupOf (lat K 1)
  have : CompactSpace (lat K (1 : SL(n, ℚ_[ℓ]))) := isCompact_iff_compactSpace.1 isCompact_lat
  have := @Fintype.ofFinite _ (H.quotient_finite_of_isOpen (isOpen_lat.preimage continuous_subtype_val))
  have R : Reps (lat k γ) (lat K 1) fun a : _ ⧸ H => a.out.1 := ⟨l, fun a => a.out.2,
    fun t m => ⟨QuotientAddGroup.mk ⟨t, m⟩, (QuotientAddGroup.eq_iff_sub_mem (N := H) (x := ⟨t, m⟩)).1 (QuotientAddGroup.out_eq' _).symm⟩,
    fun a b m => by simpa using (QuotientAddGroup.eq_iff_sub_mem (N := H) (x := a.out) (y := b.out)).2 m⟩
  refine ⟨_, this, _, R, ?_⟩
  let _ : MeasurableSpace (Exp n) := borel _
  have : BorelSpace (Exp n) := ⟨rfl⟩
  obtain ⟨μ, _⟩ : ∃ μ : Measure (Exp n), μ.IsAddHaarMeasure := ⟨.addHaar, inferInstance⟩
  let act : DistribMulAction SL(n, ℚ_[ℓ]) (Exp n) :=
    { smul γ := turn γ⁻¹, one_smul t := (congrArg (turn · t) inv_one).trans (turn_one t)
      mul_smul a b t := (congrArg (turn · t) (mul_inv_rev a b)).trans (turn_turn ..).symm, smul_zero _ := map_zero _, smul_add _ := map_add _ }
  have c : @ContinuousConstSMul _ _ _ act.toSMul := @ContinuousConstSMul.mk _ _ _ act.toSMul fun γ => (turn γ⁻¹).continuous
  have same : μ (lat k (1 : SL(n, ℚ_[ℓ]))) = μ (lat k γ) := by
    have := distribHaarChar_mul μ γ (lat k (1 : SL(n, ℚ_[ℓ])))
    rw [← MonoidHom.coe_toHomUnits, character_eq_one (distribHaarChar (Exp n)).toHomUnits, Units.val_one, ENNReal.coe_one, one_mul] at this
    refine this.trans (congrArg _ (ext fun t => ?_))
    change t ∈ turn γ⁻¹ '' _ ↔ _
    exact ⟨by rintro ⟨s, m, rfl⟩; simpa [mem_lat, turn_turn] using m, fun m => ⟨turn γ t, by simpa [mem_lat] using m, by simp [turn_turn]⟩⟩
  have vol (k) : μ (lat k (1 : SL(n, ℚ_[ℓ]))) = (ℓ ^ (k * (n * n)) : ℕ) * μ (lat 0 (1 : SL(n, ℚ_[ℓ]))) :=
    (exists_standard n k).elim fun e h => by rw [h.measure μ]; simp [pow_mul]
  have := R.measure μ
  rw [← same, vol k, vol K, ← mul_assoc (G := ENNReal), ENNReal.mul_left_inj (isOpen_lat.measure_ne_zero μ ⟨0, zero_mem _⟩) isCompact_lat.measure_ne_top] at this
  exact_mod_cast this.symm

end SteinbergForms.Filling.Cells.Mass
