import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Chamber

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set Matrix

variable [SteinbergRankThree.Datum] {m : ℕ} {θ r : ℝ} {z : Hs m}

abbrev MatrixEntryIndex₃ (m : ℕ) := Matrix (Fin (m + 1)) (Fin (m + 1)) Cl

@[reducible] scoped instance : Leaf (MatrixEntryIndex₃ m) where
  Var := Fin (m + 1) × Fin (m + 1)
  coord h v := h v.1 v.2
  walls := ∅
  isWall := by simp
  coord_injective _ _ e := Matrix.ext fun i j => congrFun e (i, j)
  exists_coord x := iff_of_true ⟨.of fun i j => x (i, j), rfl⟩ (by simp)
  bdd := by simp

@[simp] theorem coord_sq (h : MatrixEntryIndex₃ m) (v : Fin (m + 1) × Fin (m + 1)) : coord h v = h v.1 v.2 := rfl

def up : GL (Fin (m + 1)) ℚ_[ℓ] →* MatrixEntryIndex₃ m := (algebraMap ℚ_[ℓ] Cl).mapMatrix.toMonoidHom.comp (Units.coeHom _)

theorem up_apply (a : GL (Fin (m + 1)) ℚ_[ℓ]) (i j) : up a i j = algebraMap _ Cl (a i j) := rfl

def rowAt (z : Hs m) (h : MatrixEntryIndex₃ m) : (Fin (m + 1) → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Cl := Fintype.linearCombination _ (h *ᵥ z.vec)

theorem rowAt_apply (h : MatrixEntryIndex₃ m) (a) : rowAt z h a = ∑ i, a i • (h *ᵥ z.vec) i := rfl
@[simp] theorem rowAt_one : rowAt z 1 = z.form := by rw [rowAt, one_mulVec]; rfl
@[simp] theorem rowAt_add (h k : MatrixEntryIndex₃ m) (a) : rowAt z (h + k) a = rowAt z h a + rowAt z k a := by simp [rowAt_apply, add_mulVec, Finset.sum_add_distrib]
@[simp] theorem rowAt_sub (h k : MatrixEntryIndex₃ m) (a) : rowAt z (h - k) a = rowAt z h a - rowAt z k a := by simp [rowAt_apply, sub_mulVec, smul_sub]
@[simp] theorem rowAt_smul (t : Cl) (h : MatrixEntryIndex₃ m) (a) : rowAt z (t • h) a = t * rowAt z h a := by simp [rowAt_apply, smul_mulVec, Finset.mul_sum]

theorem rowAt_mem {𝕜 : Coef} {h : MatrixEntryIndex₃ m} (w : ∀ j, (h *ᵥ z.vec) j ∈ 𝕜) (a) : rowAt z h a ∈ 𝕜 := by
  rw [rowAt_apply]; exact sum_mem fun j _ => 𝕜.field.smul_mem (w j)

theorem rowAt_mul (g) (h : MatrixEntryIndex₃ m) (a) : rowAt z (up g * h) a = rowAt z h (a ᵥ* g.1) := by
  rw [rowAt_apply, rowAt_apply, ← mulVec_mulVec]; generalize h *ᵥ z.vec = w
  simp only [mulVec, vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, up_apply, ← Algebra.smul_def, smul_smul]; exact Finset.sum_comm

theorem norm_form (v : z ∈ region (Hs m) 0) (a) : ‖z.form a‖ = ‖a‖ := congrArg NNReal.toReal (Lam.mem_region_zero.1 v a)
theorem norm_vec (v : z ∈ region (Hs m) 0) (i) : ‖z.vec i‖ = 1 := congrArg NNReal.toReal (Hs.nnnorm_vec_eq_one v i)

theorem norm_mulVec_le (v : z ∈ region (Hs m) 0) {h : MatrixEntryIndex₃ m} (l : ∀ i j, ‖h i j‖ ≤ r) (i) : ‖(h *ᵥ z.vec) i‖ ≤ r :=
  ultrametric_norm_sum_le₈ (s := .univ) (f := fun j => h i j * z.vec j) (fun j _ => by simpa [norm_vec v] using l i j) ((norm_nonneg _).trans (l 0 0))

theorem norm_rowAt_le (v : z ∈ region (Hs m) 0) {h : MatrixEntryIndex₃ m} (l : ∀ i j, ‖h i j‖ ≤ r) (a) : ‖rowAt z h a‖ ≤ ‖a‖ * r :=
  have := (norm_nonneg _).trans (l 0 0)
  (rowAt_apply h a).symm ▸ ultrametric_norm_sum_le₈ fun i _ => by grw [norm_smul, norm_mulVec_le v l, norm_le_pi_norm a i]

def overStandardVertex (z : Hs m) (r : ℝ) : Set (MatrixEntryIndex₃ m) := {h | (∀ i j, ‖h i j‖ ≤ r) ∧ ∀ a, ‖rowAt z h a‖ = ‖a‖}

def beside (z : Hs m) : Set (MatrixEntryIndex₃ m) := {h | (∀ i j, ‖h i j‖ ≤ ℓ) ∧ ∀ a, ‖a‖ ≤ ℓ * ‖rowAt z h a‖}

theorem over_subset : overStandardVertex z 1 ⊆ overStandardVertex z ℓ := fun _ h => ⟨fun i j => (h.1 i j).trans one_lt_l.le, h.2⟩
theorem subset_beside : overStandardVertex z 1 ⊆ beside z := fun _ h => ⟨(over_subset h).1, fun a => (h.2 a).symm ▸ le_mul_of_one_le_left (norm_nonneg _) one_lt_l.le⟩

theorem mem_over (v : z ∈ region (Hs m) 0) {h : MatrixEntryIndex₃ m} (l : ∀ i j, ‖h i j‖ ≤ 1) (k : ∀ a, ‖a‖ ≤ ‖rowAt z h a‖) : h ∈ overStandardVertex z 1 :=
  ⟨l, fun a => le_antisymm (by simpa using norm_rowAt_le v l a) (k a)⟩

theorem one_mem_over (v : z ∈ region (Hs m) 0) : 1 ∈ overStandardVertex z 1 := ⟨fun i j => by rw [one_apply]; split <;> simp, by simp [norm_form v]⟩

theorem over_of_lt (v : z ∈ region (Hs m) 0) {h k : MatrixEntryIndex₃ m} (o : k ∈ overStandardVertex z 1) (l : ∀ i j, ‖h i j - k i j‖ < 1) : h ∈ overStandardVertex z 1 := by
  obtain ⟨p, b⟩ := Finite.exists_max fun p : Fin (m + 1) × Fin (m + 1) => ‖(h - k) p.1 p.2‖
  refine ⟨fun i j => by simpa using ultrametric_norm_add_le₇ (l i j).le (o.1 i j), fun a => ?_⟩
  obtain rfl | n := eq_or_ne a 0
  · simp
  refine (norm_eq_of_lt ?_).trans (o.2 a)
  grw [← rowAt_sub, o.2, norm_rowAt_le v fun i j => b (i, j)]; exact mul_lt_of_lt_one_right (norm_pos_iff.2 n) (l ..)

theorem exists_general (v : z ∈ region (Hs m) 0) {f} (s : IsSuper (beside z) f) (p : 0 ≤ θ) (𝕜 : Coef) (S : Finset (Fin (m + 1))) {h} (o : h ∈ overStandardVertex z 1)
    (l : f θ h < r) : ∃ h ∈ overStandardVertex z 1, f θ h < r ∧ ∀ b ∈ 𝕜, ∀ c : _ → Cl, (∀ i, c i ∈ 𝕜) → ∀ i ∈ S, ‖c i‖ ≤ ‖b + ∑ j ∈ S, c j * (h *ᵥ z.vec) j‖ := by
  induction S using Finset.induction with
  | empty => exact ⟨h, o, l, by simp⟩
  | insert i S n ih =>
    obtain ⟨h, o, l, ih⟩ := ih
    obtain ⟨𝕜', le, w⟩ := ((eventually_ge_atTop 𝕜).and (eventually_all.2 fun j => Coef.eventually_mem ((h *ᵥ z.vec) j))).exists
    let e : MatrixEntryIndex₃ m := single i (.last m) 1
    have he (a b) : ‖e a b‖ ≤ 1 := by simp only [e, single_apply]; split <;> simp
    have ez : e *ᵥ z.vec = Pi.single i 1 := by simp [e, single_mulVec_eq]
    have C : IsCurve {t : Cl | h + t • e ∈ overStandardVertex z 1} (beside z) (h + · • e) := ⟨fun _ k => subset_beside k, fun v => by simp; fun_prop⟩
    have mem : ∀ᶠ t in gaussPoint, h + t • e ∈ overStandardVertex z 1 := by
      filter_upwards [gauss_norm, gauss_field 𝕜'] with t u g
      refine mem_over v (fun a b => ultrametric_norm_add_le₇ (o.1 a b) (by simpa [u] using he a b)) fun a => ?_
      rw [rowAt_add, rowAt_smul, mul_comm, g _ (rowAt_mem w a) _ (rowAt_mem (fun j => by rw [ez, Pi.single_apply]; split <;> simp) a), o.2]; simp
    obtain ⟨t, o', g, l'⟩ := (mem.and ((gauss_field 𝕜').and (s.disc C (fun t l => over_of_lt v o fun a b => by
      simpa using (mul_le_of_le_one_right (norm_nonneg t) (he a b)).trans_lt l) mem θ p _ (half_pos (sub_pos.2 l))))).exists
    refine ⟨_, o', by rw [zero_smul, add_zero] at l'; linarith, fun b hb c hc j mj => ?_⟩
    have eq : b + ∑ j ∈ insert i S, c j * ((h + t • e) *ᵥ z.vec) j = b + ∑ j ∈ insert i S, c j * (h *ᵥ z.vec) j + c i * t := by
      simp only [add_mulVec, smul_mulVec, ez, Pi.add_apply, mul_add, Finset.sum_add_distrib]; simp [Pi.single_apply, add_assoc]
    rw [eq, g _ (add_mem (le hb) (sum_mem fun j _ => mul_mem (le (hc j)) (w j))) _ (le (hc i))]
    obtain rfl | mj := Finset.mem_insert.1 mj
    · simp
    refine (ih b hb c hc j mj).trans (le_trans (le_of_eq ?_) (ultrametric_norm_sub_le₇ (y := c i * (h *ᵥ z.vec) i) (le_max_left ..) ?_))
    · rw [Finset.sum_insert n]; congr 1; ring
    · grw [norm_mul, norm_mulVec_le v o.1]; simp

def wedge (a b : Fin (m + 1) → ℚ_[ℓ]) (i : Fin (m + 1)) : Fin (m + 1) → ℚ_[ℓ] := b i • a - a i • b

theorem exists_transverse (v : z ∈ region (Hs m) 0) {f} (s : IsSuper (beside z) f) (p : 0 ≤ θ) {h} (o : h ∈ overStandardVertex z 1) (l : f θ h < r) :
    ∃ h ∈ overStandardVertex z 1, f θ h < r ∧ h - 1 ∈ overStandardVertex z 1 ∧ ∀ a b, ‖rowAt z h a * rowAt z (h - 1) b - rowAt z (h - 1) a * rowAt z h b‖ = ‖wedge a b‖ := by
  obtain ⟨𝕜, hz⟩ := (Coef.eventually_has z).exists
  obtain ⟨h, o, l, g⟩ := exists_general v s p 𝕜 .univ o l
  have mem (a) : z.form a ∈ 𝕜 := (Hs.isFn_form isFn_id a).apply_mem hz
  refine ⟨h, o, l, mem_over v (fun i j => ultrametric_norm_sub_le₇ (o.1 i j) ((one_mem_over v).1 i j)) fun a => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_, fun a b => ?_⟩
  · have := g _ (neg_mem (mem a)) (algebraMap _ Cl <| a ·) (by simp) i (by simp)
    simpa only [← Algebra.smul_def, ← rowAt_apply, norm_algebraMap', neg_add_eq_sub, rowAt_sub, rowAt_one] using this
  have e : rowAt z h a * rowAt z (h - 1) b - rowAt z (h - 1) a * rowAt z h b = ∑ i, z.form (wedge a b i) * (h *ᵥ z.vec) i := by
    simp only [wedge, map_sub, map_smul, sub_mul, Finset.sum_sub_distrib, smul_mul_assoc]
    simp only [← mul_smul_comm, ← Finset.mul_sum, ← rowAt_apply, rowAt_sub, rowAt_one]; ring
  rw [e]
  exact le_antisymm (ultrametric_norm_sum_le₈ fun i _ => by grw [norm_mul, norm_form v, norm_mulVec_le v o.1, mul_one, norm_le_pi_norm])
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa [norm_form v] using g 0 (zero_mem _) _ (fun i => mem (wedge a b i)) i (by simp))

theorem exists_neighbour (v : z ∈ region (Hs m) 0) {k : MatrixEntryIndex₃ m} (l : ∀ i j, ‖k i j‖ ≤ 1) {a : Fin (m + 1) → ℚ_[ℓ]} (u : ‖a‖ = 1)
    (e : ∀ b (c : ℚ_[ℓ]), ‖rowAt z k (b + c • (ℓ : ℚ_[ℓ])⁻¹ • a)‖ = max ‖wedge b a‖ ‖(ℓ : ℚ_[ℓ]) • b + c • a‖) :
    ∃ g, Bdd 1 g ∧ ‖g.1.det‖ = (ℓ : ℝ)⁻¹ ∧ ∃ h ∈ overStandardVertex z ℓ, up g * h = k := by
  obtain ⟨i, ei⟩ := Hs.exists_nnnorm_eq a
  replace ei : ‖a i‖ = 1 := (congrArg NNReal.toReal ei).symm.trans u
  have d : ‖(updateRow 1 i ((ℓ : ℚ_[ℓ])⁻¹ • a)).det‖ = ℓ := by simp [Lam.det_updateRow_one, ei]
  let g : GL (Fin (m + 1)) ℚ_[ℓ] := .mkOfDetNeZero _ (norm_pos_iff.1 (d ▸ l_pos))
  have eg : g.1 = updateRow 1 i ((ℓ : ℚ_[ℓ])⁻¹ • a) := rfl
  have bd (j k) : ‖g j k‖ ≤ ℓ := by
    rw [eg, updateRow_apply, one_apply]; split_ifs
    · simpa using mul_le_of_le_one_right l_pos.le ((norm_le_pi_norm a k).trans u.le)
    · simpa using one_lt_l.le
    · simp
  have key (b) : ‖rowAt z k (b ᵥ* g.1)‖ = ‖b‖ := by
    have eq : b ᵥ* g.1 = Function.update b i 0 + b i • (ℓ : ℚ_[ℓ])⁻¹ • a := by
      rw [← vecMul_one (Function.update b i 0), vecMul_eq_sum, vecMul_eq_sum, ← Fintype.sum_ite_eq' i (b · • (ℓ : ℚ_[ℓ])⁻¹ • a), ← Finset.sum_add_distrib]
      congr! 1 with j; by_cases n : j = i <;> simp [eg, n]
    have le : ‖Function.update b i 0‖ ≤ ‖b‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      by_cases n : j = i <;> simp [n, norm_le_pi_norm]
    rw [eq, e]
    refine le_antisymm (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_) ?_) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
    · rw [← norm_form v, wedge, map_sub]
      refine ultrametric_norm_sub_le₇ ?_ ?_ <;> rw [norm_form v, norm_smul]
      exacts [by grw [norm_le_pi_norm a, u, le, one_mul], by rw [u, mul_one]; exact (norm_le_pi_norm _ j).trans le]
    · rw [← norm_form v, map_add]
      refine ultrametric_norm_add_le₇ ?_ ?_ <;> rw [norm_form v, norm_smul]
      exacts [by grw [le, Padic.norm_p_lt_one, one_mul], by grw [norm_le_pi_norm b, u, mul_one]]
    obtain rfl | n := eq_or_ne j i
    · exact le_max_of_le_right (by grw [← norm_le_pi_norm _ j]; simp [ei])
    · exact le_max_of_le_left (by grw [← norm_le_pi_norm (wedge _ a) i, ← norm_le_pi_norm (wedge _ a i) j]; simp [wedge, ei, n])
  refine ⟨g⁻¹, fun j j' => ⟨?_, by simpa using bd j j'⟩, by simp [eg, d], up g * k,
    ⟨fun j j' => by rw [mul_apply]; exact ultrametric_norm_sum_le₈ fun x _ => by grw [norm_mul, up_apply, norm_algebraMap', bd, l, mul_one], by simpa only [rowAt_mul]⟩,
    by rw [← mul_assoc, ← map_mul]; simp⟩
  grw [norm_le_pi_norm (g⁻¹.1 j) j', ← key, norm_rowAt_le v l, ← mul_apply_eq_vecMul, Units.inv_mul, ← norm_form v, Hs.form_one, norm_vec v]
  simpa using one_lt_l.le

variable (m) in
theorem exists_line : ∃ E ≥ (1 : ℝ), ∀ z ∈ region (Hs m) 0, ∀ {f θ} (L b b' : ℝ), IsSuper (beside z) f → 0 ≤ θ →
    (∀ k ∈ overStandardVertex z 1, (ℓ : Cl)⁻¹ • k ∈ beside z → L ≤ f θ ((ℓ : Cl)⁻¹ • k)) →
    (∀ g, Bdd 1 g → ‖g.1.det‖ = (ℓ : ℝ)⁻¹ → ∀ k ∈ overStandardVertex z ℓ, up g * k ∈ beside z → b ≤ f θ (up g * k)) →
    (∀ k : MatrixEntryIndex₃ m, (∀ i j, ‖(k - 1) i j‖ ≤ (ℓ : ℝ)⁻¹) → b' ≤ f θ k) → ∀ h ∈ overStandardVertex z 1, L + b' + E * b ≤ (E + 2) * f θ h := by
  classical
  obtain ⟨A, un, cov⟩ := (isCompact_sphere (0 : Fin (m + 1) → ℚ_[ℓ]) 1).elim_nhds_subcover (fun a => {b | ‖wedge b a‖ < 1}) fun a _ =>
    (isOpen_lt (by unfold wedge; fun_prop) continuous_const).mem_nhds (by unfold wedge; simp)
  obtain ⟨S, sub, ap, cov'⟩ := exists_apart (r := fun a b => ‖wedge a b‖ < 1) (by unfold wedge; simp)
    (fun a b l => by rwa [← norm_neg, show -wedge b a = wedge a b by ext1; simp [wedge]]) A
  replace un (a) (k : a ∈ A) := mem_sphere_zero_iff_norm.1 (un a k)
  replace cov (b) (u : ‖b‖ = 1) := mem_iUnion₂.1 (cov (mem_sphere_zero_iff_norm.2 u))
  have ne : S.Nonempty := let ⟨a, k, _⟩ := cov 1 norm_one; (cov' a k).imp fun _ h => h.1
  refine ⟨S.card, mod_cast ne.card_pos, fun z v f θ L b b' s p hL hb hb' h o => not_lt.1 fun l => ?_⟩
  rw [← lt_div_iff₀' (by positivity)] at l
  obtain ⟨h, o, l, d, w⟩ := exists_transverse v s p o l
  refine l.not_ge ((div_le_iff₀' (by positivity)).2 ?_)
  obtain ⟨e, he⟩ : ∃ e, h - 1 = e := ⟨_, rfl⟩
  rw [he] at d w
  let α (a) := rowAt z h a / rowAt z e a
  have nz {a} (u : ‖a‖ = 1) : rowAt z e a ≠ 0 := norm_ne_zero_iff.1 (by simp [d.2, u])
  have dist {a b} (u : ‖a‖ = 1) (u' : ‖b‖ = 1) : ‖α a - α b‖ = ‖wedge a b‖ := by simp [α, div_sub_div _ _ (nz u) (nz u'), w, d.2, u, u']
  have unit {a} (u : ‖a‖ = 1) : ‖α a‖ = 1 := by simp [α, o.2, d.2, u]
  have one {a} (u : ‖a‖ = 1) : ‖α a - 1‖ = 1 := by rw [div_sub_one (nz u), norm_div, d.2, ← he]; simp [norm_form v, u]
  have bd {r} (g : 1 ≤ r) {t : Cl} (l : ‖t‖ ≤ r) (i j) : ‖(h - t • e) i j‖ ≤ r :=
    ultrametric_norm_sub_le₇ ((o.1 i j).trans g) (by grw [Matrix.smul_apply, norm_smul, d.1, l, mul_one])
  have mem {t : Cl} (l : ‖t‖ ≤ ℓ) (far : ∀ a, ‖a‖ = 1 → (ℓ : ℝ)⁻¹ ≤ ‖t - α a‖) : h - t • e ∈ beside z := by
    refine ⟨bd one_lt_l.le l, fun a => ?_⟩
    obtain rfl | n := eq_or_ne a 0
    · simp
    obtain ⟨c, n, u⟩ := exists_norm_smul n
    have := far _ u
    rw [sub_div' (nz u), norm_div, d.2, u, div_one, norm_sub_rev, ← rowAt_smul, ← rowAt_sub, inv_le_iff_one_le_mul₀' l_pos, ← u, map_smul, norm_smul,
      norm_smul, mul_left_comm] at this
    exact le_of_mul_le_mul_left this (norm_pos_iff.2 n)
  obtain ⟨𝕜, k⟩ := (eventually_all.2 fun j => (Coef.eventually_mem ((h *ᵥ z.vec) j)).and (Coef.eventually_mem ((e *ᵥ z.vec) j))).exists
  have kh (a) : rowAt z h a ∈ 𝕜 := rowAt_mem (fun j => (k j).1) a
  have ke (a) : rowAt z e a ∈ 𝕜 := rowAt_mem (fun j => (k j).2) a
  have kα (a) : α a ∈ 𝕜 := div_mem (kh a) (ke a)
  have near {x} (k : x ∈ 𝕜) (l : ‖x‖ = 1) : ∀ᶠ t in gaussPoint, ‖x + ℓ * t‖ ≤ 1 ∧ h - (x + ℓ * t) • e ∈ beside z := by
    filter_upwards [gauss_norm, gauss_field 𝕜] with t u g
    have l : ‖x + ℓ * t‖ ≤ 1 := ultrametric_norm_add_le₇ l.le (by simpa [u] using norm_l_lt.le)
    exact ⟨l, mem (l.trans one_lt_l.le) fun a _ => by rw [add_sub_right_comm, g _ (sub_mem k (kα a)) _ (natCast_mem ..)]; simp⟩
  have C : IsCurve {t : Cl | h - t • e ∈ beside z} (beside z) (h - · • e) := ⟨fun _ => id, fun v => by simp; fun_prop⟩
  replace sub (a k) := un a (sub k)
  have := s.steps C l_ne norm_l_lt S.insertNone (·.elim 1 α) 0 1 0 θ θ L (fun _ => θ) (·.elim b' fun _ => b) (by simp)
    (Finset.forall_mem_insertNone.2 ⟨by simpa, fun a k => by simpa [p] using unit (sub a k)⟩) ?_ p (by simp; ring) (fun t l far => ?_) ?_
    (Finset.forall_mem_insertNone.2 ⟨?_, fun a k => ?_⟩)
  · simp at this; linarith
  · simp only [Finset.forall_mem_insertNone, Option.elim]
    exact ⟨⟨by simp, fun a k _ => (norm_sub_rev ..).trans (one (sub a k))⟩, fun a k => ⟨fun _ => one (sub a k), fun a' k' n =>
      (ultrametric_norm_sub_le₇ (unit (sub a k)).le (unit (sub a' k')).le).eq_of_not_lt fun l => n (congrArg _ (ap a k a' k' (dist (sub a k) (sub a' k') ▸ l)))⟩⟩
  all_goals simp only [zero_add, one_mul, Option.elim]
  · refine mem (by simpa using l.le) fun a u => not_lt.1 fun l => ?_
    obtain ⟨a₁, k₁, l₁ : ‖wedge a a₁‖ < 1⟩ := cov a u
    obtain ⟨a₂, k₂, l₂⟩ := cov' a₁ k₁
    rw [← dist u (un _ k₁)] at l₁; rw [← dist (un _ k₁) (sub _ k₂)] at l₂
    have lt := ultrametric_norm_add_lt₈ l₁ l₂
    rw [sub_add_sub_cancel, dist u (sub _ k₂)] at lt
    refine (far (some a₂) (by simpa)).not_ge ?_
    rw [norm_ell, ← sub_add_sub_cancel t (α a)]
    refine ultrametric_norm_add_le₇ l.le ((dist u (sub _ k₂)).trans_le ?_)
    simp only [pi_norm_lt_iff one_pos, pi_norm_le_iff_of_nonneg (inv_pos.2 l_pos).le] at lt ⊢
    exact fun i j => by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one _ (-1)).2 (by simpa using lt i j)
  · filter_upwards [gauss_norm, gauss_field 𝕜] with t u g
    have k : h - (t / ℓ) • e ∈ beside z := mem (by simp [u]) fun a ua => by
      rw [ultrametric_norm_sub_eq (by simpa [unit ua, u] using one_lt_l)]; simpa [u] using (inv_le_one_of_one_le₀ one_lt_l.le).trans one_lt_l.le
    have eq : h - (t / ℓ) • e = (ℓ : Cl)⁻¹ • ((ℓ : Cl) • h - t • e) := by rw [smul_sub, inv_smul_smul₀ l_ne, smul_smul, inv_mul_eq_div]
    refine ⟨k, ?_⟩
    rw [eq] at k ⊢
    refine hL _ (mem_over v (fun i j => ultrametric_norm_sub_le₇ (by grw [Matrix.smul_apply, norm_smul, o.1, norm_l_lt, mul_one]) (by simpa [u] using d.1 i j)) fun a => ?_) k
    rw [rowAt_sub, rowAt_smul, rowAt_smul, sub_eq_add_neg, mul_comm t, ← neg_mul, g _ (mul_mem (natCast_mem ..) (kh a)) _ (neg_mem (ke a))]; simp [d.2]
  · filter_upwards [gauss_norm, near (one_mem _) norm_one] with t u k
    refine ⟨k.2, hb' _ fun i j => ?_⟩
    rw [show h - (1 + ℓ * t) • e - 1 = -(ℓ * t) • e by rw [← he]; module]
    simpa [u] using mul_le_of_le_one_right (inv_pos.2 l_pos).le (d.1 i j)
  · have ua := sub a k
    filter_upwards [gauss_field 𝕜, near (kα a) (unit ua)] with t g k
    obtain ⟨γ, bγ, dγ, x, ox, ex⟩ := exists_neighbour v (bd le_rfl k.1) ua fun x c => by
      convert g _ (div_mem (sub_mem (mul_mem (kh x) (ke a)) (mul_mem (ke x) (kh a))) (ke a)) _ (neg_mem (ke ((ℓ : ℚ_[ℓ]) • x + c • a))) using 1
      · have := nz ua; have := l_ne
        simp only [map_add, map_smul, rowAt_sub, rowAt_smul]; simp only [Algebra.smul_def, map_inv₀, map_natCast, α]; congr 1; field_simp; ring
      · rw [norm_div, w, norm_neg, d.2, d.2, ua, div_one]
    exact ⟨k.2, ex ▸ hb γ bγ dγ x ox (ex ▸ k.2)⟩

end SteinbergForms.Length
