import Gln.GaussianModel.TensorProducts.Lattice

noncomputable section
namespace GaussianTensorProducts.Cycle.Tube
open Grand Grand.Limit Filter Topology Real
open FormsAsCovers.Graph (spanOf)
open scoped Matrix Nat

variable {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} {g g' : GL (Fin n) ℝ} {L : AddSubgroup (Euc (Fin n))}

def Within (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j, |A i j| ≤ a

def site (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := -log |A.det|

def column (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : Euc (Fin n) := WithLp.toLp 2 (A · j)

@[simp] theorem column_apply (j i) : column A j i = A i j := rfl

theorem column_eq (j) : column A j = WithLp.toLp 2 (A *ᵥ FormsAsCovers.Tube.ι (Pi.single j 1)) := by ext; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem column_ne (j) : column g.1 j ≠ 0 := fun e => g.det_ne_zero (Matrix.det_eq_zero_of_column_eq_zero j fun i => congrArg (· i) e)

theorem span_le : spanOf A ⊆ L ↔ ∀ j, column A j ∈ L := by
  refine ⟨fun h j => h ⟨_, (column_eq j).symm⟩, fun h => Set.range_subset_iff.2 fun v => ?_⟩
  refine Set.mem_of_eq_of_mem ?_ (L.sum_mem (t := .univ) fun j _ => zsmul_mem (h j) (v j))
  ext; simp [Matrix.mulVec, dotProduct, mul_comm]

theorem norm_le_of_abs {u : Euc (Fin n)} (h : ∀ i, |u i| ≤ a) : ‖u‖ ≤ n * a := by
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u]
  exact (norm_sum_le_of_le (n := fun _ => a) _ fun i _ => by simpa [norm_smul] using h i).trans_eq (by simp)

theorem abs_le_norm (u : Euc (Fin n)) (i) : |u i| ≤ ‖u‖ := PiLp.norm_apply_le u i

theorem Within.mono (h : Within a A) (l : a ≤ b) : Within b A := fun i j => (h i j).trans l

theorem Within.mul (h : Within a A) (k : Within b A') : Within (n * (a * b)) (A * A') := fun i j =>
  (norm_sum_le_of_le (E := ℝ) .univ fun l _ => norm_mul_le_of_le (h i l) (k l j)).trans_eq (by simp)

theorem Within.add (h : Within a A) (k : Within b (A' - A)) : Within (a + b) A' := fun i j => by
  linarith [h i j, show |A' i j - A i j| ≤ b from k i j, abs_sub_abs_le_abs_sub (A' i j) (A i j)]

theorem within_one : Within 1 (1 : Matrix (Fin n) (Fin n) ℝ) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp

theorem site_mul : site (g * g').1 = site g.1 + site g'.1 := by
  simp only [site, Units.val_mul, Matrix.det_mul, log_abs, log_mul g.det_ne_zero g'.det_ne_zero, neg_add]

variable (n) in
theorem near_one (pos : 0 < a) : ∃ η > 0, ∀ A : Matrix (Fin n) (Fin n) ℝ, Within η (A - 1) →
    ∃ g : GL (Fin n) ℝ, g.1 = A ∧ Within a (g⁻¹.1 - 1) ∧ |site A| ≤ 1 / 400 := by
  have t : Tendsto (fun A : Fin n → Fin n → ℝ => Matrix.of A) (𝓝 (Matrix.of.symm 1)) (𝓝 1) := tendsto_id
  have d := (continuous_id.matrix_det.tendsto' (1 : Matrix (Fin n) (Fin n) ℝ) 1 Matrix.det_one).comp t
  have i := (continuousAt_matrix_inv (1 : Matrix (Fin n) (Fin n) ℝ) (by simpa using continuousAt_inv₀ (one_ne_zero' ℝ))).tendsto.comp t
  obtain ⟨η, z, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <| ((d.eventually_ne one_ne_zero).and
    ((d.abs.log (by simp)).neg.abs.eventually_le_const (u := 1 / 400) (by simp))).and <| eventually_all.2 fun k => eventually_all.2 fun l =>
      (((i.sub_const 1).apply_nhds k).apply_nhds l).abs.eventually_le_const (u := a) (by simpa)
  refine ⟨η, z, fun A w => ?_⟩
  obtain ⟨⟨x, y⟩, k⟩ := h (x := Matrix.of.symm A) ((dist_pi_le_iff z.le).2 fun i => (dist_pi_le_iff z.le).2 (w i))
  exact ⟨.mkOfDetNeZero A x, rfl, by rw [Matrix.coe_units_inv]; exact k, y⟩

structure MatrixInverseBounds (a b : ℝ) (g : GL (Fin n) ℝ) : Prop where
  val : Within a g.1
  inv : Within b g⁻¹.1

theorem MatrixInverseBounds.mono {a' b'} (h : MatrixInverseBounds a b g) (l : a ≤ a') (k : b ≤ b') : MatrixInverseBounds a' b' g := ⟨h.1.mono l, h.2.mono k⟩

theorem tall_big_of_isSmall (h : IsSmall a g) : MatrixInverseBounds (big a) (big a) g := MatrixInverseBounds.mono ⟨(h · · |>.1), (h · · |>.2)⟩ (le_big a) (le_big a)

theorem MatrixInverseBounds.quotient {ε} (h : MatrixInverseBounds a b g) (k : Within ε (A - g.1)) : Within (n * (b * ε)) (g⁻¹.1 * A - 1) := by
  simpa only [mul_sub, g.inv_mul] using h.2.mul k

variable (n) in
theorem exists_perturb : ∃ C ≥ (1 : ℝ), ∀ {a b ε A} {g : GL (Fin n) ℝ}, MatrixInverseBounds a b g → Within ε (A - g.1) → 1 ≤ b → 0 ≤ ε → C * b * ε ≤ 1 →
    ∃ g' : GL (Fin n) ℝ, g'.1 = A ∧ MatrixInverseBounds (a + 1) (n * (2 * b)) g' ∧ |site A - site g.1| ≤ 1 / 400 := by
  obtain ⟨η, z, h⟩ := near_one n one_pos
  refine ⟨1 + n / η, by bound, fun {a b ε A g} t w one e l => ?_⟩
  have : 0 ≤ n / η * b * ε := by positivity
  obtain ⟨u, o, i, s⟩ := h _ ((t.quotient w).mono ((div_le_one z).1 (by linear_combination l + mul_nonneg (zero_le_one.trans one) e)))
  obtain rfl : (g * u).1 = A := by rw [Units.val_mul, o, g.mul_inv_cancel_left]
  exact ⟨_, rfl, ⟨t.1.add (w.mono (by nlinarith)), ((within_one.add i).mono one_add_one_eq_two.le).mul t.2⟩, by rwa [site_mul, add_sub_cancel_left, o]⟩

theorem exists_far (h : a ≠ round a) : ∃ m : ℕ, ∀ k : ℤ, 1 / 4 ≤ |m * a - k| := by
  have z := abs_sub_pos.2 h
  have lo := (div_le_iff₀ z).1 (Nat.le_ceil (1 / 4 / |a - round a|))
  have hi := (lt_div_iff₀ z).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := 1 / 4 / |a - round a|) (by positivity)))
  generalize ⌈1 / 4 / |a - round a|⌉₊ = m at lo hi
  refine ⟨m, fun k => ?_⟩
  have := abs_abs_sub_abs_le_abs_sub (m * (a - round a)) ((k - m * round a : ℤ) : ℝ)
  rw [show m * (a - round a) - ((k - m * round a : ℤ) : ℝ) = m * a - k by push_cast; ring, abs_mul, m.abs_cast, abs_le] at this
  obtain e | e := eq_or_ne (k - m * round a) 0
  · rw [e, Int.cast_zero, abs_zero] at this; linarith
  linarith [abs_sub_round a, show 1 ≤ |((k - m * round a : ℤ) : ℝ)| from mod_cast Int.one_le_abs e]

theorem MatrixInverseBounds.exists_dilateBases (t : MatrixInverseBounds a b g) (h : spanOf g.1 ⊆ L) {u} (m : u ∈ L) (o : u ∉ spanOf g.1) :
    ∃ g' : GL (Fin n) ℝ, MatrixInverseBounds (n * (a * 1)) (n * (4 * n ! * b)) g' ∧ spanOf g'.1 ⊆ L ∧ site g.1 + log 2 ≤ site g'.1 := by
  obtain ⟨y, rfl⟩ : ∃ y, WithLp.toLp 2 (g.1 *ᵥ y) = u := ⟨g⁻¹.1 *ᵥ u, by rw [Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec]⟩
  obtain ⟨i, ne⟩ : ∃ i, y i ≠ round (y i) := not_forall.1 fun e => o ⟨(round <| y ·), congrArg (fun y => WithLp.toLp 2 (g.1 *ᵥ y)) (funext e).symm⟩
  obtain ⟨k, far⟩ := exists_far ne
  let S := Matrix.updateCol 1 i fun j => k * y j - round (k * y j)
  have d : S.det = k * y i - round (k * y i) := by simp [S, ← Matrix.cramer_apply]
  have lo : 1 / 4 ≤ |S.det| := d ▸ far _
  have z : 0 < |S.det| := by linarith
  have w : Within 1 S := fun j l => by
    simp only [S, Matrix.updateCol_apply]; split_ifs; exacts [(abs_sub_round _).trans (by norm_num), within_one j l]
  let s : GL (Fin n) ℝ := .mkOfDetNeZero S (abs_pos.1 z)
  refine ⟨g * s, ⟨t.1.mul w, Within.mul (A := s⁻¹.1) (fun j l => ?_) t.2⟩, span_le.2 fun j => ?_, ?_⟩
  · rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv, abs_inv, Matrix.adjugate_apply]
    gcongr
    · exact inv_le_of_inv_le₀ four_pos (by rwa [← one_div])
    refine (Matrix.det_le (abv := .abs) (x := 1) fun x y => ?_).trans_eq (by simp)
    rw [Matrix.updateRow_apply, Pi.single_apply]; split_ifs; exacts [by simp, by simp, w x y]
  · obtain rfl | e := eq_or_ne j i
    · convert sub_mem (nsmul_mem m k) (h ⟨fun j => round (k * y j), rfl⟩)
      ext; simp [s, S, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.mul_sum, mul_left_comm]
    convert span_le.1 h j using 1
    ext; simp [s, S, Matrix.mul_apply, e, Matrix.one_apply]
  rw [site_mul, add_le_add_iff_left, site, le_neg, ← log_inv]
  exact log_le_log z ((d ▸ abs_sub_round _ : |S.det| ≤ 1 / 2).trans_eq (one_div _))

variable (n) in
theorem exists_net (B : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ s : Finset (GL (Fin n) ℝ), s.card ≤ ((2 * ⌈big B * ε⁻¹⌉₊ + 1 : ℝ) ^ n) ^ n ∧ (∀ g ∈ s, IsSmall B g) ∧
    ∀ g, IsSmall B g → ∃ g' ∈ s, Within ε (g.1 - g'.1) := by
  classical
  let f (g : GL (Fin n) ℝ) (i j) : ℤ := ⌊g.1 i j * ε⁻¹⌋
  let K := ⌈big B * ε⁻¹⌉₊
  let T := Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n => Finset.Icc (-K : ℤ) K
  obtain ⟨s, sub, inj, e⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f) {g | IsSmall B g} {x ∈ T | x ∈ f '' {g | IsSmall B g}}
    fun _ m => (Finset.mem_filter.1 m).2
  refine ⟨s, ?_, sub, fun g b => ?_⟩
  · norm_cast
    grw [← Finset.card_image_of_injOn inj, e, Finset.card_filter_le]
    simp only [T, Fintype.card_piFinset_const, Int.card_Icc]; gcongr; omega
  obtain ⟨g', m, o⟩ := Finset.mem_image.1 <| e.ge <| Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => by
    have : |g.1 i j * ε⁻¹| ≤ K := by grw [abs_mul, (b i j).1.trans (le_big B), abs_inv, abs_of_pos pos]; exact Nat.le_ceil _
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by simpa using (abs_le.1 this).1), Int.floor_le_iff.2 (by push_cast; linarith [abs_le.1 this])⟩, g, b, rfl⟩
  refine ⟨g', m, fun i j => ?_⟩
  have := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun₂ o i j).symm).le
  rwa [← sub_mul, abs_mul, abs_inv, abs_of_pos pos, mul_inv_le_iff₀ pos, one_mul] at this

end GaussianTensorProducts.Cycle.Tube
