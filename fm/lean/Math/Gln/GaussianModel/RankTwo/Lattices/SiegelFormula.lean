import Gln.GaussianModel.RankTwo.Lattices.LatticeVectorCount

noncomputable section
namespace RankTwoForms.Lattices
open Matrix Function MeasureTheory Set Metric
open scoped MatrixGroups ENNReal
variable {H : Subgroup G} {L R : ℝ} {W N : Ideal FldInt} {c : Plane}

def marks (x : G ⧸ H) : Set Plane := mark '' {g | ↑g = x}

structure Width (H : Subgroup G) (W : Ideal FldInt) : Prop where
  mem (t) : slide t ∈ H ↔ ∃ n : W, toAdele n = t
theorem slide_mem_iff {t} : slide t ∈ Γ ↔ ∃ n, toAdele n = t := by
  refine ⟨fun m => ?_, fun ⟨n, e⟩ => by simpa [← e] using ofInt_mem (.slide n)⟩
  obtain ⟨a, k, rfl⟩ := carries_slide_iff.1 (carries_zero.2 m)
  obtain ⟨n, e⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors FldInt) (x := a.1)).1 (by simpa [auxPow] using k)
  exact ⟨n, (auxAdele_int n).symm.trans (congrArg _ (Subtype.ext e))⟩
theorem width_one : Width Γ ⊤ := ⟨by simp [slide_mem_iff]⟩
theorem width_Γm : Width (Γm N) N := by
  have k (n : FldInt) : slide n ∈ Γm N ↔ n ∈ N := by rw [← ofInt_slide, Subgroup.mem_map_iff_mem ofInt_injective, slide_mem_gamma]
  refine ⟨fun t => ⟨fun m => ?_, fun ⟨n, e⟩ => e ▸ (k n).2 n.2⟩⟩
  obtain ⟨n, rfl⟩ := slide_mem_iff.1 (Γm_le N m)
  exact ⟨⟨n, (k n).1 m⟩, rfl⟩

theorem eq_mul_slide {g h : G} (e : mark g = mark h) : g * slide (angle h - angle g) = h := by
  nth_rw 1 [← horo_mark g]; simp [← horo_add, e]
theorem Width.fold_eq (w : Width H W) (x : G ⧸ H) : ∃ g : marks x → G, (∀ y, ↑(g y) = x ∧ mark (g y) = y) ∧
    ∀ f : G → ℝ≥0∞, fold H f x = ∑' (y) (n : W), f (g y * slide (toAdele n)) := by
  choose g a b using fun y : marks x => y.2
  replace a : ∀ y, ↑(g y) = x := a
  refine ⟨g, fun y => ⟨a y, b y⟩, fun f => ?_⟩
  let φ (z : marks x × W) : H := ⟨x.out⁻¹ * g z.1 * slide (toAdele z.2), mul_mem (QuotientGroup.eq.1 (by simp [a])) ((w.mem _).2 ⟨_, rfl⟩)⟩
  rw [fold, ← ENNReal.tsum_prod, ← (Equiv.ofBijective φ ⟨?_, fun γ => ?_⟩).tsum_eq]
  · simp [φ, mul_assoc]
  · rintro ⟨y, n⟩ ⟨z, m⟩ e
    replace e : g y * slide (toAdele n) = g z * slide (toAdele m) := by simpa [φ, mul_assoc] using e
    obtain rfl : y = z := Subtype.ext (by simpa [b] using congrArg mark e)
    replace e := congrArg angle e
    simp only [angle_mul_slide, add_right_inj, toAdele_inj] at e
    rw [Subtype.ext e]
  · let y : marks x := ⟨_, x.out * γ, by simp, rfl⟩
    have e := eq_mul_slide (h := x.out * γ) (b y)
    obtain ⟨n, k⟩ := (w.mem _).1 (eq_inv_mul_of_mul_eq e ▸ QuotientGroup.eq.1 (by simp [a]))
    exact ⟨(y, n), by simp [φ, k, mul_assoc, e]⟩

theorem siegel {F : Lat → Plane → ℝ≥0∞} (m : Measurable (uncurry F)) :
    covol Γ * ∫⁻ x, ∑' y : marks x, F x y = ∫⁻ y, (∫⁻ θ in Adele.cell 1, F (horo y θ) y) ∂markVol := by
  classical
  let f (g : G) := if angle g ∈ Adele.cell 1 then F g (mark g) else 0
  have a : Measurable f := .ite (continuous_angle.measurable Adele.measurableSet_cell) (by fun_prop) measurable_const
  convert lintegral_fold Γ a using 1
  · congr 2 with x
    obtain ⟨g, e, k⟩ := width_one.fold_eq x
    refine (tsum_congr fun y => ?_).trans (k f).symm
    have i (n : FldInt) : angle (g y) + n ∈ Adele.cell 1 ↔ n = -Adele.floor (angle (g y)) := by
      rw [← neg_eq_iff_eq_neg, eq_comm, Adele.floor_eq_iff]; simp
    rw [← (Submodule.topEquiv (R := FldInt) (M := FldInt)).symm.toEquiv.tsum_eq]; simp [f, angle_mul_slide, i, e]
  · rw [← preserving_horo.lintegral_comp a, lintegral_prod _ (by fun_prop)]
    refine lintegral_congr_ae (ae_unimodular.mono fun y n => ?_)
    simp only [← lintegral_indicator Adele.measurableSet_cell, f, mark_horo n, angle_horo n, indicator_apply]

theorem mark_mul_ofSL (g γ) : mark (g * ofSL γ) = vec g (γ · 1) := rfl
theorem mark_mul_ofInt (g) (γ : IntMat) : mark (g * ofInt γ) = γ.leg⁻¹.root • vec g (γ · 1) := funext fun i => by
  simp only [mark, mul_entry, ofInt_apply, Pi.smul_apply, vec_entry, smul_eq_mul]; ring
theorem mark_mul_even (g) {γ} (e : γ ∈ IntMat.even) : mark (g * ofInt γ) = vec g (γ · 1) := by simp [mark_mul_ofInt, IntMat.leg, e]
theorem mem_primitive {v} : v ∈ primitive ↔ ∃ γ ∈ IntMat.even, (γ · 1) = v := by
  refine ⟨fun ⟨a, b, h⟩ => ?_, fun ⟨γ, m, e⟩ => e ▸ ⟨-γ.low, γ 0 0, by linear_combination IntMat.det_low m⟩⟩
  obtain ⟨γ, m, e, -⟩ := IntMat.exists_of_det (a := b) (b := v 0) (c := -a) (d := v 1) (by linear_combination h)
  exact ⟨γ, m, by simp [e, funext_iff]⟩
theorem mark_eq_iff (g : G) {γ δ} : mark (g * ofInt γ) = mark (g * ofInt δ) ↔ ∃ n, γ * .slide n = δ := by
  refine ⟨fun e => ?_, fun ⟨n, e⟩ => by simp [← e, ← mul_assoc]⟩
  replace e := eq_mul_slide e
  refine (slide_mem_iff.1 (eq_inv_mul_of_mul_eq e ▸ QuotientGroup.eq.1 (by simp))).imp fun n k => ofInt_injective ?_
  simpa [k, mul_assoc] using e
theorem marks_mk (g : G) : marks (g : Lat) = vec g '' primitive ∪ vec (g * fricke) '' primitive := by
  have k (g : G) : vec g '' primitive ⊆ marks (g : Lat) := forall_mem_image.2 fun v p => by
    obtain ⟨γ, e, rfl⟩ := mem_primitive.1 p
    exact ⟨_, by simp, mark_mul_even g e⟩
  refine subset_antisymm (forall_mem_image.2 fun h e => ?_) (union_subset (k g) (mk_mul_fricke g ▸ k _))
  obtain ⟨γ, rfl⟩ := mk_eq_mk.1 (Eq.symm e)
  obtain ⟨δ, m, e⟩ := ofInt_cases γ
  have p : (δ · 1) ∈ primitive := mem_primitive.2 ⟨.of δ (mem_Γ₀.1 m), by simp⟩
  exact e.imp (fun e => ⟨_, p, by rw [← e, mark_mul_ofSL]⟩) fun e => ⟨_, p, by rw [← e, ← mul_assoc, mark_mul_ofSL]⟩
theorem disjoint_marks (g : G) : Disjoint (vec g '' primitive) (vec (g * fricke) '' primitive) := disjoint_image_image fun _ x _ y e => by
  obtain ⟨⟨γ, a, rfl⟩, δ, b, rfl⟩ := And.intro (mem_primitive.1 x) (mem_primitive.1 y)
  rw [← mark_mul_even _ a, ← mark_mul_even _ b, mul_assoc, ← ofInt_fricke, ← map_mul, mark_eq_iff] at e
  simpa [IntMat.mul_mem_even, a, b] using congrArg (· ∈ IntMat.even) e.choose_spec
theorem marks_subset (g : G) : marks (g : G ⧸ Γm N) ⊆ marks (g : Lat) := image_mono fun _ e => QuotientGroup.eq.2 (Γm_le N (QuotientGroup.eq.1 e))
theorem marks_class (g : G) {γ} (x : γ ∈ IntMat.even) : marks ((g * ofInt γ : G) : G ⧸ Γm N) = vec g '' (primitive ∩ residue N (γ · 1)) := by
  let q := Ideal.Quotient.mk N
  have d a : a ∈ N ↔ q a = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
  refine subset_antisymm (forall_mem_image.2 fun h e => ?_) (forall_mem_image.2 fun v ⟨p, r⟩ => ?_)
  · obtain ⟨δ, m, e⟩ := QuotientGroup.eq.1 (Eq.symm e)
    obtain rfl := mul_eq_of_eq_inv_mul e
    refine ⟨_, ⟨mem_primitive.2 ⟨γ * δ, mul_mem x m.1, rfl⟩, fun i => ?_⟩, by rw [← mark_mul_even _ (mul_mem x m.1), map_mul, mul_assoc]⟩
    simp only [SetLike.mem_coe, mem_gamma, d, map_sub, sub_eq_zero] at m
    simp [Matrix.mul_apply, d, m]
  · obtain ⟨δ, y, rfl⟩ := mem_primitive.1 p
    have e i : q (δ i 1) = q (γ i 1) := by simpa [d, sub_eq_zero] using r i
    suffices m : γ⁻¹ * δ * .slide (-(γ⁻¹ * δ).low) ∈ gamma N from ⟨g * ofInt δ * slide (toAdele (-(γ⁻¹ * δ).low)),
      ((QuotientGroup.eq (s := Γm N)).2 ⟨_, m, by simp [mul_assoc]⟩).symm, by rw [mark_mul_slide, mark_mul_even _ y]⟩
    have a := congrArg q (IntMat.det_low x)
    have b := congrArg q (IntMat.det_low y)
    simp only [map_sub, map_mul, map_one, e] at a b
    simp [mem_gamma, d, IntMat.mul_mem_even, IntMat.low_mul, x, y, Matrix.mul_apply, vecMul, dotProduct, e, γ.corner_eq, δ.corner_eq]
    and_intros <;> grobner
theorem marks_inter_subset (g : G) : marks (g : Lat) ∩ closedBall c R ⊆ vec g '' grid g c R ∪ vec (g * fricke) '' grid (g * fricke) c R := by
  rw [marks_mk, union_inter_distrib_right, ← image_inter_preimage, ← image_inter_preimage]; gcongr <;> exact inter_subset_right
theorem finite_marks (Λ : Lat) (c R) : (marks Λ ∩ closedBall c R).Finite :=
  mk_basis Λ ▸ (((finite_grid ..).image _).union ((finite_grid ..).image _)).subset (marks_inter_subset _)
theorem card_marks_le : ∃ C > 0, ∀ Λ : Lat, ∀ L ≥ (1 : ℝ), (marks Λ ∩ closedBall 0 L).ncard ≤ C * (L ^ (2 * fldDeg) + (L * altitude Λ) ^ fldDeg) := by
  obtain ⟨C, p, h⟩ := card_grid_le
  refine ⟨C + C, by positivity, QuotientGroup.mk_surjective.forall.2 fun g L l => ?_⟩
  grw [ncard_le_ncard (marks_inter_subset g) (((finite_grid ..).image _).union ((finite_grid ..).image _)), ncard_union_le,
    ncard_image_of_injective _ (vec_injective _), ncard_image_of_injective _ (vec_injective _), Nat.cast_add, h _ _ _ l, h _ _ _ l, mk_mul_fricke, add_mul]

end RankTwoForms.Lattices
