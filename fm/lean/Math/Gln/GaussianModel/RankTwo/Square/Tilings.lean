import Gln.GaussianModel.RankTwo.Square.Boxes

noncomputable section
namespace RankTwoForms
open Filter Topology MeasureTheory Set Metric Function
variable {α β : Type*} [Fintype α] [Fintype β] {ℓ ℓ' ℓ'' δ R : ℝ} {c : α → Posn} {σ ξ : Posn}

structure Tiling (ℓ ℓ' : ℝ) (c : α → Posn) : Prop where
  pos : 0 < ℓ'
  card_mul : Fintype.card α * ℓ' = ℓ
  fst_nonneg (i) : 0 ≤ (c i).1
  fst_le (i) : (c i).1 + sideOf ℓ' ≤ sideOf ℓ
  norm_le (i) : ‖c i‖ ≤ sideOf ℓ - sideOf ℓ'
  subset (ξ : Posn) (i) : boxAt (ξ + c i) ℓ' ⊆ boxAt ξ ℓ
  disjoint (ξ : Posn) : Pairwise (Disjoint on fun i => boxAt (ξ + c i) ℓ')

namespace Tiling
variable (t : Tiling ℓ ℓ' c)
include t

theorem ae_eq (ξ) : ⋃ i, boxAt (ξ + c i) ℓ' =ᵐ[volume] boxAt ξ ℓ :=
  ae_eq_of_subset_of_measure_ge (iUnion_subset (t.subset ξ))
    (by rw [measure_iUnion (t.disjoint ξ) fun _ => measurableSet_boxAt]; simp [← t.card_mul])
    (MeasurableSet.iUnion fun _ => measurableSet_boxAt).nullMeasurableSet (by simp)

theorem indicator_ae (ξ) (f : Posn → ℝ) : (boxAt ξ ℓ).indicator f =ᵐ[volume] ∑ i, (boxAt (ξ + c i) ℓ').indicator f :=
  (indicator_ae_eq_of_ae_eq_set (t.ae_eq ξ)).symm.trans (.of_forall fun σ => by
    simpa using Finset.indicator_biUnion_apply .univ _ (f := f) ((t.disjoint ξ).set_pairwise _) σ)

theorem integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Posn → E} (i : IntegrableOn f (boxAt ξ ℓ)) :
    ∫ σ in boxAt ξ ℓ, f σ = ∑ i, ∫ σ in boxAt (ξ + c i) ℓ', f σ := by
  rw [← setIntegral_congr_set (t.ae_eq ξ), integral_iUnion_fintype (fun _ => measurableSet_boxAt) (t.disjoint ξ) fun _ => i.mono_set (t.subset ..)]

theorem reindex (e : β ≃ α) : Tiling ℓ ℓ' (c ∘ e) :=
  ⟨t.pos, Fintype.card_congr e ▸ t.2, fun _ => t.3 _, fun _ => t.4 _, fun _ => t.5 _, fun _ _ => t.6 .., fun ξ _ _ n => t.7 ξ (e.injective.ne n)⟩

theorem comp {c' : β → Posn} (s : Tiling ℓ' ℓ'' c') : Tiling ℓ ℓ'' fun i : α × β => c i.1 + c' i.2 where
  pos := s.pos
  card_mul := by simp [mul_assoc, s.2, t.2]
  fst_nonneg _ := add_nonneg (t.3 _) (s.3 _)
  fst_le i := by rw [Prod.fst_add]; linarith [t.4 i.1, s.4 i.2]
  norm_le i := by grw [norm_add_le]; linarith [t.5 i.1, s.5 i.2]
  subset ξ i := add_assoc ξ .. ▸ (s.6 ..).trans (t.6 ..)
  disjoint ξ i j n := by
    simp only [onFun, ← add_assoc]
    by_cases e : i.1 = j.1
    · exact e ▸ s.7 _ (mt (Prod.ext e) n)
    · exact (t.7 ξ e).mono (s.6 ..) (s.6 ..)

end Tiling

theorem Posn.norm_coe_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := QuotientAddGroup.norm_mk_le_norm

theorem Posn.le_norm_coe {x : ℝ} (l : δ ≤ |x|) (k : |x| ≤ 1 - δ) : δ ≤ ‖(x : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  by_cases e : round x = 0; simpa [e]
  have : (1 : ℝ) ≤ |(round x : ℝ)| := mod_cast Int.one_le_abs e
  grind

theorem volOf_div (n : 0 ≤ δ) (l : δ ≤ 2⁻¹) {m : ℝ} (o : 1 ≤ m) : volOf (δ / m) = volOf δ / m ^ (datum.d + 1) := by
  rw [volOf_of_le_half l, volOf_of_le_half ((div_le_self n o).trans l)]; ring

theorem sideOf_div_pow (n : 0 ≤ ℓ) (l : sideOf ℓ ≤ 2⁻¹) {m : ℝ} (o : 1 ≤ m) : sideOf (ℓ / m ^ (datum.d + 1)) = sideOf ℓ / m := by
  have := sideOf_nonneg ℓ
  rw [← sideOf_volOf (a := sideOf ℓ / m) (by positivity), volOf_div this l o, volOf_sideOf n]

private theorem tiling_classes (S : Finset RayClass) {a : ℝ} {m : ℕ} (q : 0 < a) (e : sideOf ℓ = m * a) (one : sideOf ℓ ≤ 1) (half : a ≤ 2⁻¹)
    (vol : ℓ = S.card * m ^ (datum.d + 1) * volOf a) (cube : sideOf ℓ ≤ 2⁻¹ ∨ 1 ≤ ℓ) (near : ∀ c ∈ S, ‖c‖ ≤ (sideOf ℓ - a) / 2) :
    ∃ c : Fin (S.card * m ^ (datum.d + 1)) → Posn, Tiling ℓ (volOf a) c := by
  have s := sideOf_volOf q.le
  have b (j : Fin m) : 0 ≤ j * a ∧ j * a + a ≤ sideOf ℓ := ⟨by positivity, by have : (j + 1 : ℝ) ≤ m := (mod_cast j.2); nlinarith⟩
  have far {j k : Fin m} (n : j ≠ k) : a ≤ |j * a - k * a| := by
    rw [← sub_mul, abs_mul, abs_of_pos q]
    exact le_mul_of_one_le_left q.le (by exact_mod_cast Int.one_le_abs (z := j.1 - k.1) (by omega))
  let c (k : Fin m × (Fin datum.d → Fin m) × S) : Posn := (k.1 * a, fun i => (k.2.1 i * a + (a - sideOf ℓ) / 2 : ℝ), k.2.2)
  have small k : ‖(c k).2‖ ≤ (sideOf ℓ - a) / 2 := max_le ((pi_norm_le_iff_of_nonneg (by linarith [b k.1])).2 fun i =>
    (Posn.norm_coe_le _).trans (abs_le.2 (by constructor <;> linarith [b (k.2.1 i)]))) (near _ k.2.2.2)
  refine ⟨_, Tiling.reindex (c := c) ⟨volOf_pos q, .trans (by simp; left; ring) vol.symm, fun k => (b k.1).1, fun k => s.symm ▸ (b k.1).2, fun k => ?_,
    fun ξ k σ h => ?_, fun ξ j k n => ?_⟩ (Fintype.equivOfCardEq (by simp; ring))⟩
  · exact max_le ((abs_of_nonneg (b k.1).1).trans_le (by linarith [b k.1])) (by linarith [small k, b k.1])
  · obtain ⟨x, y, z, -⟩ := mem_boxAt.1 h
    have := dist_triangle σ.2 (ξ + c k).2 ξ.2
    rw [show dist (ξ + c k).2 ξ.2 = _ from dist_self_add_left ..] at this
    rw [show (ξ + c k).1 = ξ.1 + k.1 * a from rfl] at x y
    rw [boxAt_eq_positionBox cube, mem_positionBox]; and_intros <;> linarith [small k, b k.1]
  by_cases g : j.2.2 = k.2.2; swap
  · exact disjoint_left.2 fun σ x y => g (Subtype.ext (add_left_cancel (a := ξ.2.2) ((cls_eq_of_mem_boxAt x (s.trans_le half)).symm.trans (cls_eq_of_mem_boxAt y (s.trans_le half)))))
  apply disjoint_boxAt_of_dist
  rw [s, dist_add_left]
  by_cases h : j.1 = k.1; swap; exact le_max_of_le_left (far h)
  obtain ⟨i, h⟩ := ne_iff.1 (show j.2.1 ≠ k.2.1 from fun e => n (Prod.ext h (Prod.ext e g)))
  refine le_max_of_le_right (le_max_of_le_left (le_trans ?_ (dist_le_pi_dist _ _ i)))
  simp only [c, dist_eq_norm, ← AddCircle.coe_sub, add_sub_add_right_eq_sub]
  exact Posn.le_norm_coe (far h) (abs_le.2 (by constructor <;> linarith [b (j.2.1 i), b (k.2.1 i)]))

theorem exists_tiling (p : 0 < ℓ) (l : sideOf ℓ ≤ 2⁻¹) {m : ℕ} (o : 0 < m) : ∃ c : Fin (m ^ (datum.d + 1)) → Posn, Tiling ℓ (ℓ / m ^ (datum.d + 1)) c := by
  have s := sideOf_pos p; have one : (1 : ℝ) ≤ m := mod_cast o
  have v := volOf_div s.le l one; have k := div_le_self s.le one
  rw [volOf_sideOf p.le] at v
  have := tiling_classes (ℓ := ℓ) {0} (a := sideOf ℓ / m) (m := m) (by positivity) (by field) (by linarith) (k.trans l) (by simp [v]; field) (.inl l) (by simp; linarith)
  rwa [v, Finset.card_singleton, one_mul] at this

theorem exists_tiling_one {m : ℕ} (o : 2 ≤ m) : ∃ c : Fin (rayNum * m ^ (datum.d + 1)) → Posn, Tiling 1 (volOf (m : ℝ)⁻¹) c := by
  have l : (m : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (mod_cast o)
  have := rayNum_pos
  exact tiling_classes .univ (by positivity) (by rw [sideOf_one]; field) sideOf_one.le l (by rw [volOf_of_le_half l, inv_pow, Finset.card_univ]; field) (.inr le_rfl)
    fun c _ => by rw [RayClass.norm_eq, sideOf_one]; split_ifs <;> linarith

theorem tiling_nat (n : ℕ) : Tiling n 1 fun j : Fin n => ((j : ℝ), 0) := by
  have b (j : Fin n) : (j + 1 : ℝ) ≤ sideOf n := le_trans (mod_cast j.2) (le_sideOf n)
  refine ⟨one_pos, by simp, by simp, by simpa, fun j => by simpa [le_sub_iff_add_le] using b j,
    fun ξ j => boxAt_subset (by simp) (by simpa [add_assoc] using b j) (by simpa using le_trans (by simp) (b j)) (by simp), fun ξ j k h => disjoint_boxAt ?_⟩
  simp only [Prod.fst_add, sideOf_one, add_assoc, add_le_add_iff_left]; norm_cast; omega

theorem mem_boxAt_comm : σ ∈ boxAt ξ ℓ ↔ ξ ∈ boxAt (σ - (sideOf ℓ, 0)) ℓ := by
  simp only [mem_boxAt, Prod.fst_sub, Prod.snd_sub, sub_zero, dist_comm]; grind

theorem add_mem_boxAt_add {σ' ξ' : Posn} (m : σ ∈ boxAt ξ ℓ) (m' : σ' ∈ boxAt ξ' ℓ') : σ + σ' ∈ boxAt (ξ + ξ') (volOf (sideOf ℓ + sideOf ℓ')) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := m; obtain ⟨⟨a', b'⟩, c', d'⟩ := m'
  have k {x y u v : ℝ} (l : |2 * u - x| < x * (2 * x - 1)) (p : 0 ≤ x) (q : 0 < v) (r : v < y) : |2 * (u + v) - (x + y)| < (x + y) * (2 * (x + y) - 1) := by
    have := mul_pos (pos_of_mul_pos_right ((abs_nonneg _).trans_lt l) p) (q.trans r)
    rw [abs_lt] at l ⊢; constructor <;> linarith [sq_nonneg y]
  rw [mem_boxAt, sideOf_volOf (by linarith), Prod.fst_add, Prod.fst_add, add_sub_add_comm]
  refine ⟨by linarith, by linarith, (dist_add_add_le ..).trans_lt (by linarith), d.elim (fun e => d'.imp (congrArg₂ (· + ·) e) fun l => ?_)
    fun l => .inr (k l (sideOf_nonneg _) (by linarith) (by linarith))⟩
  rw [add_comm (sideOf ℓ), add_comm (σ.1 - _)]; exact k l (sideOf_nonneg _) (by linarith) (by linarith)

theorem integral_boxAt_zero (f : Posn → ℝ) : ∫ σ in boxAt ξ ℓ, f σ = ∫ σ in boxAt 0 ℓ, f (σ + ξ) := by rw [integral_boxAt_add, zero_add]

theorem integrable_sliding {f : Posn → ℝ} (i : Integrable f) : Integrable (fun x : Posn × Posn => f (x.1 + x.2)) ((volume.restrict (boxAt 0 ℓ)).prod volume) :=
  (measurePreserving_prod_add (volume.restrict (boxAt 0 ℓ)) volume).integrable_comp_of_integrable (i.comp_snd _)

theorem integrable_integral_boxAt {f : Posn → ℝ} (i : Integrable f) : Integrable fun ξ => ∫ σ in boxAt ξ ℓ, f σ :=
  (integrable_sliding i).integral_prod_right.congr (.of_forall fun _ => (integral_boxAt_zero f).symm)

theorem integral_integral_boxAt {f : Posn → ℝ} (i : Integrable f) (n : 0 ≤ ℓ) : ∫ ξ, ∫ σ in boxAt ξ ℓ, f σ = ℓ * ∫ σ, f σ := by
  rw [funext fun ξ => integral_boxAt_zero (ξ := ξ) (ℓ := ℓ) f, ← integral_integral_swap (f := fun σ ξ => f (σ + ξ)) (integrable_sliding i)]
  simp [integral_add_left_eq_self, n]

theorem Posn.exists_net (r : 1 ≤ R) (p : 0 < δ) (l : δ ≤ 1) : ∃ s : Finset Posn, s.card ≤ (5 * R / δ) ^ boxDim ∧ (∀ x ∈ s, |x.1| ≤ R) ∧
    ∀ σ : Posn, |σ.1| ≤ R → ∃ x ∈ s, dist σ x ≤ δ := by
  classical
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, n ≤ R / δ ∧ R / δ < n + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  let I := Finset.Icc (-n : ℤ) n
  have near (x : ℝ) (h : |x| ≤ R) : ∃ k ∈ I, |x - k * δ| ≤ δ := by
    wlog z : 0 ≤ x
    · obtain ⟨k, m, h⟩ := this r p l n lo hi (-x) (by simpa) (by linarith)
      exact ⟨-k, by grind, by push_cast; grind⟩
    have a := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg z p.le)); have b := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (x / δ))
    have : ⌊x / δ⌋₊ < n + 1 := (Nat.floor_lt' (by simp)).2 (by grw [le_abs_self x, h]; exact_mod_cast hi)
    exact ⟨⌊x / δ⌋₊, by grind, by push_cast; grind⟩
  refine ⟨(I ×ˢ (Fintype.piFinset fun _ : Fin datum.d => I) ×ˢ Finset.univ (α := RayClass)).image fun k => (k.1 * δ, fun i => (k.2.1 i * δ : ℝ), k.2.2),
    ?_, Finset.forall_mem_image.2 fun k m => ?_, fun σ h => ?_⟩
  · grw [Finset.card_image_le]
    have : I.card = 2 * n + 1 := by simp [I]; omega
    have o := (one_le_div p).2 (l.trans r)
    simp only [Finset.card_product, Fintype.card_piFinset_const, ← mul_assoc, ← pow_succ', this, Finset.card_univ]
    grw [show Fintype.card RayClass ≤ 2 ^ (2 * rayNum) from (Nat.le_mul_of_pos_left _ two_pos).trans Nat.lt_two_pow_self.le]
    rw [boxDim, add_right_comm, pow_add _ _ (2 * _), mul_div_assoc]; push_cast
    gcongr <;> linarith
  · have : |(k.1 : ℝ)| ≤ n := by exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (Finset.mem_product.1 m).1)
    rw [abs_mul, abs_of_pos p, ← le_div_iff₀ p]; linarith
  obtain ⟨k, m, h⟩ := near _ h
  choose j m' h' using fun i => near (σ.lift.2.1 i) (by have := (AddCircle.equivIco 1 (-2⁻¹ : ℝ) (σ.2.1 i)).2; simp only [Posn.lift]; grind)
  refine ⟨_, Finset.mem_image_of_mem (a := (k, j, σ.2.2)) _ (by simp [m, m']), max_le h (max_le ((dist_pi_le_iff p.le).2 fun i => ?_) (by simpa using p.le))⟩
  rw [← congr($(position_lift σ).2.1 i), dist_eq_norm]
  exact (Posn.norm_coe_le _).trans (h' i)

end RankTwoForms
