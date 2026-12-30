import Gln.GaussianModel.RankTwo.Lattices.Haar

noncomputable section
namespace RankTwoForms.Lattices
open Matrix Filter Topology MeasureTheory Set Metric NumberField
open scoped MatrixGroups ENNReal
variable {g : G} {a b : Fin 2 → FldInt} {y z : Plane} {r : ℝ}

def vec (g : G) (v : Fin 2 → FldInt) : Plane := g.1 *ᵥ fun i => v i
theorem vec_entry (g v i) : vec g v i = g i 0 * toAdele (v 0) + g i 1 * toAdele (v 1) := by simp [vec, mulVec, dotProduct]
theorem vec_mul_eq (g h : G) (v) : vec (g * h) v = g.1 *ᵥ vec h v := (mulVec_mulVec ..).symm
theorem vec_mul_ofSL (g : G) (γ v) : vec (g * ofSL γ) v = vec g (γ.1 *ᵥ v) :=
  (vec_mul_eq ..).trans (congrArg _ (funext fun i => (toAdele.map_mulVec γ.1 v i).symm))
@[simp] theorem inv_mulVec (g : G) (y) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := by
  rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; exact one_mulVec y
theorem norm_mulVec_le (g : G) (y : Plane) : ‖g.1 *ᵥ y‖ ≤ size g * ‖y‖ := (pi_norm_le_iff_of_nonempty _).2 fun i => by
  refine (norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le le_rfl (norm_le_pi_norm y j)).trans ?_
  rw [← Finset.sum_mul]; gcongr
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖g i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
theorem vec_injective (g) : Function.Injective (vec g) := fun u v e => funext fun i =>
  toAdele_injective (by simpa only [vec, inv_mulVec] using congr((g⁻¹.1 *ᵥ $e) i))
theorem abs_le_vec (g v i) : ‖toAdele (v i)‖ ≤ size g * ‖vec g v‖ := by
  simpa only [vec, inv_mulVec, size_inv] using (norm_le_pi_norm _ i).trans (norm_mulVec_le g⁻¹ (vec g v))

def grid (g : G) (c : Plane) (R : ℝ) : Set (Fin 2 → FldInt) := vec g ⁻¹' closedBall c R
theorem finite_grid (g c R) : (grid g c R).Finite := (Set.Finite.pi fun _ => Adele.finite_ball 0 (size g * (‖c‖ + R))).subset fun v h i _ =>
  mem_closedBall_zero_iff.2 ((abs_le_vec g v i).trans (mul_le_mul_of_nonneg_left (norm_le_of_mem_closedBall h) (size_pos g).le))

namespace Reduction

theorem minkowski (g : G) : ∃ a ≠ 0, ‖vec g a‖ ≤ 4 * Adele.cellSize := by
  by_contra! h
  let B (W) : Set Plane := univ.pi fun _ => Adele.cell W
  have m W : MeasurableSet (B W) := .univ_pi fun _ => Adele.measurableSet_cell
  let T (a : Fin 2 → FldInt) := B 1 ∩ (· + fun i => toAdele (a i)) ⁻¹' ((g.1 *ᵥ ·) ⁻¹' B 2)
  have d : Pairwise (Function.onFun Disjoint T) := fun a b n => disjoint_left.2 fun y p q => (h (a - b) (sub_ne_zero.2 n)).not_ge <|
    (pi_norm_le_iff_of_nonempty _).2 fun i => by
      convert norm_sub_le_of_le (Adele.norm_le_of_mem_cell one_le_two (p.2 i trivial)) (Adele.norm_le_of_mem_cell one_le_two (q.2 i trivial)) using 1
      · congr 1; simp [vec_entry, mulVec, dotProduct]; ring
      · ring
  have : volume (B 2) ≤ volume (B 1) := calc
    _ = volume ((g.1 *ᵥ ·) ⁻¹' B 2) := ((preserving_mulVec g).measure_preimage (m 2).nullMeasurableSet).symm
    _ ≤ volume (⋃ a : Fin 2 → FldInt, (· + -fun i => toAdele (a i)) ⁻¹' T a) := measure_mono fun y k =>
      mem_iUnion.2 ⟨fun i => Adele.floor (y i), fun i _ => by simpa [sub_eq_add_neg] using Adele.sub_floor_mem (y i), by
        simpa only [mem_preimage, neg_add_cancel_right] using k⟩
    _ ≤ ∑' a, volume (T a) := (measure_iUnion_le _).trans_eq (by simp only [measure_preimage_add_right])
    _ = volume (⋃ a, T a) := (measure_iUnion d fun a => (m 1).inter (measurable_add_const _ ((preserving_mulVec g).1 (m 2)))).symm
    _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_left)
  simp [B, volume_pi_pi, Adele.volume_cell] at this
  exact this.not_gt (one_lt_pow₀ (one_lt_pow₀ ENNReal.one_lt_two fldDeg_pos.ne') two_ne_zero)

def arch (y : Plane) : Fin 2 → Arch := fun i => (y i).1
theorem markAt_le_iff {v} : markAt y v ≤ r ↔ ∀ i, ‖(y i).1 v‖ ≤ r := by simp [markAt]
theorem arch_le : ‖arch y‖ ≤ r ↔ ∀ v, markAt y v ≤ r := by simp only [pi_norm_le_iff_of_nonempty, ArchOf.norm_le_iff, markAt_le_iff]; exact forall_comm
theorem le_arch (y v) : markAt y v ≤ ‖arch y‖ := arch_le.1 le_rfl v

theorem markAt_pos (g) (n : a ≠ 0) (v) : 0 < markAt (vec g a) v := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ ((le_markAt _ i v).trans (markAt_mulVec_le g⁻¹ _ v))) (size_pos _).le
  rw [vec, inv_mulVec]; simpa [InfinitePlace.pos_iff] using n

theorem exists_least (g : G) : ∃ a ≠ 0, ‖arch (vec g a)‖ ≤ 4 * Adele.cellSize ∧ ∀ b ≠ 0, ‖arch (vec g a)‖ ≤ ‖arch (vec g b)‖ := by
  have := Adele.one_le_cellSize
  obtain ⟨a, m, l⟩ := exists_min_image {a | a ≠ 0 ∧ ‖arch (vec g a)‖ ≤ 4 * Adele.cellSize} (‖arch <| vec g ·‖)
    ((finite_grid g 0 (4 * Adele.cellSize)).subset fun a h => mem_closedBall_zero_iff.2 <| (pi_norm_le_iff_of_nonempty _).2 fun i =>
      (Adele.norm_le_iff (by linarith)).2 fun v => markAt_le_iff.1 (arch_le.1 h.2 v) i)
    ((minkowski g).imp fun a h => ⟨h.1, arch_le.2 fun v => (markAt_le ..).trans h.2⟩)
  exact ⟨a, m.1, m.2, fun b n => (le_total ..).elim (fun k => l b ⟨n, k⟩) m.2.trans⟩

theorem exists_frame (p : ∀ v, 0 < markAt y v) : ∃ h : G, (∀ i, (h i 1).1 = (y i).1) ∧ ∀ i v, ‖(h i 0).1 v‖ ≤ (markAt y v)⁻¹ := by
  let z : Plane := fun i => ((y i).1, 1)
  have u : Unimodular z := unimodular_iff.2 ⟨p, isCoprime_one_left⟩
  refine ⟨horo z 0, fun i => congr(($(mark_horo u 0) i).1), fun i v => le_trans ?_ ((le_markAt _ i v).trans (markAt_coMark z v))⟩
  rw [coe_horo u]; fin_cases i <;> simp

def wedge {R : Type} [CommRing R] (b a : Fin 2 → R) : R := b 0 * a 1 - a 0 * b 1
theorem wedge_vec (g : G) (b a) : wedge (vec g b) (vec g a) = toAdele (wedge b a) := by
  simp only [wedge, vec_entry, map_sub, map_mul]
  linear_combination (toAdele (b 0) * toAdele (a 1) - toAdele (a 0) * toAdele (b 1)) * det_eq g

theorem exists_pair : ∃ C > 0, ∀ g : G, ∃ b a, wedge b a ≠ 0 ∧ ∃ ρ ∈ Ioc 0 C, ∀ v, markAt (vec g a) v ≤ ρ ∧ markAt (vec g b) v ≤ C / ρ := by
  obtain ⟨K, e⟩ : ∃ K, 4 * Adele.cellSize = K := ⟨_, rfl⟩
  have o : 1 ≤ K := by linarith [Adele.one_le_cellSize]
  refine ⟨3 * K ^ 2, by positivity, fun g => ?_⟩
  obtain ⟨a, n, l, least⟩ := exists_least g
  have p := markAt_pos g n
  have big := le_arch (vec g a)
  rw [e] at l
  generalize ‖arch (vec g a)‖ = ρ at *
  have r : 0 < ρ := (p (Classical.arbitrary _)).trans_le (big _)
  let u : Adele := (.ofReal fun v => ρ / (2 * K) / markAt (vec g a) v, 1)
  have len v : markAt (u • vec g a) v = ρ / (2 * K) := by
    have := p v
    rw [markAt_smul, ArchOf.ofReal_apply, Complex.norm_of_nonneg (by positivity)]; field_simp
  obtain ⟨h, y, x⟩ := exists_frame (y := u • vec g a) fun v => by rw [len]; positivity
  obtain ⟨b, m, k⟩ := minkowski (h⁻¹ * g)
  have eq : vec g b = h.1 *ᵥ vec (h⁻¹ * g) b := by rw [← vec_mul_eq, mul_inv_cancel_left]
  have first v : (vec (h⁻¹ * g) b 0).1 v = u.1 v * (wedge (vec g b) (vec g a)).1 v := by
    rw [vec_mul_eq, inv_entries]; simp [wedge, y, mulVec, dotProduct]; ring
  generalize vec (h⁻¹ * g) b = w at *
  have small i v : ‖(w i).1 v‖ ≤ K := (le_markAt ..).trans ((markAt_le ..).trans (k.trans e.le))
  have bound v : markAt (vec g b) v ≤ 2 * K / ρ * ‖(w 0).1 v‖ + ρ / 2 := markAt_le_iff.2 fun i => by
    rw [show (vec g b i).1 v = (h i 0).1 v * (w 0).1 v + (h i 1).1 v * (w 1).1 v by simp [eq, mulVec, dotProduct]]
    grw [norm_add_le, norm_mul, norm_mul, x, y, le_markAt (u • vec g a), small 1, len]
    exacts [le_of_eq (by field_simp), markAt_nonneg ..]
  refine ⟨b, a, fun z => ?_, ρ, ⟨r, by nlinarith⟩, fun v => ⟨big v, ?_⟩⟩
  · exact (half_lt_self r).not_ge ((least b m).trans (arch_le.2 fun v => by simpa [first, wedge_vec, z] using bound v))
  · grw [bound, small]; field_simp; nlinarith

theorem exists_cusps {d : FldInt} (n : d ≠ 0) : ∃ S : Set ((Fin 2 → FldInt) × (Fin 2 → FldInt)), S.Finite ∧
    ∀ b a, wedge b a = d → ∃ s ∈ S, wedge s.1 s.2 = d ∧ ∃ γ ∈ Γ₀, γ.1 *ᵥ s.1 = b ∧ γ.1 *ᵥ s.2 = a := by
  have := Ideal.finiteQuotientOfFreeOfNeBot (.span {auxMu * d}) (by simpa)
  let q := Ideal.Quotient.mk (.span {auxMu * d})
  let f (s : (Fin 2 → FldInt) × (Fin 2 → FldInt)) := (q ∘ s.1, q ∘ s.2)
  refine ⟨range (f.invFunOn {s | wedge s.1 s.2 = d}), finite_range _, fun b a e => ⟨_, ⟨f (b, a), rfl⟩, ?_⟩⟩
  obtain ⟨k, l⟩ := Function.invFunOn_pos (f := f) (s := {s : (Fin 2 → FldInt) × (Fin 2 → FldInt) | wedge s.1 s.2 = d}) ⟨(b, a), e, rfl⟩
  generalize f.invFunOn _ _ = s at *
  have dvd {x y} (h : q x = q y) : auxMu * d ∣ y - x := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h.symm)
  choose x hx using fun i => show auxMu * d ∣ b i - s.1 i from dvd congr($l.1 i)
  choose y hy using fun i => show auxMu * d ∣ a i - s.2 i from dvd congr($l.2 i)
  refine ⟨k, ?_⟩
  simp only [sub_eq_iff_eq_add] at hx hy
  simp only [wedge, mem_ofPred, hx, hy] at k e
  refine ⟨⟨!![1 + auxMu * (x 0 * s.2 1 - y 0 * s.1 1), auxMu * (y 0 * s.1 0 - x 0 * s.2 0);
    auxMu * (x 1 * s.2 1 - y 1 * s.1 1), 1 + auxMu * (y 1 * s.1 0 - x 1 * s.2 0)], mul_left_cancel₀ n ?_⟩, ⟨_, rfl⟩, funext fun i => ?_, funext fun i => ?_⟩
  · rw [det_fin_two_of]; grind
  all_goals fin_cases i <;> simp [hx, hy, mulVec, dotProduct, ← k] <;> ring

theorem size_le (n : wedge b a ≠ 0) : ∀ᶠ D : ℝ in atTop, ∀ g : G, ∀ r ≥ 1, (∀ v, markAt (vec g a) v ≤ r ∧ markAt (vec g b) v ≤ r) → size g ≤ D * r := by
  filter_upwards [eventually_ge_atTop 4, eventually_all.2 fun v : InfinitePlace Fld => eventually_all.2 fun j =>
    eventually_ge_atTop (4 * (v (a j) + v (b j)) / v (wedge b a : FldInt))] with D o l g r p h
  have b i j : ‖g i j‖ ≤ D * r / 4 := (Adele.norm_le_iff (by nlinarith)).2 fun v => by
    have z : 0 < v (wedge b a : FldInt) := by simpa [InfinitePlace.pos_iff] using n
    have e : ‖(g i j).1 v * toArch (wedge b a : FldInt) v‖ = ‖(vec g b i).1 v * toArch (a (j + 1)) v - (vec g a i).1 v * toArch (b (j + 1)) v‖ := by
      fin_cases j
      on_goal 2 => rw [norm_sub_rev]
      all_goals congr 1; simp [wedge, vec_entry]; ring
    replace e := e.le
    grw [norm_sub_le] at e
    simp only [norm_mul, norm_toArch_apply] at e
    grw [le_markAt (vec g b), le_markAt (vec g a), (h v).1, (h v).2] at e
    refine le_of_mul_le_mul_right ?_ z
    nlinarith [(div_le_iff₀ z).1 (l v (j + 1))]
  grw [size_eq, b, b, b, b]; linarith

theorem exists_reduced : ∃ (S : Finset (Fin 2 → FldInt)) (C : ℝ), 0 < C ∧ ∀ g : G, ∃ γ ∈ Γ₀, ∃ a ∈ S, a ≠ 0 ∧
    ∀ v, markAt (vec (g * ofSL γ) a) v ≤ C / size (g * ofSL γ) := by
  obtain ⟨C, c, h⟩ := exists_pair
  choose! S f k using @exists_cusps
  have F := ((Adele.finite_ball 0 (2 * C + 1)).sdiff (t := {0})).biUnion fun d m => f m.2
  obtain ⟨D, d, l⟩ := ((eventually_gt_atTop 0).and (F.eventually_all.2 fun s _ => eventually_imp_distrib_left.2 (size_le (b := s.1) (a := s.2)))).exists
  refine ⟨(F.image Prod.snd).toFinset, D * (C * (1 + C)), by positivity, fun g => ?_⟩
  obtain ⟨b, a, n, ρ, ⟨r, u⟩, h⟩ := h g
  obtain ⟨s, m, e, γ, even, x, y⟩ := k n b a rfl
  have : ‖toAdele (wedge b a)‖ ≤ 2 * C + 1 := (Adele.norm_le_iff (by linarith)).2 fun v => by
    have p := markAt_le_iff.1 (h v).1
    have q := markAt_le_iff.1 (h v).2
    rw [← wedge_vec g]
    exact (norm_sub_le_of_le (norm_mul_le_of_le (q 0) (p 1)) (norm_mul_le_of_le (p 0) (q 1))).trans (by field_simp; linarith)
  replace m : s ∈ ⋃ d ∈ toAdele ⁻¹' closedBall 0 (2 * C + 1) \ {0}, @S d := mem_biUnion ⟨mem_closedBall_zero_iff.2 this, n⟩ m
  have big := l s m (e ▸ n) (g * ofSL γ) (C * (1 + C) / ρ) ((one_le_div r).2 (by nlinarith)) fun v => by
    simp only [vec_mul_ofSL, x, y]
    exact ⟨(h v).1.trans ((le_div_iff₀ r).2 (by nlinarith)), (h v).2.trans (div_le_div_of_nonneg_right (by nlinarith) r.le)⟩
  refine ⟨γ, even, s.2, (Finite.mem_toFinset _).2 ⟨s, m, rfl⟩, fun z => n (by rw [← e, z]; simp [wedge]), fun v => ?_⟩
  grw [vec_mul_ofSL, y, (h v).1, le_div_iff₀ (size_pos _), big]; exact le_of_eq (by field_simp)

theorem volume_arch (U : Set (Fin 2 → ModN)) : ∃ C ≥ 0, ∀ c, ∀ r ≥ 0,
    volume {y : Plane | ‖arch y - c‖ ≤ r ∧ (fun i => (y i).2) ∈ U} = .ofReal (C * r ^ (2 * fldDeg)) := by
  have : (volume : Measure Arch).IsAddHaarMeasure := inferInstance
  have : (volume : Measure (Fin 2 → Arch)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure Arch)
  have d : Module.finrank ℝ (Fin 2 → Arch) = 2 * fldDeg := by rw [Module.finrank_pi_fintype, Module.finrank_eq_card_basis archBasis]; simp
  refine ⟨volume.real (closedBall (0 : Fin 2 → Arch) 1) * volume.real U, by positivity, fun c r p => ?_⟩
  simp only [← dist_eq_norm]
  refine ((volume_measurePreserving_arrowProdEquivProdArrow Arch ModN (Fin 2)).measure_preimage_equiv (closedBall c r ×ˢ U)).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_closedBall' _ _ p, d, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_measureReal measure_closedBall_lt_top.ne, ofReal_measureReal]
  ring

def siegelSet (r : ℝ) : Set G := (fun g => (mark g, angle g)) ⁻¹' {y | ‖arch y‖ ≤ r} ×ˢ closedBall 0 (natLevel * Adele.cellSize)

theorem volume_siegelSet : ∃ C ≥ 0, ∀ r ≥ 0, volume (siegelSet r) ≤ .ofReal (C * r ^ (2 * fldDeg)) := by
  obtain ⟨C, c, h⟩ := volume_arch univ
  refine ⟨C * volume.real (closedBall (0 : Adele) (natLevel * Adele.cellSize)), by positivity, fun r p => (preserving_mark.measure_preimage_le _).trans ?_⟩
  replace h := h 0 r p
  simp only [sub_zero, mem_univ, and_true] at h
  grw [Measure.prod_prod, Measure.restrict_apply_le, h, mul_right_comm, ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal measure_closedBall_lt_top.ne]

theorem exists_mem_siegelSet (n : a ≠ 0) : ∃ m : G, ∀ g r, (∀ v, markAt (vec g a) v ≤ r) → ∃ γ ∈ Γ₀, g * ofSL γ * m ∈ siegelSet r := by
  obtain ⟨m, e, -⟩ := exists_frame (markAt_pos 1 n)
  replace e i : (m i 1).1 = toArch (a i) := by simpa [vec] using e i
  have k (x : FldInt) (z : toModN x = 0) (u : auxMu ∣ x) : ∃ γ ∈ Γ₀, ofSL γ * m = m * lower (toAdele x) := by
    obtain ⟨γ, c⟩ : ∃ γ : SL(2, FldInt), γ.1 = !![1 + x * a 0 * a 1, -(x * a 0 * a 0); x * a 1 * a 1, 1 - x * a 0 * a 1] := ⟨⟨_, by simp; ring⟩, rfl⟩
    have d := congrArg Prod.fst (det_eq m)
    simp only [Prod.fst_sub, Prod.fst_mul, Prod.fst_one, e] at d
    refine ⟨γ, by simpa [mem_Γ₀, c] using (u.mul_right (a 1)).mul_right (a 1), ?_⟩
    apply ext_entries <;> refine Prod.ext ?_ ?_ <;> simp only [mul_entry, ofSL_apply, c] <;> simp [z, e] <;> grind
  refine ⟨m, fun g r h => ?_⟩
  have o : (1 : ℝ) ≤ natLevel := mod_cast natLevel_pos
  let t : Adele := ((natLevel : ℝ)⁻¹ • (angle (g * m)).1, 0)
  obtain ⟨γ, u, k⟩ := k (auxMu * -(natLevel * Adele.floor t)) (by simp) (by simp)
  refine ⟨γ, u, ?_⟩
  rw [mul_assoc, k, map_mul, ← slide, ← mul_assoc]
  refine ⟨arch_le.2 fun v => le_trans (le_of_eq ?_) (h v), mem_closedBall_zero_iff.2 ((Adele.norm_le_iff (by nlinarith [Adele.one_le_cellSize])).2 fun v => ?_)⟩
  · simp only [mark_mul_slide]; simp only [markAt, mark, mul_entry, vec_entry]; simp [e]
  · grw [← Adele.norm_sub_floor t, ← Adele.norm_apply_le _ v, ← Complex.norm_natCast, ← norm_mul]
    refine (congrArg _ ?_).le
    generalize Adele.floor t = f
    simp [angle_mul_slide, t, mul_add, sub_eq_add_neg, natLevel_pos.ne']

end RankTwoForms.Lattices.Reduction
