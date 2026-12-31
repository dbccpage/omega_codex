import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Sections
import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Ordinary

noncomputable section
namespace GaussianFoundations.Points.Construction.Curve
open Filter Topology Lin.Sub Module Finsupp
variable {k : Type} [Field k] [Ground k] {ι κ : Type} [Finite ι] [Fintype κ] {L : Lin} [Module k L.M] [Linear k L]
  {D D' D₁ : M k →₀ ℤ} {W : Submodule k (M k → k)} {m : M k → k}

theorem exists_free (l : W ≤ Sec D) (n : W ≠ ⊥) :
    ∃ m D' W', (∀ᶠ u in general (M k), m u ≠ 0) ∧ W' ≤ Sec D' ∧ (∀ u, ∃ f ∈ W', f u ≠ 0) ∧ W = scaled m W' := by
  induction e : (D.degree + 1).toNat generalizing D W with
  | zero => exact (n (le_bot_iff.1 (l.trans ((isSystem_sec D).eq_bot (by omega)).le))).elim
  | succ j ih =>
    by_cases! free : ∀ u, ∃ f ∈ W, f u ≠ 0
    · exact ⟨1, D, W, by simp, l, free, by simp⟩
    obtain ⟨u, z⟩ := free
    have : W = scaled (theta {u}) (Sec (D - divOf {u}) ⊓ W.comap (.mulLeft k (theta {u}))) := by
      rw [scaled, ← Submodule.map_inf_eq_map_inf_comap, right_eq_inf, ← scaled, ← vanishing_sec]
      exact fun f m => mem_vanishing.2 ⟨l m, by simpa using z f m⟩
    obtain ⟨m, D', W', a, b, c, d⟩ := ih inf_le_left (fun z => n (by rw [this, z]; simp [scaled])) (by simp; omega)
    exact ⟨theta {u} * m, D', W', by filter_upwards [a, general_ne u]; simp +contextual, b, c, by rw [← scaled_scaled, ← d, ← this]⟩

variable (c : κ → M k → k) (E : M k → L.Sub κ)

def images (D : M k →₀ ℤ) : Submodule k (M k → k) where
  carrier := {f | ∃ s : κ → M k → k, (∀ a, s a ∈ Sec D) ∧ (∀ᶠ u in general (M k), ∀ y, (s · u • y) ∈ E u) ∧ ∑ a, c a * s a = f}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨s, a, b, e⟩ ⟨s', a', b', e'⟩ => ⟨s + s', fun i => add_mem (a i) (a' i), by
    filter_upwards [b, b'] with u b b' y; simpa only [Pi.add_apply, add_smul] using! add_mem (b y) (b' y), by simp [mul_add, Finset.sum_add_distrib, e, e']⟩
  smul_mem' r _ := fun ⟨s, a, b, e⟩ => ⟨r • s, fun i => Submodule.smul_mem _ r (a i), b.mono fun u b y => by simpa [smul_smul, mul_comm] using b (r • y), by
    simp [← e, Finset.smul_sum]⟩

def twisted (F : M k → L.Sub ι) (u : M k) : L.Sub (κ × ι) := (E u).left ι ⊓ (F u).scalarComap (evalAt ι c u)

variable {c E} {F : M k → L.Sub ι}

theorem images_le (h : ∀ a, c a ∈ Sec D₁) : images c E D ≤ Sec (D₁ + D) := fun _ ⟨_, a, _, e⟩ => e ▸ sum_mem fun i _ => mul_mem_sec (h i) (a i)

theorem images_mul_le : images c E D * Sec D' ≤ images c E (D + D') := Submodule.mul_le.2 fun _ ⟨s, a, b, e⟩ f m =>
  ⟨(s · * f), fun i => mul_mem_sec (a i) m, b.mono fun u b y => by simpa [smul_smul] using b (f u • y), by simp [← e, Finset.sum_mul, mul_assoc]⟩

variable [Ranked L] [Complete L]

theorem rk_sections_twisted (o : ∀ᶠ u in general (M k), Ordinary k L (E u)) (l : images c E D ≤ scaled m (Sec D')) (n : ∀ᶠ u in general (M k), m u ≠ 0) :
    rk (sections (secBasis D) (twisted c E F)) ≤ rk (sections (secBasis D) (twisted c E (⊥ : M k → L.Sub ι))) + rk (sections (secBasis D') F) := by
  set N := sections (secBasis D) (twisted c E F)
  have on := eventually_sections_le (secBasis D) (twisted c E F)
  let w (b : _ × κ) := c b.2 * secBasis D b.1
  let e := (Equiv.prodAssoc (Fin (finrank k (Sec D))) κ ι).symm
  have ev u (x : _ → L.M) : act (evalAt ι w u) x = act (evalAt ι c u) (act (evalAt _ (secBasis D) u) fun i => x (e i)) := by
    simp [act_evalAt, w, e, Fintype.sum_prod_type_right, Finset.smul_sum, mul_smul]
  obtain ⟨f, hf⟩ := exists_matrix_evalAt ι L.M w fun b => m * secBasis D' b
  simp only [span_mul_eq, act_evalAt_mul, span_secBasis, ev] at hf
  have hf x (h : x ∈ N.reindex e) := hf x fun i g => l ⟨fun a => coeff (secBasis D) (fun i => x (e i)) (a, i) g, fun _ => coeff_mem (secBasis_mem D) .., by
    filter_upwards [o, on] with u o l using ordinary_smul_mem o (mem_left.1 (l (mem_reindex.1 h)).1 i) g, by ext u; simp [coeff, ev, act_evalAt c]⟩
  rw [← rk_reindex e N, ← rk_kexact f, ← rk_reindex e (sections ..)]
  refine add_le_add (rk_mono ?_) (rk_mono (le_sections.2 ?_))
  · refine map_le_iff.1 (le_sections.2 (on.mono fun u l => map_le_iff.2 fun x h => ⟨(l h.1).1, mem_scalarComap.2 ?_⟩))
    simp [← hf x h.1 u, show act f x = 0 from h.2]
  · filter_upwards [n, on] with u n l using scalarMap_le_iff_le_scalarComap.2 fun x h => mem_scalarComap.2 <| mem_scalarComap.2 <|
      (smul_mem_iff (F u) n).1 (hf x h u ▸ (l (mem_reindex.1 h)).2)

variable [Uncountable k]

theorem rk_sections_le_add (F : M k → L.Sub ι) (D : M k →₀ ℤ) (T) : rk (sections (secBasis D) F) ≤ rk (sections (secBasis (D + divOf T)) F) := by
  have i : LinearIndependent k fun b => theta T * secBasis D b := (isBasis_sec D).indep.map (f := .mulLeft k (theta T)) <| by
    rw [span_secBasis, Submodule.disjoint_def]
    refine fun f m z => by_contra fun n => ?_
    obtain ⟨u, a, b⟩ := (((isSystem_sec D).eventually_ne_zero m n).and T.eventually_cofinite_notMem).exists
    simpa [a, b] using congrFun z u
  refine (rk_mono (le_sections.2 ?_)).trans (rk_sections_le (m := 1) i (fun b => ?_) (by simp))
  · exact (eventually_sections_le _ F).mono fun u l x m => by rw [mem_scalarComap, act_evalAt_mul]; exact smul_mem _ _ (l m)
  · simpa [mul_comm] using mul_mem_sec (secBasis_mem D b) (theta_mem_sec T)

theorem le_rk_sections_twisted (l : scaled m (Sec D') ≤ images c E D) (n : ∀ᶠ u in general (M k), m u ≠ 0) :
    rk (sections (secBasis D) (twisted c E (⊥ : M k → L.Sub ι))) + finrank k (Sec D') * Nat.card ι ≤ rk (sections (secBasis D) (twisted c E (⊤ : M k → L.Sub ι))) := by
  choose s a on sum using fun j => l ⟨_, secBasis_mem D' j, rfl⟩
  choose r hr using fun j i => (Submodule.mem_span_range_iff_exists_fun k).1 ((span_secBasis D).ge (a j i))
  let f : Matrix (_ × κ × ι) (_ × ι) k := scalarMatrixOf k fun x p => ∑ j, r j p.2.1 p.1 • x (j, p.2.2)
  have ev u (x : _ → L.M) : act (evalAt _ (secBasis D) u) (act f x) = fun p => ∑ j, s j p.1 u • x (j, p.2) := by
    ext p; simp [act_evalAt, f, ← hr, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm]; exact Finset.sum_comm
  set N := sections (secBasis D) (twisted c E (⊥ : M k → L.Sub ι))
  have z : N.scalarComap f = ⊥ := le_bot_iff.1 fun x h => by
    have : ∀ᶠ u in general (M k), act (evalAt ι (secBasis D') u) x = 0 := by
      filter_upwards [n, eventually_sections_le (secBasis D) (twisted c E (⊥ : M k → L.Sub ι))] with u n l
      rw [← smul_eq_zero_iff_right n, ← act_evalAt_mul, ← show act (evalAt ι c u) (act (evalAt _ (secBasis D) u) (act f x)) = 0 from (l h).2, ev]
      simp only [LinearMap.mulLeft_apply] at sum
      ext; simp [act_evalAt, ← sum, Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm
    obtain ⟨S, l, c⟩ := (infinite_of_general this).exists_subset_card_eq (D'.degree.toNat + 1)
    exact eq_zero_of_evalAt (isBasis_sec _).indep (((isSystem_sec D').determined (S := S) (by omega)).evalAt (secBasis_mem D') fun _ m => l m)
  have e := excess_scalarMap_eq_excess_scalarComap f ⊤ N
  have l : scalarMap₂ f ⊤ ⊔ N ≤ sections (secBasis D) (twisted c E ⊤) := sup_le
    (le_sections.2 ((eventually_all.2 on).mono fun u h => scalarMap_le_iff_le_scalarComap.2 fun x _ => by
      simpa [twisted, ev, Finset.sum_fn] using fun i => sum_mem (t := .univ) fun j _ => h j (x (j, i))))
    (sections_mono (.of_forall fun _ => by simp [twisted]))
  rw [z, exc] at e; simp at e; linarith [rk_mono l]

variable {G G' G₁ G₂ : Set (M k)} (lo : Tame G (twisted c E (⊥ : M k → L.Sub ι))) (hi : Tame G' (twisted c E (⊤ : M k → L.Sub ι)))
  (flo : height (twisted c E (⊥ : M k → L.Sub ι)) ≠ ⊤) (fhi : height (twisted c E (⊤ : M k → L.Sub ι)) ≠ ⊤)
  (one : generalFibreRank (twisted c E (⊤ : M k → L.Sub ι)) = generalFibreRank (twisted c E (⊥ : M k → L.Sub ι)) + Nat.card ι)

omit [Ground k] [Uncountable k] in
private theorem large (D : M k →₀ ℤ) : Tendsto (fun a : ℤ => (D + single 0 a).degree) atTop atTop := by
  simpa using tendsto_atTop_add_const_left _ D.degree tendsto_id

include lo hi flo fhi one

theorem le_height_sub (l : scaled m W ≤ images c E D) (n : ∀ᶠ u in general (M k), m u ≠ 0) (le : W ≤ Sec D') (free : ∀ u, ∃ f ∈ W, f u ≠ 0) :
    (D'.degree - D.degree) * Nat.card ι ≤ (height (twisted c E (⊥ : M k → L.Sub ι))).toReal - (height (twisted c E (⊤ : M k → L.Sub ι))).toReal := by
  refine ge_of_tendsto ((lo.tendsto_defect_real flo (large D)).sub (hi.tendsto_defect_real fhi (large D))) ?_
  filter_upwards [eventually_gt_atTop D'.degree, (large D').eventually_gt_atTop 0] with a big pos
  have := le_rk_sections_twisted (ι := ι) (c := c) (E := E) (D := D + single 0 a) (D' := D' + single 0 a) (by
    rw [← mul_sec_eq le free (by simpa), scaled_eq_mul, ← mul_assoc, ← scaled_eq_mul]; exact le_trans (by gcongr) images_mul_le) n
  rw [← Int.cast_natCast (finrank ..), (isSystem_sec _).finrank_eq pos] at this
  simp only [defect, one, map_add, degree_single, Int.cast_add] at this ⊢; linarith

theorem height_twisted [Nonempty ι] (o : ∀ᶠ u in general (M k), Ordinary k L (E u)) (h : ∀ a, c a ∈ Sec D₁) (t : Tame G₁ F) (t' : Tame G₂ (twisted c E F))
    (f : height F ≠ ⊤) (f' : height (twisted c E F) ≠ ⊤) (r : generalFibreRank (twisted c E F) = generalFibreRank (twisted c E (⊥ : M k → L.Sub ι)) + generalFibreRank F) {d : ℝ}
    (e : (height (twisted c E (⊥ : M k → L.Sub ι))).toReal - (height (twisted c E (⊤ : M k → L.Sub ι))).toReal = d * Nat.card ι) :
    (height (twisted c E (⊥ : M k → L.Sub ι))).toReal - (height (twisted c E F)).toReal + (height F).toReal ≤ d * generalFibreRank F := by
  have (D : M k →₀ ℤ) : ∃ D' : M k →₀ ℤ, D'.degree = D.degree + ⌊d⌋ ∧
      rk (sections (secBasis D) (twisted c E F)) ≤ rk (sections (secBasis D) (twisted c E (⊥ : M k → L.Sub ι))) + rk (sections (secBasis D') F) := by
    by_cases z : images c E D = ⊥
    · exact ⟨D + single 0 ⌊d⌋, by simp, rk_sections_twisted (m := 1) o (by simp [z]) (by simp)⟩
    obtain ⟨m, D', W, n, l, free, eq⟩ := exists_free (images_le h) z
    obtain ⟨j, hj⟩ := Int.le.dest (Int.le_floor (z := D'.degree - D.degree) (a := d) |>.2 <| by
      push_cast; exact le_of_mul_le_mul_right (e ▸ le_height_sub lo hi flo fhi one eq.ge n l free) (mod_cast Nat.card_pos))
    obtain ⟨T, rfl⟩ := Infinite.exists_subset_card_eq (M k) j
    exact ⟨D' + divOf T, by simp; omega, (rk_sections_twisted o (eq.trans_le (Submodule.map_mono l)) n).trans (add_le_add le_rfl (rk_sections_le_add ..))⟩
  choose D' deg le using this
  have l : Tendsto (fun a : ℤ => (D' (0 + single 0 a)).degree) atTop atTop := by simpa only [deg] using tendsto_atTop_add_const_right _ _ (large 0)
  refine le_of_tendsto' (((lo.tendsto_defect_real flo (large 0)).sub (t'.tendsto_defect_real f' (large 0))).add (t.tendsto_defect_real f l)) fun a => ?_
  obtain ⟨u, g⟩ := t.general.exists
  simp only [defect, r, deg, Int.cast_add]
  linarith [le (0 + single 0 a), mul_le_mul_of_nonneg_right (Int.floor_le d) (t.rk_eq g ▸ rk_nonneg _)]

end GaussianFoundations.Points.Construction.Curve
