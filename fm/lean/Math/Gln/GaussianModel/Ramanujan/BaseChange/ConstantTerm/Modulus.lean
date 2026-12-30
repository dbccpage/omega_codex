import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Parabolic
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.CuspVolume

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
variable {n a b : ℕ} {E : Type} [Field E] [NumberField E]

variable (a b E) in
abbrev Levi := GA a E × GA b E

variable (a b E) in
abbrev Rad := Fin a × Fin b → Adele E

def rho (m : Levi a b E) : ℝ := (a * detPos m.2 - b * detPos m.1) / 2

@[simp] theorem rho_mul (m m' : Levi a b E) : rho (m * m') = rho m + rho m' := by simp [rho]; ring

@[simp] theorem rho_global (γ : GL (Fin a) E) (δ : GL (Fin b) E) : rho (global γ, global δ) = 0 := by simp [rho]

@[simp] theorem rho_upper (y z) : rho ((upper y, upper z) : Levi a b E) = 0 := by simp [rho]

@[fun_prop] theorem continuous_rho : Continuous (rho (a := a) (b := b) (E := E)) := by unfold rho; fun_prop

@[fun_prop] theorem measurable_rho : Measurable (rho (a := a) (b := b) (E := E)) := continuous_rho.measurable

@[fun_prop] theorem measurable_radical : Measurable (radical : Rad a b E → _) := continuous_radical.measurable

@[fun_prop] theorem measurable_levi : Measurable (levi : Levi a b E → _) := continuous_levi.measurable

instance : MeasurableMul₂ (GA n E) := ContinuousMul.measurableMul₂

theorem eq_zero_of_diagonal {f : GA n E → ℝ} (mul : ∀ g h, f (g * h) = f g + f h) (bdd : ∀ C, IsCompact C → ∃ B, ∀ g ∈ C, f g ≤ B)
    (diag : ∀ g d, g.1 = diagonal d → f g = 0) (g) : f g = 0 := by
  have one : f 1 = 0 := by simpa using mul 1 1
  have rat (γ : GL (Fin n) E) : f (global γ) = 0 := by
    refine diagonal_transvection_induction_of_det_ne_zero (fun X => ∀ γ : GL (Fin n) E, γ.1 = X → f (global γ) = 0) γ.1 γ.det_ne_zero
      (fun d _ γ e => diag _ _ ((congr(Matrix.map $e (algebraMap E (Adele E)))).trans (diagonal_map (map_zero _)))) (fun ⟨i, j, ne, c⟩ γ e => ?_) (fun A B p q r s γ e => ?_) γ rfl
    · let t : GL (Fin n) E := Volume.corner i (-1)
      have : γ * t * γ = t := by
        ext k l
        simp only [Units.val_mul, e, TransvectionStruct.toMatrix_mk, t, Volume.coe_corner]
        by_cases p : l = j <;> by_cases q : k = i <;> simp [p, q, -mul_diagonal, ne, ne.symm, diagonal_apply, @eq_comm _ j]
      simpa [mul, add_right_comm] using congr(f (global $this))
    · rw [show γ = .mkOfDetNeZero A p * .mkOfDetNeZero B q from Units.ext e, map_mul, mul, r _ rfl, s _ rfl, add_zero]
  obtain ⟨C, c, red⟩ := reduction n E
  obtain ⟨B, l⟩ := bdd C c
  have le (g) : f g ≤ 0 := not_lt.1 fun p => by
    obtain ⟨k, lt⟩ := exists_lt_nsmul p B
    obtain ⟨γ, t, -, c, m, e⟩ := red (g ^ k)
    have (k : ℕ) : f (g ^ k) = k • f g := by induction k <;> simp only [pow_zero, zero_nsmul, pow_succ, succ_nsmul, *]
    rw [← this, e, mul, mul, rat, diag _ _ (coe_torus t)] at lt
    linarith [l c m]
  linarith [le g, le g⁻¹, mul_inv_cancel g ▸ mul g g⁻¹]

theorem haarChar_eq (m : Levi a b E) : (distribHaarChar (Rad a b E) m : ℝ) = (2 * rho m).exp := by
  let f (m : Levi a b E) := Real.log (distribHaarChar (Rad a b E) m) - 2 * rho m
  have p (m : Levi a b E) : (0 : ℝ) < distribHaarChar (Rad a b E) m := distribHaarChar_pos
  have mul (m m') : f (m * m') = f m + f m' := by simp [f, Real.log_mul (p _).ne' (p _).ne']; ring
  let K : Set (Rad a b E) := Set.univ.pi fun _ => cube E 1
  have k : IsCompact K := isCompact_univ_pi fun _ => isCompact_cube
  have pos : 0 < volume.real K := by simpa [K, Measure.real, volume_pi_pi] using pow_pos (volume_cube_pos E one_pos) (a * b)
  have e (m : Levi a b E) : distribHaarChar (Rad a b E) m * volume.real K = volume.real (m • K) := by
    simp [Measure.real, ← distribHaarChar_mul]
  have bdd (C) (c : IsCompact C) : ∃ B, ∀ m ∈ C, f m ≤ B := by
    obtain ⟨B, l⟩ := c.bddBelow_image continuous_rho.continuousOn
    refine ⟨Real.log (volume.real (C • K) / volume.real K) - 2 * B, fun m h => sub_le_sub (Real.log_le_log (p m) ?_) (by linarith [l ⟨m, h, rfl⟩])⟩
    rw [le_div_iff₀ pos, e]
    exact measureReal_mono (Set.smul_set_subset_smul h) (c.smul_set k).measure_ne_top
  have diag (m : Levi a b E) (s t) (h : m.1.1 = diagonal s) (h' : m.2.1 = diagonal t) : f m = 0 := by
    lift s to Fin a → Idele E using Pi.isUnit_iff.1 (isUnit_diagonal.1 (h ▸ m.1.isUnit))
    lift t to Fin b → Idele E using Pi.isUnit_iff.1 (isUnit_diagonal.1 (h' ▸ m.2.isUnit))
    have inv : m.2⁻¹.1 = diagonal fun j => (t j)⁻¹.1 := Units.inv_eq_of_mul_eq_one_left (by simp [h'])
    have : m • K = Set.univ.pi fun q => (s q.1 / t q.2) • cube E 1 := .trans
      (Set.image_congr' fun x => funext fun q => by simp [smul_eq_flat, flat, h, inv, Units.smul_def, div_eq_mul_inv, mul_right_comm]) (Set.piMap_image_univ_pi ..)
    have : (distribHaarChar (Rad a b E) m : ℝ) = ∏ q : Fin a × Fin b, inorm (s q.1 / t q.2) := mul_right_cancel₀ pos.ne' (by
      rw [e, this]
      simp only [K, Measure.real, volume_pi_pi, volume_smul, Finset.prod_mul_distrib, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_ofReal (inorm_pos _).le])
    have d : m.1.det = ∏ i, s i := Units.ext (by simp [h])
    have d' : m.2.det = ∏ i, t i := Units.ext (by simp [h'])
    simp only [f, this, rho, detPos, pos_mk, d, d', map_prod, Real.log_prod fun _ _ => (inorm_pos _).ne']
    simp [Real.log_div (inorm_pos _).ne' (inorm_pos _).ne', Fintype.sum_prod_type, ← Finset.mul_sum]; ring
  have l : f (m.1, 1) = 0 := eq_zero_of_diagonal (f := fun g => f (g, 1)) (fun _ _ => by simp [← mul])
    (fun C c => (bdd _ (c.prod isCompact_singleton)).imp fun _ l _ h => l _ ⟨h, rfl⟩) (fun _ _ h => diag _ _ _ h diagonal_one.symm) _
  have r : f (1, m.2) = 0 := eq_zero_of_diagonal (f := fun g => f (1, g)) (fun _ _ => by simp [← mul])
    (fun C c => (bdd _ (isCompact_singleton.prod c)).imp fun _ l _ h => l _ ⟨rfl, h⟩) (fun _ _ h => diag _ _ _ diagonal_one.symm h) _
  have : f m = 0 := by simpa [l, r] using mul (m.1, 1) (1, m.2)
  rw [← sub_eq_zero.1 this, Real.exp_log (p m)]

theorem map_levi_smul (m : Levi a b E) : (volume : Measure (Rad a b E)).map (m • ·) = ENNReal.ofReal (-2 * rho m).exp • volume := by
  ext s h
  rw [Measure.map_apply (continuous_const_smul m).measurable h, Set.preimage_smul, ← distribHaarChar_mul, map_inv, neg_mul, Real.exp_neg, ← haarChar_eq,
    ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]; rfl

theorem lintegral_levi (m : Levi a b E) (f : Rad a b E → ℝ≥0∞) : ∫⁻ x, f (m • x) = .ofReal (-2 * rho m).exp * ∫⁻ x, f x := by
  rw [← (measurableEmbedding_const_smul m).lintegral_map, map_levi_smul, lintegral_smul_measure]; rfl

theorem integral_levi (m : Levi a b E) (f : Rad a b E → ℂ) : ∫ x, f (m • x) = (-2 * rho m).exp • ∫ x, f x := by
  rw [← (measurableEmbedding_const_smul m).integral_map, map_levi_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

theorem exists_inorm_le {C : Set (Adele E)} (c : IsCompact C) : ∃ B, ∀ x : Idele E, x.1 ∈ C → inorm x ≤ B := by
  refine ⟨volume.real (C * cube E 1) / volume.real (cube E 1), fun x m => (le_div_iff₀ (volume_cube_pos E one_pos)).2 ?_⟩
  refine .trans ?_ (measureReal_mono (s₁ := x • cube E 1) (Set.smul_set_subset_mul m) (c.mul isCompact_cube).measure_ne_top)
  simp [Measure.real, volume_smul, (inorm_pos x).le]

variable {ι : Type} [Fintype ι]

scoped instance instCountableForall : Countable (ι → E) := have := countable E; inferInstance

scoped instance instAddActionForallForallAdele : AddAction (ι → E) (ι → Adele E) := .compHom _ rat

scoped instance instMeasurableConstVAddForallForallAdele : MeasurableConstVAdd (ι → E) (ι → Adele E) := ⟨fun γ => measurable_const_add (rat γ)⟩

scoped instance instVAddInvariantMeasureForallForallAdeleVolume : VAddInvariantMeasure (ι → E) (ι → Adele E) volume := ⟨fun γ _ _ => measure_preimage_add _ (rat γ) _⟩

theorem fundamental_cell : IsAddFundamentalDomain (ι → E) (Set.univ.pi fun _ : ι => domain E) :=
  .mk' (MeasurableSet.univ_pi fun _ => measurableSet_domain).nullMeasurableSet existsUnique_rat

theorem tsum_lintegral_cell (f : (ι → Adele E) → ℝ≥0∞) : ∑' γ, ∫⁻ x, f (rat γ + x) ∂cell E ι = ∫⁻ x, f x := by
  rw [cell_eq]; exact (fundamental_cell.lintegral_eq_tsum'' f).symm

theorem tsum_integral_cell {f : (ι → Adele E) → ℂ} (i : Integrable f) : ∑' γ, ∫ x, f (rat γ + x) ∂cell E ι = ∫ x, f x := by
  rw [cell_eq]; exact (fundamental_cell.integral_eq_tsum'' f i).symm

end RamanujanBound.Change.Constant
