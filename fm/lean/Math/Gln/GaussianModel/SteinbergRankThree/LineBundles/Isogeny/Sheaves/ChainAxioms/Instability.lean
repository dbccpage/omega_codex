import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Chain
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.Energy
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Chain
open GaussianFoundations Lin.Sub Filter Topology Finset
open ENNReal hiding sum_div
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {V : ι → Twist τ ν}
  (C : Chain K V) {C' : Chain K V} {Z Z' : Cls ν} {t : ℝ}

variable {C} in
theorem sum_le_of_le {G : Type} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G] (h : C ≤ C') (φ : Subsheaf K ν ι → Subsheaf K ν ι → G)
    (o : ∀ A, Algebraic V A → φ A A = 0) (s : ∀ A B, Algebraic V A → Algebraic V B → ∀ S ∈ between V A B, φ A B ≤ φ A S + φ S B) :
    ∑ i, φ (C.bot i) (C.top i) ≤ ∑ i, φ (C'.bot i) (C'.top i) := by
  let P (C : Chain K V) := Fin.partialSum fun i => φ (C.bot i) (C.top i)
  have e (C : Chain K V) : P C (.last _) = ∑ i, φ (C.bot i) (C.top i) := by simp [P, Fin.partialSum, List.take_of_length_le, List.sum_ofFn]
  have a (j k) (l : j ≤ k) : P C' j + φ (C'.U j) (C'.U k) ≤ P C' k := by
    induction k using Fin.induction with
    | zero => simp [Fin.le_zero_iff.1 l, o _ (C'.algebraic 0)]
    | succ k ih =>
      rcases l.eq_or_lt with rfl | l; · simp [o _ (C'.algebraic _)]
      rw [← Fin.le_castSucc_iff] at l
      grw [s _ _ (C'.algebraic _) (C'.algebraic _) _ ⟨C'.algebraic _, C'.mono l, C'.mono k.castSucc_le_succ⟩, ← add_assoc, ih l]
      exact (Fin.partialSum_succ ..).ge
  have b (i) : ∃ j, C'.U j = C.U i ∧ P C i ≤ P C' j := by
    induction i using Fin.induction with
    | zero => exact ⟨0, by rw [zero, zero], by simp [P]⟩
    | succ i ih =>
      obtain ⟨j, e, l⟩ := ih; obtain ⟨k, f⟩ := h ⟨i.succ, rfl⟩
      have m : C'.U (j ⊔ k) = C.U i.succ := by rw [C'.mono.map_sup, e, f, sup_eq_right]; exact C.bot_le_top i
      refine ⟨_, m, (Fin.partialSum_succ ..).trans_le (le_trans ?_ (a j _ le_sup_left))⟩
      rw [m, e]; exact add_le_add l le_rfl
  obtain ⟨j, f, l⟩ := b (.last _)
  have := a j _ j.le_last
  rw [f, C'.last, ← C.last, o _ (C.algebraic _), add_zero] at this
  simpa only [e] using l.trans this

theorem deg_slope (i Z) : (C.slope i).deg Z = (cls V (C.top i) - cls V (C.bot i)).deg Z / C.size i := by rw [slope, deg_of_smul, inv_mul_eq_div]

theorem size_mul_deg_slope (i Z) : C.size i * (C.slope i).deg Z = (cls V (C.top i) - cls V (C.bot i)).deg Z := by
  rw [deg_slope, mul_comm, size, deg_div_mul (C.bot_le_top i)]

def slopeSqIntegral (Z : Cls ν) : ℝ≥0∞ := ∑ i, energy V (C.bot i) (C.top i) Z 0

theorem slopeSqIntegral_smul (p : 0 ≤ t) : C.slopeSqIntegral (t • Z) = .ofReal (t ^ 2) * C.slopeSqIntegral Z := by
  rcases p.eq_or_lt with rfl | p; · simp [slopeSqIntegral, energy_zero (C.alg_bot _) (C.bot_le_top _)]
  simp only [slopeSqIntegral, mul_sum, ← energy_smul p, mul_zero]

theorem σ₀_sq (Z) : C.σ₀ Z ^ 2 = (C.spread Z).toReal / Fintype.card ι := Real.sq_sqrt (by positivity)

variable [Nonempty ι]

theorem mean_g (φ) : C.g.mean φ = (∑ i, C.size i * φ (C.slope i)) / Fintype.card ι := by
  rw [sum_div]; exact sum_congr rfl fun i _ => div_mul_eq_mul_div ..

theorem form_g (Z Z') : C.g.form Z Z' =
    (∑ i, (cls V (C.top i) - cls V (C.bot i)).deg Z * (cls V (C.top i) - cls V (C.bot i)).deg Z' / C.size i) / Fintype.card ι := by
  simp only [Law.form, mean_g, ← mul_assoc, size_mul_deg_slope]; simp only [deg_slope, mul_div_assoc]

theorem form_nonneg (Z) : 0 ≤ C.g.form Z Z := by
  rw [form_g]; exact div_nonneg (sum_nonneg fun i _ => div_nonneg (mul_self_nonneg _) (C.size_nonneg i)) (Nat.cast_nonneg _)

theorem σ_nonneg (Z) : 0 ≤ C.σ Z := Real.sqrt_nonneg _

theorem σ_sq (Z) : C.σ Z ^ 2 = C.σ₀ Z ^ 2 + C.g.form Z Z := Real.sq_sqrt (add_nonneg (sq_nonneg _) (C.form_nonneg Z))

variable {C} in
theorem form_mono (h : C ≤ C') (Z) : C.g.form Z Z ≤ C'.g.form Z Z := by
  rw [form_g, form_g]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine sum_le_of_le h (fun A B => (cls V B - cls V A).deg Z * (cls V B - cls V A).deg Z / (rk B - rk A)) (by simp) fun A B _ _ S s => ?_
  have e : (cls V B - cls V A).deg Z = (cls V S - cls V A).deg Z + (cls V B - cls V S).deg Z := by simp [deg_of_sub]
  have a := deg_div_mul (V := V) s.2.1 Z; have b := deg_div_mul (V := V) s.2.2 Z; have c := deg_div_mul (V := V) (s.2.1.trans s.2.2) Z
  simp only [mul_div_assoc]
  generalize (cls V S - cls V A).deg Z / _ = x at *; generalize (cls V B - cls V S).deg Z / _ = y at *; generalize (cls V B - cls V A).deg Z / _ = w at *
  linear_combination mul_nonneg (sq_nonneg (x - w)) (sub_nonneg.2 (rk_mono s.2.1)) + mul_nonneg (sq_nonneg (y - w)) (sub_nonneg.2 (rk_mono s.2.2)) +
    (x - 2 * w) * a + (y - 2 * w) * b + w * c + 2 * w * e

variable [Complete K]

theorem slopeSqIntegral_eq (z : Z.Nonneg) : C.slopeSqIntegral Z = C.spread Z + .ofReal (Fintype.card ι * C.g.form Z Z) := by
  rw [form_g, mul_div_cancel₀ _ (by simp), ofReal_sum_of_nonneg fun i _ => div_nonneg (mul_self_nonneg _) (C.size_nonneg i)]
  simp [slopeSqIntegral, energy_eq (C.alg_bot _) (C.alg_top _) (C.bot_le_top _) z, sum_add_distrib, spread, size, sq]

theorem instability_eq_of_spread_ne_top (z : Z.Nonneg) (n : C.spread Z ≠ ⊤) : C.slopeSqIntegral Z = .ofReal (Fintype.card ι * C.σ Z ^ 2) := by
  rw [C.slopeSqIntegral_eq z, σ_sq, σ₀_sq, mul_add, mul_div_cancel₀ _ (by simp), ofReal_add toReal_nonneg (mul_nonneg (by simp) (C.form_nonneg Z)), ofReal_toReal n]

theorem spread_ne_top_and_sigma_sq_le (z : Z.Nonneg) (p : 0 ≤ t) (h : C.slopeSqIntegral Z ≤ .ofReal (Fintype.card ι * t)) : C.spread Z ≠ ⊤ ∧ C.σ Z ^ 2 ≤ t := by
  have n : C.spread Z ≠ ⊤ := ne_top_of_le_ne_top ofReal_ne_top (le_self_add.trans (C.slopeSqIntegral_eq z ▸ h))
  rw [C.instability_eq_of_spread_ne_top z n, ofReal_le_ofReal_iff (by positivity)] at h
  exact ⟨n, le_of_mul_le_mul_left h (by positivity)⟩

theorem σ_smul (z : Z.Nonneg) (n : C.spread Z ≠ ⊤) (p : 0 ≤ t) : C.spread (t • Z) ≠ ⊤ ∧ C.σ (t • Z) ≤ t * C.σ Z := by
  refine (C.spread_ne_top_and_sigma_sq_le (z.smul p) (sq_nonneg _) ?_).imp_right fun h => le_of_sq_le_sq h (mul_nonneg p (C.σ_nonneg Z))
  rw [C.slopeSqIntegral_smul p, C.instability_eq_of_spread_ne_top z n, ← ofReal_mul (sq_nonneg t), mul_left_comm, mul_pow]

theorem σ_add (z : Z.Nonneg) (z' : Z'.Nonneg) (n : C.spread Z ≠ ⊤) (n' : C.spread Z' ≠ ⊤) : C.σ (Z + Z') ≤ C.σ Z + C.σ Z' := by
  refine le_add_of_forall_lt fun x h y k => ?_
  have u := C.σ_nonneg Z; have u' := C.σ_nonneg Z'; have p := u.trans_lt h; have q := u'.trans_lt k
  refine le_of_sq_le_sq (C.spread_ne_top_and_sigma_sq_le (z.add z') (sq_nonneg _) ?_).2 (by positivity)
  have a : 0 < x / (x + y) := by positivity
  have b : 0 < y / (x + y) := by positivity
  have := sum_le_sum (s := univ) fun i _ => energy_convex (v := 0) (C.alg_bot i) (C.bot_le_top i) (z.smul (inv_pos.2 a).le) (z'.smul (inv_pos.2 b).le) a.le b.le
    (by field_simp)
  rw [smul_inv_smul₀ a.ne', smul_inv_smul₀ b.ne', sum_add_distrib, ← mul_sum, ← mul_sum, ← slopeSqIntegral, ← slopeSqIntegral, ← slopeSqIntegral] at this
  simp (disch := positivity) only [C.slopeSqIntegral_smul, C.instability_eq_of_spread_ne_top z n, C.instability_eq_of_spread_ne_top z' n', ← ofReal_mul, ← ofReal_add] at this
  refine this.trans (ofReal_le_ofReal ?_)
  grw [h.lt, k.lt]; exact le_of_eq (by field_simp)

variable {C} in
omit [Nonempty ι] in
theorem slopeSqIntegral_mono (h : C ≤ C') (z : Z.Nonneg) : C.slopeSqIntegral Z ≤ C'.slopeSqIntegral Z :=
  sum_le_of_le h (energy V · · Z 0) (fun _ a => energy_self a ..) fun _ _ a b _ s => energy_split a b s z 0

variable {C} in
theorem spread_ne_top_and_sigma_le_sigma (z : Z.Nonneg) (n : C'.spread Z ≠ ⊤) (h : C.slopeSqIntegral Z ≤ C'.slopeSqIntegral Z) : C.spread Z ≠ ⊤ ∧ C.σ Z ≤ C'.σ Z :=
  (C.spread_ne_top_and_sigma_sq_le z (sq_nonneg _) (h.trans_eq (C'.instability_eq_of_spread_ne_top z n))).imp_right fun h => le_of_sq_le_sq h (C'.σ_nonneg Z)

theorem σ_sq_le_of_near (z : Z.Nonneg) (z' : Z'.Nonneg) {b : ℝ → ℝ} (c : Continuous b)
    (h : ∀ t ∈ Set.Ioo 0 1, C.spread (Z + t • Z') ≠ ⊤ ∧ C.σ (Z + t • Z') ^ 2 ≤ b t) : C.spread Z ≠ ⊤ ∧ C.σ Z ^ 2 ≤ b 0 := by
  have w (t : ℝ) := z.add (z'.smul (abs_nonneg t))
  have l : LowerSemicontinuous fun t : ℝ => C.slopeSqIntegral (Z + |t| • Z') :=
    lowerSemicontinuous_sum fun i _ => semicontinuous_energy (C.alg_bot i) (C.bot_le_top i) (by fun_prop) w 0
  have := closure_minimal (s := .Ioo 0 1) (t := {t | 0 ≤ b t ∧ C.slopeSqIntegral (Z + |t| • Z') ≤ .ofReal (Fintype.card ι * b t)})
    (fun t m => ⟨(sq_nonneg _).trans (h t m).2, by grw [abs_of_pos m.1, C.instability_eq_of_spread_ne_top (z.add (z'.smul m.1.le)) (h t m).1, (h t m).2]⟩)
    ((isClosed_le continuous_const c).inter (l.isClosed_epigraph.preimage (continuous_id.prodMk (continuous_ofReal.comp (c.const_mul _)))))
    (show 0 ∈ _ by simp)
  exact C.spread_ne_top_and_sigma_sq_le z this.1 (by simpa using this.2)
