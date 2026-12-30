import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa.Coordinates
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers

noncomputable section
namespace AutomorphicGLn.Family.IwasawaMeasure
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Function
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {m : Measure (Adele k)} {H C : Set (G k n)}

theorem coe_unit (x : ℝ) (d) : (realUnit k x d).1 = ((Real.exp x : ℂ), (principal k d.1).2) := rfl

theorem unit_mul (x y : ℝ) (d d') : realUnit k x d * realUnit k y d' = realUnit k (x + y) (d * d') :=
  Units.ext (by simp [coe_unit, Real.exp_add])

theorem unit_one : realUnit k 0 1 = 1 := Units.ext (by simp [coe_unit])

theorem ord_one : ideleOrd (1 : (Adele k)ˣ) = 0 := by simpa using ideleOrd_mul (1 : (Adele k)ˣ) 1

theorem ord_inv (t : (Adele k)ˣ) : ideleOrd t⁻¹ = -ideleOrd t :=
  eq_neg_of_add_eq_zero_left (by simp [← ideleOrd_mul, ord_one])

theorem ord_zpow (t : (Adele k)ˣ) (l : ℤ) : ideleOrd (t ^ l) = l • ideleOrd t := by
  induction l with
  | zero => simp [ord_one]
  | succ l ih => rw [zpow_add_one, ideleOrd_mul, ih, add_smul, one_smul]
  | pred l ih => rw [zpow_sub_one, ideleOrd_mul, ih, sub_smul, one_smul, ord_inv, sub_eq_add_neg]

theorem ord_eq_iff {t t' : (Adele k)ˣ} {v} : ideleOrd t v = ideleOrd t' v ↔ Valued.v (t.1.2 v) = Valued.v (t'.1.2 v) := by
  rw [val_eq_ideleOrd, val_eq_ideleOrd, WithZero.exp_inj, neg_inj]

theorem exists_bounds (hC : IsCompact C) : ∃ (S : Set (Place k →₀ ℤ)) (R : ℝ), S.Finite ∧
    ∀ t, torus t ∈ C → ∀ i, ideleOrd (t i) ∈ S ∧ ‖(t i).1.1‖ ≤ R ∧ ‖(t i).1.1‖⁻¹ ≤ R := by
  classical
  obtain ⟨S, hS, -, h⟩ := exists_entries hC
  obtain ⟨q, R, hq, box⟩ := exists_box_superset hS
  let Q := realUnit k 0 ⟨q, by positivity⟩
  have key (t : (Adele k)ˣ) (ht : t.1 ∈ S) (v) : -ideleOrd Q v ≤ ideleOrd t v := by
    have : Valued.v ((Q * t).1.2 v) ≤ WithZero.exp 0 := by simpa [Q, coe_unit] using (box _ ht).1 v
    rw [val_eq_ideleOrd, WithZero.exp_le_exp, ideleOrd_mul, Finsupp.add_apply] at this
    omega
  refine ⟨.Icc (-ideleOrd Q) (ideleOrd Q), R, Set.finite_Icc _ _, fun t ht i => ?_⟩
  have := h _ ht i
  rw [← map_inv, torus_apply, torus_apply, ite_eq_left rfl, ite_eq_left rfl, Pi.inv_apply] at this
  refine ⟨⟨key _ this.1, fun v => by simpa [ord_inv] using key _ this.2 v⟩, (box _ this.1).2, ?_⟩
  rw [← norm_inv, inv_eq_of_mul_eq_one_right (congrArg Prod.fst (t i).mul_inv)]
  exact (box _ this.2).2

theorem isCoordinates_prod {Λ : Type} [CommGroup Λ] [Countable Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    (τ : ℝ → Λ → (Adele k)ˣ) (N : ℝ → Λ → ℝ) (mul : ∀ x y d d', τ x d * τ y d' = τ (x + y) (d * d'))
    (mulN : ∀ x y d d', N x d * N y d' = N (x + y) (d * d')) (one : ∀ x, τ x 1 = realUnit k x 1)
    (fst : ∀ x d, (τ x d).1.1 = Real.exp x) (inj : Injective fun d => ideleOrd (τ 0 d)) (cont : ∀ d, Continuous (N · d))
    (mem : ∀ (x : Fin n → ℝ) (d : Fin n → Λ), torus (fun i => τ (x i) (d i)) ∈ H) (sc : ∀ x d, Scales m (τ x d) (N x d))
    (dec : ∀ g ∈ H, ∃ u ∈ unipotent k n ∩ H, ∃ (x : Fin n → ℝ) (d : Fin n → Λ), ∃ κ ∈ ↑(Kmax k n) ∩ H,
      g = u * torus (fun i => τ (x i) (d i)) * κ) :
    IsCoordinates H m ((Measure.count : Measure (Fin n → Λ)).prod (volume : Measure (Fin n → ℝ)))
      (fun l i => τ (l.2 i) (l.1 i)) fun l i => N (l.2 i) (l.1 i) := by
  have e (x d) : τ x d = realUnit k x 1 * τ 0 d := by simp [← one, mul]
  have c₀ : Continuous fun x => (realUnit k x 1).1 := by simp only [coe_unit]; fun_prop
  have c₁ : Continuous fun x => realUnit k x 1 := Units.continuous_iff.2 ⟨c₀, (c₀.comp continuous_neg).congr fun x => by
    rw [inv_eq_of_mul_eq_one_right (b := realUnit k (-x) 1) (by simp [unit_mul, unit_one])]; rfl⟩
  have c₂ (d) : Continuous (τ · d) := (c₁.mul continuous_const).congr fun x => (e x d).symm
  have c₃ (d : Fin n → Λ) : Continuous fun x : Fin n → ℝ => weight fun i => N (x i) (d i) :=
    continuous_finsetProd _ fun i _ => ((cont _).comp (continuous_apply i)).zpow₀ _ fun x => .inl (sc _ _).1.ne'
  have mw : Measurable fun l : (Fin n → Λ) × (Fin n → ℝ) => weight fun i => N (l.2 i) (l.1 i) :=
    measurable_from_prod_countable_right fun d => (c₃ d).measurable
  refine ⟨measurable_from_prod_countable_right fun d =>
      (continuous_torus.comp (continuous_pi fun i => (c₂ (d i)).comp (continuous_apply i))).measurable, mw,
    fun l => mem _ _, fun l i => sc _ _, fun a => ⟨_, (measurePreserving_mul_left _ a.1).prod (measurePreserving_add_left _ a.2),
      fun l => ⟨funext fun i => (mul ..).symm, funext fun i => (mulN ..).symm⟩⟩, ?_, fun C hC => ?_, fun g hg => ?_⟩
  · rw [← Measure.measure_univ_ne_zero, ← Set.univ_prod_univ, Measure.prod_prod]
    exact mul_ne_zero (Measure.count_ne_zero ⟨1, trivial⟩) (NeZero.ne _)
  · obtain ⟨S, R, hS, h⟩ := exists_bounds hC
    have fin := Set.Finite.pi fun _ : Fin n => hS.preimage inj.injOn
    refine (lintegral_mono_set (t := ↑fin.toFinset ×ˢ .Icc (fun _ => -R) fun _ => R) fun l hl => ?_).trans_lt ?_
    · have z (x) : ideleOrd (realUnit k x 1) = 0 := (Finsupp.ext fun v => ord_eq_iff.2 (by simp [coe_unit])).trans ord_one
      have b := h _ hl
      simp only [fst, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_neg] at b
      refine ⟨fin.mem_toFinset.2 fun i _ => ?_, fun i => ?_, fun i => ?_⟩
      · have := (b i).1
        rwa [e, ideleOrd_mul, z, zero_add] at this
      · linarith [(b i).2.2, Real.add_one_le_exp (-l.2 i)]
      · linarith [(b i).2.1, Real.add_one_le_exp (l.2 i)]
    rw [setLIntegral_prod _ mw.ennreal_ofReal.aemeasurable, lintegral_finset, ENNReal.sum_lt_top]
    exact fun d _ => ENNReal.mul_lt_top (c₃ d).integrableOn_Icc.lintegral_lt_top (by simp)
  · obtain ⟨u, hu, x, d, h⟩ := dec g hg
    exact ⟨u, hu, (d, x), h⟩

theorem isOver_univ : IsOver ⊤ (.univ : Set (G k n)) := ⟨.of ⊤ isClosed_univ, by simp⟩

variable (k) in
def Divisor := Multiplicative (Place k →₀ ℤ)

instance : CommGroup (Divisor k) := inferInstanceAs (CommGroup (Multiplicative (Place k →₀ ℤ)))
instance : Countable (Divisor k) := inferInstanceAs (Countable (Place k →₀ ℤ))
instance : MeasurableSpace (Divisor k) := ⊤
instance : MeasurableSingletonClass (Divisor k) := ⟨fun _ => trivial⟩

variable (k) in
theorem exists_section : ∃ s : Divisor k →* (Adele k)ˣ, (∀ d, (s d).1.1 = 1) ∧ Bijective fun d => ideleOrd (s d) := by
  let s : (Place k →₀ ℤ) →+ Additive (Adele k)ˣ := Finsupp.liftAddHom fun v => zmultiplesHom _ (.ofMul (unif v))
  have key (d) : (s d).toMul.1.1 = 1 ∧ ideleOrd (s d).toMul = d := by
    induction d using Finsupp.induction_linear with
    | zero => simp [ord_one]
    | add a b ha hb => simp [ideleOrd_mul, ha, hb]
    | single v l =>
      have : (s (.single v l)).toMul = unif v ^ l := by simp [s]
      have e : Units.map (MonoidHom.fst _ _) (unif v ^ l) = 1 := by
        rw [map_zpow, show Units.map (MonoidHom.fst _ _) (unif v) = 1 from Units.ext (unif_fst v), one_zpow]
      rw [this]
      exact ⟨congrArg Units.val e, by simp [ord_zpow, ideleOrd_unif]⟩
  exact ⟨s.toMultiplicativeLeft, fun d => (key d).1, fun a b h => (key a).2.symm.trans (h.trans (key b).2), fun d => ⟨d, (key d).2⟩⟩

variable [IsImaginaryQuadratic k]

theorem isOver_real : IsOver (realAdeles k).toNonUnitalSubring (real k n : Set (G k n)) := by
  refine ⟨.of _ isClosed_real, fun u hu => mem_real_iff.trans ⟨fun h i j _ => h i j, fun h i j => ?_⟩⟩
  obtain l | l := lt_or_ge i j
  · exact h i j l
  · rw [hu i j l]
    by_cases e : i = j <;> simp [e]

theorem isCoordinates_real : IsCoordinates (real k n) (realMeasure k)
    ((Measure.count : Measure (Fin n → {d : ℚ // 0 < d})).prod (volume : Measure (Fin n → ℝ)))
    (fun l i => realUnit k (l.2 i) (l.1 i)) fun l i => Real.exp (l.2 i) / (l.1 i).1 := by
  refine isCoordinates_prod (realUnit k) (fun x d => Real.exp x / d.1) unit_mul
    (fun x y d d' => by simp [Real.exp_add, div_mul_div_comm]) (fun _ => rfl) (fun _ _ => rfl) (fun d d' h => ?_) (by fun_prop)
    torus_realUnit_mem_real (fun x d => ?_) fun g hg => ?_
  · refine (exists_rat_val_eq (realUnit_mem_realAdeles (k := k) 0 d)).unique (fun _ => by rw [coe_unit]) fun v => ?_
    beta_reduce at h
    have : ideleOrd (realUnit k 0 d) v = ideleOrd (realUnit k 0 d') v := by rw [h]
    rw [ord_eq_iff.1 this, coe_unit]
  · have := scales_real (realUnit_mem_realAdeles (k := k) x d)
    rwa [ideleNorm_realUnit, Real.sqrt_sq (by have := d.2; positivity)] at this
  · obtain ⟨u, hu, x, d, κ, hκ, e⟩ := iwasawa_real hg
    exact ⟨u, ⟨hu.2, hu.1⟩, x, d, κ, ⟨hκ.2, hκ.1⟩, e⟩

theorem isCoordinates_univ {s : Divisor k →* (Adele k)ˣ} (fst : ∀ d, (s d).1.1 = 1) (bij : Bijective fun d => ideleOrd (s d)) :
    IsCoordinates .univ volume ((Measure.count : Measure (Fin n → Divisor k)).prod (volume : Measure (Fin n → ℝ)))
      (fun l i => realUnit k (l.2 i) 1 * s (l.1 i)) fun l i => Real.exp (2 * l.2 i) * ideleNorm (s (l.1 i)).1 := by
  refine isCoordinates_prod (fun x d => realUnit k x 1 * s d) (fun x d => Real.exp (2 * x) * ideleNorm (s d).1)
    (fun x y d d' => by rw [mul_mul_mul_comm, unit_mul, map_mul, mul_one])
    (fun x y d d' => by rw [mul_mul_mul_comm, map_mul, Units.val_mul, ideleNorm_mul, mul_add, Real.exp_add])
    (by simp) (by simp [coe_unit, fst]) (by simpa [unit_one] using bij.1) (by fun_prop) (by simp) (fun x d => ?_) fun g _ => ?_
  · refine .mul ?_ (scales_volume _)
    simpa [ideleNorm_realUnit, ← Real.exp_nat_mul] using scales_volume (realUnit k x 1)
  · obtain ⟨u, hu, t, κ, hκ, rfl, -⟩ := iwasawa g
    choose d hd using fun i => bij.2 (ideleOrd (t i))
    obtain ⟨t', ht'⟩ : ∃ t', t' = fun i => realUnit k (Real.log ‖(t i).1.1‖) 1 * s (d i) := ⟨_, rfl⟩
    refine ⟨u, ⟨hu, trivial⟩, fun i => Real.log ‖(t i).1.1‖, d, torus (t'⁻¹ * t) * κ,
      ⟨(Kmax k n).mul_mem (torus_mem_maximalCompact_iff.2 fun i => ⟨?_, fun v => ?_⟩) hκ, trivial⟩, by simp [← ht', mul_assoc]⟩
    · have ne : 0 < ‖(t i).1.1‖ := norm_pos_iff.2 (adele_isUnit_iff.1 (t i).isUnit).1
      rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Prod.fst_mul, ← inv_eq_of_mul_eq_one_right (congrArg Prod.fst (t' i).mul_inv)]
      simp [ht', coe_unit, fst, Real.exp_log ne, ne.ne']
    · have : ideleOrd (t' i) v = ideleOrd (t i) v := hd i ▸ ord_eq_iff.2 (by simp [ht', coe_unit])
      rw [val_eq_ideleOrd]
      simp [ideleOrd_mul, ord_inv, this]

end AutomorphicGLn.Family.IwasawaMeasure
