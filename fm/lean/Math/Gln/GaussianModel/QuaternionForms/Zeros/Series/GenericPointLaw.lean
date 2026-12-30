import Gln.GaussianModel.QuaternionForms.Zeros.Series.Fibre

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Products SeriesFamily
open scoped ENNReal NNReal

variable {E R ι κ : Type} [VField E] [NRing R] [Fintype ι] [Countable κ]

theorem SeriesFamily.NearOn.of_conj {c ε r r' : ℝ} {e a w : E} (b : Within r r' w) (i : e * e = e) (n : 0 ≤ v e) (k : Commute e a) (u : IsUnit a)
    (low : (c - ε : ℝ) ≤ v (e * a)) (high : (-c - ε : ℝ) ≤ v (e * Ring.inverse a)) :
    NearOn c ε (Ring.inverse w * e * w) (Ring.inverse w * a * w) := by
  obtain ⟨⟨w, rfl⟩, p, q⟩ := b
  obtain ⟨a, rfl⟩ := u
  simp only [Ring.inverse_unit] at *
  have g {a : E} {s : ℝ} (k : Commute e a) (l : s ≤ v (e * a)) : Grows s (↑w⁻¹ * e * w) (↑w⁻¹ * a * w) := ⟨r' - r, fun m => by
    have t : e * a ^ m = e * (e * a) ^ m := by rw [k.mul_pow, ← mul_assoc, ← pow_succ', IsIdempotentElem.pow_succ_eq _ i]
    rw [Units.conj_pow', show ↑w⁻¹ * e * w * (↑w⁻¹ * a ^ m * w) = ↑w⁻¹ * (e * a ^ m) * (w : E) by simp [mul_assoc], t]
    exact le_v_mul_of_le (le_v_mul q ((le_v_pow l m).trans (v_le_mul_left n _))) p (by linarith)⟩
  refine ⟨by simp [Commute, SemiconjBy, mul_assoc, k.left_comm], (w⁻¹ * a * w).isUnit, g k low, ?_⟩
  rw [← Units.val_mul, ← Units.val_mul, Ring.inverse_unit]
  simpa [mul_assoc] using g k.units_inv_right high

variable [VComplete E]

namespace Products

theorem le_of_multiples {r s C : ℝ} (h : ∀ n : ℕ, n * r ≤ n * s + C) : r ≤ s := le_of_not_gt fun l => by
  obtain ⟨n, k⟩ := exists_lt_nsmul (sub_pos.2 l) C
  simp only [nsmul_eq_mul] at k; linarith [h n]

theorem proj_near {ρ : Act Free (𝒪 E)} [ρ.Unital] {c ε : ℝ} {e : E} (idem : e * e = e) (h : NearOn c ε e (ρ .gen)) :
    ρ.proj {x | x.len .gen ∈ Icc (.ofReal (c - ε)) (.ofReal (c + ε))} * e = e := by
  have comm (p : Free) : Commute e (ρ p) := by
    obtain ⟨p, rfl⟩ := Free.of.surjective p
    induction p using Polynomial.induction_on' with
    | add p q a b => simpa using a.add_right b
    | monomial n m =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Act.coe_toRingHom, ← 𝒪.incl_apply]
      simp only [map_mul, map_pow, eq_intCast, map_intCast]
      exact (Int.commute_cast ..).mul_right (h.commute.pow_right n)
  obtain ⟨q, int, i, qe, ⟨d, eq⟩, -⟩ := exists_idem_image e
  have keep {a} (k : Commute e a) : q * (a * q) = a * q := by
    rw [show a * q = e * (a * d) by rw [eq, k.left_comm], ← mul_assoc, qe]
  replace eq : e * q = q := by rw [eq, ← mul_assoc, idem]
  lift q to 𝒪 E using int
  let τ : Act Free (𝒪 E) := .of (ρ, q) (ρ · * q) (by simp [add_mul]) (fun a b => by ext; simp [mul_assoc, keep (comm b)]) fun g k a => by
    simp only [Prod.smul_mk, Prod.mk.injEq, Act.smul_eq_iff] at k; rw [k.1, smul_mul', k.2]
  have maps : τ.gen.Maps ρ.gen q := .of () (by simp) fun a _ => by simp [τ, keep (comm a)]
  have pow n : (τ (.gen ^ n) : E) = (ρ .gen : E) ^ n * q := by simp [τ, show ρ (.gen ^ n) = _ from map_pow ρ.toRingHom _ n]
  have bound {a} (k : Commute e a) : v (e * a) ≤ v (a * q) := by simpa only [k.eq, mul_assoc, eq] using v_le_mul_right q.v_nonneg (e * a)
  have mv : MeasurableSet {x : Pt Free | x.len .gen ∈ Icc (.ofReal (c - ε)) (.ofReal (c + ε))} := Pt.measurable_len Free.gen measurableSet_Icc
  rw [← qe, ← mul_assoc, ((ρ.isProj_proj mv).2 τ q maps).1]
  refine mem_ae_iff.1 (mem_of_superset Measure.support_mem_ae_of_regular fun x m => ?_)
  obtain ⟨C, low⟩ := h.low
  obtain ⟨D, high⟩ := h.high
  obtain ⟨a, ea⟩ := h.unit
  have inv n : Commute e (↑a⁻¹ ^ n) := (ea ▸ h.commute).units_inv_right.pow_right n
  rw [← ea, Ring.inverse_unit] at high
  have w (n : ℕ) : Within (n * (c - ε) - C) (n * max (c + ε) 0 + |D|) (x .gen ^ n) := by
    have p : Free.gen ^ n ⫫ τ := .of_fixed (by simp)
    have l := mul_le_mul_of_nonneg_left (le_max_left (c + ε) 0) n.cast_nonneg
    rw [← 𝒪.coe_pow, ← map_pow]
    refine within_iff_rks.2 ⟨((low n).trans (bound (h.commute.pow_right n))).trans (pow n ▸ Act.v_le_of_support m p),
      Act.rks_of_support m p ((within_of_mul_eq_one (s := 0) (b := ↑a⁻¹ ^ n * q + (1 - q : 𝒪 E).val) ?_ (𝒪.v_nonneg _) (le_v_add
        (le_v_of_le ((high n).trans (bound (inv n))) (by linarith [le_abs_self D]))
        (le_v_of_le (s := 0) (𝒪.v_nonneg _) (neg_nonpos.2 (by positivity))))).rks_eq_one le_rfl)⟩
    have : (a : E) ^ n * (↑a⁻¹ ^ n * q) = q := by rw [← mul_assoc, pow_mul_pow_eq_one n a.mul_inv, one_mul]
    rw [Act.pad, 𝒪.coe_add, pow, ← ea]
    simp only [τ, Act.coe_of, Act.map_one, 𝒪.coe_sub, 𝒪.coe_one, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, keep (inv n), i, this, one_mul, mul_one]
    abel
  obtain z | ⟨s, k, -, l⟩ := scalar_cases (fixed_at (a := Free.gen) (by simp) x)
  · simpa [z] using (w 1).unit
  change x.len _ ∈ Icc _ _
  rw [← Pt.len_hom, l]
  exact ⟨ENNReal.ofReal_le_ofReal (le_of_multiples fun n => sub_le_iff_le_add.1 (EReal.coe_le_coe_iff.1 ((w n).le.trans (k.pow n).v_le))),
    ENNReal.ofReal_le_ofReal_iff'.2 (le_max_iff.1 (le_of_multiples fun n => EReal.coe_le_coe_iff.1 ((k.pow n).le.trans (w n).v_le)))⟩

theorem map_of_eigenLaw {ρ : Act R (𝒪 E)} [ρ.Unital] {t : κ → R} (fix : ∀ k (g : 𝔖), g • t k = t k) {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {ψ : κ → Y → ℝ} (m : ∀ k, AEMeasurable (ψ k) ν) (law : EigenLaw (fun k => (ρ (t k) : E)) ν ψ) :
    ρ.measure.map (fun x k => x.len (t k)) = ν.map fun y k => ENNReal.ofReal (ψ k y) := by
  classical
  have mt : Measurable fun (x : Pt R) k => x.len (t k) := by fun_prop
  have mψ : AEMeasurable (fun y k => ENNReal.ofReal (ψ k y)) ν := by fun_prop
  have key {O : Set (κ → ℝ≥0∞)} (o : IsOpen O) (S : Finset κ) {ε : ℝ} (p : 0 < ε) :
      ν {y | ∀ w : κ → ℝ≥0∞, (∀ k ∈ S, w k ∈ Icc (.ofReal (ψ k y - ε)) (.ofReal (ψ k y + ε))) → w ∈ O} ≤ ρ.measure ((fun x k => x.len (t k)) ⁻¹' O) := by
    obtain ⟨J, _, V, e, mv, dis, orth, h⟩ := law S _ (half_pos p)
    choose! mass c near ae using h
    have mo := mt o.measurableSet
    have sum (T : Finset J) : ν (⋃ j ∈ T, V j) = .ofReal ‖∑ j ∈ T, e j‖ := by
      rw [Valued.Residue.rank_sum orth.1, ← ofReal_measureReal (measure_ne_top ν _),
        measureReal_biUnion_finset (dis.set_pairwise _) (fun j _ => mv j) fun _ _ => measure_ne_top _ _]
      simp only [mass]
    let box j (S : Finset κ) := ⋂ k ∈ S, {x : Pt R | x.len (t k) ∈ Icc (.ofReal (c j k - ε / 2)) (.ofReal (c j k + ε / 2))}
    have mb j S : MeasurableSet (box j S) := S.measurableSet_biInter fun _ _ => Pt.measurable_len _ measurableSet_Icc
    have fixes j T (l : T ⊆ S) : ρ.proj (box j T) * e j = e j := by
      induction T using Finset.induction with
      | empty => simp [box]
      | insert k T _ ih =>
        obtain ⟨i, l⟩ := Finset.insert_subset_iff.1 l
        have := proj_near (ρ := ρ.comp (Free.lift _ (fix k)).toAct) (orth.idem j) (by simpa using near j k i)
        rw [Act.proj_comap (z := ()) (τ := ρ) (φ := Free.lift _ (fix k)) (fun _ _ => rfl) (by exact Pt.measurable_len _ measurableSet_Icc)] at this
        rw [show box j (insert k T) = _ ∩ box j T from Finset.set_biInter_insert .., ← Act.proj_mul (by exact Pt.measurable_len _ measurableSet_Icc) (mb j T),
          mul_assoc, ih l]
        simpa using this
    let T := Finset.univ.filter fun j => box j S ⊆ (fun x k => x.len (t k)) ⁻¹' O
    refine (measure_mono_ae (t := ⋃ j ∈ T, V j) ?_).trans ?_
    · filter_upwards [(mem_ae_iff_prob_eq_one (Finset.univ.measurableSet_biUnion fun j _ => mv j)).2 (by rw [sum, orth.complete]; simp),
        ae_all_iff.2 fun j => S.eventually_all.2 (ae j)] with y i a hy
      obtain ⟨j, -, i⟩ := mem_iUnion₂.1 i
      refine mem_biUnion (x := j) (Finset.mem_filter.2 ⟨by simp, fun x b => hy _ fun k s => ?_⟩) i
      obtain ⟨_, _⟩ := abs_le.1 (a j k s i)
      exact Icc_subset_Icc (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal (by linarith)) (mem_iInter₂.1 b k s)
    · have : ρ.proj ((fun x k => x.len (t k)) ⁻¹' O) * ∑ j ∈ T, e j = ∑ j ∈ T, e j := (T.mul_sum ..).trans <| Finset.sum_congr rfl fun j i => by
        rw [← fixes j S le_rfl, ← mul_assoc, Act.proj_mul mo (mb ..), inter_eq_right.2 (Finset.mem_filter.1 i).2]
      rw [sum, ← ofReal_measureReal, ← Act.rank_proj mo, ← this]
      exact ENNReal.ofReal_le_ofReal (rank_mul_le_left ..)
  refine (Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff'.2 fun A => ?_) (by
    simp [Measure.map_apply mt, Measure.map_apply_of_aemeasurable mψ])).symm
  rw [A.measure_eq_iInf_isOpen (ρ.measure.map _)]
  refine le_iInf₂ fun O l => le_iInf fun o => (measure_mono l).trans ?_
  rw [Measure.map_apply mt o.measurableSet, Measure.map_apply_of_aemeasurable mψ o.measurableSet]
  refine le_trans ?_ (iSup_le fun i : Finset κ × ℕ => key o i.1 (Nat.one_div_pos_of_nat (n := i.2)))
  rw [← Monotone.measure_iUnion (by
    exact fun i j l y h w k => h w fun n s => Icc_subset_Icc (by gcongr; exact l.2) (by gcongr; exact l.2) (k n (l.1 s)))]
  refine measure_mono fun y i => ?_
  obtain ⟨S, U, h, sub⟩ := isOpen_pi_iff.1 o _ i
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n, k⟩ := (S.eventually_all.2 fun k s => ((ENNReal.tendsto_ofReal (by simpa only [sub_zero] using z.const_sub (ψ k y))).Icc
    (ENNReal.tendsto_ofReal (by simpa only [add_zero] using z.const_add (ψ k y)))).eventually
      (eventually_smallSets_subset.2 ((h k s).1.mem_nhds (h k s).2))).exists
  exact mem_iUnion.2 ⟨(S, n), fun w m => sub fun j s => k j s (m j s)⟩

end Products

theorem SeriesFamily.map_gauss (F : SeriesFamily (𝒪 E) ι κ) {s : ι → ℝ≥0} {Λ : ι → Set (Scalar E)} (p : ∀ i, 0 < s i) (h : ∀ i, IsCircle (s i) (Λ i))
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {ψ : κ → Y → ℝ} (m : ∀ k, AEMeasurable (ψ k) ν)
    (law : ∀ z : ι → Scalar E, (∀ i, z i ∈ Λ i) → EigenLaw (fun k => (evalAt z (F k) : E)) ν ψ) :
    (F.variety.gauss (.ground E) s).map (fun x k => F.coord k x) = ν.map fun y k => ENNReal.ofReal (ψ k y) := by
  have c : Continuous fun x k => F.coord k x := by fun_prop
  obtain ⟨D, count, dense⟩ := TopologicalSpace.exists_countable_dense C(κ → ℝ≥0∞, ℝ)
  obtain ⟨z, i, e⟩ := F.exists_fibre p h (count.image fun u x => u fun k => F.coord k x) (forall_mem_image.2 fun u _ => u.continuous.comp c)
  have : (F.fibre z).Unital := by unfold fibre; infer_instance
  refine .trans ?_ (map_of_eigenLaw (ρ := F.fibre z) (t := F.fn) (by simp) m (by simpa [fibre] using law z i))
  have cont (μ : Measure (κ → ℝ≥0∞)) [IsFiniteMeasure μ] : Continuous fun u : C(κ → ℝ≥0∞, ℝ) => ∫ x, u x ∂μ :=
    (continuous_integral.comp (ContinuousMap.toLp 1 μ ℝ).continuous).congr fun u => integral_congr_ae (u.coeFn_toLp μ)
  have := (cont ((F.variety.gauss (.ground E) s).map fun x k => F.coord k x)).ext_on dense (cont ((F.fibre z).measure.map fun x k => F.coord k x))
    fun u d => by simpa only [integral_map c.aemeasurable u.continuous.aestronglyMeasurable] using e _ ⟨u, d, rfl⟩
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun u => congrFun this u.toContinuousMap

end QuaternionForms
