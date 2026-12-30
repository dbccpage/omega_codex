import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Defs

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

variable (k) in
abbrev RealAdelicMatrix (s r : ℕ) := Fin s → Fin r → realAdeles k

def toMat (x : RealAdelicMatrix k s r) : Matrix (Fin s) (Fin r) (Adele k) := .of fun i j => (x i j).1

@[fun_prop] theorem continuous_toMat : Continuous (toMat : RealAdelicMatrix k s r → _) :=
  continuous_matrix fun i j => by simp only [toMat, of_apply]; fun_prop

instance : (volume : Measure (Fin r → realAdeles k)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _

instance : (volume : Measure (RealAdelicMatrix k s r)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _

variable (k) in
def ofRat (a : ℚ) : realAdeles k := ⟨principal k a, ratCast_mem_realAdeles a⟩

variable (k) in
def ball (X : ℝ) : Set (realAdeles k) := {x | Small X x.1}

variable (k) in
def cell : Set (realAdeles k) := {x | IsInt x.1 ∧ x.1.1.re ∈ Set.Ico (0 : ℝ) 1}

theorem isCompact_ball (X : ℝ) : IsCompact (ball k X) :=
  isClosed_realAdeles.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_box X)

theorem measurableSet_cell : MeasurableSet (cell k) :=
  (isClopen_isInt.1.preimage continuous_subtype_val).measurableSet.inter
    ((by fun_prop : Continuous fun x : realAdeles k => x.1.1.re).measurable measurableSet_Ico)

theorem norm_fst (x : realAdeles k) : ‖x.1.1‖ = |x.1.1.re| :=
  (Complex.abs_re_eq_norm.2 (mem_realAdeles_iff.1 x.2).1).symm

theorem cell_subset : cell k ⊆ ball k 1 := fun x h => ⟨h.1, by rw [norm_fst, abs_of_nonneg h.2.1]; exact h.2.2.le⟩

theorem existsUnique_cell (x : realAdeles k) : ∃! a : ℚ, x - ofRat k a ∈ cell k := by
  convert existsUnique_rat x.2 using 2 with a
  refine and_congr Iff.rfl ?_
  change (x.1.1 - (principal k a).1).re ∈ _ ↔ _
  rw [principal_fst, map_ratCast, Complex.sub_re, Complex.ratCast_re]

theorem volume_ball_le {X : ℝ} (hX : 2 ≤ X) : volume (ball k X) ≤ 4 * .ofReal X * volume (ball k 1) := by
  have sub : ball k X ⊆ ⋃ j ∈ Finset.Icc (-⌈X⌉₊ : ℤ) ⌈X⌉₊, (· + -(j : realAdeles k)) ⁻¹' ball k 1 := by
    intro x hx
    have h := abs_le.1 ((norm_fst x).ge.trans (hx.2.trans (Nat.le_ceil X)))
    refine Set.mem_iUnion₂.2 ⟨⌊x.1.1.re⌋, Finset.mem_Icc.2 ⟨Int.le_floor.2 (by simpa using h.1), ?_⟩, cell_subset ⟨?_, ?_⟩⟩
    · exact_mod_cast (Int.floor_le _).trans h.2
    · simpa using hx.1.add (isInt_intCast ⌊x.1.1.re⌋).neg
    · simpa [← sub_eq_add_neg] using Int.fract_lt_one x.1.1.re
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [measure_preimage_add_right, Finset.sum_const, nsmul_eq_mul]
  gcongr
  have : (Finset.Icc (-⌈X⌉₊ : ℤ) ⌈X⌉₊).card = 2 * ⌈X⌉₊ + 1 := by rw [Int.card_Icc]; omega
  rw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Nat.ceil_lt_add_one (by linarith : 0 ≤ X)
  push_cast; linarith

variable (k m r) in
def strip : Set (RealAdelicMatrix k (m + 1) r) := {x | ∀ (i : Fin m) j, x i.castSucc j ∈ cell k}

variable (k) in
def pad (y : Fin m → Fin r → ℚ) : RealAdelicMatrix k (m + 1) r := Fin.snoc (fun i j => ofRat k (y i j)) 0

theorem measurableSet_strip : MeasurableSet (strip k r m) := by
  simp only [strip, Set.ofPred_forall]
  exact .iInter fun i => .iInter fun j => (by fun_prop : Measurable fun x : RealAdelicMatrix k (m + 1) r => x i.castSucc j) measurableSet_cell

theorem lintegral_strip {F : RealAdelicMatrix k (m + 1) r → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in strip k r m, ∑' y, F (x + pad k y) = ∫⁻ x, F x := by
  have h (y : Fin m → Fin r → ℚ) : ∫⁻ x in strip k r m, F (x + pad k y) = ∫⁻ x in (· - pad k y) ⁻¹' strip k r m, F x := by
    rw [← (measurePreserving_sub_right volume (pad k y)).setLIntegral_comp_preimage measurableSet_strip
      (f := fun x => F (x + pad k y)) (by fun_prop)]
    simp
  have mem (x : RealAdelicMatrix k (m + 1) r) (y) : x ∈ (· - pad k y) ⁻¹' strip k r m ↔ ∀ (i : Fin m) j, x i.castSucc j - ofRat k (y i j) ∈ cell k := by
    simp [strip, pad]
  rw [lintegral_tsum fun y => by fun_prop]
  simp only [h]
  rw [← lintegral_iUnion (fun y => measurable_sub_const _ measurableSet_strip), Set.iUnion_eq_univ_iff.2, Measure.restrict_univ]
  · exact fun x => ⟨fun i j => (existsUnique_cell (x i.castSucc j)).choose,
      (mem _ _).2 fun i j => (existsUnique_cell (x i.castSucc j)).choose_spec.1⟩
  · exact fun y y' ne => Set.disjoint_left.2 fun x h h' => ne (funext₂ fun i j =>
      (existsUnique_cell _).unique ((mem _ _).1 h i j) ((mem _ _).1 h' i j))

variable [IsImaginaryQuadratic k]

theorem map_rows (h : GL (Fin r) (realAdeles k)) : volume.map (fun (x : RealAdelicMatrix k s r) i => x i ᵥ* h.1) =
    ENNReal.ofReal (√(ideleNorm h.1.det.1))⁻¹ ^ s • volume := by
  have mh : Measurable fun x : Fin r → realAdeles k => x ᵥ* h.1 := (continuous_id.matrix_vecMul continuous_const).measurable
  have hm := map_vecMul_volume_real h
  have pos : 0 < ideleNorm h.1.det.1 := ideleNorm_pos (Units.map (realAdeles k).subtype.toMonoidHom h.det)
  generalize hc : ENNReal.ofReal (√(ideleNorm h.1.det.1))⁻¹ = c at hm
  have c0 : c ^ s ≠ 0 := pow_ne_zero _ (by simpa [← hc] using pos)
  have c1 : c ^ s ≠ ⊤ := ENNReal.pow_ne_top (hc ▸ ENNReal.ofReal_ne_top)
  have : (volume : Measure (RealAdelicMatrix k s r)) = (c ^ s)⁻¹ • volume.map (fun (x : RealAdelicMatrix k s r) i => x i ᵥ* h.1) := by
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.smul_apply, Measure.map_apply (measurable_pi_iff.2 fun i => by exact mh.comp (measurable_pi_apply i)) (.univ_pi ht),
      show (fun (x : RealAdelicMatrix k s r) i => x i ᵥ* h.1) ⁻¹' Set.univ.pi t = Set.univ.pi fun i => (· ᵥ* h.1) ⁻¹' t i from rfl, volume_pi_pi]
    simp only [← Measure.map_apply mh (ht _), hm, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc, ENNReal.inv_mul_cancel c0 c1, one_mul]
  conv_rhs => rw [this, smul_smul, ENNReal.mul_inv_cancel c0 c1, one_smul]

theorem map_columns (g : GL (Fin s) (realAdeles k)) (hg : ideleNorm g.1.det.1 = 1) :
    MeasurePreserving (fun (x : RealAdelicMatrix k s r) i j => ∑ l, g i l * x l j) := by
  let w : RealAdelicMatrix k r s ≃+ RealAdelicMatrix k s r := ⟨Equiv.piComm _, fun _ _ => rfl⟩
  have cw : Continuous w := by change Continuous fun (x : RealAdelicMatrix k r s) i j => x j i; fun_prop
  have : (volume.map w).IsAddHaarMeasure := w.isAddHaarMeasure_map _ cw
    (by change Continuous fun (x : RealAdelicMatrix k s r) i j => x j i; fun_prop)
  have mg : Measurable fun (x : RealAdelicMatrix k s r) i j => ∑ l, g i l * x l j := by fun_prop
  let t : GL (Fin s) (realAdeles k) := GeneralLinearGroup.mk'' g.1ᵀ (by simp)
  have ht : t.1 = g.1ᵀ := rfl
  have h := map_rows (s := r) t
  simp only [ht, det_transpose, hg, Real.sqrt_one, inv_one, ENNReal.ofReal_one, one_pow, one_smul] at h
  refine ⟨mg, ?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul volume (volume.map w), Measure.map_smul _ mg.aemeasurable]
  congr 1
  conv_rhs => rw [← h]
  rw [Measure.map_map mg cw.measurable, Measure.map_map cw.measurable
    (continuous_pi fun i => (continuous_apply i).matrix_vecMul continuous_const).measurable]
  congr 1
  funext x i j
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [IsImaginaryQuadratic k] in
theorem absDet_map (h : GL (Fin r) (realAdeles k)) :
    absDet (GeneralLinearGroup.map (realAdeles k).subtype h) = ideleNorm h.1.det.1 :=
  congrArg ideleNorm ((realAdeles k).subtype.map_det h.1).symm

theorem lintegral_mul_mul {h : G k r} (hh : h ∈ real k r) {g : G k s} (hg : g ∈ real k s) (one : absDet g = 1)
    {F : Matrix (Fin s) (Fin r) (Adele k) → ℝ≥0∞} (hF : Measurable fun x => F (toMat x)) :
    ENNReal.ofReal (√(absDet h) ^ s) * ∫⁻ x : RealAdelicMatrix k s r, F (g.1 * toMat x * h.1) = ∫⁻ x, F (toMat x) := by
  have pos := Real.sqrt_pos.2 (absDet_pos h)
  obtain ⟨h, rfl⟩ := hh
  obtain ⟨g, rfl⟩ := hg
  rw [absDet_map] at one pos ⊢
  have mh : Measurable fun (x : RealAdelicMatrix k s r) i => x i ᵥ* h.1 :=
    (continuous_pi fun i => (continuous_apply i).matrix_vecMul continuous_const).measurable
  have := ((map_columns (r := r) g one).lintegral_comp (hF.comp mh)).trans (lintegral_map hF mh).symm
  rw [map_rows, lintegral_smul_measure] at this
  convert congrArg (ENNReal.ofReal (√(ideleNorm h.1.det.1) ^ s) * ·) this using 1
  · refine congrArg _ (lintegral_congr fun x => congrArg F ?_)
    refine Matrix.ext fun i j => ?_
    simp [toMat, mul_apply, vecMul, dotProduct]
  · rw [smul_eq_mul, ← mul_assoc, ENNReal.ofReal_pow pos.le, ← mul_pow, ← ENNReal.ofReal_mul pos.le, mul_inv_cancel₀ pos.ne']
    simp

theorem volume_strip_le {h : G k r} (hh : h ∈ real k r) (X : ℝ) :
    volume ({x | ∀ j, Small X ((toMat x * h.1) (Fin.last m) j)} ∩ strip k r m) ≤
      (volume (ball k 1) ^ r) ^ m * (.ofReal (√(absDet h))⁻¹ * volume (ball k X) ^ r) := by
  obtain ⟨h, rfl⟩ := hh
  have mh : Measurable fun x : Fin r → realAdeles k => x ᵥ* h.1 := (continuous_id.matrix_vecMul continuous_const).measurable
  refine (measure_mono (t := Set.univ.pi (Fin.snoc (α := fun _ => Set (Fin r → realAdeles k))
    (fun _ => Set.univ.pi fun _ => ball k 1) ((· ᵥ* h.1) ⁻¹' Set.univ.pi fun _ => ball k X))) ?_).trans_eq ?_
  · rintro x ⟨h1, h2⟩ i -
    induction i using Fin.lastCases with
    | last => simpa [ball, toMat, mul_apply, vecMul, dotProduct] using h1
    | cast i => simpa using fun j => cell_subset (h2 i j)
  · rw [volume_pi_pi, Fin.prod_univ_castSucc, Fin.snoc_last,
      ← Measure.map_apply mh (.univ_pi fun _ => (isCompact_ball X).measurableSet), map_vecMul_volume_real, absDet_map]
    simp only [Fin.snoc_castSucc, Measure.smul_apply, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end AutomorphicGLn.Family.GeometricSide₂.Cut
