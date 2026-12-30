import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.ThetaSeries.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FundamentalDomain

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Theta

open NumberField GaussianFoundations.Ideles Filter Set
open MeasureTheory hiding integral
open scoped Pointwise NNReal ENNReal

variable [Datum]

def scalar : Idele E →* AdelicAlgebraˣ := Units.map (algebraMap (Adele E) AdelicAlgebra).toMonoidHom

@[simp] theorem val_scalar (z) : (scalar z).1 = algebraMap (Adele E) AdelicAlgebra z.1 := rfl
theorem scalar_comm (z g) : scalar z * g = g * scalar z := Units.ext (Algebra.commutes _ _)
@[fun_prop] theorem continuous_scalar : Continuous scalar := Units.continuous_map (continuous_algebraMap _ _)

@[simp] theorem size_scalar (z) : size (scalar z) = inorm z ^ 3 := by
  rw [← map_pow]; exact congrArg inorm (Units.ext (reducedNorm_algebraMap₄ _))

theorem scalar_diag (a : Eˣ) : scalar (diag a) = rational (Units.map (algebraMap E D).toMonoidHom a) := Units.ext (Alg.of_algebraMap _).symm

def ray (t : ℝ) : AdelicAlgebraˣ := scalar (realIdele E (-(t / 3)))

@[simp] theorem size_ray (t) : size (ray t) = Real.exp t := by
  rw [ray, size_scalar, inorm_realIdele, ← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem ray_add (s t) : ray (s + t) = ray s * ray t := by simp only [ray, add_div, neg_add, realIdele_add, map_mul]
theorem ray_comm (t g) : ray t * g = g * ray t := scalar_comm _ _
@[fun_prop] theorem continuous_ray : Continuous ray := by unfold ray; fun_prop

def flat (g : AdelicAlgebraˣ) : AdelicAlgebraˣ := g * (ray (Real.log (size g)))⁻¹

@[simp] theorem size_flat (g) : size (flat g) = 1 := by simp [flat, Real.exp_log (size_pos g), (size_pos g).ne']
theorem ray_flat (g) : ray (Real.log (size g)) * flat g = g := by simp [ray_comm, flat]
theorem flat_rational (δ g) : flat (rational δ * g) = rational δ * flat g := by simp [flat, mul_assoc]

@[fun_prop] theorem continuous_flat : Continuous flat :=
  continuous_id.mul (continuous_ray.comp (continuous_size.log fun g => (size_pos g).ne')).inv

theorem fujisaki : ∃ C : Set AdelicAlgebraˣ, IsCompact C ∧ ∀ g, ∃ δ, flat (rational δ * g) ∈ C := by
  obtain ⟨C, C', c, c', h⟩ := cocompact_units
  refine ⟨Full.units ⁻¹' C ×ˢ C', Full.units.toHomeomorph.isCompact_preimage.2 (c.prod c'), fun g => ?_⟩
  refine (h (Full.units (flat g)).1 (Full.units (flat g)).2 ((Full.inorm_map_reducedNorm _).symm.trans (size_flat g))).imp fun δ m => ?_
  rwa [mem_preimage, flat_rational, map_mul, show Full.units (rational δ) = _ from Full.units_unitOf δ]

theorem exists_cover : ∃ C : Set AdelicAlgebraˣ, IsCompact C ∧ ∀ g, ∃ δ t, ∃ k ∈ C, rational δ * (ray t * k) = g :=
  fujisaki.imp fun C h => ⟨h.1, fun g => have ⟨δ, m⟩ := h.2 g; ⟨δ⁻¹, _, _, m, by rw [ray_flat]; simp⟩⟩

theorem bounded_of_periodic {f : AdelicAlgebraˣ → ℝ} (b : ∀ C, IsCompact C → BddAbove (f '' C)) (l : ∀ δ g, f (rational δ * g) = f g)
    (z : ∀ z g, f (scalar z * g) = f g) : ∃ B, ∀ g, f g ≤ B := by
  obtain ⟨C, c, h⟩ := exists_cover
  refine (b C c).imp fun B u g => ?_
  obtain ⟨δ, t, k, m, rfl⟩ := h g
  rw [l, ray, z]; exact u ⟨k, m, rfl⟩

theorem rigid (m : AdelicAlgebraˣ →* ℝ) (p : ∀ g, 0 ≤ m g) (b : ∀ C, IsCompact C → BddAbove (m '' C)) (z : ∀ z, m (scalar z) = 1) (g) : m g = 1 := by
  have r (δ) : m (rational δ) = 1 := by
    let a : Dˣ := Units.map (algebraMap E D).toMonoidHom (Units.map divisionReducedNorm δ)
    have := congrArg Units.val <| Abelianization.commutator_subset_ker (m.comp rational).toHomUnits <|
      mem_commutatorD (x := δ ^ 3 * a⁻¹) <| by
        have : Units.map divisionReducedNorm (δ ^ 3 * a⁻¹) = 1 := by rw [map_mul, map_inv, mul_inv_eq_one]; ext; simp [a]
        exact congrArg Units.val this
    have e : m (rational a) = 1 := by rw [← scalar_diag, z]
    exact (pow_eq_one_iff_of_nonneg (p _) three_ne_zero).1 (by simpa [e] using this)
  obtain ⟨B, h⟩ := bounded_of_periodic b (by simp [r]) (by simp [z])
  have l (g) : m g ≤ 1 := not_lt.1 fun l => have ⟨n, k⟩ := pow_unbounded_of_one_lt B l; k.not_ge (by simpa using h (g ^ n))
  have e : m g * m g⁻¹ = 1 := by rw [← map_mul]; simp
  exact (l g).antisymm (e ▸ mul_le_of_le_one_right (p g) (l _))

theorem map_action {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (a : AdelicAlgebraˣ → X → X) (c : Continuous a.uncurry)
    (one : ∀ x, a 1 x = x) (mul : ∀ g h x, a (g * h) x = a g (a h x)) (h : ∀ g, ∃ c : ℝ≥0, μ.map (a g) = c • μ) (n : ℕ)
    (z : ∀ z, μ.map (a (scalar z)) = ENNReal.ofReal (size (scalar z) ^ n)⁻¹ • μ) (g) : μ.map (a g) = ENNReal.ofReal (size g ^ n)⁻¹ • μ := by
  choose r h using h
  obtain ⟨K, k, m⟩ := exists_compact_mem_nhds (Classical.arbitrary X)
  have pos : 0 < μ.real K := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds m).ne' k.measure_ne_top
  have meas (g) : Measurable (a g) := (c.uncurry_left g).measurable
  have val (g) : (μ.map (a g)).real K = r g * μ.real K := by simp [h]
  have cen (t) : r (scalar t) * size (scalar t) ^ n = 1 := by
    have p := pow_pos (size_pos (scalar t)) n
    have := val (scalar t)
    rw [z, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (inv_pos.2 p).le] at this
    rw [← mul_right_cancel₀ pos.ne' this, inv_mul_cancel₀ p.ne']
  have hom (g k) : (r (g * k) : ℝ) = r g * r k := mul_right_cancel₀ pos.ne' <| by
    rw [← val, show a (g * k) = a g ∘ a k from funext (mul g k), ← Measure.map_map (meas g) (meas k), h, Measure.map_smul _ (meas g).aemeasurable, h]
    simp; ring
  have := rigid ⟨⟨fun g => r g * size g ^ n, by simpa using cen 1⟩, fun g k => by simp only [hom, map_mul]; ring⟩
    (fun g => mul_nonneg (r g).2 (pow_pos (size_pos g) n).le) (fun C d => by
      obtain ⟨B, b⟩ := (d.image (continuous_size.pow n)).bddAbove
      refine ⟨μ.real (a.uncurry '' C⁻¹ ×ˢ K) / μ.real K * B, forall_mem_image.2 fun g m =>
        mul_le_mul ((le_div_iff₀ pos).2 ?_) (b ⟨g, m, rfl⟩) (pow_pos (size_pos g) n).le (by positivity)⟩
      rw [← val, map_measureReal_apply (meas g) k.measurableSet]
      exact measureReal_mono (fun x l => ⟨(g⁻¹, a g x), ⟨by simpa, l⟩, by simp [← mul, one]⟩) ((d.inv.prod k).image c).measure_ne_top) cen g
  rw [h, ← eq_inv_of_mul_eq_one_left this, ENNReal.ofReal_coe_nnreal]; rfl

theorem exists_volume_eq : ∃ c : ℝ≥0, c ≠ 0 ∧ (volume : Measure AdelicAlgebra) = c • volume.map (Alg.coords (R := Adele E)).symm :=
  have : (volume : Measure (Fin 9 → Adele E)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure (Adele E))
  have := (Alg.coords (R := Adele E)).symm.isAddHaarMeasure_map volume
  ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', Measure.isAddLeftInvariant_eq_smul _ _⟩

theorem map_smul (z : Idele E) : volume.map (z.1 • · : AdelicAlgebra → AdelicAlgebra) = ENNReal.ofReal (size (scalar z) ^ 3)⁻¹ • volume := by
  obtain ⟨c, -, e⟩ := exists_volume_eq
  have k : (volume : Measure (Fin 9 → Adele E)).map (z.1 • ·) = ENNReal.ofReal (inorm z)⁻¹ ^ 9 • volume := by
    have p : ENNReal.ofReal (inorm z)⁻¹ ^ 9 ≠ 0 := by simp [inorm_pos]
    have : (volume : Measure (Fin 9 → Adele E)) = (ENNReal.ofReal (inorm z)⁻¹ ^ 9)⁻¹ • (volume : Measure (Fin 9 → Adele E)).map (z.1 • ·) :=
      Measure.pi_eq fun s m => by
        rw [Measure.smul_apply, Measure.map_apply (continuous_const_smul _).measurable (.univ_pi m),
          show (z.1 • ·) ⁻¹' univ.pi s = univ.pi fun i => (z.1 * ·) ⁻¹' s i from rfl, volume_pi_pi]
        simp only [← (Automorphic.Tate.embedding_idele_mul z).map_apply, Automorphic.Tate.map_idele_mul, Measure.smul_apply, smul_eq_mul,
          Finset.prod_mul_distrib, Fin.prod_const]
        exact ENNReal.inv_mul_cancel_left p (by simp)
    conv_rhs => rw [this, smul_smul, ENNReal.mul_inv_cancel p (by simp), one_smul]
  have m := (Alg.coords (R := Adele E)).symm.continuous.measurable
  rw [e, Measure.map_smul _ (continuous_const_smul _).aemeasurable, Measure.map_map (continuous_const_smul _).measurable m,
    show (z.1 • · : AdelicAlgebra → AdelicAlgebra) ∘ (Alg.coords (R := Adele E)).symm = (Alg.coords (R := Adele E)).symm ∘ (z.1 • ·) by ext; simp,
    ← Measure.map_map m (continuous_const_smul _).measurable, k, Measure.map_smul _ m.aemeasurable, smul_comm, size_scalar, ← pow_mul, ← inv_pow,
    ENNReal.ofReal_pow (inv_pos.2 (inorm_pos z)).le]

theorem exists_map_mul (x y : AdelicAlgebraˣ) : ∃ c : ℝ≥0, volume.map (fun a : AdelicAlgebra => x * a * y) = c • volume :=
  have : (volume.map fun a : AdelicAlgebra => x * a * y).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map volume (⟨x.mulLeft.trans y.mulRight, fun _ _ => by simp [mul_add, add_mul]⟩ : AdelicAlgebra ≃+ AdelicAlgebra)
      ((continuous_const_mul x.1).mul_const y.1) ((continuous_mul_const y⁻¹.1).const_mul x⁻¹.1)
  ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩

theorem map_left (g : AdelicAlgebraˣ) : volume.map (g.1 * ·) = ENNReal.ofReal (size g ^ 3)⁻¹ • volume :=
  map_action volume (fun g (x : AdelicAlgebra) => g * x) (by fun_prop) (by simp) (by simp [mul_assoc]) (fun g => by simpa using exists_map_mul g 1) 3
    (fun z => by simpa only [Algebra.smul_def, val_scalar] using map_smul z) g

theorem map_conj (g : AdelicAlgebraˣ) : volume.map (g.1 * · * g⁻¹.1) = volume := by
  simpa using map_action volume (fun g (x : AdelicAlgebra) => g * x * g⁻¹.1) (by fun_prop) (by simp) (by simp [mul_assoc]) (fun g => exists_map_mul _ _) 0
    (fun z => by simp [show ∀ x : AdelicAlgebra, (scalar z).1 * x = x * (scalar z).1 from Algebra.commutes _, -val_scalar]) g

theorem integral_mul (x y : AdelicAlgebraˣ) (f : AdelicAlgebra → ℂ) : ∫ a, f (x * a * y) = ((size (x * y) : ℂ) ^ 3)⁻¹ * ∫ a, f a := by
  have l (g : AdelicAlgebraˣ) : MeasurableEmbedding (g.1 * ·) := (Homeomorph.smul g : AdelicAlgebra ≃ₜ AdelicAlgebra).measurableEmbedding
  have r : MeasurableEmbedding (y⁻¹.1 * · * y.1) :=
    (Homeomorph.measurableEmbedding ⟨y.mulRight, continuous_mul_const y.1, continuous_mul_const y⁻¹.1⟩).comp (l y⁻¹)
  have a := (l (x * y)).integral_map (μ := volume) f
  have b := r.integral_map (μ := volume) fun a => f ((x * y).1 * a)
  rw [show volume.map (y⁻¹.1 * · * y.1) = volume from map_conj y⁻¹] at b
  rw [b, map_left, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 (pow_pos (size_pos _) 3)).le] at a
  simpa [mul_assoc] using a.symm

theorem right : (volume : Measure AdelicAlgebraˣ).IsMulRightInvariant := ⟨fun g => by
  simpa using map_action volume (fun g x : AdelicAlgebraˣ => x * g⁻¹) (by fun_prop) (by simp) (by simp [mul_assoc])
    (fun g => ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩) 0 (fun z => by simp only [← map_inv, ← scalar_comm, map_mul_left_eq_self]; simp) g⁻¹⟩

theorem inv : (volume : Measure AdelicAlgebraˣ).IsInvInvariant := by
  have := right
  obtain ⟨K, k, m⟩ := exists_compact_mem_nhds (1 : AdelicAlgebraˣ)
  have e := Measure.isMulLeftInvariant_eq_smul (volume : Measure AdelicAlgebraˣ).inv volume
  generalize Measure.haarScalarFactor (volume : Measure AdelicAlgebraˣ).inv volume = c at e
  have h := congrArg (· (K ∪ K⁻¹)) e
  simp only [Measure.inv_apply, union_inv, inv_inv, union_comm K⁻¹, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  have := (ENNReal.mul_eq_right (Measure.measure_pos_of_mem_nhds _ (mem_of_superset m subset_union_left)).ne' (k.union k.inv).measure_ne_top).1 h.symm
  exact ⟨by rw [e, ENNReal.coe_eq_one.1 this, one_smul]⟩

end SteinbergRankThree.Analysis.Standard.Theta
