import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.CapelliEquation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SteinbergForms.Actual.Cayley
open Statement Filter Topology Matrix MeasureTheory Function
open Module (finrank)
open scoped ContDiff Matrix.Norms.Operator

theorem integral_eq_of_orbits {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} (ν : Measure Y) [SFinite μ] [SigmaFinite ν] (ne : ν ≠ 0)
    (a : Y → X → X) (b : X → Y → Y) (c : X → Y) (ma : Measurable (uncurry a)) (mb : Measurable (uncurry b)) (pa : ∀ y, μ.map (a y) = μ) (pb : ∀ x, ν.map (b x) = ν)
    (e : ∀ᵐ y ∂ν, ∀ x, b (a y x) y = c x) {f g : X → ℂ} (i : Integrable f μ) (j : Integrable g μ) (h : ∀ x, ∫ y, f (a y x) ∂ν = ∫ y, g (a y x) ∂ν) :
    ∫ x, f x ∂μ = ∫ x, g x ∂μ := by
  obtain ⟨s, m, -, p, l⟩ := ν.exists_subset_measure_lt_top .univ (Measure.measure_univ_pos.2 ne)
  have T := ((MeasurePreserving.id μ).skew_product mb (.of_forall pb)).comp <| Measure.measurePreserving_swap.comp <|
    ((MeasurePreserving.id ν).skew_product ma (.of_forall pa)).comp Measure.measurePreserving_swap
  have {f : X → ℂ} (i : Integrable f μ) : (∫ x, f x ∂μ) * ∫ y, s.indicator (fun _ => 1) y ∂ν = ∫ x, (∫ y, f (a y x) ∂ν) * s.indicator (fun _ => 1) (c x) ∂μ := by
    have i := i.mul_prod ((integrableOn_const (C := (1 : ℂ)) l.ne).integrable_indicator m)
    rw [← integral_prod_mul, ← T.map_eq, integral_map T.aemeasurable (T.map_eq.symm ▸ i.1)]
    refine (integral_prod _ (T.integrable_comp_of_integrable i)).trans (congrArg _ (funext fun x => ?_))
    rw [← integral_mul_const]; exact integral_congr_ae (e.mono fun y e => by simp [e])
  refine mul_right_cancel₀ ?_ ((this i).trans (.trans (by simp only [h]) (this j).symm))
  rw [integral_indicator_const _ m]; simp [Measure.real, ENNReal.toReal_eq_zero_iff, p.ne', l.ne]

variable {n : ℕ} {𝕜 R : Type} [RCLike 𝕜]

local instance instSecondCountableTopologyMatrixFin : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))

def cayleyAt [Add R] (emb : Matrix (Fin n) (Fin n) 𝕜 → R) (Φ : R → ℂ) (x : R) : ℂ := cayley (fun A => Φ (x + emb A)) 0

section
variable [NormedAddCommGroup R] [NormedSpace ℝ R] (l : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] R) {γ : R → ℂ}

theorem contDiff_cayleyAt (h : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (cayleyAt l γ) := by
  have {k} (a b : Fin k → Fin n) : ∃ δ : R → ℂ, ContDiff ℝ ∞ δ ∧ ∀ x, word a b (fun A => γ (x + l A)) = fun A => δ (x + l A) := by
    induction k with
    | zero => exact ⟨γ, h, by simp⟩
    | succ k ih =>
      obtain ⟨δ, s, e⟩ := ih (Fin.tail a) (Fin.tail b)
      have d (X) := (s.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const (c := X))
      refine ⟨fun x => wirtingerLinearPart fun z => fderiv ℝ δ x (l (single (a 0) (b 0) z)), ((d _).sub (contDiff_const.mul (d _))).div_const _, fun x => funext fun A => ?_⟩
      rw [word_succ, e]; exact entryDeriv_eq ((s.differentiable (by simp) _).hasFDerivAt.comp A (l.hasFDerivAt.const_add x))
  choose δ s e using @this n
  unfold cayleyAt; simp only [cayley_eq, e, map_zero, add_zero]
  exact .sum fun _ _ => contDiff_const.mul (s ..)

theorem tsupport_cayleyAt : tsupport (cayleyAt l γ) ⊆ tsupport γ := closure_minimal (fun x => not_imp_comm.1 fun h => cayley_eq_zero <|
  (notMem_tsupport_iff_eventuallyEq.1 h).comp_tendsto ((l.continuous.const_add x).tendsto' _ _ (by simp))) (isClosed_tsupport _)

end

variable [Ring R] [TopologicalSpace R]

variable (n 𝕜 R) in
structure Corner where
  emb : Matrix (Fin n) (Fin n) 𝕜 →ₙ+* R
  mat : R →+* Matrix (Fin n) (Fin n) 𝕜
  mat_emb (A) : mat (emb A) = A
  mul_emb (x A) : x * emb A = emb (mat x * A)
  continuous_emb : Continuous emb
  continuous_mat : Continuous mat

namespace Corner
variable (c : Corner n 𝕜 R) {Φ E : R → ℂ} {φ χ : Rˣ → ℂ} {e : Fin n → ℂ}

def unit : GL (Fin n) 𝕜 →* Rˣ := Units.map ⟨⟨fun m => 1 + c.emb (m - 1), by simp⟩, fun m n => by
  simp only [mul_add, add_mul, one_mul, mul_one, ← map_mul, add_assoc, ← map_add]; congr 2; noncomm_ring⟩

theorem val_unit (y) : (c.unit y).1 = 1 + c.emb (y.1 - 1) := rfl
@[simp] theorem mat_unit (y) : c.mat (c.unit y) = y := by simp [val_unit, c.mat_emb]
theorem mul_unit (x : R) (y) : x * c.unit y = x + c.emb (c.mat x * (y.1 - 1)) := by rw [val_unit, mul_add, mul_one, c.mul_emb]

theorem eventually_unit : ∀ᶠ A in 𝓝 0, ∃ y : GL (Fin n) 𝕜, y.1 = 1 + A :=
  (tendsto_det.eventually_ne one_ne_zero).mono fun _ h => (isUnit_iff_isUnit_det _).2 h.isUnit

theorem around_eq {y : GL (Fin n) 𝕜} {A} (e : y.1 = 1 + A) (g) : around c.emb φ g A = φ (g * c.unit y) := by
  have : (c.unit y).1 = 1 + c.emb A := by rw [val_unit, e, add_sub_cancel_left]
  simp [around, ← this]

theorem hasExponents_iff : HasExponents c.emb φ e ↔ ∀ g, IsGerm (around c.emb φ g) e :=
  have this (g) : around c.emb φ g 0 = φ g := by simp [c.around_eq (y := 1) (A := 0) (by simp)]
  ⟨fun h g => ⟨h.1 g, this g ▸ h.2 g⟩, fun h => ⟨fun g => (h g).1, fun g => this g ▸ (h g).2⟩⟩

theorem twist (h : HasExponents c.emb φ e) {u s} (k : Shifts u s) (m : ∀ g y, χ (g * c.unit y) = χ g * u y.1.det) :
    HasExponents c.emb (fun g => φ g * χ g) (e · + s) := c.hasExponents_iff.2 fun g =>
  ((k (c.hasExponents_iff.1 h g)).const_mul (χ g)).congr (eventually_unit.mono fun A ⟨y, e⟩ => by simp only [c.around_eq e, m, e]; ring)

structure IsBump (Φ : R → ℂ) : Prop where
  smooth (x) : ContDiff ℝ ∞ fun A => Φ (x + c.emb A)
  compact : ∃ K, IsCompact K ∧ (∀ A ∈ K, IsUnit A) ∧ ∀ x, Φ x ≠ 0 → c.mat x ∈ K

theorem cayleyAt_add (x A) : cayleyAt c.emb Φ (x + c.emb A) = cayley (fun A => Φ (x + c.emb A)) A := by
  simpa only [cayleyAt, add_assoc, map_add, add_zero] using cayley_translate (f := fun A => Φ (x + c.emb A)) (y := A) (A := 0)

variable [IsTopologicalRing R]

theorem transform_cayleyAt [MeasurableSpace R] [BorelSpace R] {μ : Measure R} [SFinite μ] [μ.IsAddRightInvariant] (b : c.IsBump Φ) {κ : ℂ} {M}
    (e : ∀ x A, E (x + c.emb A) = E x * (κ * (finrank ℝ 𝕜 * RCLike.re (A * M).trace)).exp) (i : Integrable (fun x => Φ x * E x) μ)
    (j : Integrable (fun x => cayleyAt c.emb Φ x * E x) μ) : ∫ x, cayleyAt c.emb Φ x * E x ∂μ = (-κ) ^ n * inc M.det * ∫ x, Φ x * E x ∂μ := by
  let := borel (Matrix (Fin n) (Fin n) 𝕜)
  have : BorelSpace (Matrix (Fin n) (Fin n) 𝕜) := ⟨rfl⟩
  rw [← integral_const_mul]
  refine integral_eq_of_orbits .addHaar (NeZero.ne _) (fun A x => x + c.emb A) (fun x A => A + -c.mat x) (-c.mat ·)
    (continuous_snd.add (c.continuous_emb.comp continuous_fst)).measurable (continuous_snd.add (c.continuous_mat.comp continuous_fst).neg).measurable
    (fun _ => map_add_right_eq_self ..) (fun _ => map_add_right_eq_self ..) (by simp [c.mat_emb]) j (i.const_mul _) fun x => ?_
  obtain ⟨K, k, -, l⟩ := b.compact
  let L : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    ⟨⟨fun A => κ * (finrank ℝ 𝕜 * RCLike.re (A * M).trace), by simp [add_mul, mul_add]⟩, fun _ _ => by simp [RCLike.smul_re]; ring⟩
  replace e (A) : E (x + c.emb A) = E x * (L A).exp := e x A
  have eigen (A) := cayley_eigen (A := A) (f := fun A => E x * (L A).exp) (M := κ • (M.map inc)ᵀ) fun i j A => by
    rw [entryDeriv_eq (L.hasFDerivAt.cexp.const_mul _)]
    generalize (L A).exp = z
    obtain ⟨h, d⟩ | ⟨h, d⟩ := real_or_complex 𝕜
    · simp [wirtingerLinearPart, L, trace_single_mul, inc_apply, h, d, RCLike.im_eq_zero h]; ring
    · simp [wirtingerLinearPart, L, trace_single_mul, inc_apply, h, d]; ring
  simp only [cayleyAt_add, e]
  rw [integral_cayley _ (b.smooth x) (.intro (k.image (continuous_sub_right (c.mat x))) fun A => not_imp_comm.1 fun z => ⟨_, l _ z, by simp [c.mat_emb]⟩)
    fun _ _ => contDiffAt_const.mul L.contDiff.contDiffAt.cexp, ← integral_const_mul]
  simp only [eigen, det_smul, det_transpose, Fintype.card_fin, neg_pow κ, RingHom.map_det, RingHom.mapMatrix_apply]; congr! 2; ring

theorem integral_cayleyAt [NeZero n] {_ : MeasurableSpace Rˣ} [BorelSpace Rˣ] [MeasurableMul₂ Rˣ] {μ : Measure Rˣ} [SFinite μ] [μ.IsMulRightInvariant] {U : Subgroup Rˣ}
    (o : MeasurableSet (U : Set Rˣ)) (mem : ∀ y, c.unit y ∈ U) (b : c.IsBump Φ) (h : HasExponents c.emb φ e) (i : IntegrableOn (fun g : Rˣ => Φ g * φ g) U μ)
    (j : IntegrableOn (fun g : Rˣ => cayleyAt c.emb Φ g.1 * (inc (c.mat g).det * φ g)) U μ) :
    ∫ g : Rˣ in U, cayleyAt c.emb Φ g.1 * (inc (c.mat g).det * φ g) ∂μ = (∏ i, ((n - 1) / 2 - e i)) * ∫ g : Rˣ in U, Φ g * φ g ∂μ := by
  let := borel (Matrix (Fin n) (Fin n) 𝕜)
  have : BorelSpace (Matrix (Fin n) (Fin n) 𝕜) := ⟨rfl⟩
  obtain ⟨ι, m, val⟩ : ∃ ι : Matrix (Fin n) (Fin n) 𝕜 → U, Measurable ι ∧ ∀ y : GL (Fin n) 𝕜, ι y = c.unit y := by
    let := borel (GL (Fin n) 𝕜)
    have : BorelSpace (GL (Fin n) 𝕜) := ⟨rfl⟩
    have : Continuous c.unit := Units.continuous_map ((c.continuous_emb.comp (continuous_sub_right 1)).const_add 1)
    exact ((Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) 𝕜)).measurableEmbedding.exists_measurable_extend (this.measurable.subtype_mk (h := mem))
      fun _ => ⟨(1 : U)⟩).imp fun ι => .imp_right fun e y => congrArg Subtype.val (congrFun e y)
  have pos (y : Matrix (Fin n) (Fin n) 𝕜) : (density y : ENNReal) ≠ 0 ↔ IsUnit y := by simp [density, isUnit_iff_isUnit_det, NeZero.ne, Module.finrank_pos.ne']
  rw [← integral_const_mul]
  refine integral_eq_of_orbits (Measure.addHaar.withDensity (density ·)) (fun z => ?_) (fun y (g : Rˣ) => g * (ι y).1) (fun g y => y * c.mat g⁻¹.1) (c.mat ·⁻¹.1) ?_
    (continuous_snd.mul (c.continuous_mat.comp (Units.continuous_coe_inv.comp continuous_fst))).measurable (fun y => ?_) (fun g => map_density _ (g⁻¹.isUnit.map _))
    ((ae_withDensity_iff measurable_density.coe_nnreal_ennreal).2 (.of_forall fun y u g => ?_)) j (i.const_mul _) fun g => ?_
  · exact (Units.isOpen.measure_ne_zero (Measure.addHaar (G := Matrix (Fin n) (Fin n) 𝕜)) ⟨1, isUnit_one⟩) (by
      simpa only [← pos] using! ae_iff.1 ((withDensity_eq_zero_iff measurable_density.coe_nnreal_ennreal.aemeasurable).1 z))
  · exact measurable_snd.mul (m.subtype_val.comp measurable_fst)
  · have := ((measurePreserving_mul_right μ (ι y).1).restrict_preimage o).map_eq
    rwa [show (· * (ι y).1) ⁻¹' U = U from Set.ext fun _ => mul_mem_cancel_right (ι y).2] at this
  · obtain ⟨y, rfl⟩ := (pos y).1 u
    simp only [val, _root_.mul_inv_rev, ← map_inv, Units.val_mul, map_mul, mat_unit, Units.mul_inv_cancel_left]
  obtain ⟨K, k, u, l⟩ := b.compact
  let x := g.1 - c.emb (c.mat g)
  have eq (y) : (g * c.unit y).1 = x + c.emb (c.mat g * y) := by rw [Units.val_mul, mul_unit, mul_sub_one, map_sub]; simp only [x]; abel
  have k := k.image (continuous_const_mul (c.mat g⁻¹.1))
  have sub : tsupport (fun y => Φ (x + c.emb (c.mat g * y))) ⊆ (c.mat g⁻¹.1 * ·) '' K := closure_minimal (fun y z => ⟨_, l _ z, by
    simp only [x, map_add, map_sub, c.mat_emb, sub_self, zero_add]; rw [← mul_assoc, ← map_mul]; simp⟩) k.isClosed
  have := integral_capelli .addHaar (f := fun y => φ (g * ι y)) (e := e) (fun _ ⟨y, e⟩ => (c.hasExponents_iff.1 h (g * c.unit y)).congr <|
      eventually_unit.mono fun A ⟨z, f⟩ => by simp only [c.around_eq f, ← e, ← f, ← Units.val_mul, val, map_mul, mul_assoc])
    (γ := fun y => Φ (x + c.emb (c.mat g * y))) ((b.smooth x).comp (contDiff_const.mul contDiff_id)) (k.of_isClosed_subset (isClosed_tsupport _) sub)
    fun y i => by obtain ⟨y, j, rfl⟩ := sub i; exact (g⁻¹.isUnit.map _).mul (u y j)
  refine .trans ?_ (this.trans ?_) <;> refine integral_congr_ae ((ae_withDensity_iff measurable_density.coe_nnreal_ennreal).2 (.of_forall fun y u => ?_)) <;>
    obtain ⟨y, rfl⟩ := (pos y).1 u <;> simp only [val]
  · rw [cayley_mul_left (f := fun A => Φ (x + c.emb A)) (b.smooth x).contDiffAt, ← cayleyAt_add, ← eq, Units.val_mul, map_mul, mat_unit, det_mul, map_mul]; ring
  · rw [eq]

end Corner
end SteinbergForms.Actual.Cayley
