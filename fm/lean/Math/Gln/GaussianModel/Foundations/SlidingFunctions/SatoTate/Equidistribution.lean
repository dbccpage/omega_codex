import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.IrreduciblesAndMotives

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix NumberField Filter Topology MeasureTheory
open Systems hiding kernel classes

namespace IsSemisimplePart
variable {n : ℕ} {s t g : Mat n} (h : IsSemisimplePart s g)
include h

theorem smul (c : ℂ) : IsSemisimplePart (c • s) (c • g) :=
  ⟨by simpa using End.IsSemisimple_smul c h.1, (h.2.1.smul_left c).smul_right c, smul_sub c g s ▸ h.2.2.smul c⟩

theorem map (e : Mat n ≃ₐ[ℂ] Mat n) : IsSemisimplePart (e s) (e g) :=
  ⟨End.isSemisimple_of_squarefree_aeval_eq_zero (by simpa using h.1.minpoly_squarefree) (minpoly.aeval ..), h.2.1.map e, map_sub e g s ▸ h.2.2.map e⟩

theorem unique (k : IsSemisimplePart t g) : s = t := by
  suffices ∀ x, s * x = t * x by simpa using this 1
  exact fun x => Eigen.induction g x (fun _ _ e => (h.replica e).trans (k.replica e).symm) fun _ _ a b => by simp only [mul_add, a, b]

end IsSemisimplePart

theorem continuous_esymm {n} : Continuous fun x : Mat n => x.charpoly.roots.esymm := continuous_pi fun j => by
  have card (x : Mat n) : x.charpoly.roots.card = n := by simp [IsAlgClosed.card_roots_eq_natDegree]
  obtain l | l := lt_or_ge n j
  · simp [Multiset.esymm, Multiset.powersetCard_eq_empty, card, l, continuous_const]
  have : Continuous fun x : Mat n => MvPolynomial.eval (fun i => x i.1 i.2) ((charpoly.univ ℂ (Fin n)).coeff (n - j)) :=
    (MvPolynomial.continuous_eval _).comp (continuous_pi fun _ => continuous_id.matrix_elem ..)
  refine (this.div_const ((-1) ^ j)).congr fun x => (div_eq_iff (by simp)).2 ((charpoly.univ_coeff_eval₂Hom _ (.id ℂ) _ _).trans ?_)
  change x.charpoly.coeff _ = _
  simp [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits x.charpoly), Nat.sub_sub_self l, x.charpoly_monic.leadingCoeff, mul_comm]

variable [Calculus] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w : ℤ} {𝔭 : PrimeIndex k}
  {σ : k.fixingSubgroup} {H : Subgroup (GL (Fin S.r) ℂ)}

theorem IsClass.angles_eq {h} (c : IsClass S ι w 𝔭 h) (i : IsFrobAt 𝔭 σ) : angles S ι w 𝔭 σ = h.1.charpoly.roots := by
  obtain ⟨g, -, s⟩ := c σ i
  have (x : Mat S.r) : (size w 𝔭 • x).charpoly.comp (.C (size w 𝔭) * .X + .C 0) = .C (size w 𝔭 ^ S.r) * x.charpoly := Polynomial.funext fun z => by
    have := det_smul (scalar _ z - x) (size w 𝔭)
    rw [smul_sub] at this
    simpa [eval_charpoly, ← diagonal_smul, Pi.smul_def] using this
  replace := congr($(this (g * h * g⁻¹).1).roots)
  rw [Polynomial.roots_comp_C_mul_X_add_C _ _ _ size_ne_zero.isUnit, Polynomial.roots_C_mul _ (pow_ne_zero _ size_ne_zero), ← s.replica.charpoly,
    Units.val_mul, charpoly_mul_comm] at this
  simpa [angles, div_eq_inv_mul] using this

namespace OneWeight
variable (W : OneWeight S ι w) (f : IsForm (core S ι w) (mats H))
include W f

theorem exists_class (I : IntegerTraces) (g : S.GoodAt 𝔭) : ∃ h : H, ∀ h' : H, IsClass S ι w 𝔭 h' ↔ IsConj h h' := by
  have a := W.algebraic I
  obtain ⟨s, e⟩ := exists_semisimplePart ((size w 𝔭)⁻¹ • S.hom ι (frobAt 𝔭))
  obtain ⟨c, h, m, rfl⟩ := f.exists_conj a (subset_zariski (by
    rw [size_eq, ← _root_.inv_zpow]; exact normal_mem (by rw [cyclo_eq g (frob 𝔭), ← mul_pow, mul_inv_cancel₀ (sqrt_ne_zero 𝔭), one_pow]))) e.replica fun z m => by
      have := W.norm_eq (z := size w 𝔭 * z) g (frob 𝔭) (by simpa [size_ne_zero] using (spectrum.smul_mem_smul_iff (r := .mk0 (size w 𝔭) size_ne_zero)).2 m)
      simpa [norm_size, size_ne_zero] using this
  replace e := e.smul (size w 𝔭)
  rw [smul_inv_smul₀ size_ne_zero] at e
  refine ⟨h, fun h' => ⟨fun k => ?_, fun k σ i => ?_⟩⟩
  · obtain ⟨c', m', e'⟩ := k _ (frob 𝔭)
    have := Units.ext (smul_right_injective _ size_ne_zero (e.unique e'))
    obtain ⟨_, ⟨u, m, rfl⟩, e⟩ := f.conjugate (mul_mem (a.inv_mem (W.mem_kernel.1 m')) m) (val_mem_mats.2 h.2) (val_mem_mats.2 h'.2)
      (by simp only [← Units.val_mul]; exact congr_arg _ (by simpa [mul_assoc] using congr(c'⁻¹ * $this * c)))
    exact ⟨toUnits ⟨u, m⟩, Subtype.ext (Units.ext e)⟩
  obtain ⟨u, rfl⟩ := isConj_iff.1 k.symm
  obtain ⟨γ, q⟩ := exists_conj_frob (ι := ι) g (frob 𝔭) i
  obtain ⟨t, -, r⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := γ))
  have n : _ ∈ core S ι w := subset_zariski (normal_mem r)
  obtain ⟨x, v⟩ := a.isUnit n
  refine ⟨x * c * u, W.mem_kernel.2 (mul_mem (mul_mem (v ▸ n) m) (f.mem u)), ?_⟩
  convert e.map (inner x) using 1
  · rw [map_smul]; simp only [inner_apply, _root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mul_assoc]
  · rw [inner_apply, Units.eq_mul_inv_iff_mul_eq, v, smul_mul_assoc, ← q, mul_smul_comm]; rfl

variable [Weights]

theorem mean [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {h : PrimeIndex k → H}
    (c : ∀ᶠ 𝔭 in cofinite, IsClass S ι w 𝔭 (h 𝔭)) (φ : C(H, ℂ)) (i : ∀ g x, φ (g * x * g⁻¹) = φ x) : IdealMean (φ <| h ·) (∫ x, φ x ∂μ) := by
  have := f.compactSpace
  have := counts (k := k) ι
  have : TopologicalSpace.MetrizableSpace (Mat S.r) := inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin S.r → Fin S.r → ℂ))
  have : TopologicalSpace.MetrizableSpace H :=
    (Continuous.isClosedEmbedding (f := fun h : H => h.1.1) (by fun_prop) (Units.val_injective.comp Subtype.val_injective)).metrizableSpace
  let V : Submodule ℂ C(H, ℂ) :=
    { carrier := {φ | IdealMean (φ <| h ·) (integralMap μ φ)}
      zero_mem' := by simpa using IdealMean.const (k := k) (0 : ℂ)
      add_mem' := fun a b => by rw [mem_ofPred_eq, map_add]; exact a.add b
      smul_mem' := fun c _ a => by rw [mem_ofPred_eq, map_smul]; exact a.map (.mul ℝ ℂ c) }
  rw [← integralMap_apply]
  refine class_mem (V := V) (isClosed_of_closure_subset fun φ m => IdealMean.close fun ε e => ?_) (fun n π φ i t => ?_) φ i
  · obtain ⟨ψ, m, a, b⟩ := ((mem_closure_iff_frequently.1 m).and_eventually
      ((((integralMap μ).continuous.tendsto φ).eventually (Metric.closedBall_mem_nhds _ e)).and (Metric.closedBall_mem_nhds _ e))).exists
    exact ⟨_, _, m, a, fun _ => (ContinuousMap.dist_apply_le_dist _).trans (dist_comm φ ψ ▸ b)⟩
  change IdealMean _ _
  simp only [integralMap_apply, t]
  by_cases one : ∀ g, π g = 1
  · simpa [one] using IdealMean.const (k := k) (n : ℂ)
  have : ∫ g, (π g).trace ∂μ = 0 := by
    have (j : Fin n) : Integrable (fun g => π g j j) μ := ((map_continuous π).matrix_elem j j).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_finsetSum _ fun j _ => this j).trans (Finset.sum_eq_zero fun j _ => ?_)
    simpa using integral_eq_zero (n := 1) μ π 1 (fun A e => by
      obtain k | k := i.2 (⨅ g, (π g).toLin'.eqLocus .id) fun g x m => by simp at m; simp [m g, m]
      · ext a b
        exact congr($((Submodule.eq_bot_iff _).1 k (A · b) (Submodule.mem_iInf _ |>.2 fun g => funext fun a => congr($((e g).trans A.mul_one) a b))) a)
      · exact (one fun g => ext_iff_mulVec.2 fun x => by simpa using (Submodule.mem_iInf _).1 (k.ge (Submodule.mem_top (x := x))) g).elim) j j 0 0
  obtain ⟨d, ρ, R, e, rfl, piece⟩ := exists_motive f i
  obtain ⟨S', p⟩ := exists_power S d
  exact this ▸ (mean_motive (W.power p ⟨_, ρ, (e.irreducible_iff f).1 i, piece S' p⟩) (mt (e.eq_one_iff f W).2 one)).congr
    (c.mono fun 𝔭 c => (e.trace f W (frob 𝔭) c).symm)

omit [Weights] in
theorem exists_classes (I : IntegerTraces) : ∃ h : PrimeIndex k → H, ∀ 𝔭, S.GoodAt 𝔭 → IsClass S ι w 𝔭 (h 𝔭) := by
  choose! h e using fun 𝔭 => W.exists_class (𝔭 := 𝔭) f I
  exact ⟨h, fun 𝔭 g => (e 𝔭 g _).2 (.refl _)⟩

theorem distribution (I : IntegerTraces) : Distribution S ι w H := by
  have := f.compactSpace
  have := counts (k := k) ι
  refine ⟨W.exists_class f I, fun i c => c.angles_eq i, fun μ _ _ h φ c k i =>
    (W.mean f μ c ⟨φ, k⟩ i).hasMean (.of_forall fun _ => ContinuousMap.norm_coe_le_norm ..), fun μ _ _ F φ i k => ?_⟩
  obtain ⟨h, c⟩ := W.exists_classes f I
  replace c := S.eventually_goodAt.mono c
  let ψ : C(H, ℂ) := ⟨fun x => φ x.1.1.charpoly.roots.esymm, k.comp (continuous_esymm.comp (by fun_prop))⟩
  have e : ∀ᶠ 𝔭 in cofinite, ψ (h 𝔭) = φ (angles S ι w 𝔭 (F 𝔭)).esymm := by filter_upwards [i, c] with 𝔭 i c; rw [c.angles_eq i]; rfl
  refine ((W.mean f μ c ψ fun g x => ?_).congr e).hasMean (e.mono fun _ e => e ▸ ψ.norm_coe_le_norm _)
  change φ (g.1.1 * x.1.1 * g.1⁻¹.1).charpoly.roots.esymm = _
  rw [charpoly_mul_comm, Units.inv_mul_cancel_left]; rfl

end GaussianFoundations.SlidingFunctions.SatoTate.OneWeight
