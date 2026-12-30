import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FundamentalDomain
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.StandardCharacter

noncomputable section
namespace Automorphic.Tate
open NumberField MeasureTheory GaussianFoundations.Ideles ComplexConjugate
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]

theorem coe_psi_add (x y : Adele F) : (psi (x + y) : ℂ) = psi x * psi y := by rw [AddChar.map_add_eq_mul, Circle.coe_mul]
theorem conj_psi (x : Adele F) : conj (psi x : ℂ) = psi (-x) := by rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

def mode (f : Adele F → ℂ) (a : F) : ℂ := ∫ x in domain F, f x * psi (-(algebraMap F _ a * x))

theorem periodic_psi : Periodic fun x : Adele F => (psi x : ℂ) := fun a x => by simp [coe_psi_add]

theorem integral_psi (a : F) : ∫ x in domain F, (psi (algebraMap F _ a * x) : ℂ) = if a = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  obtain ⟨z, n⟩ := exists_psi_ne F
  have := periodic_psi.integral_add z
  simp only [coe_psi_add, integral_mul_const] at this
  rw [periodic_psi.integral_mul h]
  exact eq_zero_of_mul_eq_self_right (Circle.coe_eq_one.not.2 n) this

def rat : (ι → F) →+ ι → Adele F := ((algebraMap F (Adele F)).compLeft ι).toAddMonoidHom

@[simp] theorem rat_apply (v : ι → F) (i) : rat v i = algebraMap F _ (v i) := rfl

theorem existsUnique_rat (x : ι → Adele F) : ∃! v, rat v + x ∈ Set.univ.pi fun _ => domain F := by
  choose v m u using fun i => existsUnique_add_mem_domain (x i)
  simp only [add_comm _ x]
  exact ⟨v, fun i _ => m i, fun w h => funext fun i => u i _ (h i trivial)⟩

variable [Fintype ι]

variable (F ι) in
abbrev cell : Measure (ι → Adele F) := .pi fun _ => volume.restrict (domain F)

theorem cell_eq : cell F ι = volume.restrict (Set.univ.pi fun _ => domain F) := (Measure.restrict_pi_pi ..).symm

instance isAddHaar_pi : (volume : Measure (ι → Adele F)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure (Adele F))

theorem integrable_cell {E : Type} [NormedAddCommGroup E] {f : (ι → Adele F) → E} (c : Continuous f) : Integrable f (cell F ι) :=
  have ⟨_, _, h⟩ := exists_domain_subset F
  cell_eq (F := F) (ι := ι) ▸ (c.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_cube)).mono_set (Set.pi_mono fun _ _ => h)

@[simp] theorem psi_rat (v w : ι → F) : psi (rat v ⬝ᵥ rat w) = 1 := by simp only [dotProduct, rat_apply, ← map_mul, ← map_sum, psi_algebraMap]

theorem coe_psi_dot (x y : ι → Adele F) : (psi (x ⬝ᵥ y) : ℂ) = ∏ i, (psi (x i * y i) : ℂ) := by
  rw [dotProduct, psi_sum]; exact map_prod Circle.coeHom ..

theorem integral_cell_psi (v w : ι → F) : ∫ x, (psi (rat v ⬝ᵥ x) * psi (-(rat w ⬝ᵥ x)) : ℂ) ∂cell F ι = if v = w then 1 else 0 := by
  simp only [← coe_psi_add, ← sub_eq_add_neg, ← sub_dotProduct, ← map_sub]
  simp only [coe_psi_dot, rat_apply]
  rw [integral_fintype_prod_eq_prod fun i x => (psi (algebraMap F (Adele F) ((v - w) i) * x) : ℂ)]
  simp only [integral_psi]
  simp [Finset.prod_boole, sub_eq_zero, funext_iff]

def modes (f : (ι → Adele F) → ℂ) (v : ι → F) : ℂ := ∫ x, f x * psi (-(rat v ⬝ᵥ x)) ∂cell F ι

structure OnTorus (f : (ι → Adele F) → ℂ) : Prop where
  continuous : Continuous f
  periodic (v x) : f (rat v + x) = f x

theorem onTorus_psi (v : ι → F) : OnTorus fun x => psi (rat v ⬝ᵥ x) := ⟨by fun_prop, by simp [coe_psi_add]⟩

theorem dense_span {X Λ : Type} [TopologicalSpace X] [CompactSpace X] [AddCommGroup Λ] (e : AddChar Λ C(X, ℂ)) (neg : ∀ a, e (-a) = star (e a))
    (sep : ∀ x y, (∀ a, e a x = e a y) → x = y) : (Submodule.span ℂ (.range e)).topologicalClosure = ⊤ := by
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (StarAlgebra.adjoin ℂ (.range e)) fun x y n =>
    have ⟨a, h⟩ := not_forall.1 (mt (sep x y) n)
    ⟨_, ⟨_, StarAlgebra.subset_adjoin _ _ ⟨a, rfl⟩, rfl⟩, h⟩
  have : (StarAlgebra.adjoin ℂ (.range e)).toSubmodule = Submodule.span ℂ (.range e) := by
    rw [StarAlgebra.adjoin_eq_span, Set.union_eq_left.2 (show star (Set.range e) ⊆ .range e from fun _ ⟨a, h⟩ => ⟨-a, by rw [neg, h, star_star]⟩)]
    exact congrArg (Submodule.span ℂ ·.carrier) (MonoidHom.mrange e.toMonoidHom).closure_eq
  rw [← this]
  exact congrArg (·.toSubalgebra.toSubmodule) h

namespace OnTorus
variable {f g : (ι → Adele F) → ℂ}

theorem parseval (p : OnTorus f) (q : OnTorus g) : HasSum (fun v => modes f v * conj (modes g v)) (∫ x, f x * conj (g x) ∂cell F ι) := by
  have := countable F
  let E (x : ι → Adele F) (v : ι → F) : ℂ := psi (rat v ⬝ᵥ x)
  let X := Quotient (Setoid.ker E)
  let π : (ι → Adele F) → X := Quotient.mk _
  have c : Continuous π := continuous_quot_mk
  have lift {f} (p : OnTorus f) : ∃ h : C(X, ℂ), ∀ x, h (π x) = f x := by
    refine ⟨⟨_, p.1.quotient_lift fun x y h => ?_⟩, fun _ => rfl⟩
    choose v e using fun i => exists_eq_of_psi (z := x i - y i) fun a => by
      simpa [E, dotProduct, Pi.single_apply, apply_ite, mul_sub, AddChar.map_sub_eq_div, div_eq_one] using Circle.ext (congrFun h (Pi.single i a))
    rw [← p.2 v y]; congr; ext1; simp [e]
  have : CompactSpace X := by
    obtain ⟨r, -, h⟩ := exists_domain_subset F
    refine ⟨((isCompact_univ_pi fun _ => isCompact_cube (r := r)).image c).of_isClosed_subset isClosed_univ ?_⟩
    rintro ⟨x⟩ -
    obtain ⟨v, m, -⟩ := existsUnique_rat x
    exact ⟨_, fun i k => h (m i k), Quotient.sound (funext fun w => (onTorus_psi w).2 v x)⟩
  have : TopologicalSpace.MetrizableSpace X :=
    (((show Continuous E by fun_prop).quotient_lift _).isClosedEmbedding (Setoid.kerLift_injective E)).isEmbedding.metrizableSpace
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  choose e h using fun v => lift (onTorus_psi v)
  let T := ContinuousMap.toLp (E := ℂ) 2 ((cell F ι).map π) ℂ
  have inner (a b) : inner ℂ (T a) (T b) = ∫ x, b (π x) * conj (a (π x)) ∂cell F ι :=
    (ContinuousMap.inner_toLp ..).trans (integral_map c.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)))
  have d := dense_span ⟨e, ContinuousMap.ext (Quotient.ind fun x => (h _ x).trans (by simp)), fun v w => ContinuousMap.ext (Quotient.ind fun x =>
      show e _ (π x) = e _ (π x) * e _ (π x) by simp [h, coe_psi_add])⟩
    (fun v => ContinuousMap.ext (Quotient.ind fun x => show e _ (π x) = conj (e _ (π x)) by simp [h, conj_psi]))
    (Quotient.ind₂ fun x y k => Quotient.sound (funext fun v => (h v x).symm.trans ((k v).trans (h v y))))
  have o : Orthonormal ℂ (T ∘ e) := orthonormal_iff_ite.2 fun v w => by simp only [Function.comp, inner, h, conj_psi, integral_cell_psi, eq_comm]
  obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (lift p) (lift q)
  have s := (ContinuousMap.toLp_denseRange (p := 2) ℂ ((cell F ι).map π) ℂ (by simp)).topologicalClosure_map_submodule d
  rw [Submodule.map_span, ← Set.range_comp] at s
  simpa only [HilbertBasis.coe_mk, Function.comp, ← inner_conj_symm (T b) (T (e _)), inner, h, p, q, conj_psi, mul_comm (conj _), modes]
    using (HilbertBasis.mk o s.ge).hasSum_inner_mul_inner (T b) (T a)

theorem eq_zero (p : OnTorus f) (h : ∀ v, modes f v = 0) : f = 0 := by
  have := countable F
  have c := p.1
  have z := (p.parseval p).tsum_eq
  simp only [h, zero_mul, tsum_zero] at z
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at z
  replace z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (integrable_cell (c.norm.fun_pow 2))).1 (Complex.ofReal_eq_zero.1 z.symm)
  rw [cell_eq] at z
  refine (c.ae_eq_iff_eq volume continuous_zero).1 ?_
  filter_upwards [ae_all_iff.2 fun v : ι → F => (measurePreserving_add_left volume (rat v)).quasiMeasurePreserving.ae (ae_imp_of_ae_restrict z)] with x k
  obtain ⟨v, m, -⟩ := existsUnique_rat x
  simpa [p.2] using k v m

theorem hasSum (p : OnTorus f) (s : Summable (modes f)) (x) : HasSum (fun v => modes f v * psi (rat v ⬝ᵥ x)) (f x) := by
  have := countable F
  have q : OnTorus fun x => ∑' v, modes f v * psi (rat v ⬝ᵥ x) := ⟨continuous_tsum (by fun_prop) s.norm (by simp), by simp [coe_psi_add]⟩
  refine (s.norm.of_norm_bounded (by simp)).hasSum_iff.2 (sub_eq_zero.1 (congrFun (eq_zero ⟨q.1.fun_sub p.1, fun v x => congr($(q.2 v x) - $(p.2 v x))⟩
    fun w => ?_) x))
  rw [modes]
  simp only [sub_mul]
  rw [integral_sub (integrable_cell (q.1.fun_mul (by fun_prop))) (integrable_cell (p.1.fun_mul (by fun_prop))), sub_eq_zero]
  simp only [← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm (fun _ => integrable_cell (by fun_prop)) (by simpa using s.norm)]
  simp only [mul_assoc, integral_const_mul, integral_cell_psi]
  simp [modes]

end OnTorus

variable {f g : Adele F → ℂ}

theorem integral_cell_unit (f : Adele F → ℂ) : ∫ y, f (y ()) ∂cell F Unit = ∫ x in domain F, f x := (measurePreserving_funUnique _ Unit).integral_comp' f

theorem modes_unit (f : Adele F → ℂ) : modes (fun y => f (y ())) = mode f ∘ Equiv.funUnique Unit F := by
  ext; simp [mode, modes, ← integral_cell_unit, dotProduct]

theorem Periodic.onTorus (p : Periodic f) (c : Continuous f) : OnTorus fun y => f (y ()) := ⟨by fun_prop, fun _ _ => p _ _⟩

theorem Periodic.parseval (p : Periodic f) (q : Periodic g) (c : Continuous f) (d : Continuous g) :
    HasSum (fun a => mode f a * conj (mode g a)) (∫ x in domain F, f x * conj (g x)) := by
  rw [← integral_cell_unit, ← (Equiv.funUnique Unit F).hasSum_iff]
  simpa only [modes_unit, Function.comp_def] using (p.onTorus c).parseval (q.onTorus d)

theorem Periodic.hasSum_sq (p : Periodic f) (c : Continuous f) : HasSum (fun a => ‖mode f a‖ ^ 2) (∫ x in domain F, ‖f x‖ ^ 2) := by
  simpa only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.hasSum_ofReal] using p.parseval p c c

theorem Periodic.hasSum (p : Periodic f) (c : Continuous f) (s : Summable (mode f)) (x) :
    HasSum (fun a => mode f a * psi (algebraMap F _ a * x)) (f x) := by
  rw [← (Equiv.funUnique Unit F).hasSum_iff]
  simpa [modes_unit, Function.comp_def, dotProduct] using (p.onTorus c).hasSum (by rwa [modes_unit, Equiv.summable_iff]) fun _ => x

theorem Periodic.eq_zero (p : Periodic f) (c : Continuous f) (h : ∀ a, mode f a = 0) (x) : f x = 0 :=
  congrFun ((p.onTorus c).eq_zero (by simp [modes_unit, h])) fun _ => x

end Automorphic.Tate
