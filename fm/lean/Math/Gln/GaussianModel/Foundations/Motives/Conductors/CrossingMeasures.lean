import Gln.GaussianModel.Foundations.Motives.Conductors.HeckeDedekindZeros
import Gln.GaussianModel.Foundations.Motives.Conductors.EulerFactors
import Gln.GaussianModel.Foundations.Motives.Conductors.GaloisCharacters

noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Filter Topology Set MeasureTheory Zeros Zeta LFun Statement MulAction
open ArithmeticFunction (vonMangoldt)
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {γ : Z →ₜ* GalQ} {p j m : ℕ} {f : GalQ → ℂ} {U : Subgroup GalQ} {σ : GalQ}

def slice (κ : Measure Z) (p j : ℕ) : Measure Z := κ.restrict (Z.pos ⁻¹' {j * Real.log p})

theorem vonMangoldt_pow (hp : p.Prime) (pos : 0 < j) : vonMangoldt (p ^ j) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow pos.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]

theorem atom_eq (hp : p.Prime) (pos : 0 < j) : primeMeasure {j * Real.log p} = .ofReal (Real.log p) := by
  simpa [vonMangoldt_pow hp pos] using primeMeasure_log (pow_ne_zero j hp.ne_zero)

theorem slice_univ (full : Full κ) (hp : p.Prime) (pos : 0 < j) : slice κ p j univ = .ofReal (Real.log p) := by
  rw [← atom_eq hp pos, ← full, Measure.restrict_eq_self _ (by simpa [hp.log_pos]), Measure.map_apply Z.measurable_pos (.singleton _)]; simp [slice]

theorem exists_terms [Riemann] (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral) (σ : URep Z) {ι : Type} [Fintype ι] {χ : ι → Z → ℂ}
    (irr : ∀ i, χ i ∈ Irr Z) (sum : σ.char = ∑ i, χ i) : ∃ a n, Obeys a σ.dim (∫ g, σ.char g ∂haar Z) n ∧ (∀ t, n t = ∑ i, S.m (χ i) (-t)) ∧
      ∀ p : ℕ, p.Prime → ∀ j > 0, ∫ z, σ.char z ∂slice κ p j = vonMangoldt (p ^ j) * a (Real.log (p ^ j : ℕ)) := by
  obtain ⟨a, ma, le, e⟩ := (IsFull.out h G).exists_local σ.continuous_char.measurable σ.norm_char_le
  choose n hn using int
  refine ⟨a, fun t => ∑ i, n (χ i) (-t), ⟨ma, le, ?_, fun {φ} d c p => ?_⟩, by simp [hn], fun p hp j pos => ?_⟩
  · simpa [← hn, Finset.sum_div] using summable_sum (s := .univ) fun i _ => (S.summable (χ i)).comp_injective neg_injective
  · have k (i) := Irr.continuous (irr i)
    rw [← e φ d.continuous.measurable (integrable_right primeMeasure_lt_top d.continuous c p) ((subset_tsupport _).trans p)]
    convert hasSum_sum (s := .univ) fun i _ => explicit_irr h G (irr i) d c p using 1
    · simp [hn, Finset.sum_mul]
    simp only [sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), Finset.sum_mul, integral_finsetSum _ fun i _ => ?_]
    exact integrable_crosses h (by have := d.continuous; fun_prop) ((hasCompactSupport_comp_pos c).comp_left Complex.ofReal_zero).mul_right
      fun z m => p (tsupport_pos φ (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_left m)))
  rw [slice, ← integral_indicator (Z.measurable_pos (.singleton _))]
  refine Eq.trans ?_ ((e (({j * Real.log p} : Set ℝ).indicator fun _ => 1) (measurable_const.indicator (.singleton _))
    ((integrableOn_const (by simp [atom_eq hp pos])).integrable_indicator (.singleton _)) (support_indicator_subset.trans (by simpa [hp.log_pos]))).trans
    (Eq.trans ?_ ((integral_indicator_const (μ := primeMeasure) (a (j * Real.log p)) (.singleton (j * Real.log p))).trans ?_)))
  · congr 1; ext z; by_cases e : Z.pos z = j * Real.log p <;> simp [e]
  · congr 1; ext ξ; by_cases e : ξ = j * Real.log p <;> simp [e]
  · simp [Measure.real, atom_eq hp pos, vonMangoldt_pow hp pos, hp.log_pos.le]

@[simp] theorem map_real (γ : Z →ₜ* GalQ) (t) : γ (Z.real t) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous (fun t => γ (Z.real t)) (by fun_prop) t 0

theorem IsChar.exists_unitaryRep_char_eq₂ (h : IsChar f) (γ : Z →ₜ* GalQ) : ∃ σ : URep Z, σ.char = fun z => f (γ z) := by
  obtain ⟨ι, _, _, π, o, e⟩ := h
  have c : Continuous π := continuous_of_continuousAt_one π (tendsto_const_nhds.congr' ((o.eventually_mem (one_mem π.ker)).mono (by simp +contextual)))
  obtain ⟨σ, -, k, -⟩ := exists_unitaryRep_trace_det_eq (Z := Z) ⟨(π.comp γ).comp Z.ker.subtype, (c.comp γ.continuous).comp continuous_subtype_val⟩
  refine ⟨σ, funext fun z => ?_⟩
  conv_rhs => rw [← Z.real_mul_phase z, map_mul, map_real, one_mul, e]
  exact k z

def TrueAt (κ : Measure Z) (γ : Z →ₜ* GalQ) (U : Subgroup GalQ) (p : ℕ) : Prop :=
  ∀ j > 0, ∀ᵐ z ∂slice κ p j, ∃ σ, IsFrobenius p σ ∧ (σ ^ j)⁻¹ * γ z ∈ U

variable (𝓔 κ S γ) in
structure Setting : Prop where
  crosses : 𝓔.Crosses κ
  gives : S.Gives 𝓔
  integral : S.Integral
  large (U : Subgroup GalQ) : IsOpen (U : Set GalQ) → ∀ᶠ p : ℕ in atTop, p.Prime → TrueAt κ γ U p

variable {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {Λ : ℂ → ℂ}

def Reciprocal (f : GalQ → ℂ) (ψ : Hecke K) : Prop :=
  IsChar f ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, ∀ σ, IsFrobenius p σ → ψ.mangoldt (p ^ j) = Real.log p * f (σ ^ j)

theorem reciprocal_field (F : IntermediateField ℚ Qbar) [NumberField F] : Reciprocal (fun g => (fixedBy (GalQ ⧸ F.fixingSubgroup) g).ncard) (1 : Hecke F) :=
  ⟨isChar_fixed F.fixingSubgroup_isOpen, (eventually_inertia_le F).mono fun _ u hp _ pos _ => mangoldt_field F hp pos (u hp)⟩

namespace Setting
variable [Riemann] (h : Setting 𝓔 κ S γ)
include h

theorem finite (hp : p.Prime) (pos : 0 < j) : IsFiniteMeasure (slice κ p j) := ⟨by simp [slice_univ (IsFull.out h.crosses h.gives) hp pos]⟩

theorem real_univ (hp : p.Prime) (pos : 0 < j) : (slice κ p j).real univ = Real.log p := by
  simp [Measure.real, slice_univ (IsFull.out h.crosses h.gives) hp pos, hp.log_pos.le]

theorem compare (r : Reciprocal f ψ) (xi : ψ.IsXi m 0 Λ) : (∀ p : ℕ, p.Prime → ∀ j > 0, ∫ z, f (γ z) ∂slice κ p j = ψ.mangoldt (p ^ j)) ∧
    ∃ (ι : Type) (_ : Fintype ι) (χ : ι → Z → ℂ) (n : ℝ → ℕ), (∀ i, χ i ∈ Irr Z) ∧ (∀ z, f (γ z) = ∑ i, χ i z) ∧ (∀ t, n t = ∑ i, S.m (χ i) (-t)) ∧
      (LFun.Sparse fun t => n t) ∧ ∃ c > 0, ∀ x > (0 : ℝ), ‖product (fun t => n t) (up x)‖ = c * ‖Λ x‖ := by
  obtain ⟨σ, char⟩ := r.1.exists_unitaryRep_char_eq₂ γ
  obtain ⟨ι, _, ρ, irr, sum⟩ := σ.char_eq_sum
  obtain ⟨a, n, obeys, zeros, terms⟩ := exists_terms h.crosses h.gives h.integral σ (fun i => ⟨_, irr i, rfl⟩) sum
  obtain ⟨b, c, terms'⟩ := exists_completes xi
  obtain ⟨⟨_, _, _, π, o, tr⟩, r⟩ := r
  rw [σ.integral_char] at obeys
  rw [char] at terms sum
  obtain ⟨e, z⟩ := (completes_product obeys.formula).rigid c (by
    filter_upwards [r, h.large _ o] with p r t hp j pos
    refine mul_left_cancel₀ (a := (Real.log p * Real.log p : ℂ)) (mod_cast (mul_pos hp.log_pos hp.log_pos).ne') ?_
    have := integral_congr_ae (f := fun z => Real.log p * f (γ z)) (g := fun _ => ψ.mangoldt (p ^ j))
      ((t hp j pos).mono fun z ⟨σ, k, e⟩ => by simp only [r hp j pos σ k, tr, π.eq_iff.2 e])
    rw [integral_const_mul, integral_const, h.real_univ hp pos, terms p hp j pos, ← terms', vonMangoldt_pow hp pos] at this
    simpa only [mul_assoc, Complex.real_smul] using this)
  exact ⟨fun p hp j pos => by rw [terms p hp j pos, e _ (hp.isPrimePow.pow pos.ne'), terms'], ι, _, _, n, fun i => ⟨_, irr i, rfl⟩,
    by simpa using congrFun sum, zeros, obeys.sparse, z⟩

theorem terms (r : Reciprocal f ψ) (prim : ψ.Primitive) (t : ψ.t = 0) (hp : p.Prime) (pos : 0 < j) : ∫ z, f (γ z) ∂slice κ p j = ψ.mangoldt (p ^ j) :=
  let ⟨_, _, xi⟩ := ψ.exists_xi_zero prim (congrFun t _)
  (h.compare r xi).1 p hp j pos

theorem cyclotomic [NeZero m] (hp : p.Prime) (pos : 0 < j) (cop : p.Coprime m) : ∀ᵐ z ∂slice κ p j, ((exists_cyclotomic m).choose (γ z)).1 = p ^ j := by
  obtain ⟨o, k⟩ := (exists_cyclotomic m).choose_spec
  generalize (exists_cyclotomic m).choose = c at *
  have := h.finite hp pos
  suffices ∀ χ : DirichletCharacter ℂ m, ∀ᵐ z ∂slice κ p j, χ (c (γ z)) = χ (p ^ j) from (ae_all_iff.2 this).mono fun z e => by
    refine Units.inv_mul_eq_one.1 (by_contra fun n => ?_)
    obtain ⟨χ, n⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ n
    exact n (by rw [map_mul, ← e, ← map_mul]; simp)
  intro χ
  obtain ⟨ψ, prim, t, e⟩ := exists_dirichlet χ
  have int := h.terms (f := fun g => χ (c g)) ⟨isChar_hom ((χ.toMonoidHom.comp (Units.coeHom _)).comp c) (Subgroup.isOpen_mono (fun g => by simp +contextual) o),
    (eventually_gt_atTop m).mono fun p l hp j pos σ s => by
      have cop := Nat.coprime_of_lt_prime (NeZero.ne m) l hp
      simp [e p hp cop j pos, (k p hp cop).2 σ s]⟩ prim t hp pos
  have mean : ⨍ z, χ (c (γ z)) ∂slice κ p j = χ (p ^ j) := by
    rw [average_eq, int, e p hp cop j pos, h.real_univ hp pos, ← Complex.real_smul, inv_smul_smul₀ hp.log_pos.ne']
  exact mean ▸ (ae_eq_const_or_norm_average_lt_of_norm_le_const (μ := slice κ p j) (.of_forall fun z => χ.norm_le_one (c (γ z)))).resolve_right
    (by simp [mean, show ‖χ p‖ = 1 from χ.unit_norm_eq_one (ZMod.unitOfCoprime _ cop)])

theorem ae_conj (hp : p.Prime) (pos : 0 < j) [U.Normal] (o : IsOpen (U : Set GalQ)) (le : inertia p ≤ U) (s : IsFrobenius p σ) :
    ∀ᵐ z ∂slice κ p j, ∃ x, (x * σ ^ j * x⁻¹)⁻¹ * γ z ∈ U := by
  obtain ⟨m, _, V, cop, o, le, mem, test⟩ := exists_test hp o le s
  have := h.finite hp pos
  have := V.quotient_finite_of_isOpen o
  replace test := (h.cyclotomic hp pos cop).mono fun z => test (γ z) j
  have one : 0 < (fixedBy (GalQ ⧸ V) (σ ^ j)).ncard := (ncard_pos).2 ⟨(1 : GalQ), QuotientGroup.eq.2 (by simpa using pow_mem mem j)⟩
  have int : ∫ z, ((fixedBy (GalQ ⧸ V) (γ z)).ncard : ℝ) ∂slice κ p j = Real.log p * (fixedBy (GalQ ⧸ V) (σ ^ j)).ncard := by
    obtain ⟨F, _, rfl⟩ := exists_fixed o
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal, Complex.ofReal_mul]
    exact (h.terms (reciprocal_field F) (Hecke.primitive_of_top _ rfl) Hecke.one_t hp pos).trans (mangoldt_field F hp pos le s)
  filter_upwards [test, (integral_eq_iff_of_ae_le (.of_integral_ne_zero (int ▸ (mul_pos hp.log_pos (mod_cast one)).ne'))
    (integrable_const ((fixedBy (GalQ ⧸ V) (σ ^ j)).ncard : ℝ))
    (test.mono fun z t => Nat.cast_le.2 ((eq_empty_or_nonempty _).elim (fun e : fixedBy (GalQ ⧸ V) (γ z) = ∅ => by simp [e]) (t · |>.1)))).1
    (by simp [int, h.real_univ hp pos])] with z t e
  exact (t ((ncard_pos).1 (one.trans_eq (Nat.cast_injective e.symm)))).2

theorem of_support (hp : p.Prime) (pos : 0 < j) {z} (m : z ∈ (slice κ p j).support) : ∃ σ, IsFrobenius p σ ∧ (σ ^ j)⁻¹ * γ z ∈ inertia p := by
  obtain ⟨σ, s⟩ := exists_isFrobenius hp
  obtain ⟨_, ⟨x, rfl⟩, k⟩ := exists_mod_inertia (p := p) (x := γ z) (isCompact_range (f := fun x => x * σ ^ j * x⁻¹) (by fun_prop)) fun U _ o le => by
    obtain ⟨y, k, x, l⟩ := ((frequently_ae_mem_iff.2 ((Measure.mem_support_iff_forall z).1 m _
      ((o.preimage (f := fun y => (γ y)⁻¹ * γ z) (by fun_prop)).mem_nhds (by simp))).ne').and_eventually (h.ae_conj hp pos o le s)).exists
    exact ⟨_, ⟨x, rfl⟩, by simpa [mul_assoc] using U.mul_mem l k⟩
  exact ⟨_, s.conj x, by rwa [conj_pow]⟩

theorem trueAt (hp : p.Prime) : TrueAt κ γ (inertia p) p := fun _ pos => mem_of_superset Measure.support_mem_ae fun _ => h.of_support hp pos

end Setting
end GaussianFoundations.Motives.Conductors
