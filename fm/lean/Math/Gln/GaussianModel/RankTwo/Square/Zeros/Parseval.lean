import Gln.GaussianModel.RankTwo.Square.NormalClosure.InducedRepresentations
import Gln.GaussianModel.RankTwo.Square.Zeros.Characters
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set UnitAddTorus ComplexConjugate
open Complex (I)
open scoped Matrix Matrix.Norms.Frobenius

namespace FewZeros

abbrev turnRep (k : CharacterIndex₂) : URep posFlow where
  ι := Unit
  hom := ⟨⟨fun z => turnChar k (posFlow.out z).2 • 1, by simp⟩, fun _ _ => by simp [AddChar.map_add_eq_mul, smul_smul, mul_comm]⟩
  continuous := ((continuous_turnChar k).comp posFlow.continuous_out.snd).smul continuous_const
  unitary z := by simp [turnChar_neg]
  real := by simp

def transform (φ : Posn → ℝ) (k : CharacterIndex₂) (t : ℝ) : ℂ := ∫ σ : Posn, φ σ * Complex.exp ((1 / 2 + t * I) * σ.1) * turnChar k σ.2

end FewZeros

namespace Integers.Theta.Over
open FewZeros
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (O : Θ.Over) (k : CharacterIndex₂) (ρ : URep O.Z) {z u : O.Z} {φ : Posn → ℝ}

def subgroupCharacter (z : O.Z) : ℂ := O.block (turnRep k) z () ()

theorem wave_eq_turnChar_of_mem (m : z ∈ O.part.S) : O.subgroupCharacter k z = turnChar k (O.proj (O.Z.phase z)).2 := by simp [subgroupCharacter, block, m]
theorem wave_eq_zero_of_notMem (m : z ∉ O.part.S) : O.subgroupCharacter k z = 0 := by simp [subgroupCharacter, block, m]
theorem subgroupCharacter_mul (m : u ∈ O.part.S) : O.subgroupCharacter k (z * u) = O.subgroupCharacter k z * O.subgroupCharacter k u := by simp [subgroupCharacter, O.block_mul _ m, Matrix.mul_apply]
theorem wave_inv_eq_conj : O.subgroupCharacter k z⁻¹ = conj (O.subgroupCharacter k z) := congrFun₂ (O.block_inv (turnRep k)) () ()
theorem wave_mul_of_mem (m : u ∈ O.part.S) : O.subgroupCharacter k (u * z) = O.subgroupCharacter k z * O.subgroupCharacter k u := by
  rw [← inv_inv (u * z), wave_inv_eq_conj, mul_inv_rev, O.subgroupCharacter_mul k (inv_mem m)]; simp [wave_inv_eq_conj]
@[fun_prop] theorem continuous_subgroupCharacter : Continuous (O.subgroupCharacter k) := (polys.continuous (O.block_mem (turnRep k) 1)).congr (by simp [subgroupCharacter, Matrix.trace])
theorem char_induced_turn (z) : (O.induced (turnRep k)).char z = ∑ a : O.Z ⧸ O.part.S, O.subgroupCharacter k (a.out⁻¹ * z * a.out) := by
  simp [induced_char, subgroupCharacter, Matrix.trace]

theorem exists_wave_eq_exp_mul_turnChar : ∃ τ : ℝ, ∀ z ∈ O.part.S, O.subgroupCharacter k z = Complex.exp (τ * I * O.Z.pos z) * turnChar k (O.proj z).2 := by
  obtain ⟨l, e⟩ := HeckeCharacters₂.exists_linear ⟨fun t : ℝ => ⟨turnChar k (O.proj (O.Z.real (-t))).2, mem_sphere_zero_iff_norm.2 (by simp)⟩, Circle.ext (by simp),
    fun s t => Circle.ext (by simp only [neg_add, O.Z.real_add, O.proj_mul, O.real_mem_S]; exact AddChar.map_add_eq_mul ..)⟩ (.subtype_mk (by fun_prop) _)
  refine ⟨l 1, fun z m => ?_⟩
  rw [O.wave_eq_turnChar_of_mem k m, Flow.phase_apply, O.proj_mul (O.real_mem_S _) m, Prod.snd_add, AddChar.map_add_eq_mul]
  refine congrArg (· * _) ((congrArg Subtype.val (e _)).trans ?_)
  rw [show l (O.Z.pos z) = O.Z.pos z * l 1 by simpa using l.map_smul (O.Z.pos z) 1, Circle.coe_exp]; push_cast; ring_nf

theorem trace_wave_pull_eq_transform {τ : ℝ} (e : ∀ z ∈ O.part.S, O.subgroupCharacter k z = Complex.exp (τ * I * O.Z.pos z) * turnChar k (O.proj z).2) (p : Square.Profile φ) (t) :
    trace (O.subgroupCharacter k) t (O.pull φ) = transform φ k (t + τ) := by
  have := p.2.1
  rw [transform, ← O.integral_proj (by fun_prop), ← integral_smul, ← integral_indicator O.part.isOpen.measurableSet, trace]
  congr 1 with z
  by_cases m : z ∈ O.part.S; swap; simp [O.pull_of_notMem m, m]
  rw [indicator_of_mem m, e z m, O.pull_of_mem m, O.proj_fst m]; simp [add_mul, Complex.exp_add]; ring

abbrev level : Subgroup O.Z.ker := O.part.S.subgroupOf _

theorem isClopen_level : IsClopen (O.level : Set O.Z.ker) := O.isClopen_S.preimage continuous_subtype_val

theorem surjective_turn : Function.Surjective fun g : O.level => (O.proj g).2 := fun x =>
  let ⟨u, m, e⟩ := O.exists_proj (0, x); ⟨⟨⟨u, by simpa [e] using (O.proj_fst m).symm⟩, m⟩, congrArg Prod.snd e⟩

theorem integral_turn {f : PositionAngleClass → ℂ} (c : Continuous f) {F : O.Z.ker → ℂ} (on : ∀ g ∈ O.level, F g = f (O.proj g).2)
    (off : ∀ g ∉ O.level, F g = 0) : classDeg * ∫ g, F g ∂haar O.Z = ∫ x, f x := by
  have m : Measurable fun g : O.Z.ker => (O.proj g).2 := by fun_prop
  have o := O.isClopen_level.2.measurableSet
  let μ := ((classDeg : ENNReal) • (haar O.Z).restrict O.level).map fun g : O.Z.ker => (O.proj g).2
  have e {B} (b : MeasurableSet B) : μ B = classDeg * haar O.Z ((fun g : O.Z.ker => (O.proj g).2) ⁻¹' B ∩ O.level) := by
    rw [Measure.map_apply m b, Measure.smul_apply, Measure.restrict_apply (m b)]; rfl
  have i : O.level.index = classDeg := by
    rw [← O.level.index_comap_of_surjective (f := toKer O.Z) fun g => ⟨g, by simp⟩]
    convert O.part.index; ext z; exact mul_mem_cancel_left (O.real_mem_S _)
  have : O.level.FiniteIndex := ⟨i ▸ classDeg_pos.ne'⟩
  have : IsProbabilityMeasure μ := ⟨by simpa [e, i] using O.level.index_mul_measure o (haar O.Z)⟩
  have : μ.IsAddLeftInvariant := (forall_measure_preimage_add_iff _).1 fun x B b => by
    obtain ⟨⟨u, s⟩, rfl⟩ := O.surjective_turn x
    rw [e b, e (measurable_const_add _ b), ← measure_preimage_mul (haar O.Z) u (_ ⁻¹' B ∩ _)]
    congr 2; ext z; simp +contextual [Subgroup.mem_subgroupOf, O.part.S.mul_mem_cancel_left (x := u) s, O.proj_mul (z := u) s]
  have : μ = volume := by
    rw [μ.addHaarMeasure_unique ⊤, (volume : Measure PositionAngleClass).addHaarMeasure_unique ⊤]; simp only [TopologicalSpace.PositiveCompacts.coe_top, measure_univ]
  rw [← this, integral_map m.aemeasurable c.aestronglyMeasurable, integral_smul_measure, ← setIntegral_congr_fun o on, setIntegral_eq_integral_of_forall_compl_eq_zero off]
  simp

def projector : Matrix ρ.ι ρ.ι ℂ := (classDeg : ℂ) • matrixIntegral₂ (haar O.Z) fun g => conj (O.subgroupCharacter k g) • ρ.hom g

theorem mul_projector (M : Matrix ρ.ι ρ.ι ℂ) (i j) : (M * O.projector k ρ) i j = classDeg * ∫ g, conj (O.subgroupCharacter k g) * (M * ρ.hom g) i j ∂haar O.Z := by
  have := ρ.continuous
  rw [projector, mul_smul_comm, mul_matrixIntegral (integrable_entries (by fun_prop))]; simp [matrixIntegral_apply]

theorem hom_mul_projector (m : z ∈ O.part.S) : ρ.hom z * O.projector k ρ = O.subgroupCharacter k z • O.projector k ρ := by
  have s : (toKer O.Z z : O.Z) ∈ O.part.S := O.phase_mem_S m
  have e : O.subgroupCharacter k (toKer O.Z z) = O.subgroupCharacter k z := by rw [O.wave_eq_turnChar_of_mem k m, O.wave_eq_turnChar_of_mem k s, ← coe_toKer, toKer_coe]; rfl
  ext i j
  rw [← smul_one_mul (O.subgroupCharacter k z) (O.projector k ρ), mul_projector, mul_projector, ← integral_mul_left_eq_self _ (toKer O.Z z)⁻¹, ← ρ.hom_toKer z]
  simp only [← map_mul]
  simp [O.wave_mul_of_mem k (inv_mem s), wave_inv_eq_conj, e, mul_assoc]

theorem integral_mul_projector {X : Type} [MeasurableSpace X] {μ : Measure X} {c : X → ℂ} {z : X → O.Z} (s : ∀ x, z x ∉ O.part.S → c x = 0)
    (i : ∀ i j, Integrable (fun x => (c x • ρ.hom (z x)) i j) μ) :
    matrixIntegral₂ μ (fun x => c x • ρ.hom (z x)) * O.projector k ρ = (∫ x, c x * O.subgroupCharacter k (z x) ∂μ) • O.projector k ρ := by
  rw [matrixIntegral_mul i]; ext i j
  rw [matrixIntegral_apply, Matrix.smul_apply, smul_eq_mul, ← integral_mul_const]; congr 1 with x
  by_cases m : z x ∈ O.part.S <;> simp [hom_mul_projector, m, s, mul_assoc]

theorem norm_projector : ‖O.projector k ρ‖ ^ 2 = (∫ g, ρ.char g * conj ((O.induced (turnRep k)).char g) ∂haar O.Z).re := by
  have := ρ.continuous
  have a : (O.projector k ρ)ᴴ = (classDeg : ℂ) • matrixIntegral₂ (haar O.Z) fun g => O.subgroupCharacter k g • ρ.hom (g : O.Z)⁻¹ := by
    ext; simp [projector, matrixIntegral_apply, ← integral_conj, ρ.inv_apply]
  have b := O.integral_turn (f := 1) (F := fun g => O.subgroupCharacter k g * O.subgroupCharacter k (g : O.Z)⁻¹) continuous_const
    (fun g m => by rw [wave_inv_eq_conj, Complex.mul_conj', O.wave_eq_turnChar_of_mem k (z := g) m]; simp) fun g m => by simp [O.wave_eq_zero_of_notMem k (z := g) m]
  have c (u : O.Z) : ∫ g, ρ.char g * conj (O.subgroupCharacter k (u⁻¹ * g * u)) ∂haar O.Z = ∫ g, conj (O.subgroupCharacter k g) * ρ.char g ∂haar O.Z := by
    rw [← integral_mul_left_eq_self _ (toKer O.Z u), ← integral_mul_right_eq_self _ (toKer O.Z u)⁻¹]; congr 1 with g
    have : ((toKer O.Z u * (g * (toKer O.Z u)⁻¹) : O.Z.ker) : O.Z) = u * (g * u⁻¹) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_toKer, Flow.phase_apply, mul_assoc]; rw [O.Z.real_comm]; group
    rw [this, ρ.char_comm]; simp [mul_comm]
  rw [← Complex.ofReal_re (_ ^ 2), ← trace_star_mul, a, smul_mul_assoc, O.integral_mul_projector k ρ (fun g m => O.wave_eq_zero_of_notMem k (mt inv_mem m))
    (integrable_entries (by fun_prop)), smul_smul, b]
  simp only [char_induced_turn, map_sum, Finset.mul_sum, projector, Matrix.trace_smul]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop), trace_matrixIntegral (integrable_entries (by fun_prop))]
  simp only [c, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, O.part.index]; simp [URep.char]

theorem hasSum_normSq (o : Square.OpenProfile φ) (t) : HasSum (fun k => ‖trace (O.subgroupCharacter k) t (O.pull φ)‖ ^ 2 * ‖O.projector k ρ‖ ^ 2) (normSq ρ.char t (O.pull φ)) := by
  have b : IsBdd (O.pull φ) := have o := O.isOpenProfile_pull o; IsOpenProfile.isBdd ⟨o.1, o.2, o.3, o.4⟩
  let M := ρ.hat (1 / 2 + t * I) (O.pull φ)
  let F x := ρ.hat (1 / 2 + t * I) (O.pull (Square.shift (0, x) φ))
  have e (g : O.Z.ker) (m : (g : O.Z) ∈ O.part.S) : F (O.proj g).2 = M * ρ.hom g := by
    simp only [F]; rw [← pos_coe_ker _ g, ← O.proj_fst m, Prod.eta, O.pull_shift m]; exact (ρ.hat_shift _ b g).trans (by simp [M])
  have : CompactSpace O.level := isCompact_iff_compactSpace.1 O.isClopen_level.1.isCompact
  have c : Continuous F := (Topology.IsQuotientMap.of_surjective_continuous O.surjective_turn (by fun_prop)).continuous_iff.2
    (.congr (by have := ρ.continuous; fun_prop) fun g : O.level => (e g g.2).symm)
  have s := hasSum_sum (s := .univ) fun i _ => hasSum_sum (s := .univ) fun j _ => hasSum_sq_turn (c.matrix_elem i j)
  convert s with k
  · rw [← mul_pow, ← norm_smul, trace, ← O.integral_mul_projector k ρ (z := fun z => z) (fun z m => by simp [O.pull_of_notMem m]) (ρ.integrable_hat _ b), frobenius_sq]
    congr! 4 with i _ j
    refine (O.mul_projector k ρ M i j).trans ?_
    exact O.integral_turn (by fun_prop) (fun g m => by simp [O.wave_eq_turnChar_of_mem k (z := g) m, ← coe_toKer, e g m]) fun g m => by simp [O.wave_eq_zero_of_notMem k (z := g) m]
  have n x : ∑ i, ∑ j, ‖F x i j‖ ^ 2 = ‖M‖ ^ 2 := by
    obtain ⟨g, rfl⟩ := O.surjective_turn x
    rw [← frobenius_sq, e g g.2, ← norm_star, star_mul, ← ρ.unitary, ρ.norm_hom_mul, norm_star]
  calc _ = ∫ x, ∑ i, ∑ j, ‖F x i j‖ ^ 2 := by simp only [n, integral_const, probReal_univ, one_smul]; exact ρ.normSq_eq t b
    _ = _ := by
      simp only [← Finset.sum_product']
      exact integral_finsetSum _ fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

end RankTwoForms.Integers.Theta.Over
