import Gln.Reciprocity.LocalLanglands.CharacterFamily.Laws

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise Topology
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf oneI)
namespace CharacterFamily

variable {k : Fld} [NumberField k]
theorem norm_char (l : Gal k →* ℂˣ) (N : Fld) (fd : FiniteDimensional ℚ N) (hl : ∀ g : Gal k, (g : GQ) ∈ Gal N → l g = 1) (g : Gal k) : ‖(l g : ℂ)‖ = 1 := by
  haveI := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional N
  haveI : l.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (Gal k)) fun g hg => hl g hg
  have e : l g ^ l.ker.index = 1 := by rw [← map_pow]; exact l.ker.pow_index_mem g
  have e' : (l g : ℂ) ^ l.ker.index = 1 := by rw [← Units.val_pow_eq_pow_val, e, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one e' Subgroup.FiniteIndex.index_ne_zero

variable {D : Datum} (B : Base D)
def characterRep₂ (D : Datum) (l : Gal k →* ℂˣ) (g : D.Z) : Mat 1 := Matrix.of fun _ _ => subgroupExtendByZero₃ (fun g => (l g : ℂ)) (D.gal g)
theorem characterRep_eq (l : Gal k →* ℂˣ) {g : D.Z} (h : D.gal g ∈ Gal k) : characterRep₂ D l g = (l ⟨_, h⟩ : ℂ) • 1 := by
  ext i j
  rw [Subsingleton.elim i j, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact dif_pos h
include B
theorem characterRep_isRep (l : Gal k →* ℂˣ) (N : Fld) (fd : FiniteDimensional ℚ N) (hl : ∀ g : Gal k, (g : GQ) ∈ Gal N → l g = 1) :
    D.IsRep (inc k) (characterRep₂ D l) := by
  haveI : NumberField N := { to_finiteDimensional := fd }
  have b := ((B.bridge k).2 D).1
  have mul : ∀ g h (hg : D.gal g ∈ Gal k) (hh : D.gal h ∈ Gal k), characterRep₂ D l (g * h) = characterRep₂ D l g * characterRep₂ D l h := fun g h hg hh => by
    have hm : D.gal (g * h) ∈ Gal k := by rw [map_mul]; exact mul_mem hg hh
    have : (⟨_, hm⟩ : Gal k) = ⟨_, hg⟩ * ⟨_, hh⟩ := Subtype.ext (map_mul D.gal g h)
    rw [characterRep_eq l hm, characterRep_eq l hg, characterRep_eq l hh, this, map_mul, Units.val_mul, smul_mul_smul_comm, mul_one]
  have one : ∀ g (hg : D.gal g ∈ Gal k), D.gal g ∈ Gal N → characterRep₂ D l g = 1 := fun g hg hN => by
    rw [characterRep_eq l hg, hl ⟨_, hg⟩ hN, Units.val_one, one_smul]
  refine ⟨one 1 (by rw [map_one]; exact one_mem _) (by rw [map_one]; exact one_mem _), fun g h hg hh => mul g h ((b g).1 hg) ((b h).1 hh),
    fun g hg => ?_, fun g hg => ?_⟩
  · rw [characterRep_eq l ((b g).1 hg), conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, Complex.star_def, Complex.conj_mul',
      norm_char l N fd hl]
    simp
  · have o : IsOpen ((fun z => g⁻¹ * z) ⁻¹' {z | D.H (inc N) z}) := (B.weil.isOpen N (inc N)).preimage (continuous_const.mul continuous_id)
    have m : g ∈ (fun z => g⁻¹ * z) ⁻¹' {z | D.H (inc N) z} := fun a => by simp
    refine (continuousWithinAt_const (b := characterRep₂ D l g)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds m), self_mem_nhdsWithin] with z hz hk
    have hq : D.gal (g⁻¹ * z) ∈ Gal k := by rw [map_mul, map_inv]; exact mul_mem (inv_mem ((b g).1 hg)) ((b z).1 hk)
    have := mul g (g⁻¹ * z) ((b g).1 hg) hq
    rwa [mul_inv_cancel_left, one _ hq ((((B.bridge N).2 D).1 _).1 hz), mul_one] at this
theorem l_gal (l : Gal k →* ℂˣ) (N : Fld) (fd : FiniteDimensional ℚ N) (hl : ∀ g : Gal k, (g : GQ) ∈ Gal N → l g = 1) :
    ∃ X, AutomorphicTensorProduct.Unit X ∧ ∀ i, (fam D B.weil).Θ k X i = restrictConjCharacter ((fam D B.weil).pt k i).W 1 (subgroupExtendByZero₃ fun g => (l g : ℂ)) := by
  obtain ⟨X, h⟩ := (B.lawsA k).aut _ _ (characterRep_isRep B l N fd hl)
  refine ⟨X, h.1, fun i => funext fun σ => ?_⟩
  by_cases s : σ ∈ ((fam D B.weil).pt k i).W
  · refine (th_on B i h s).uniq B.circle ((LaurentEvaluation.const _ _).congr fun c => ?_)
    refine Eq.trans ?_ (dif_pos s).symm
    show (characterRep₂ D l _).trace = subgroupExtendByZero₃ (fun g => (l g : ℂ)) (1⁻¹ * σ * 1)
    rw [Matrix.trace_fin_one, inv_one, one_mul, mul_one]
    exact congrArg (subgroupExtendByZero₃ fun g => (l g : ℂ)) (B.weil.gal _ _ σ c (inW B _ s))
  · rw [th_off B i h s, restrictConjCharacter, subgroupExtendByZero₃, dif_neg s]
end CharacterFamily

theorem s_family : St_family := fun ev inner indRep ind D B k _ =>
  ⟨fun _ i => CharacterFamily.ic_theta B i, fun _ _ i => CharacterFamily.l_add B i, fun _ i => CharacterFamily.l_sph B i, fun _ _ => CharacterFamily.exists_wTen_and_theta_eq_mul B, fun _ i => CharacterFamily.l_dual B i, CharacterFamily.l_gal B,
    ind ev indRep D B k, fun A => (inner D B k A).1, fun _ => CharacterFamily.l_eqn B⟩

end LocalLanglandsTheory
