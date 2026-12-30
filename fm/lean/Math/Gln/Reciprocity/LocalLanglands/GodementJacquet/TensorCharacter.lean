import Gln.Reciprocity.LocalLanglands.GodementJacquet.Propositions
import Gln.Reciprocity.LocalLanglands.Consequences.GlobalCorrespondence

open NumberField Filter Matrix MeasureTheory
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

theorem exists_diag {t : ℂ} (h : ‖t‖ = 1) : ∃ c, Diag c t := by
  have e : t * conj t = 1 := by rw [Complex.mul_conj', h]; simp
  have e' : conj t * t = 1 := by rw [mul_comm, e]
  refine ⟨⟨!![t, 0; 0, conj t], Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩⟩, rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, e, e']
  · simp [Matrix.det_fin_two, e]

theorem boundedParameterCharacter_eq_zero_of_notMem (x : Pt) (φ : Par x) {σ : GQ} (h : σ ∉ WW x.k x.P) (c : SU2) : boundedParameterCharacter x φ σ c = 0 := by
  refine Multiset.sum_eq_zero fun z hz => ?_
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨n, ρ, -, -, -, e⟩ := a.1.1.2
  rw [show a.1.1.1 σ = 0 from (congrFun e σ).trans (dif_neg h), zero_mul]

theorem chP_mul_of_boundedParameterCharacter (x : Pt) (hq : (x.q : ℂ) ≠ 0) {φ φ' χ : Par x} (h : ∀ a ∈ φ, a.2 = 0) (h' : ∀ a ∈ φ', a.2 = 0) (h'' : ∀ a ∈ χ, a.2 = 0)
    (e : ∀ σ ∈ WW x.k x.P, ∀ c, boundedParameterCharacter x χ σ c = boundedParameterCharacter x φ σ c * boundedParameterCharacter x φ' σ c) : chP x χ = chP x φ * chP x φ' := by
  funext σ
  have d (ω : Par x) := Root.diff_sum ω (fun a z => a.1.1.1 σ * Root.sy a.1.2 z) fun a => (Root.differentiable_sy _).const_mul _
  rw [Pi.mul_apply, GlobalCorrespondence₂.chP_eq_sum_mul_sy x hq h, GlobalCorrespondence₂.chP_eq_sum_mul_sy x hq h', GlobalCorrespondence₂.chP_eq_sum_mul_sy x hq h'']
  refine congrFun (Root.eq_of_axis (d χ) ((d φ).mul (d φ')) fun r => ?_) _
  obtain ⟨c, hc⟩ := exists_diag (Complex.norm_exp_ofReal_mul_I r)
  have : boundedParameterCharacter x χ σ c = boundedParameterCharacter x φ σ c * boundedParameterCharacter x φ' σ c := by
    by_cases k : σ ∈ WW x.k x.P
    · exact e σ k c
    · rw [boundedParameterCharacter_eq_zero_of_notMem x χ k, boundedParameterCharacter_eq_zero_of_notMem x φ k, zero_mul]
  simp only [boundedParameterCharacter, GlobalCorrespondence₂.tr_sym _ hc, Root.sum_exp_pow_mul_conj_pow_eq_sy] at this
  exact this

theorem snd_eq_zero_of_mem_tenP {x : Pt} {φ φ' : Par x} (h : ∀ a ∈ φ, a.2 = 0) (h' : ∀ a ∈ φ', a.2 = 0) : ∀ a ∈ tenP φ φ', a.2 = 0 := fun z hz => by
  obtain ⟨a, ha, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨b, hb, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hz
  show a.2 + b.2 = 0
  rw [h a ha, h' b hb, add_zero]

theorem j_tensor_of (q : ∀ x : Pt, 1 < x.q) (support : LocalLanglandsCorrespondence.ExP) (iff : ∀ (x : Pt) (φ φ' : Par x), chP x φ = chP x φ' → sup φ = sup φ')
    (ten : ∀ (x : Pt) (φ φ' : Par x), chP x (tenP φ φ') = chP x φ * chP x φ') : J_tensor := fun x φ φ' χ h h' h'' e =>
  support x _ _ (fun a ha => by rw [h'' a ha]; norm_num) (fun a ha => by rw [snd_eq_zero_of_mem_tenP h h' a ha]; norm_num)
    (iff x _ _ ((chP_mul_of_boundedParameterCharacter x (Nat.cast_ne_zero.2 (zero_lt_one.trans (q x)).ne') h h' h'' e).trans (ten x φ φ').symm))

end LocalLanglandsTheory
