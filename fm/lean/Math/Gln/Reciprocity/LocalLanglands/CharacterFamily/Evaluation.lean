import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.CharacterFamily.LaurentPolynomials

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

def rt (x : Pt) (σ : GQ) : ℂ := nrm x.k x.P (1 / 2) σ
theorem nrm_half (x : Pt) (m : ℤ) (σ : GQ) : nrm x.k x.P ((m : ℂ) / 2) σ = rt x σ ^ m := by
  unfold rt nrm
  rw [← Complex.cpow_int_mul]; congr 1; ring
theorem rt_ne_zero₄ (x : Pt) (σ : GQ) : rt x σ ≠ 0 := fun e => by
  have h := (LocalCoefficients.wlf.weil.phi x).2.2.1
  have := ((Complex.cpow_eq_zero_iff _ _).1 e).1
  have : x.q = 0 := Nat.cast_eq_zero.1 this
  omega
theorem deg_inv' (x : Pt) {σ : GQ} (h : σ ∈ x.W) : deg x.k x.P σ⁻¹ = -deg x.k x.P σ := by
  have a := LocalCoefficients.wlf.weil.mul x 1 (one_mem _) 1 (one_mem _)
  have b := LocalCoefficients.wlf.weil.mul x σ h σ⁻¹ (inv_mem h)
  rw [mul_one] at a
  rw [mul_inv_cancel] at b
  omega
theorem inv_rt_inv (x : Pt) {σ : GQ} (h : σ ∈ x.W) : (rt x σ⁻¹)⁻¹ = rt x σ := by
  unfold rt nrm
  rw [deg_inv' x h, ← Complex.cpow_neg]; congr 1; push_cast; ring

theorem ev_iff {x : Pt} {F : GQ → SU2 → ℂ} {θ : GQ → ℂ} : IsLaurentEvaluation x F θ ↔ (∀ σ ∉ x.W, θ σ = 0) ∧ ∀ σ ∈ x.W, LaurentEvaluation (rt x σ) (F σ) (θ σ) := by
  simp only [IsLaurentEvaluation, LaurentEvaluation, ev, nrm_half]
theorem ev_uniq (C : St_circle) {x F θ θ'} (h : IsLaurentEvaluation x F θ) (h' : IsLaurentEvaluation x F θ') : θ = θ' := by
  rw [ev_iff] at h h'
  funext σ
  by_cases s : σ ∈ x.W
  · exact (h.2 σ s).uniq C (h'.2 σ s)
  · rw [h.1 σ s, h'.1 σ s]
theorem thW_apply (x : Pt) (M) (σ : GQ) : thW x M σ = (M.map fun a => a.1.1 σ * rt x σ ^ a.2).sum := by
  unfold thW
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons a M ih => simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, Pi.mul_apply, ih, nrm_half]
theorem irr_off {x : Pt} (a : BoundedIrreducibleWeilCharacter x.k x.P) {σ : GQ} (s : σ ∉ x.W) : a.1 σ = 0 := by
  obtain ⟨n, ρ, -, -, -, e⟩ := a.2
  rw [e]; exact dif_neg s
theorem ev_thW_of_isWt {x F M} (h : IsWt x F M) : IsLaurentEvaluation x F (thW x M) := by
  refine ev_iff.2 ⟨fun σ s => ?_, fun σ s => ⟨M.map fun a => (a.1.1 σ, a.2), fun c t hc => ?_, ?_⟩⟩
  · rw [thW_apply]
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hy
    rw [irr_off a.1 s, zero_mul]
  · rw [h σ s c t hc, ev, Multiset.map_map]; rfl
  · rw [thW_apply, ev, Multiset.map_map]; rfl

variable {D : Datum} (B : Base D) {k : Fld} [NumberField k]
include B
theorem weil_of {p x} (hP : (D.prime p x).IsMaximal) {σ : GQ} (s : σ ∈ (PolarisedDeformation.pt k _ hP).W) :
    D.Weil (inc k) (PolarisedDeformation.pt k _ hP).v p x σ (deg k (D.prime p x) σ) := (((B.bridge k).2 D).2 p x hP _ σ _).2 ⟨rfl, s, rfl⟩
theorem inW {p x} (hP : (D.prime p x).IsMaximal) {σ : GQ} (s : σ ∈ (PolarisedDeformation.pt k _ hP).W) : D.MemWeilGroup p x σ :=
  (B.weil.inW k _ _ p x σ _ (weil_of B hP s)).1
theorem loc_mem_of_mem_weilGroup {p x} (hP : (D.prime p x).IsMaximal) {σ : GQ} (s : σ ∈ (PolarisedDeformation.pt k _ hP).W) (c) : D.H (inc k) (D.loc p x σ c) :=
  (B.weil.inW k _ _ p x σ _ (weil_of B hP s)).2 c
theorem ev_theta {A : Isob k} {n} {ρ : D.Z → Mat n} (i) (h : IsAttachedParameter A D ρ) :
    IsLaurentEvaluation ((fam D B.weil).pt k i) (fun σ c => (ρ (D.loc i.1 i.2 σ c)).trace) ((fam D B.weil).Θ k A i) := by
  obtain ⟨M, hM, -⟩ := B.wt B.circle B.bridge D B.weil k n ρ i.1 i.2 (B.weil.max i.1 i.2).1 h.2.1
  refine Classical.epsilon_spec (p := fun θ => ∀ n (ρ : D.Z → Mat n), IsAttachedParameter A D ρ →
    IsLaurentEvaluation (PolarisedDeformation.pt k _ (B.weil.max i.1 i.2).1) (fun σ c => (ρ (D.loc i.1 i.2 σ c)).trace) θ) ⟨thW _ M, fun n' ρ' h' => ?_⟩ n ρ h
  refine ev_thW_of_isWt fun σ s c t hc => ?_
  exact (((B.lawsA k).inj _ _ ρ' ρ A A h' h).1 rfl _ (loc_mem_of_mem_weilGroup B _ s c)).trans (hM σ s c t hc)
end CharacterFamily

theorem s_ev : St_ev := fun C => ⟨fun _ _ _ _ => CharacterFamily.ev_uniq C, fun _ _ _ => CharacterFamily.ev_thW_of_isWt, fun _ B _ _ _ _ _ i => CharacterFamily.ev_theta B i⟩

end LocalLanglandsTheory
