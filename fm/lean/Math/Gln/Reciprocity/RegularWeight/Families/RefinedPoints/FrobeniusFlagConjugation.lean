import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.RamifiedExtension

open scoped Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight
namespace FlagConjugationIdentification
variable {p : ℕ} [Fact p.Prime]

theorem one_conj (g : Γ p) : (1 : Γ p)⁻¹ * g * 1 = g := by simp

theorem semistable_conj_of_isOpen {n : ℕ} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {x y : LRep p n} (X : GL (Fin n) (Qp p))
    (hc : ∀ g ∈ H, y g = X * x g * X⁻¹) (h : SSt H x) : SSt H y :=
  ((PadicHodge.local_admissibility_laws p).res n H H x y X 1 hH (fun g hg => by rw [one_conj]; exact hg)
    (fun g hg => by rw [one_conj]; exact hc g hg)).2.1 h

theorem hasWeilDeligneFlag_of_conj {n f : ℕ} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {x y : LRep p n}
    {a : Fin (n + 1) → Qp p} (X : GL (Fin n) (Qp p)) (hc : ∀ g ∈ H, x g = X * y g * X⁻¹)
    (h : SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f x a) : SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f y a := by
  have hc' : ∀ g ∈ H, y g = X⁻¹ * x g * X⁻¹⁻¹ := fun g hg => by
    rw [hc g hg, inv_inv]; group
  refine ⟨semistable_conj_of_isOpen hH X⁻¹ hc' h.1, fun r N hW => ?_⟩
  have hW' := ((PadicHodge.local_admissibility_laws p).res n H H y x X 1 hH (fun g hg => by rw [one_conj]; exact hg)
    (fun g hg => by rw [one_conj]; exact hc g hg)).2.2.2.2 r N hW
  simp only [one_conj] at hW'
  exact h.2 r N hW'

theorem prod_ratio_telescope {N : ℕ} (a : ℕ → Qp p) (hne : ∀ i ≤ N, a i ≠ 0) (h0 : a 0 = 1) :
    ∀ i ≤ N, (∏ l : Fin N, if l.val < i then a (l.val + 1) / a l.val else 1) = a i := by
  intro i hi
  rw [Fin.prod_univ_eq_prod_range (fun l => if l < i then a (l + 1) / a l else 1) N, ← Finset.prod_filter]
  have hf : (Finset.range N).filter (fun l => l < i) = Finset.range i := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]
  clear hf
  induction i with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (by omega)]
    have := hne k (by omega)
    field_simp

end FlagConjugationIdentification
end ChangeOfWeight
