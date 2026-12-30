import Gln.Reciprocity.LocalLanglands.Induction.InducedRepresentation

set_option backward.isDefEq.respectTransparency false
open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace LocalLanglandsTheory.Ind
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob)

theorem sum_sum {ι α : Type} (s : Finset ι) (L : ι → Multiset α) (f : α → ℂ) : ((∑ i ∈ s, L i).map f).sum = ∑ i ∈ s, ((L i).map f).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]

end LocalLanglandsTheory.Ind

namespace LocalLanglandsTheory
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal)

theorem s_ind : St_ind := by
  intro ev ir D B k _ c
  obtain ⟨uniq, -, hev⟩ := ev B.circle
  obtain ⟨fin, y, hy, hr⟩ := ir D B k c.K c.le
  letI := Fintype.ofFinite (Emb k c.K)
  obtain ⟨ρ, hρ⟩ := (B.lawsA c.K).par (isobaricOfHecke c.χ) ((B.chars B.prerequisites₃).1 c.K c.χ 0 c.u (fun _ h => absurd h (Multiset.notMem_zero _))).1
  obtain ⟨m, r, hr, e⟩ := hr _ ρ hρ.2.1
  obtain ⟨A, hA⟩ := (B.lawsA k).aut m r hr
  refine ⟨A, hA.1, fun i => ?_⟩
  obtain ⟨p, x⟩ := i
  have hP : ∀ t : Emb k c.K, D.prime p (x * y t) = (t.out : GQ)⁻¹ • D.prime p x := fun t => by rw [B.weil.move, hy]
  have mk : ∀ (t : Emb k c.K) (g : GQ),
      ((t.out : GQ)⁻¹ * g * t.out ∈ WW c.K (D.prime p (x * y t)) ↔ g ∈ WW k (D.prime p x) ∧ (t.out : GQ)⁻¹ * g * t.out ∈ Gal c.K) ∧
      ((t.out : GQ)⁻¹ * g * t.out ∈ WW c.K (D.prime p (x * y t)) →
        ∀ s, nrm c.K (D.prime p (x * y t)) s ((t.out : GQ)⁻¹ * g * t.out) = nrm k (D.prime p x) s g) := fun t g => by
    rw [hP]
    exact Ind.mackey c.le (B.weil.max p x).1 (hP t ▸ (B.weil.max p (x * y t)).1) t.out.2 g
  refine ⟨fun t => (p, x * y t), hP, congrFun (uniq _ _ _ _ (hev D B k A m r (p, x) hA) ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩)⟩
  · exact finsum_eq_zero_of_forall_eq_zero fun t => (hev D B c.K _ _ ρ (p, x * y t) hρ).1 _ fun h => hσ ((mk t σ).1.1 h).1
  · have hσ' : σ ∈ WW k (D.prime p x) := hσ
    have key : ∀ t : Emb k c.K, ∃ L : Multiset (ℂ × ℤ), (∀ d u, Diag d u →
        (if D.H (inc c.K) ((y t)⁻¹ * D.loc p x σ d * y t) then (ρ ((y t)⁻¹ * D.loc p x σ d * y t)).trace else 0) = (L.map fun a => a.1 * u ^ a.2).sum) ∧
        (fam D B.weil).Θ c.K (isobaricOfHecke c.χ) (p, x * y t) ((t.out : GQ)⁻¹ * σ * t.out) = (L.map fun a => a.1 * nrm k (D.prime p x) ((a.2 : ℂ) / 2) σ).sum := fun t => by
      have hH : ∀ d, D.H (inc c.K) ((y t)⁻¹ * D.loc p x σ d * y t) ↔ (t.out : GQ)⁻¹ * σ * t.out ∈ Gal c.K := fun d => by
        rw [((B.bridge c.K).2 D).1, map_mul, map_mul, map_inv, hy, (Ind.loc_gal B hσ' d).1]
      by_cases h : (t.out : GQ)⁻¹ * σ * t.out ∈ Gal c.K
      · have hw := (mk t σ).1.2 ⟨hσ', h⟩
        obtain ⟨L, h1, h2⟩ := (hev D B c.K _ _ ρ (p, x * y t) hρ).2 _ hw
        refine ⟨L, fun d u hd => ?_, h2.trans ?_⟩
        · rw [if_pos ((hH d).2 h), ← B.weil.conjugation₂, hy]
          exact h1 d u hd
        · exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => congrArg (a.1 * ·) ((mk t σ).2 hw _))
      · refine ⟨0, fun d u _ => ?_, ((hev D B c.K _ _ ρ (p, x * y t) hρ).1 _ fun h' => h ((mk t σ).1.1 h').2).trans ?_⟩
        · rw [if_neg fun h' => h ((hH d).1 h')]
          rfl
        · rfl
    choose L h1 h2 using key
    refine ⟨∑ t, L t, fun d u hd => ?_, ?_⟩
    · rw [Ind.sum_sum]
      exact (e _ (Ind.loc_gal B hσ' d).2).trans ((finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun t _ => h1 t d u hd))
    · rw [Ind.sum_sum]
      exact (finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun t _ => h2 t)

end LocalLanglandsTheory
