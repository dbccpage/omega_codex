import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.SymmetricPowerUnitary
import Gln.Results.Clauses.AutomorphicForms.Transfer.Existence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory WeilDeligneTheory

theorem enumerate {α : Type} (M : Multiset α) : ∃ (r : ℕ) (a : Fin r → α), M = Finset.univ.val.map a :=
  M.inductionOn fun l => ⟨_, l.get, by simp [Fin.univ_val_map]⟩

theorem on_sym (j : ℕ) : ∃ g : GL (Fin (j + 1)) ℂ, IsUnitaryRepOnSubgroup ⊤ fun c : SU2 => g.val * TotallyRealAndCMFunctoriality.symPowerMatrix j c.val * g⁻¹.val :=
  (sym_unitary j).imp fun g h => ⟨fun a _ b _ => by
    rw [show TotallyRealAndCMFunctoriality.symPowerMatrix j (a * b).val = _ from TotallyRealAndCMFunctoriality.symPowerMatrix_mul j a.val b.val]
    simp only [mul_assoc, Units.inv_mul_cancel_left], fun c _ => h c, fun _ a => (a trivial).elim⟩

variable {x : Pt} {r : ℕ} {a : Fin r → IrrF x} {d : Fin r → ℕ} {τ : ∀ i, x.W →* LocalLanglandsTheory.Mat (d i)}

theorem character_blocks (h : ∀ i, ch (τ i) = (a i).1.1) (g : x.W × SU2) :
    (blockDiagonal' fun i => τ i g.1 ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (a i).2 g.2.val).trace = boundedParameterCharacter x (Finset.univ.val.map fun i => (a i, (0 : ℝ))) g.1 g.2 := by
  rw [trace_blockDiagonal', boundedParameterCharacter, Multiset.map_map]
  refine Finset.sum_congr rfl fun i _ => (trace_kronecker ..).trans (congrArg (· * _) ?_)
  exact ((congrFun (h i) g.1).symm.trans (dif_pos g.1.2)).symm

theorem exists_blocks {n : ℕ} {F : x.W × SU2 → LocalLanglandsTheory.Mat n} (o : IsUnitaryRepOnSubgroup ⊤ F) {φ : Par x} (b : ∀ y ∈ φ, y.2 = 0) (t : ∀ g, (F g).trace = boundedParameterCharacter x φ g.1 g.2) :
    ∃ (r : ℕ) (a : Fin r → IrrF x) (d : Fin r → ℕ) (τ : ∀ i, x.W →* LocalLanglandsTheory.Mat (d i)), φ = Finset.univ.val.map (fun i => (a i, (0 : ℝ))) ∧
      (∀ i, Irred (τ i) ∧ ch (τ i) = (a i).1.1) ∧ Iso F fun g => blockDiagonal' fun i => τ i g.1 ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (a i).2 g.2.val := by
  obtain ⟨r, a, rfl⟩ : ∃ (r : ℕ) (a : Fin r → IrrF x), φ = Finset.univ.val.map fun i => (a i, (0 : ℝ)) := by
    obtain ⟨r, a, rfl⟩ := enumerate φ
    exact ⟨r, fun i => (a i).1, Multiset.map_congr rfl fun i m => Prod.ext rfl (b _ (Multiset.mem_map_of_mem _ m))⟩
  choose e σ _ irr _ c using fun i => (a i).1.2
  let R : x.W →* LocalLanglandsTheory.Mat n := ⟨⟨fun w => F (w, 1), o.one⟩, fun w w' => (congrArg F (by simp)).trans (o.mul (w, 1) trivial (w', 1) trivial)⟩
  obtain ⟨M, m1, m2⟩ := Lift.UnitaryBrauerNesbitt.dec n R fun w => (o.inv (w, 1)).symm.trans (congrArg F (by simp))
  let θ (i) : IrreducibleCharacters ℂ x.W := ⟨trc (σ i), _, σ i, irr i, rfl⟩
  have eM : M = ∑ i, Multiset.replicate ((a i).2 + 1) (θ i) := WeilDeligneTheory.multiset_map_sum_injective (WeilDeligneTheory.linearIndependent_irreducibleCharacters (E := ℂ) (H := x.W)) (m1.trans (by
    show _ = (Multiset.map (fun θ : IrreducibleCharacters ℂ x.W => θ.1) _).sum
    rw [Transfer.multiset_map_finset_sum₃, Multiset.sum_sum]
    funext w
    refine (t (w, 1)).trans ((character_blocks (fun i => (c i).symm) (w, 1)).symm.trans ?_)
    rw [trace_blockDiagonal', Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => (trace_kronecker ..).trans ?_
    rw [Multiset.map_replicate, Multiset.sum_replicate, show TotallyRealAndCMFunctoriality.symPowerMatrix (a i).2 (1 : SU2).val = 1 from TotallyRealAndCMFunctoriality.symPowerMatrix_one _, trace_one, Fintype.card_fin, mul_comm, ← nsmul_eq_mul]
    rfl))
  choose d τ _ i u e' _ using fun i => m2 (θ i) (eM ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, Multiset.mem_replicate.2 ⟨Nat.succ_ne_zero _, rfl⟩⟩)
  have c' (i) : ch (τ i) = (a i).1.1 := (congrArg subgroupExtendByZero₃ (e' i).symm).trans (c i).symm
  choose g on using fun i => on_sym (a i).2
  have j : Iso (fun y : x.W × SU2 => blockDiagonal' fun i => τ i y.1 ⊗ₖ ((g i).val * TotallyRealAndCMFunctoriality.symPowerMatrix (a i).2 y.2.val * (g i)⁻¹.val))
      fun y => blockDiagonal' fun i => τ i y.1 ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (a i).2 y.2.val := by
    refine ⟨blockDiagonal' fun i => (1 : LocalLanglandsTheory.Mat (d i)) ⊗ₖ (g i).val, blockDiagonal' fun i => (1 : LocalLanglandsTheory.Mat (d i)) ⊗ₖ (g i)⁻¹.val, ?_, ?_, fun y => ?_⟩
    · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
      exact congrArg _ (funext fun i => by rw [← mul_kronecker_mul, Units.mul_inv, mul_one, one_kronecker_one]; rfl)
    · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
      exact congrArg _ (funext fun i => by rw [← mul_kronecker_mul, Units.inv_mul, mul_one, one_kronecker_one]; rfl)
    · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
      exact congrArg _ (funext fun i => by rw [← mul_kronecker_mul, ← mul_kronecker_mul, Units.inv_mul_cancel_right, mul_one, one_mul])
  have oτ (i) : IsUnitaryRepOnSubgroup ⊤ (τ i) := ⟨fun _ _ _ _ => map_mul .., fun w _ => by rw [u i w, ← map_mul, inv_mul_cancel, map_one], fun _ a => (a trivial).elim⟩
  refine ⟨r, a, d, τ, rfl, fun l => ⟨i l, c' l⟩, ((iso_iff o (.blocks fun l => ?_)).2 fun y _ => ?_).trans j⟩
  · exact ((oτ l).top (f := Prod.fst) (fun _ => trivial) fun _ _ => rfl).tensor ((on l).top (f := Prod.snd) (fun _ => trivial) fun _ _ => rfl)
  · rw [j.character, character_blocks c', t]

end MainClauses.ArithmeticGeometry.Param
