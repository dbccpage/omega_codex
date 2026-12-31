import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.WeilDeligneStatement
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.SpecialRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param.Deligne
open WeilDeligneTheory LocalLanglandsTheory

theorem form {x : Pt} {n r : ℕ} {l : x.W × SU2 → LocalLanglandsTheory.Mat n} (ss : ∀ g, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple (l g)) {a : Fin r → IrrF x} {d : Fin r → ℕ} {τ : ∀ i, x.W →* LocalLanglandsTheory.Mat (d i)}
    (h : ∀ i, Irred (τ i) ∧ ch (τ i) = (a i).1.1) (e : Iso l fun g => blockDiagonal' fun i => τ i g.1 ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (a i).2 g.2.val) :
    (∃ V : WeilDeligneRep₂ x.k x.P ℂ n, IsWeilDeligneOf x l V) ∧ ∀ V : WeilDeligneRep₂ x.k x.P ℂ n, IsWeilDeligneOf x l V ↔ V.IsFrobeniusSemisimple ∧ V.par = Finset.univ.val.map fun i => (a i, (0 : ℝ)) := by
  have P := Words.parameters
  have c (i) (w : x.W) : (a i).1.1 w = (τ i w).trace := (congrFun (h i).2 w).symm.trans (dif_pos w.2)
  have key (V : WeilDeligneRep₂ x.k x.P ℂ n) : IsWeilDeligneOf x l V → V.IsFrobeniusSemisimple ∧ V.par = Finset.univ.val.map fun i => (a i, (0 : ℝ)) := by
    rintro ⟨r', j, d', σ, e', X, Y, p, q, s⟩
    refine ⟨frobeniusSemisimple_of_blockDiagonal p q s fun w => ?_, TotallyRealAndCMFunctoriality.parameter_ext_of_forall_eq fun t w => (Z_model p q s P.sum P.tensor t w).trans (.trans (torus (a' := fun i => (τ i w).trace) (j' := fun i => (a i).2) (fun u => ?_) t) ?_)⟩
    · obtain ⟨X', Y', -, q', s'⟩ := e'
      exact semisimple_of (ss (w, 1)) q' (s' (w, 1))
    · have := (e'.character (w, u)).symm.trans (e.character (w, u))
      simpa only [trace_blockDiagonal', trace_kronecker] using this
    · rw [Z_apply, Multiset.map_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = (a i).1.1 w * nrm x.k x.P ((0 : ℝ) : ℂ) w * sg (a i).2 t
      rw [c, nrm, Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one]
  have sm (i) : Smooth (τ i) := by
    obtain ⟨m, σ, s, irr, -, u⟩ := (a i).1.2
    obtain ⟨X, Y, p, -, v⟩ := WeilDeligneTheory.bn' (h i).1 irr (funext fun w => (c i w).symm.trans ((congrFun u w).trans (dif_pos w.2)))
    exact s.imp fun K k => ⟨k.1, fun w y z => by rw [← Matrix.mul_one (τ i w), ← p, ← Matrix.mul_assoc, v, k.2 w y z, Matrix.mul_one]⟩
  obtain ⟨f⟩ : Nonempty ((Σ i, Fin (d i) × Fin ((a i).2 + 1)) ≃ Fin n) :=
    let ⟨_, _, p, q, _⟩ := e
    Fintype.card_eq.1 (card_eq p q)
  obtain ⟨U, u⟩ := exists_model (j := fun i => (a i).2) sm f
  have i : Iso (fun g : Option x.W => g.elim U.N U.ρ) fun g => blockDiagonal' fun i => block (τ i) (a i).2 g :=
    ⟨(1 : Matrix _ _ ℂ).submatrix f.symm (Equiv.refl _), (1 : Matrix _ _ ℂ).submatrix (Equiv.refl _) f.symm,
      by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv], by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv], fun g => by
        beta_reduce
        rw [u, reindex_apply, submatrix_mul_equiv, Matrix.mul_one, one_submatrix_mul]
        rfl⟩
  have hU : IsWeilDeligneOf x l U := ⟨r, _, d, τ, e, i⟩
  refine ⟨⟨U, hU⟩, fun V => ⟨key V, fun k => ⟨r, _, d, τ, e, Iso.trans ?_ i⟩⟩⟩
  obtain ⟨X, p, q⟩ := (P.classes.inj x n U V).2 (key U hU).1 k.1 ((key U hU).2.trans k.2.symm)
  exact ⟨X.val, X⁻¹.val, X.mul_inv, X.inv_mul, fun g => g.rec p.symm fun w => (q w).symm⟩

end MainClauses.ArithmeticGeometry.Param.Deligne

open MainClauses.ArithmeticGeometry.Param in
theorem MainClauses.ArithmeticGeometry.weilDeligneForm : MainClauses.ArithmeticGeometry.WeilDeligneForm := fun D _ k _ n A ρ h p x hP => by
  obtain ⟨r, a, d, τ, e, i, j⟩ := h.finite p x hP
  rw [e]
  refine Deligne.form (x := WeilDeligneTheory.ptP k inferInstance (D.prime p x) hP) (fun g => Deligne.semisimple_normal ?_) i j
  by_cases m : D.loc p x g.1 g.2 ∈ (CharactersWithLocalConditions.Gal k).comap D.gal
  · exact (mul_eq_one_comm.1 ((on_mat ρ).unitary _ m)).trans ((on_mat ρ).unitary _ m).symm
  · rw [(on_mat ρ).off _ m, Matrix.zero_mul, Matrix.mul_zero]
