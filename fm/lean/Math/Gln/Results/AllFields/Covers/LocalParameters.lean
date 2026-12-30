import Gln.Results.AllFields.Covers.Steps
import Gln.Results.AllFields.Covers.BlockMatrices
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.SpecialRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory Blocks
open MainClauses.ArithmeticGeometry.Param (Iso IsWeilDeligneOf)

theorem complexCharacter_mul_eq_add (l : ℤ) (z : ℂ) (y : ℝ) (u : ℂˣ) : chC 0 y u * chC l z u = chC l (z + y) u := by
  simp only [chC, mul_add, cpow_add _ _ (FunctorialOperations.norm_ne u), zpow_zero]
  ring

theorem s_local : St_local := fun D pos P k _ n s d x r f ρ h ss iso => by
  refine ⟨ss, fun p y hP => ?_, fun y => ?_, fun y w e => ?_⟩
  · choose R a d' τ e i j using fun l => (h l).finite p y hP
    let E := (finSigmaFinEquiv (n := R)).symm
    refine ⟨_, fun t => (a (E t).1 (E t).2, x (E t).1), fun t => d' (E t).1 (E t).2, fun t => τ (E t).1 (E t).2, ?_, fun t => i _ _, ?_⟩
    · refine (bind_sum ..).trans (.trans (Finset.sum_congr rfl fun l _ => ?_) (sum_sigma E fun l m => (a l m, x l)))
      refine (FunctorialOperations.recF_twist (ptP k inferInstance _ hP) (f l) (x l)).trans ((congrArg _ (e l)).trans ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun m _ => ?_)))
      exact Prod.ext rfl (zero_add _)
    · refine iso_congr (((iso.comp fun g : WW k (D.prime p y) × SU2 => D.loc p y g.1 g.2).trans (iso_blocks fun l => iso_smul _ (j l))).trans
        (iso_flatten E (fun l (g : WW k (D.prime p y) × SU2) => exp (x l * pos (D.loc p y g.1 g.2) : ℝ)) fun l m g => τ l m g.1 ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (a l m).2 g.2.val)) fun g => ?_
      refine congrArg _ (funext fun t => .trans ?_ (smul_kronecker ..).symm)
      rw [ofReal_mul, P.finite k p y g.2 _ g.1 g.1.2]
  · choose R a e j using fun l => (h l).complex y
    let E := (finSigmaFinEquiv (n := R)).symm
    refine ⟨_, fun t => ((a (E t).1 (E t).2).1, (a (E t).1 (E t).2).2 + x (E t).1), ?_, ?_⟩
    · refine (bind_sum ..).trans (.trans (Finset.sum_congr rfl fun l _ => ?_) (sum_sigma E fun l m => ((a l m).1, (a l m).2 + x l)))
      exact (Transfer.pE_map_normTwist (f l) (x l) _).trans ((congrArg _ (e l)).trans (Multiset.map_map ..))
    · refine iso_congr (((iso.comp fun u : ℂˣ => y⁻¹ * D.ι u * y).trans (iso_blocks fun l => iso_smul _ (j l))).trans
        (iso_diagonal E (fun l (u : ℂˣ) => exp (x l * pos (y⁻¹ * D.ι u * y) : ℝ)) fun l m u => chC (a l m).1 (a l m).2 u)) fun u => ?_
      exact congrArg _ (funext fun t => (congrArg (· * _) (P.real y _ (some u))).trans (complexCharacter_mul_eq_add ..))
  · choose R S a b e j using fun l => (h l).real y w e
    let E := (finSigmaFinEquiv (n := R)).symm
    let E' := (finSigmaFinEquiv (n := S)).symm
    refine ⟨_, _, fun t => (a (E t).1 (E t).2, x (E t).1), fun t => (b (E' t).1 (E' t).2, x (E' t).1), ?_, ?_⟩
    · refine (bind_sum ..).trans (.trans (Finset.sum_congr rfl fun l _ => ?_) (Finset.sum_add_distrib.trans (congrArg₂ (· + ·)
        (sum_sigma E fun l m => ((.inl (a l m), x l) : SymmetricPowerDeduction.RI × ℝ)) (sum_sigma E' fun l m => ((.inr (b l m), x l) : SymmetricPowerDeduction.RI × ℝ)))))
      refine ((Grand.shift_twist (f l) (x l)).2.1 w).trans ((congrArg _ (e l)).trans ((Multiset.map_add ..).trans (congrArg₂ (· + ·) ?_ ?_)))
      all_goals exact (Multiset.map_map ..).trans (Multiset.map_congr rfl fun m _ => Prod.ext rfl (zero_add _))
    · refine (iso_congr ((iso.comp fun g : Option ℂˣ => y⁻¹ * g.elim D.j D.ι * y).trans (iso_blocks fun l => iso_smul _ (j l))) fun g => ?_).trans
        ((iso_split _ _).trans (iso_sum (iso_diagonal E (fun l => realWeilModulus (x l)) fun l m => Param.realWeilUnitaryCharacter (a l m))
          (iso_equal E' (fun l => realWeilModulus (x l)) fun l m => Param.realInducedRep (b l m))))
      refine congrArg _ (funext fun l => ?_)
      rw [P.real, fromBlocks_smul, smul_zero, smul_zero]

theorem s_character : St_character := fun D k _ n A ρ h p x c hP σ m => by
  obtain ⟨r, a, d, τ, e, i, j⟩ := h.finite p x hP
  rw [FunctorialOperations.characterAt, dif_pos hP, e, FunctorialOperations.character, Multiset.map_map]
  refine (j.character (⟨σ, m⟩, c)).trans ((trace_blockDiagonal' _).trans (Finset.sum_congr rfl fun l _ => (trace_kronecker ..).trans (congrArg (· * _) ?_)))
  exact (trace_smul ..).trans ((mul_comm _ _).trans (congrArg (· * _) ((congrFun (i l).2 σ).symm.trans (dif_pos m)).symm))

open MainClauses.ArithmeticGeometry.Param.Deligne in
theorem form {x : Pt} {n r : ℕ} {l : x.W × SU2 → LocalLanglandsTheory.Mat n} (ss : ∀ g, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple (l g)) {a : Fin r → IrrF x × ℝ} {d : Fin r → ℕ} {τ : ∀ i, x.W →* LocalLanglandsTheory.Mat (d i)}
    (h : ∀ i, Irred (τ i) ∧ ch (τ i) = (a i).1.1.1)
    (e : Iso l fun g => blockDiagonal' fun i => twR (weilNormHom weil x (a i).2) (τ i) g.1 ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (a i).1.2 g.2.val) :
    (∃ V : WeilDeligneRep₂ x.k x.P ℂ n, IsWeilDeligneOf x l V) ∧ ∀ V : WeilDeligneRep₂ x.k x.P ℂ n, IsWeilDeligneOf x l V ↔ V.IsFrobeniusSemisimple ∧ V.par = Finset.univ.val.map a := by
  have P := Words.parameters
  have c (i) (w : x.W) : (a i).1.1.1 w = (τ i w).trace := (congrFun (h i).2 w).symm.trans (dif_pos w.2)
  have key (V : WeilDeligneRep₂ x.k x.P ℂ n) : IsWeilDeligneOf x l V → V.IsFrobeniusSemisimple ∧ V.par = Finset.univ.val.map a := by
    rintro ⟨r', j, d', σ, e', X, Y, p, q, s⟩
    refine ⟨frobeniusSemisimple_of_blockDiagonal p q s fun w => ?_, TotallyRealAndCMFunctoriality.parameter_ext_of_forall_eq fun t w => (Z_model p q s P.sum P.tensor t w).trans
      (.trans (torus (a' := fun i => (twR (weilNormHom weil x (a i).2) (τ i) w).trace) (j' := fun i => (a i).1.2) (fun u => ?_) t) ?_)⟩
    · obtain ⟨X', Y', -, q', s'⟩ := e'
      exact semisimple_of (ss (w, 1)) q' (s' (w, 1))
    · have := (e'.character (w, u)).symm.trans (e.character (w, u))
      simpa only [trace_blockDiagonal', trace_kronecker] using this
    · rw [Z_apply, Multiset.map_map]
      refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
      exact (trace_smul ..).trans ((mul_comm _ _).trans (congrArg (· * _) (c i w).symm))
  have sm (i) : Smooth (τ i) := by
    obtain ⟨m, σ, s, irr, -, u⟩ := (a i).1.1.2
    obtain ⟨X, Y, p, -, v⟩ := WeilDeligneTheory.bn' (h i).1 irr (funext fun w => (c i w).symm.trans ((congrFun u w).trans (dif_pos w.2)))
    exact s.imp fun K k => ⟨k.1, fun w y z => by rw [← Matrix.mul_one (τ i w), ← p, ← Matrix.mul_assoc, v, k.2 w y z, Matrix.mul_one]⟩
  obtain ⟨f⟩ : Nonempty ((Σ i, Fin (d i) × Fin ((a i).1.2 + 1)) ≃ Fin n) :=
    let ⟨_, _, p, q, _⟩ := e
    Fintype.card_eq.1 (card_eq p q)
  obtain ⟨U, u⟩ := exists_model (j := fun i => (a i).1.2) (fun i => (sm i).tw weil (a i).2) f
  have i : Iso (fun g : Option x.W => g.elim U.N U.ρ) fun g => blockDiagonal' fun i => block (twR (weilNormHom weil x (a i).2) (τ i)) (a i).1.2 g :=
    iso_symm (iso_equiv f.symm fun g s t => congrFun (congrFun (u g) s) t)
  have hU : IsWeilDeligneOf x l U := ⟨r, _, d, _, e, i⟩
  refine ⟨⟨U, hU⟩, fun V => ⟨key V, fun k => ⟨r, _, d, _, e, Iso.trans ?_ i⟩⟩⟩
  obtain ⟨X, p, q⟩ := (P.classes.inj x n U V).2 (key U hU).1 k.1 ((key U hU).2.trans k.2.symm)
  exact ⟨X.val, X⁻¹.val, X.mul_inv, X.inv_mul, fun g => g.rec p.symm fun w => (q w).symm⟩

theorem s_weilDeligne : St_weilDeligne := fun D k _ n A ρ p x hP h ss => by
  obtain ⟨r, a, d, τ, e, i, j⟩ := h.finite p x hP
  rw [e]
  exact form (x := ptP k inferInstance (D.prime p x) hP) (fun g => ss _) i j

end MainClauses.ArithmeticGeometry.AllSums
