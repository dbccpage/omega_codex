import Gln.Reciprocity.FontaineMazur.Local.Infinity.ComplexCharacters
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.MatrixCoefficient

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace FontaineMazurTheory.Local.Infinity.Member

variable {Γ : Type} [CommGroup Γ] {r : ℕ} (U : Γ →* Matrix (Fin r) (Fin r) ℂ)

theorem exists_eigenvector (W : Submodule ℂ (Fin r → ℂ)) (ne : W ≠ ⊥) (keeps : ∀ z, ∀ v ∈ W, U z *ᵥ v ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ z, ∃ c : ℂ, U z *ᵥ v = c • v := by
  induction W using WellFoundedLT.induction with | _ W ih => ?_
  by_cases! all : ∀ z, ∃ c, W ≤ Module.End.eigenspace (U z).mulVecLin c
  · obtain ⟨v, m, ne⟩ := W.ne_bot_iff.1 ne
    exact ⟨v, m, ne, fun z => (all z).imp fun _ h => Module.End.mem_eigenspace_iff.1 (h m)⟩
  obtain ⟨z, h⟩ := all
  have := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((U z).mulVecLin.restrict (keeps z))
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine (ih _ (inf_lt_left.2 (h c)) ((Submodule.ne_bot_iff _).2 ⟨v, ⟨v.2, Module.End.mem_eigenspace_iff.2
    (congrArg Subtype.val hv.apply_eq_smul)⟩, by simpa using hv.2⟩) fun y x m => ⟨keeps y x m.1, Module.End.mem_eigenspace_iff.2 ?_⟩).imp
    fun _ => And.imp_left (·.1)
  rw [mulVecLin_apply, mulVec_mulVec, ← map_mul, mul_comm, map_mul, ← mulVec_mulVec, ← mulVec_smul]
  exact congrArg _ (Module.End.mem_eigenspace_iff.1 m.2)

theorem exists_diagonal (unitary : ∀ z, U z ∈ unitaryGroup (Fin r) ℂ) :
    ∃ Q ∈ unitaryGroup (Fin r) ℂ, ∃ χ : Γ → Fin r → ℂ, ∀ z, U z * Q = Q * diagonal (χ z) := by
  have adj z : (U z⁻¹)ᴴ = U z := left_inv_eq_right_inv (unitary z⁻¹).1 (by simp [← map_mul])
  have key n (le : n ≤ r) : ∃ b : Fin n → Fin r → ℂ, (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      ∀ z i, ∃ c : ℂ, U z *ᵥ b i = c • b i := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨b, orth, eigen⟩ := ih (by omega)
      obtain ⟨v, m, ne, hv⟩ := exists_eigenvector U (LinearMap.ker (Matrix.of fun i => star (b i)).mulVecLin)
        (LinearMap.ker_ne_bot_of_finrank_lt (by simpa using le)) fun z v m => funext fun i => by
          obtain ⟨c, e⟩ := eigen z⁻¹ i
          change star (b i) ⬝ᵥ U z *ᵥ v = 0
          rw [dotProduct_mulVec, ← adj, ← star_mulVec, e, star_smul, smul_dotProduct]
          exact smul_eq_zero_of_right _ (congrFun m i)
      have left i : star (b i) ⬝ᵥ v = 0 := congrFun m i
      have right i : star v ⬝ᵥ b i = 0 := by rw [star_dotProduct, left, star_zero]
      obtain ⟨t, pos, e⟩ := RCLike.pos_iff_exists_ofReal.1 (dotProduct_star_self_pos_iff.2 ne)
      have one : ((√t : ℝ) : ℂ)⁻¹ * (((√t : ℝ) : ℂ)⁻¹ * star v ⬝ᵥ v) = 1 := by
        rw [← e, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt pos.le]
        exact inv_mul_cancel₀ (mod_cast pos.ne')
      refine ⟨Fin.cons (((√t : ℝ) : ℂ)⁻¹ • v) b, ?_, fun z => Fin.forall_fin_succ.2 ⟨(hv z).imp fun c e => ?_, eigen z⟩⟩
      · simp [Fin.forall_fin_succ, orth, left, right, one, (Fin.succ_ne_zero _).symm]
      · rw [Fin.cons_zero, mulVec_smul, e, smul_comm]
  obtain ⟨b, orth, eigen⟩ := key r le_rfl
  choose χ e using eigen
  refine ⟨(Matrix.of b)ᵀ, mem_unitaryGroup_iff'.2 (Matrix.ext orth), χ, fun z => Matrix.ext fun i j => ?_⟩
  rw [mul_diagonal, mul_comm (_ᵀ i j)]; exact congrFun (e z j) i

theorem exists_eq_character {χ : ℂ → ℂ} (cont : Continuous χ) (zero : χ 0 = 1) (add : ∀ s t, χ (s + t) = χ s * χ t) :
    ∃ a, χ = character a := by
  have ne s : χ s ≠ 0 := left_ne_zero_of_mul_eq_one (b := χ (-s)) (by simp [← add, zero])
  obtain ⟨f, ⟨f0, e⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun s => ⟨χ s, ne s⟩, cont.subtype_mk _⟩ 0 0 (by simp [zero])
  replace e s : Complex.exp (f s) = χ s := congrArg Subtype.val (congrFun e s)
  let F : ℂ →L[ℝ] ℂ := (AddMonoidHom.mk' f fun s => congrFun <| Complex.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun t => f (s + t)) (g₂ := fun t => f s + f t) (by fun_prop) (by fun_prop)
    (by ext t; simp [Complex.exp_add, e, add]) 0 (by simp [f0])).toRealLinearMap f.continuous
  refine ⟨((F 1 - .I * F .I) / 2, (F 1 + .I * F .I) / 2), funext fun s => (e s).symm.trans (congrArg _ ?_)⟩
  have : f s = s.re • F 1 + s.im • F .I := by rw [← map_smul, ← map_smul, ← map_add]; simp; rfl
  rw [this]
  apply Complex.ext <;> simp <;> ring

def expUnit (s : ℂ) : ℂˣ := .mk0 (Complex.exp s) (Complex.exp_ne_zero s)

@[simp] theorem expUnit_val (s) : (expUnit s : ℂ) = Complex.exp s := rfl

theorem expUnit_surjective : Function.Surjective expUnit := fun z => ⟨Complex.log z, Units.ext (Complex.exp_log z.ne_zero)⟩

theorem continuous_expUnit : Continuous expUnit := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp

theorem exists_characters (U : ℂˣ →* Matrix (Fin r) (Fin r) ℂ) (cont : Continuous U) (unitary : ∀ z, U z ∈ unitaryGroup (Fin r) ℂ) :
    ∃ Q ∈ unitaryGroup (Fin r) ℂ, ∃ a : Fin r → ℂ × ℂ, ∀ s, U (expUnit s) = Q * diagonal (fun i => character (a i) s) * star Q := by
  obtain ⟨Q, hQ, χ, e⟩ := exists_diagonal U unitary
  have d z : star Q * (U z * Q) = diagonal (χ z) := by rw [e, ← mul_assoc, hQ.1, one_mul]
  have mul y z : χ (y * z) = χ y * χ z := diagonal_injective <| by
    rw [← d, map_mul, mul_assoc, e, ← mul_assoc (U y), ← mul_assoc, d, diagonal_mul_diagonal]; rfl
  have one : χ 1 = 1 := diagonal_injective (by rw [← d, map_one, one_mul, hQ.1]; rfl)
  have c i : Continuous (χ · i) := by
    simpa only [d, diagonal_apply_eq] using (show Continuous fun z => star Q * (U z * Q) by fun_prop).matrix_elem i i
  choose a ha using fun i => exists_eq_character (χ := fun s => χ (expUnit s) i) ((c i).comp continuous_expUnit)
    (by simp [expUnit, one]) fun s t => by simp [expUnit, Complex.exp_add, mul]
  exact ⟨Q, hQ, a, fun s => by simp only [← ha]; rw [← e, mul_assoc, hQ.2, mul_one]⟩

theorem unitaryChar_expUnit (n : ℤ × ℝ) (s : ℂ) :
    unitaryChar n (expUnit s) = character (n.2 * .I + n.1 / 2, n.2 * .I - n.1 / 2) s := by
  simp only [unitaryChar, expUnit_val, Complex.norm_exp, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_int_mul,
    ← Complex.exp_add, character]
  push_cast [Complex.re_eq_add_conj]
  ring_nf

theorem unitaryChar_injective : Function.Injective unitaryChar := fun n m h => by
  have := congrArg Prod.fst (character_injective (funext fun s =>
    (unitaryChar_expUnit n s).symm.trans ((congrFun h _).trans (unitaryChar_expUnit m s))))
  simpa [Complex.ext_iff, Prod.ext_iff] using this

theorem parameterTrace_injective : Function.Injective parameterTrace := fun P P' h => by
  classical
  have li : LinearIndependent ℂ unitaryChar := (linearIndependent_monoidHom ℂˣ ℂ).comp
    (fun n => ⟨⟨unitaryChar n, unitaryChar_one n⟩, unitaryChar_mul n⟩) fun _ _ e => unitaryChar_injective (congrArg DFunLike.coe e)
  have e (P : Multiset (ℤ × ℝ)) : Finsupp.linearCombination ℕ unitaryChar P.toFinsupp = parameterTrace P := by
    induction P using Multiset.induction with
    | empty => ext; simp [parameterTrace]
    | cons n P ih => rw [← Multiset.singleton_add, map_add, map_add, ih]; ext; simp [parameterTrace]
  exact Multiset.toFinsupp.injective (li.restrict_scalars' ℕ (by rwa [e, e]))

end FontaineMazurTheory.Local.Infinity.Member
