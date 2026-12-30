import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.TensorProducts

namespace LanglandsGroupTheory.Forms
open Matrix Finset Statement

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_reorder {α : Type} {f : ι → α} {g : κ → α} (h : univ.val.map f = univ.val.map g) : ∃ e : ι ≃ κ, ∀ i, g (e i) = f i := by
  classical
  refine ⟨.ofFiberEquiv fun a => Fintype.equivOfCardEq ?_, Equiv.ofFiberEquiv_map _⟩
  simpa only [Multiset.count_map, Fintype.card_subtype, card, filter_val, eq_comm] using congrArg (Multiset.count a) h

open scoped Matrix.Norms.L2Operator in
theorem exists_diagonal [DecidableEq ι] {A : Matrix ι ι ℂ} (u : A ∈ unitaryGroup ι ℂ) :
    ∃ (V : unitaryGroup ι ℂ) (x : ι → ℂ), A = V.1 * diagonal x * star V.1 := by
  obtain ⟨e⟩ : Nonempty (ℂ ≃ ℝ) := Cardinal.eq.1 (Cardinal.mk_complex.trans Cardinal.mk_real.symm)
  have n := isStarNormal_of_mem_unitary u
  have c (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ A) := A.finite_spectrum.continuousOn f
  have h : (cfc (fun z : ℂ => (e z : ℂ)) A).IsHermitian := (cfc_star (fun z : ℂ => (e z : ℂ)) A).symm.trans (by simp)
  have part (f : ℂ → ℝ) : ∃ x, cfc (fun z => (f z : ℂ)) A = h.eigenvectorUnitary.1 * diagonal x * star h.eigenvectorUnitary.1 := by
    refine ⟨_, .trans ?_ (h.cfc_eq (f ∘ e.symm))⟩
    rw [cfc_real_eq_complex _ h.isSelfAdjoint, ← cfc_comp' _ _ A ((A.finite_spectrum.image _).continuousOn _) (c _)]
    simp
  obtain ⟨x, a⟩ := part Complex.re
  obtain ⟨y, b⟩ := part Complex.im
  refine ⟨h.eigenvectorUnitary, fun i => x i + (Complex.I • y) i, ?_⟩
  rw [← diagonal_add, diagonal_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← a, ← b, ← cfc_smul _ _ _ (c _), ← cfc_add _ _ _ (c _) (c _)]
  simp [mul_comm Complex.I, cfc_id' ℂ A]

def IsFunctor (Φ : Multiset ℂ → Multiset ℂ) : Prop := ∀ d, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
  (F : Matrix (Fin d) (Fin d) ℂ →* Matrix κ κ ℂ), Continuous F ∧ (∀ A, F Aᴴ = (F A)ᴴ) ∧
    ∀ x, ∃ y, F (diagonal x) = diagonal y ∧ univ.val.map y = Φ (univ.val.map x)

open Set.powersetCard exteriorPower in
theorem isFunctor_exterior (m : ℕ) : IsFunctor (exterior m) := fun d => by
  let b := Pi.basisFun ℂ (Fin d)
  let F : Matrix (Fin d) (Fin d) ℂ →* Matrix _ _ ℂ := (LinearMap.toMatrixAlgEquiv (b.exteriorPower m)).toMonoidHom.comp
    ⟨⟨fun A => exteriorPower.map m A.toLin', by simp [Module.End.one_eq_id]⟩, by simp [Module.End.mul_eq_comp]⟩
  have entry A s t : F A s t = (A.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm t)).det := by
    refine (LinearMap.toMatrixAlgEquiv_apply ..).trans ?_
    rw [← det_transpose, basis_repr_apply, basis_apply, ιMulti_family]
    refine (congrArg _ (map_apply_ιMulti ..)).trans ((ιMultiDual_apply_ιMulti ..).trans (congrArg _ ?_))
    ext; simp [b]
  refine ⟨_, _, _, F, continuous_matrix fun s t => ?_, fun A => ?_, fun x => ⟨fun s => ∏ i ∈ s.1, x i, ?_, ?_⟩⟩
  · simp only [entry]; fun_prop
  · ext; simp only [conjTranspose_apply, entry, ← det_conjTranspose, conjTranspose_submatrix]
  · ext s t
    rw [← mul_one (diagonal fun s : Set.powersetCard (Fin d) m => _), diagonal_mul, ← F.map_one, entry, entry,
      ← s.1.map_orderEmbOfFin_univ s.2, Finset.prod_map, ← det_mul_column]
    congr 1; ext; simp [diagonal_apply, one_apply, ofFinEmbEquiv_symm_apply]
  · rw [exterior, Multiset.powersetCard_map, ← map_val_val_powersetCard,
      show univ.powersetCard m = (univ : Finset (Set.powersetCard (Fin d) m)).map (.subtype _) by ext; simp]
    simp only [map_val, Multiset.map_map]; rfl

theorem symmetric_map [DecidableEq ι] (m : ℕ) (x : ι → ℂ) :
    symmetric m (univ.val.map x) = univ.val.map fun s : Sym ι m => (s.1.map x).prod := by
  classical
  obtain ⟨e, k⟩ := exists_reorder (Multiset.map_univ_coe (univ.val.map x))
  rw [symmetric, ← map_univ_equiv (Sym.equivCongr (n := m) e), map_val, Multiset.map_map]
  exact Multiset.map_congr (by congr!) fun s _ => by simp [k]

def tensorPower [DecidableEq ι] (m : ℕ) : Matrix ι ι ℂ →* Matrix (Fin m → ι) (Fin m → ι) ℂ where
  toFun A := .of fun v w => ∏ i, A (v i) (w i)
  map_one' := by ext; simp [one_apply, Fintype.prod_boole, funext_iff]
  map_mul' A B := by ext; simp [mul_apply, Fintype.prod_sum, prod_mul_distrib]

theorem isFunctor_symmetric (m : ℕ) : IsFunctor (symmetric m) := fun d => by
  let T := tensorPower (ι := Fin d) m
  have entry A v w : T A v w = ∏ i, A (v i) (w i) := rfl
  obtain ⟨q, val⟩ : ∃ q : (Fin m → Fin d) → Sym (Fin d) m, ∀ w, (q w).1 = univ.val.map w := ⟨fun w => ⟨univ.val.map w, by simp⟩, fun _ => rfl⟩
  have onto : Function.Surjective q := by
    rintro ⟨⟨l⟩, rfl⟩
    exact ⟨l.get, Subtype.ext ((val _).trans ((Fin.univ_val_map _).trans (congrArg _ l.ofFn_get)))⟩
  choose r sec using onto
  obtain ⟨c, real, sq⟩ : ∃ c : Sym (Fin d) m → ℂ, (∀ s, starRingEnd ℂ (c s) = c s) ∧ ∀ s, #{w | q w = s} * (c s * c s) = 1 := by
    refine ⟨fun s => (√(#{w | q w = s} : ℝ)⁻¹ : ℝ), fun _ => Complex.conj_ofReal _, fun s => ?_⟩
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨r s, by simp [sec]⟩))
  have ne s : c s ≠ 0 := fun z => by simpa [z] using sq s
  let V : Matrix _ _ ℂ := .of fun w s => if q w = s then c s else 0
  have left (B : Matrix _ (Sym (Fin d) m) ℂ) w s : (V * B) w s = c (q w) * B (q w) s := by simp [mul_apply, V]
  have one : Vᴴ * V = 1 := by
    ext s t
    by_cases e : s = t
    · simp +contextual [mul_apply, V, e, ← sum_filter, real, sq, one_apply]
    · simp +contextual [mul_apply, V, e, Ne.symm e]
  have keeps A : V * (Vᴴ * T A * V) = T A * V := by
    suffices e : T A * V = V * Matrix.of fun s t => (T A * V) (r s) t / c s by rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc Vᴴ, one, Matrix.one_mul]
    ext w t
    obtain ⟨e, k⟩ := exists_reorder (f := w) (g := r (q w)) (by rw [← val, ← val, sec])
    rw [left, of_apply, mul_div_cancel₀ _ (ne _), mul_apply, mul_apply]
    refine Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun v => ?_
    have : q (e.arrowCongr (.refl _) v) = q v := Subtype.ext <| by
      rw [val, val]; exact (Multiset.map_map v e.symm _).symm.trans (congrArg _ (Multiset.map_univ_val_equiv _))
    rw [entry, entry, ← e.prod_comp fun i => A (r _ i) _]
    simp [V, this, k]
  refine ⟨_, _, _, ⟨⟨fun A => Vᴴ * T A * V, by simpa⟩, fun A B => ?_⟩, ?_, fun A => ?_, fun x => ⟨_, ?_, (symmetric_map m x).symm⟩⟩
  · dsimp only; rw [Matrix.mul_assoc _ V, keeps]; simp [Matrix.mul_assoc]
  · have : Continuous T := continuous_matrix fun v w => by simp only [entry]; fun_prop
    exact (by fun_prop : Continuous fun A => Vᴴ * T A * V)
  · simp [show T Aᴴ = (T A)ᴴ by ext; simp [entry], Matrix.mul_assoc]
  have diag : T (diagonal x) = diagonal fun w => ((q w).1.map x).prod := by
    ext v w
    simp only [entry, diagonal_apply, Fintype.prod_ite_zero, funext_iff, val, Multiset.map_map]; congr 1
  have : T (diagonal x) * V = V * diagonal fun s : Sym (Fin d) m => (s.1.map x).prod := by
    ext w s
    rw [diag, diagonal_mul, mul_diagonal]; by_cases e : q w = s <;> simp [V, e, mul_comm]
  change Vᴴ * T _ * V = _
  rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, one, Matrix.one_mul]

end LanglandsGroupTheory.Forms
