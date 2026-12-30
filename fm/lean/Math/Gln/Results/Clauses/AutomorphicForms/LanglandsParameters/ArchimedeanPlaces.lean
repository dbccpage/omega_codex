import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.LFunctions.RankinSelberg.ArchimedeanParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory AutomorphicRepresentationsGL
open CharactersWithLocalConditions (Fld Gal)

theorem chC_mul (l : ℤ) (z : ℂ) (u v : ℂˣ) : chC l z ((u : ℂ) * v) = chC l z u * chC l z v := (Arch.ch (l, z)).map_mul u v
theorem chC_neg_one (l : ℤ) (z : ℂ) : chC l z (-1) = (-1) ^ l := by simp [chC]
theorem norm_unit (u : ℂˣ) : ‖(u : ℂ) / (‖(u : ℂ)‖ : ℂ)‖ = 1 := by simp
theorem chC_conj (l : ℤ) (z : ℂ) (u : ℂˣ) : chC l z (conj (u : ℂ)) = chC (-l) z u := by
  rw [chC, chC, norm_conj, ← _root_.inv_zpow', inv_eq_conj (norm_unit u), map_div₀, conj_ofReal]
theorem conj_chC_mul_self (l : ℤ) {z : ℂ} (h : z.re = 0) (u : ℂˣ) : conj (chC l z u) * chC l z u = 1 := by
  rw [conj_mul', chC, norm_mul, norm_zpow, norm_unit, norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 u.ne_zero)]
  simp [h]

theorem exists_fin {α : Type} (M : Multiset α) : ∃ (r : ℕ) (a : Fin r → α), M = Finset.univ.val.map a :=
  Quotient.inductionOn M fun l => ⟨l.length, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
theorem exists_split (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (h : ∀ a ∈ φ, a.2 = 0) : ∃ (M : Multiset (Bool × ℝ)) (N : Multiset (ℕ+ × ℝ)),
    φ = M.map (fun c => (.inl c, (0 : ℝ))) + N.map fun c => (.inr c, (0 : ℝ)) := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨0, 0, rfl⟩
  | cons a φ ih =>
    obtain ⟨M, N, e⟩ := ih fun b m => h b (Multiset.mem_cons_of_mem m)
    have z := h a (Multiset.mem_cons_self _ _)
    obtain ⟨c | c, x⟩ := a <;> obtain rfl : x = 0 := z
    · exact ⟨c ::ₘ M, N, by rw [e, Multiset.map_cons, Multiset.cons_add]⟩
    · exact ⟨M, c ::ₘ N, by rw [e, Multiset.map_cons, Multiset.add_cons]⟩

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
theorem OnReal.sum {F : Option ℂˣ → Matrix ι ι ℂ} {F' : Option ℂˣ → Matrix κ κ ℂ} (h : OnReal F) (h' : OnReal F') : OnReal fun g => fromBlocks (F g) 0 0 (F' g) :=
  ⟨fun g => by simp [fromBlocks_conjTranspose, fromBlocks_multiply, h.unitary, h'.unitary], fun u v => by simp [fromBlocks_multiply, h.mul, h'.mul],
    by simp [fromBlocks_multiply, h.sq, h'.sq], fun u u' e => by simp [fromBlocks_multiply, h.swap u u' e, h'.swap u u' e]⟩
theorem OnReal.blocks {F : κ → Option ℂˣ → Matrix ι ι ℂ} (h : ∀ i, OnReal (F i)) : OnReal fun g => blockDiagonal fun i => F i g :=
  ⟨fun g => by rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_one]; exact congrArg _ (funext fun i => (h i).unitary g),
    fun u v => by rw [← blockDiagonal_mul]; exact congrArg _ (funext fun i => (h i).mul u v),
    by rw [← blockDiagonal_mul]; exact congrArg _ (funext fun i => (h i).sq),
    fun u u' e => by rw [← blockDiagonal_mul, ← blockDiagonal_mul]; exact congrArg _ (funext fun i => (h i).swap u u' e)⟩
omit [DecidableEq ι] [DecidableEq κ] in
theorem character_sum (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) : (fromBlocks X 0 0 Y).trace = X.trace + Y.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem onReal_sign (a : ι → Bool × ℝ) : OnReal fun g => diagonal fun i => realWeilUnitaryCharacter (a i) g := by
  have s (i) : ((-1 : ℂ) ^ (a i).1.toNat) * (-1) ^ (a i).1.toNat = 1 := by rw [← mul_pow]; simp
  refine ⟨fun g => ?_, fun u v => ?_, ?_, fun u u' e => ?_⟩
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    cases g with
    | none => simpa [realWeilUnitaryCharacter] using s i
    | some u => exact conj_chC_mul_self 0 (by simp) u
  · rw [diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => chC_mul _ _ u v)
  · rw [diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => (s i).trans (chC_neg_one 0 _).symm)
  · rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine congrArg _ (funext fun i => ?_)
    simp only [realWeilUnitaryCharacter, Option.elim, e, chC_conj, neg_zero, mul_comm]
end

theorem onReal_induced (c : ℕ+ × ℝ) : OnReal (realInducedRep c) := by
  have s : ((-1 : ℂ) ^ (c.1 : ℕ)) * (-1) ^ (c.1 : ℕ) = 1 := by rw [← mul_pow]; simp
  have t (l u) := conj_chC_mul_self l (z := c.2 * I) (by simp) u
  refine ⟨fun g => ?_, fun u v => ?_, ?_, fun u u' e => ?_⟩
  · cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [realInducedRep, Matrix.mul_apply, s, t]
  · simp [realInducedRep, chC_mul]
  · simp [realInducedRep, chC_neg_one, ← inv_pow]
  · simp [realInducedRep, e, chC_conj, mul_comm]

variable {D : Datum} {k : Fld} [NumberField k] {n : ℕ} (ρ : Rep D k n)
theorem gal_ι (x u) : D.gal (x⁻¹ * D.ι u * x) = 1 := by rw [map_mul, map_mul, D.ι_gal, mul_one, ← map_mul, inv_mul_cancel, map_one]
omit [NumberField k] in
theorem mem_ι (x u) : x⁻¹ * D.ι u * x ∈ (Gal k).comap D.gal := by rw [Subgroup.mem_comap, gal_ι]; exact one_mem _
theorem on_ι (x) : IsUnitaryRepOnSubgroup ⊤ fun u => mat ρ (x⁻¹ * D.ι u * x) := (on_mat ρ).top (mem_ι x) fun u v => by rw [map_mul]; group
theorem mat_j {x} (h : x⁻¹ * D.j * x ∈ (Gal k).comap D.gal) (u) : mat ρ (x⁻¹ * D.j * x) * mat ρ (x⁻¹ * D.ι u * x) = mat ρ (x⁻¹ * (D.j * D.ι u) * x) := by
  rw [← (on_mat ρ).mul _ h _ (mem_ι x u)]
  simp only [mul_assoc, mul_inv_cancel_left]
theorem onReal_mat {x} (h : x⁻¹ * D.j * x ∈ (Gal k).comap D.gal) : OnReal fun g => mat ρ (x⁻¹ * g.elim D.j D.ι * x) := by
  refine ⟨fun g => (on_mat ρ).unitary _ (g.rec h (mem_ι x)), fun u v => (on_ι ρ x).mul u trivial v trivial,
    ((on_mat ρ).mul _ h _ h).symm.trans (congrArg _ ?_), fun u u' e => (mat_j ρ h u).trans (.trans (congrArg _ ?_) ((on_mat ρ).mul _ (mem_ι x u') _ h))⟩
  · simp only [Option.elim, ← D.j_sq, mul_assoc, mul_inv_cancel_left]
  · rw [D.j_conj u u' e]
    simp only [Option.elim, mul_assoc, mul_inv_cancel_left]

theorem s_archimedean : St_archimedean := fun D B k _ n A ρ c x => by
  refine ⟨?_, fun w e => ?_⟩
  · obtain ⟨r, a, e⟩ := exists_fin (BaseChangeAndInduction.pE A (D.emb (inc k) x))
    have t (i) : (a i).2.re = 0 := Inf.re_eq_zero_of_mem_pE_of_tempered c.temperedInf _ _ (e ▸ Multiset.mem_map_of_mem a (Finset.mem_univ_val i))
    refine ⟨r, a, e, (iso_iff (on_ι ρ x) ⟨fun u _ v _ => ?_, fun u _ => ?_, fun _ m => (m trivial).elim⟩).2 fun u _ => ?_⟩
    · rw [diagonal_mul_diagonal]
      exact congrArg _ (funext fun i => chC_mul _ _ u v)
    · rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg _ (funext fun i => conj_chC_mul_self _ (t i) u)
    · rw [c.complex, characterOnComplexUnits, e, Multiset.map_map, trace_diagonal]
      rfl
  · obtain ⟨M, N, f⟩ := exists_split _ (c.temperedInf.1 w)
    obtain ⟨r, a, rfl⟩ := exists_fin M
    obtain ⟨s, b, rfl⟩ := exists_fin N
    rw [Multiset.map_map, Multiset.map_map] at f
    have h := (B.weil.real k (inc k) x).2 (e ▸ InfinitePlace.isReal_iff.1 w.2)
    have m := (Transfer.Global.mem B _).1 h
    refine ⟨r, s, a, b, f, iso_real (onReal_mat ρ m) ((onReal_sign a).sum (.blocks fun i => onReal_induced (b i))) (fun u => ?_) fun u => ?_⟩
    · refine (c.complex x u).trans ?_
      rw [characterOnComplexUnits, e, Inf.pE_real_eq_resRC_recR₂, character_sum, trace_diagonal, trace_blockDiagonal]
      refine (Arch.tC_resRC_eq_sum_tI _ u).trans ?_
      rw [f, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by simp [Arch.realIrreducibleCharacter, realWeilUnitaryCharacter]) (Finset.sum_congr rfl fun i _ => by simp [Arch.realIrreducibleCharacter, realInducedRep])
    · refine (congrArg _ (mat_j ρ m u)).trans ((c.real x u h).trans ?_)
      obtain ⟨o, p⟩ := Inf.mk_w w
      rw [characterOnNontrivialCoset, e, dif_pos o, p, f, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [character_sum, diagonal_mul_diagonal, ← blockDiagonal_mul, trace_diagonal, trace_blockDiagonal]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by simp [realWeilUnitaryCharacter, chC]) (Finset.sum_congr rfl fun i _ => by simp [realInducedRep])

end MainClauses.ArithmeticGeometry.Param
